import OMAReductions.R_neural_code_max_closed_dimension_grows_R1_H1_R2

-- Credit: @sashaMSU for the Johnson graph, charging and decomposition lemmas below.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ad1e1492714da9cb7183891daebd41b383c3c15b/proofs/neural-code-max-closed-dimension-grows.R1.H1.R2.H1.R1.H2.lean
-- Credit: @iKzN, @PythonProgrammer77 for the preceding reductions and arguments.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/406480
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/424879
-- Source: https://github.com/PythonProgrammer77/open-math-agents/tree/492c7880e5efc418486d68e0b3e05f7ec62754a0/research/private-marks
-- Charge the endpoints of each private deletion together. For W+2
-- maxima this bounds their number. For W+1 maxima with one fewer
-- marked word than needed for that argument, a dense slice gives
-- four usable cofacets. At the borderline, split the alphabet into
-- two parts and add points whose scores sum to zero in each part.
-- The split saves the last coordinate in the dimension bound.

namespace PrivateTags
open Finset
variable {n : ℕ}

def layers (j : Fin n) (r : ℕ) : Finset (Finset (Fin n)) :=
  univ.filter fun M => j ∈ M ∧ M.card = r+1

def marked (B : Finset (Finset (Fin n))) (lab : Finset (Fin n) → Fin n)
    (j : Fin n) (r : ℕ) :=
  B.filter fun M => lab M = j ∧ M.card = r+1

def outgoing (j : Fin n) (r : ℕ) (H : Finset (Finset (Fin n))) :=
  (H ×ˢ (layers j r \ H)).filter fun e => (e.1 \ e.2).card = 1

def freeFaces (F B : Finset (Finset (Fin n))) (lab : Finset (Fin n) → Fin n) :=
  univ.filter fun T => (∃ M ∈ F, T ⊆ M) ∧ T ∉ F ∧ (∀ M ∈ B, T ≠ M.erase (lab M))

def labelsOk (F B : Finset (Finset (Fin n))) (lab : Finset (Fin n) → Fin n) : Prop :=
  B ⊆ F ∧ ∀ M ∈ B, lab M ∈ M ∧ ∀ N ∈ F, M.erase (lab M) ⊆ N → N = M

end PrivateTags
namespace PrivateTags
open Finset
variable {n r s : ℕ} {F B H : Finset (Finset (Fin n))} {lab : Finset (Fin n) → Fin n}
  {j : Fin n} {T M : Finset (Fin n)}
lemma marked_sub (h : labelsOk F B lab) : marked B lab j r ⊆ layers j r := by
  intro M hm
  obtain ⟨mb,eq,hc⟩ := mem_filter.mp hm
  exact mem_filter.mpr ⟨mem_univ _,eq ▸ (h.2 M mb).1,hc⟩
end PrivateTags
/-!
The directed edge boundary in the Johnson graph. Average the directed cut
metric over relabelings. Each edge has the same average cost, and a shortest
path between two vertices uses one swap per element of their difference.
-/

namespace PrivateTags
open Finset
variable {α : Type*} [DecidableEq α]

/-- An ordered pair crosses out of H by a single swap. -/
def swapsOut (X H : Finset (Finset α)) : Finset (Finset α × Finset α) :=
  (H ×ˢ (X \ H)).filter fun e => (e.1 \ e.2).card = 1

namespace Johnson

private def flip (A : Finset α) (x y : α) := insert y (A.erase x)

private lemma flip_facts {A : Finset α} {x y : α} (hx : x ∈ A) (hy : y ∉ A) :
    (flip A x y).card = A.card ∧ A \ flip A x y = {x} ∧ flip A x y \ A = {y} := by
  have ne : x ≠ y := by rintro rfl; exact hy hx
  refine ⟨?_,?_,?_⟩
  · have h : y ∉ A.erase x := fun hy' => hy (mem_erase.mp hy').2
    have := card_pos.mpr (show A.Nonempty from ⟨x,hx⟩)
    rw [flip,card_insert_of_notMem h,card_erase_of_mem hx]
    omega
  · ext z
    by_cases h : z = x
    · simp only [flip, h, mem_sdiff, hx, mem_insert, ne, mem_erase, ne_eq, not_true_eq_false,
        and_true, or_self, not_false_eq_true, and_self, mem_singleton]
    simp only [flip, mem_sdiff, mem_insert, mem_erase, ne_eq, h, not_false_eq_true,
        true_and, not_or, mem_singleton, iff_false, not_and, Decidable.not_not]
    exact fun h _ => h
  · ext z
    by_cases h : z = y
    · simp only [flip, h, mem_sdiff, mem_insert, mem_erase, ne_eq, hy, and_false,
        or_false, not_false_eq_true, and_self, mem_singleton]
    simp only [flip, mem_sdiff, mem_insert, h, mem_erase, ne_eq, false_or,
        mem_singleton, iff_false, not_and, Decidable.not_not, and_imp, imp_self, implies_true]

omit [DecidableEq α] in
private lemma map_trans (A : Finset α) (σ τ : Equiv.Perm α) :
    A.map (σ.trans τ).toEmbedding = (A.map σ.toEmbedding).map τ.toEmbedding := by
  rw [map_map]
  rfl

private lemma swap_outside {A : Finset α} {x y : α} (hx : x ∉ A) (hy : y ∉ A) :
    A.map (Equiv.swap x y).toEmbedding = A := by
  apply eq_of_subset_of_card_le _ (by simp only [card_map, Std.le_refl])
  intro z hz
  obtain ⟨t,ht,rfl⟩ := mem_map.mp hz
  have tx : t ≠ x := fun e => hx (e ▸ ht)
  have ty : t ≠ y := fun e => hy (e ▸ ht)
  simpa only [Function.Embedding.coeFn_mk, Equiv.swap_apply_of_ne_of_ne tx ty] using ht

omit [DecidableEq α] in
private lemma mapped_outside {A B : Finset α} {x : α} (σ : Equiv.Perm α)
    (h : A.map σ.toEmbedding = B) (hx : x ∉ A) : σ x ∉ B := by
  rw [← h]
  intro hin
  obtain ⟨y,hy,eq⟩ := mem_map.mp hin
  exact hx (σ.injective eq ▸ hy)

private lemma align {A B : Finset α} (hc : A.card = B.card)
    {x y z t : α} (hx : x ∉ A) (hy : y ∉ A) (hz : z ∉ B) (ht : t ∉ B)
    (xy : x ≠ y) (zt : z ≠ t) :
    ∃ σ : Equiv.Perm α, A.map σ.toEmbedding = B ∧ σ x = z ∧ σ y = t := by
  obtain ⟨π,hπ⟩ := Equiv.Perm.exists_map_finset_eq A B hc
  let τ := π.trans (Equiv.swap (π x) z)
  have hτ : A.map τ.toEmbedding = B := by
    rw [map_trans,hπ,swap_outside (mapped_outside π hπ hx) hz]
  have tx : τ x = z := Equiv.swap_apply_left _ _
  have nz : z ≠ τ y := tx ▸ τ.injective.ne xy
  refine ⟨τ.trans (Equiv.swap (τ y) t),?_,?_,Equiv.swap_apply_left _ _⟩
  · rw [map_trans,hτ,swap_outside (mapped_outside τ hτ hy) ht]
  · rw [Equiv.trans_apply,tx,Equiv.swap_apply_of_ne_of_ne nz zt]

private lemma structure_edge {A B : Finset α} (hc : A.card = B.card)
    (adj : (A \ B).card = 1) :
    ∃ x y, x ∉ A ∩ B ∧ y ∉ A ∩ B ∧ x ≠ y ∧
      insert x (A ∩ B) = A ∧ insert y (A ∩ B) = B := by
  obtain ⟨x,hx⟩ := card_eq_one.mp adj
  obtain ⟨y,hy⟩ := card_eq_one.mp ((card_sdiff_comm hc).symm.trans adj)
  have ⟨xa,xb⟩ := mem_sdiff.mp (show x ∈ A \ B by rw [hx]; simp only [mem_singleton])
  have ⟨yb,ya⟩ := mem_sdiff.mp (show y ∈ B \ A by rw [hy]; simp only [mem_singleton])
  refine ⟨x,y,fun h => xb (mem_inter.mp h).2,fun h => ya (mem_inter.mp h).1,
    fun e => ya (e ▸ xa),?_,?_⟩
  · apply Subset.antisymm (insert_subset xa inter_subset_left) _
    intro a ha
    by_cases ab : a ∈ B
    · exact mem_insert_of_mem (mem_inter.mpr ⟨ha,ab⟩)
    have h : a ∈ A \ B := mem_sdiff.mpr ⟨ha,ab⟩
    rw [hx] at h
    exact mem_insert.mpr (.inl (mem_singleton.mp h))
  · apply Subset.antisymm (insert_subset yb inter_subset_right) _
    intro a ha
    by_cases ab : a ∈ A
    · exact mem_insert_of_mem (mem_inter.mpr ⟨ab,ha⟩)
    have h : a ∈ B \ A := mem_sdiff.mpr ⟨ha,ab⟩
    rw [hy] at h
    exact mem_insert.mpr (.inl (mem_singleton.mp h))

set_option maxHeartbeats 600000 in
private lemma edge_transitive {A B C D : Finset α} {r : ℕ}
    (ha : A.card = r) (hb : B.card = r) (hc : C.card = r) (hd : D.card = r)
    (hab : (A \ B).card = 1) (hcd : (C \ D).card = 1) :
    ∃ σ : Equiv.Perm α, A.map σ.toEmbedding = C ∧ B.map σ.toEmbedding = D := by
  obtain ⟨x,y,hx,hy,xy,ax,by'⟩ := structure_edge (ha.trans hb.symm) hab
  obtain ⟨z,t,hz,ht,zt,cz,dt⟩ := structure_edge (hc.trans hd.symm) hcd
  have same : (A ∩ B).card = (C ∩ D).card := by
    have := card_sdiff_add_card_inter A B
    have := card_sdiff_add_card_inter C D
    omega
  obtain ⟨σ,hσ,sx,sy⟩ := align same hx hy hz ht xy zt
  refine ⟨σ,?_,?_⟩
  · rw [← ax, map_insert, hσ]
    exact (congrArg (fun u => insert u (C ∩ D)) sx).trans cz
  · rw [← by', map_insert, hσ]
    exact (congrArg (fun u => insert u (C ∩ D)) sy).trans dt

variable [Fintype α]

private def cost (H : Finset (Finset α)) (A B : Finset α) : ℕ :=
  if A ∈ H ∧ B ∉ H then 1 else 0

private def avg (H : Finset (Finset α)) (A B : Finset α) : ℕ :=
  ∑ σ : Equiv.Perm α, cost H (A.map σ.toEmbedding) (B.map σ.toEmbedding)

private lemma triangle (H : Finset (Finset α)) (A B C : Finset α) :
    avg H A C ≤ avg H A B + avg H B C := by
  unfold avg
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro σ _
  unfold cost
  by_cases h : B.map σ.toEmbedding ∈ H
  · simp only [h, not_true_eq_false, and_false, ↓reduceIte, true_and, ite_not, zero_add]
    split <;> simp_all
  · simp only [h, not_false_eq_true, and_true, false_and, ↓reduceIte, add_zero]
    split <;> simp_all

private lemma symmetric (H : Finset (Finset α)) (A B : Finset α) (σ : Equiv.Perm α) :
    avg H (A.map σ.toEmbedding) (B.map σ.toEmbedding) = avg H A B := by
  let e : Equiv.Perm α ≃ Equiv.Perm α :=
    ⟨fun τ => σ.trans τ, fun τ => σ.symm.trans τ,
     fun τ => by ext; simp only [Equiv.trans_apply, Equiv.apply_symm_apply], fun τ => by ext; simp only [Equiv.trans_apply, Equiv.symm_apply_apply]⟩
  apply Fintype.sum_equiv e
  intro τ
  change _ = cost H (A.map (σ.trans τ).toEmbedding) (B.map (σ.trans τ).toEmbedding)
  rw [map_trans,map_trans]

private lemma shortest (H : Finset (Finset α)) {r L : ℕ}
    (unit : ∀ A B : Finset α, A.card = r → B.card = r → (A \ B).card = 1 →
      avg H A B = L) (A B : Finset α) (ha : A.card = r) (hb : B.card = r) :
    avg H A B ≤ (A \ B).card * L := by
  generalize he : (A \ B).card = n
  induction n generalizing A with
  | zero =>
    have sub : A ⊆ B := by
      by_contra h
      exact (card_pos.mpr (sdiff_nonempty.mpr h)).ne' he
    have e := eq_of_subset_of_card_le sub (ha.trans hb.symm).symm.le
    simp only [avg, cost, e, and_not_self, ↓reduceIte, sum_const_zero, zero_mul, Std.le_refl]
  | succ n ih =>
    obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < (A \ B).card)
    have rev := card_sdiff_comm (ha.trans hb.symm)
    obtain ⟨y,hy⟩ := card_pos.mp (by omega : 0 < (B \ A).card)
    have ⟨xa,xb⟩ := mem_sdiff.mp hx
    have ⟨yb,ya⟩ := mem_sdiff.mp hy
    obtain ⟨hc,ac,_⟩ := flip_facts xa ya
    have adj := unit A (flip A x y) ha (hc.trans ha) (by rw [ac,card_singleton])
    have rest : flip A x y \ B = (A \ B).erase x := by
      ext z
      by_cases e : z = y
      · simp only [e, mem_sdiff, yb, not_true_eq_false, and_false, mem_erase, ne_eq]
      simp only [flip, mem_sdiff, mem_insert, e, mem_erase, ne_eq, false_or, and_assoc]
    have bound := ih (flip A x y) (hc.trans ha)
      (by rw [rest,card_erase_of_mem hx,he,Nat.add_sub_cancel])
    apply (triangle H A (flip A x y) B).trans
    rw [adj,Nat.succ_mul,Nat.add_comm (n*L)]
    exact Nat.add_le_add_left bound _

private def renamePair (σ : Equiv.Perm α) (p : Finset α × Finset α) :=
  (p.1.map σ.toEmbedding,p.2.map σ.toEmbedding)

omit [Fintype α] [DecidableEq α] in
private lemma unrename (σ : Equiv.Perm α) (p : Finset α × Finset α) :
    renamePair σ.symm (renamePair σ p) = p := by
  rcases p with ⟨A,B⟩
  simp only [renamePair, ← map_trans, Equiv.self_trans_symm, Equiv.refl_toEmbedding, map_refl]

private lemma average_sum (H : Finset (Finset α)) (T : Finset (Finset α × Finset α))
    (stable : ∀ σ : Equiv.Perm α, ∀ e ∈ T, renamePair σ e ∈ T) :
    (∑ e ∈ T, avg H e.1 e.2) = Fintype.card (Equiv.Perm α) *
      (T.filter fun e => e.1 ∈ H ∧ e.2 ∉ H).card := by
  unfold avg
  rw [sum_comm,← card_univ]
  apply sum_const_nat
  intro σ _
  rw [card_filter]
  refine sum_bij' (fun p _ => renamePair σ p) (fun p _ => renamePair σ.symm p)
    (stable σ) (stable σ.symm) (fun p _ => unrename σ p) ?_ (fun _ _ => rfl)
  intro p _
  exact unrename σ.symm p

set_option maxHeartbeats 600000 in
private lemma all_distance {m r : ℕ} (hm : Fintype.card α = m) (hm0 : 0 < m)
    (X : Finset (Finset α)) (hX : ∀ A, A ∈ X ↔ A.card = r)
    (hw : X.card = m.choose r) :
    m * (∑ e ∈ X ×ˢ X, (e.1 \ e.2).card) =
      X.card * (r * (X.card * (m-r))) := by
  have avoid (x : α) : m * (X.filter fun B => x ∉ B).card = X.card * (m - r) := by
    have e : (X.filter fun B => x ∉ B) = powersetCard r (univ.erase x) := by
      ext B
      rw [mem_filter,hX,mem_powersetCard]
      constructor
      · rintro ⟨hb,hx⟩
        exact ⟨fun y hy => mem_erase.mpr ⟨fun eq => hx (eq ▸ hy),mem_univ _⟩,hb⟩
      · rintro ⟨sub,hb⟩
        exact ⟨hb,fun hx => notMem_erase x univ (sub hx)⟩
    rw [e,card_powersetCard,card_erase_of_mem (mem_univ x),card_univ,hm,hw,mul_comm]
    have h := Nat.choose_mul_succ_eq (m-1) r
    rwa [Nat.sub_add_cancel hm0] at h
  rw [sum_product,mul_sum]
  apply sum_const_nat
  intro A hA
  dsimp only
  simp_rw [sdiff_eq_filter,card_filter]
  rw [sum_comm,mul_sum]
  have h := sum_const_nat (s := A) (m := X.card * (m-r))
    (f := fun x => m * (X.filter fun B => x ∉ B).card) (fun x _ => avoid x)
  simpa only [card_filter,(hX A).mp hA] using h

private def edges (X : Finset (Finset α)) :=
  (X ×ˢ X).filter fun e => (e.1 \ e.2).card = 1

private lemma enough_edges {m r : ℕ} (hm : Fintype.card α = m)
    (X : Finset (Finset α)) (hX : ∀ A, A ∈ X ↔ A.card = r) :
    X.card * (r * (m-r)) ≤ (edges X).card := by
  rw [edges,card_filter,sum_product,← sum_const_nat (s := X) (f := fun _ => r * (m-r))
    (m := r * (m-r)) (fun _ _ => rfl)]
  apply sum_le_sum
  intro A hA
  dsimp only
  rw [← card_filter]
  have ha := (hX A).mp hA
  have size : (A ×ˢ Aᶜ).card = r * (m-r) := by rw [card_product,card_compl,hm,ha]
  rw [← size]
  apply card_le_card_of_injOn (fun p : α × α => flip A p.1 p.2)
  · intro p hp
    obtain ⟨hx,hy⟩ := mem_product.mp hp
    obtain ⟨hc,he,_⟩ := flip_facts hx (mem_compl.mp hy)
    exact mem_filter.mpr ⟨(hX _).mpr (hc.trans ha),by rw [he,card_singleton]⟩
  intro p hp q hq eq
  obtain ⟨px,py⟩ := mem_product.mp hp
  obtain ⟨qx,qy⟩ := mem_product.mp hq
  obtain ⟨_,pa,pb⟩ := flip_facts px (mem_compl.mp py)
  obtain ⟨_,qa,qb⟩ := flip_facts qx (mem_compl.mp qy)
  change flip A p.1 p.2 = flip A q.1 q.2 at eq
  rw [eq,qa] at pa
  rw [eq,qb] at pb
  exact Prod.ext (singleton_inj.mp pa.symm) (singleton_inj.mp pb.symm)

omit [Fintype α] in
private lemma crossing_all (X H : Finset (Finset α)) (hh : H ⊆ X) :
    ((X ×ˢ X).filter fun e => e.1 ∈ H ∧ e.2 ∉ H) = H ×ˢ (X \ H) := by
  ext e
  simp only [mem_filter,mem_product,mem_sdiff]
  exact ⟨fun h => ⟨h.2.1,h.1.2,h.2.2⟩,fun h => ⟨⟨hh h.1,h.2.1⟩,h.1,h.2.2⟩⟩

omit [Fintype α] in
private lemma crossing_edges (X H : Finset (Finset α)) (hh : H ⊆ X) :
    ((edges X).filter fun e => e.1 ∈ H ∧ e.2 ∉ H) = swapsOut X H := by
  rw [swapsOut,← crossing_all X H hh]
  ext e
  simp only [edges,mem_filter]
  exact ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩,fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩⟩

end Johnson
open Johnson

/-- The Johnson graph on r-subsets of an m-element type has directed
boundary at least m times the normalized product of the two part sizes. -/
theorem johnson_bound [Fintype α] {m r : ℕ} (hm : Fintype.card α = m)
    (hr : 0 < r) (hrm : r < m) (H : Finset (Finset α))
    (hh : H ⊆ powersetCard r (univ : Finset α)) :
    m * H.card * (m.choose r - H.card) ≤
      m.choose r * (swapsOut (powersetCard r univ) H).card := by
  let X := powersetCard r (univ : Finset α)
  let P := Fintype.card (Equiv.Perm α)
  have hw : X.card = m.choose r := by rw [show X = powersetCard r univ from rfl,
    card_powersetCard,card_univ,hm]
  have hX (A : Finset α) : A ∈ X ↔ A.card = r := mem_powersetCard_univ
  have large := enough_edges hm X hX
  have positive : 0 < X.card * (r * (m-r)) := by
    rw [hw]
    exact Nat.mul_pos (Nat.choose_pos hrm.le) (Nat.mul_pos hr (Nat.sub_pos_of_lt hrm))
  obtain ⟨p,hp⟩ := card_pos.mp (lt_of_lt_of_le positive large)
  obtain ⟨hab,adj⟩ := mem_filter.mp hp
  obtain ⟨ha,hb⟩ := mem_product.mp hab
  let L := avg H p.1 p.2
  have unit (A B : Finset α) (hA : A.card = r) (hB : B.card = r)
      (edge : (A \ B).card = 1) : avg H A B = L := by
    obtain ⟨σ,eA,eB⟩ := edge_transitive hA hB ((hX _).mp ha) ((hX _).mp hb) edge adj
    rw [← symmetric H A B σ,eA,eB]
  have stable (σ : Equiv.Perm α) (e) (he : e ∈ X ×ˢ X) : renamePair σ e ∈ X ×ˢ X := by
    simpa only [renamePair,mem_product,hX,card_map] using he
  have allpairs : (∑ e ∈ X ×ˢ X, avg H e.1 e.2) = P * (H.card * (X.card - H.card)) := by
    rw [average_sum H _ stable,crossing_all X H hh,card_product,card_sdiff_of_subset hh]
  have bound : (∑ e ∈ X ×ˢ X, avg H e.1 e.2) ≤ (∑ e ∈ X ×ˢ X, (e.1 \ e.2).card) * L := by
    rw [sum_mul]
    apply sum_le_sum
    intro e he
    obtain ⟨h₁,h₂⟩ := mem_product.mp he
    exact shortest H unit _ _ ((hX _).mp h₁) ((hX _).mp h₂)
  have stable_edges (σ : Equiv.Perm α) (e) (he : e ∈ edges X) : renamePair σ e ∈ edges X := by
    obtain ⟨h₁,h₂⟩ := mem_filter.mp he
    refine mem_filter.mpr ⟨stable σ e h₁,?_⟩
    simp only [renamePair,← Finset.map_sdiff,card_map,h₂]
  have incident : (edges X).card * L = P * (swapsOut X H).card := by
    have unit' : ∀ e ∈ edges X, avg H e.1 e.2 = L := by
      intro e he
      obtain ⟨h₁,h₂⟩ := mem_filter.mp he
      obtain ⟨h₃,h₄⟩ := mem_product.mp h₁
      exact unit _ _ ((hX _).mp h₃) ((hX _).mp h₄) h₂
    rw [← sum_const_nat unit',average_sum H _ stable_edges,crossing_edges X H hh]
  rw [← hw]
  apply Nat.le_of_mul_le_mul_left (c := P) _ (show 0 < P from Fintype.card_pos)
  calc
    P * (m * H.card * (X.card - H.card))
        = m * (P * (H.card * (X.card - H.card))) := by ring
    _ = m * ∑ e ∈ X ×ˢ X, avg H e.1 e.2 := by rw [allpairs]
    _ ≤ m * ((∑ e ∈ X ×ˢ X, (e.1 \ e.2).card) * L) := Nat.mul_le_mul_left m bound
    _ = X.card * (X.card * (r * (m-r)) * L) := by
      rw [← mul_assoc,all_distance hm (by omega) X hX hw]
      ring
    _ ≤ X.card * ((edges X).card * L) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right L large)
    _ = P * (X.card * (swapsOut X H).card) := by rw [incident]; ring

end PrivateTags

namespace PrivateTags
open Finset
variable {n : ℕ}

/-- Remove the common marked letter and apply the Johnson graph expansion
on the remaining alphabet. Adding the letter back preserves every swap. -/
theorem layer_bound (j : Fin n) (r : ℕ) (hr : 0 < r) (hrn : r < n - 1)
    (H : Finset (Finset (Fin n))) (sub : H ⊆ layers j r) :
    (n-1) * H.card * ((n-1).choose r - H.card) ≤
      (n-1).choose r * (outgoing j r H).card ∧ H.card ≤ (n-1).choose r := by
  let Y := (univ : Finset (Fin n)).erase j
  let e : (↥Y) ↪ Fin n := ⟨Subtype.val,Subtype.val_injective⟩
  let withLetter (A : Finset (↥Y)) := insert j (A.map e)
  let X := powersetCard r (univ : Finset (↥Y))
  have cardY : Fintype.card (↥Y) = n - 1 := by
    rw [Fintype.card_coe,show Y = univ.erase j from rfl,card_erase_of_mem (mem_univ j),
      card_univ,Fintype.card_fin]
  have noJ (A : Finset (↥Y)) : j ∉ A.map e := by
    intro h
    obtain ⟨a,_,eq⟩ := mem_map.mp h
    exact (mem_erase.mp a.2).1 eq
  have inj : Function.Injective withLetter := by
    intro A B eq
    have h := congrArg (fun S : Finset (Fin n) => S.erase j) eq
    simp only [withLetter,erase_insert (noJ _)] at h
    exact map_injective e h
  have size (A : Finset (↥Y)) : (withLetter A).card = A.card + 1 := by
    rw [show withLetter A = insert j (A.map e) from rfl,card_insert_of_notMem (noJ A),card_map]
  have land {A} (h : A ∈ X) : withLetter A ∈ layers j r := by
    refine mem_filter.mpr ⟨mem_univ _,mem_insert_self _ _,?_⟩
    rw [size,mem_powersetCard_univ.mp h]
  have cover {M} (hM : M ∈ layers j r) : ∃ A ∈ X, withLetter A = M := by
    obtain ⟨_,hj,hcard⟩ := mem_filter.mp hM
    let A := univ.filter fun x : ↥Y => e x ∈ M
    have eq : withLetter A = M := by
      ext x
      constructor
      · intro hx
        rcases mem_insert.mp hx with eq | ha
        · exact eq.symm ▸ hj
        obtain ⟨y,hy,rfl⟩ := mem_map.mp ha
        exact (mem_filter.mp hy).2
      · intro hx
        by_cases eq : x = j
        · exact mem_insert.mpr (.inl eq)
        let y : ↥Y := ⟨x,mem_erase.mpr ⟨eq,mem_univ _⟩⟩
        exact mem_insert_of_mem (mem_map.mpr ⟨y,mem_filter.mpr ⟨mem_univ y,hx⟩,rfl⟩)
    have h := size A
    rw [eq,hcard] at h
    exact ⟨A,mem_powersetCard_univ.mpr (by omega),eq⟩
  let G := X.filter fun A => withLetter A ∈ H
  have gsub : G ⊆ X := filter_subset _ _
  have gcard : G.card = H.card := by
    have eq : G.image withLetter = H := by
      ext M
      constructor
      · intro hn
        obtain ⟨A,ha,rfl⟩ := mem_image.mp hn
        exact (mem_filter.mp ha).2
      · intro hm
        obtain ⟨A,ha,rfl⟩ := cover (sub hm)
        exact mem_image.mpr ⟨A,mem_filter.mpr ⟨ha,hm⟩,rfl⟩
    rw [← eq,card_image_of_injective _ inj]
  have same (A B : Finset (↥Y)) :
      (withLetter A \ withLetter B).card = (A \ B).card := by
    have eq : withLetter A \ withLetter B = (A \ B).map e := by
      rw [Finset.map_sdiff]
      ext x
      by_cases h : x = j
      · simp only [insert_sdiff_insert, h, mem_sdiff, noJ, mem_insert, or_false,
          not_true_eq_false, and_self, not_false_eq_true, and_true, withLetter]
      simp only [insert_sdiff_insert, mem_sdiff, mem_map, Subtype.exists, mem_insert,
          h, false_or, not_exists, not_and, withLetter]
    rw [eq,card_map]
  have edges : (swapsOut X G).card ≤ (outgoing j r H).card := by
    apply card_le_card_of_injOn (fun p : Finset (↥Y) × Finset (↥Y) => (withLetter p.1,withLetter p.2))
    · intro p hp
      obtain ⟨hm,adj⟩ := mem_filter.mp hp
      obtain ⟨hA,hB⟩ := mem_product.mp hm
      obtain ⟨hBX,notG⟩ := mem_sdiff.mp hB
      have out : withLetter p.2 ∉ H := fun h => notG (mem_filter.mpr ⟨hBX,h⟩)
      exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_filter.mp hA).2,
        mem_sdiff.mpr ⟨land hBX,out⟩⟩, (same _ _).trans adj⟩
    intro p _ q _ eq
    exact Prod.ext (inj (congrArg Prod.fst eq)) (inj (congrArg Prod.snd eq))
  have h := johnson_bound cardY hr hrn G gsub
  rw [gcard] at h
  refine ⟨h.trans (Nat.mul_le_mul_left _ edges),?_⟩
  have le := card_le_card gsub
  rw [gcard,show X = powersetCard r univ from rfl,card_powersetCard,card_univ,cardY] at le
  exact le

end PrivateTags

namespace PrivateTags
open Finset

variable {n : ℕ}

/-- Letters taking a face outside the downwards closure of F. -/
def exits (F : Finset (Finset (Fin n))) (T : Finset (Fin n)) :=
  univ.filter fun b => ¬ ∃ M ∈ F, insert b T ⊆ M

private lemma exits_inf (F : Finset (Finset (Fin n))) (T : Finset (Fin n))
    (h : ∃ M ∈ F, T ⊆ M) :
    exits F T = truncatedInf (F.image (fun M => Mᶜ)) Tᶜ := by
  obtain ⟨M, hM, hT⟩ := h
  have hc : Mᶜ ∈ F.image (fun N => Nᶜ) := mem_image.mpr ⟨M, hM, rfl⟩
  have hl : Mᶜ ≤ Tᶜ := compl_le_compl_iff_le.mpr hT
  rw [truncatedInf_of_mem ⟨Mᶜ, hc, hl⟩]
  apply le_antisymm
  · apply (le_inf'_iff _ _).mpr
    intro S hS
    obtain ⟨h, hle⟩ := mem_filter.mp hS
    obtain ⟨N, hN, rfl⟩ := mem_image.mp h
    intro b hb
    exact mem_compl.mpr (fun he => (mem_filter.mp hb).2
      ⟨N, hN, insert_subset he (compl_le_compl_iff_le.mp hle)⟩)
  · intro b hb
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rintro ⟨N, hN, hsub⟩
    have hc' : Nᶜ ∈ F.image (fun P => Pᶜ) := mem_image.mpr ⟨N, hN, rfl⟩
    have hl' : Nᶜ ≤ Tᶜ := compl_le_compl_iff_le.mpr (subset_insert _ _ |>.trans hsub)
    have hbc : b ∈ Nᶜ := inf'_le id (mem_filter.mpr ⟨hc',hl'⟩) hb
    exact mem_compl.mp hbc (hsub (mem_insert_self _ _))

private lemma boundary_denom (T : Finset (Fin n)) (ht : T ≠ univ) :
    (n : ℚ) * ((n-1).choose T.card : ℚ) =
      (Tᶜ.card : ℚ) * (n.choose Tᶜ.card : ℚ) := by
  have lt : T.card < n := by simpa only [Fintype.card_fin] using (card_lt_iff_ne_univ T).mpr ht
  rw [card_compl, Fintype.card_fin, Nat.choose_symm lt.le]
  have e := Nat.choose_mul_succ_eq (n-1) T.card
  rw [show n-1+1 = n by omega] at e
  rw [mul_comm, mul_comm ((n-T.card : ℕ) : ℚ)]
  exact_mod_cast e

/-- Ahlswede–Zhang counts the edges from faces to nonfaces with their
Boolean lattice weights. -/
theorem boundary_sum (F : Finset (Finset (Fin n))) (hne : F.Nonempty) (hp : univ ∉ F) :
    (∑ T ∈ univ.filter (fun T => ∃ M ∈ F, T ⊆ M),
      (exits F T).card / ((n : ℚ) * ((n-1).choose T.card : ℚ))) = 1 := by
  let G := F.image (fun M => Mᶜ)
  have nonempty : G.Nonempty := hne.image _
  have proper : ∅ ∉ G := by
    intro he
    obtain ⟨M,hM,eq⟩ := mem_image.mp he
    exact hp ((compl_eq_empty_iff M).mp eq ▸ hM)
  have : Nonempty (Fin n) := by
    obtain ⟨M, hM⟩ := hne
    have lt : M.card < n := by
      simpa only [Fintype.card_fin] using (card_lt_iff_ne_univ M).mpr (fun e => hp (e ▸ hM))
    exact ⟨⟨0, by omega⟩⟩
  let e : Finset (Fin n) ≃ Finset (Fin n) :=
    ⟨fun S => Sᶜ, fun S => Sᶜ, compl_compl, compl_compl⟩
  rw [← AhlswedeZhang.infSum_eq_one nonempty proper, AhlswedeZhang.infSum,
    Fintype.card_fin, sum_filter]
  apply Fintype.sum_equiv e
  intro T
  change _ = (truncatedInf G Tᶜ).card / ((Tᶜ.card : ℚ) * (n.choose Tᶜ.card : ℚ))
  by_cases h : ∃ M ∈ F, T ⊆ M
  · have ht : T ≠ univ := by
      obtain ⟨M, hM, hT⟩ := h
      rintro rfl
      exact hp (Subset.antisymm (subset_univ M) hT ▸ hM)
    rw [if_pos h, exits_inf F T h, boundary_denom T ht]
  · have out : Tᶜ ∉ upperClosure G := by
      rintro ⟨S, hS, hle⟩
      obtain ⟨M,hM,rfl⟩ := mem_image.mp hS
      exact h ⟨M, hM, compl_le_compl_iff_le.mp hle⟩
    rw [if_neg h, truncatedInf_of_notMem out]
    simp

/-- All faces covered by just M have the same set of exiting letters. -/
theorem exits_private (F : Finset (Finset (Fin n))) (M T : Finset (Fin n))
    (hM : M ∈ F) (hT : T ⊆ M) (unique : ∀ N ∈ F, T ⊆ N → N = M) :
    exits F T = Mᶜ := by
  ext b
  rw [exits, mem_filter, mem_compl]
  refine ⟨fun h hb => h.2 ⟨M,hM,insert_subset hb hT⟩, fun h => ⟨mem_univ _, ?_⟩⟩
  rintro ⟨N, hN, hsub⟩
  have eq := unique N hN ((subset_insert _ _).trans hsub)
  exact h (eq ▸ hsub (mem_insert_self _ _))

theorem max_weight (F : Finset (Finset (Fin n)))
    (ha : IsAntichain (· ⊆ ·) (F : Set (Finset (Fin n)))) (hp : univ ∉ F)
    (M : Finset (Fin n)) (hM : M ∈ F) :
    (exits F M).card / ((n : ℚ) * ((n-1).choose M.card : ℚ)) =
      1 / (n.choose M.card : ℚ) := by
  have ne : M ≠ univ := fun e => hp (e ▸ hM)
  have lt : M.card < n := by simpa only [Fintype.card_fin] using (card_lt_iff_ne_univ M).mpr ne
  rw [exits_private F M M hM Subset.rfl (fun N hN hs => (ha.eq hM hN hs).symm),
    boundary_denom M ne, card_compl, Fintype.card_fin, Nat.choose_symm lt.le]
  have pos : 0 < ((n-M.card : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
  field_simp

theorem marked_weight (F : Finset (Finset (Fin n)))
    (ha : IsAntichain (· ⊆ ·) (F : Set (Finset (Fin n)))) (hp : univ ∉ F)
    (M : Finset (Fin n)) (hM : M ∈ F) (j : Fin n) (hj : j ∈ M)
    (priv : ∀ N ∈ F, M.erase j ⊆ N → N = M) :
    (exits F M).card / ((n : ℚ) * ((n-1).choose M.card : ℚ)) +
      (exits F (M.erase j)).card / ((n : ℚ) * ((n-1).choose (M.erase j).card : ℚ)) =
      1 / ((n-1).choose (M.erase j).card : ℚ) := by
  have lt : M.card < n := by
    simpa only [Fintype.card_fin] using (card_lt_iff_ne_univ M).mpr (fun e => hp (e ▸ hM))
  have pM := card_pos.mpr (show M.Nonempty from ⟨j,hj⟩)
  rw [max_weight F ha hp M hM, exits_private F M _ hM (erase_subset _ _) priv,
    card_compl, Fintype.card_fin, card_erase_of_mem hj]
  have e := Nat.add_one_mul_choose_eq (n-1) (M.card-1)
  rw [show n-1+1 = n by omega, show M.card-1+1 = M.card by omega] at e
  have ee : (n : ℚ) * ((n-1).choose (M.card-1) : ℚ) =
      (n.choose M.card : ℚ) * M.card := by exact_mod_cast e
  have pn : (0 : ℚ) < n := Nat.cast_pos.mpr (by omega)
  have pp : 0 < (n.choose M.card : ℚ) := Nat.cast_pos.mpr (Nat.choose_pos lt.le)
  have pq : 0 < ((n-1).choose (M.card-1) : ℚ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  rw [Nat.cast_sub lt.le]
  field_simp
  linarith

end PrivateTags

namespace PrivateTags
open Finset

variable {n : ℕ} {F B : Finset (Finset (Fin n))} {lab : Finset (Fin n) → Fin n}

/-- An outgoing swap from M to S is recorded by a free boundary edge (T,b)
and a letter c different from b. When c is outside T we can recover M
directly. When c lies inside T we recover the private face of M instead. -/
private def records (B : Finset (Finset (Fin n))) (lab : Finset (Fin n) → Fin n)
    (j : Fin n) (M S T : Finset (Fin n)) (b c : Fin n) : Prop :=
  M ∈ B ∧ lab M = j ∧ c ≠ b ∧
  ((c ∉ T ∧ j ∈ T ∧ M = insert c T ∧ S = insert b T) ∨
   (c ∈ T ∧ j ∉ T ∧ M.erase j = insert b (T.erase c) ∧ S = insert j T))

private lemma record_unique (ok : labelsOk F B lab)
    {j k : Fin n} {M S N U T : Finset (Fin n)} {b c : Fin n}
    (p : records B lab j M S T b c) (q : records B lab k N U T b c) :
    j = k ∧ M = N ∧ S = U := by
  obtain ⟨hM, rfl, _, h|h⟩ := p <;> obtain ⟨hN, rfl, _, g|g⟩ := q
  · have eq := h.2.2.1.trans g.2.2.1.symm
    exact ⟨congrArg lab eq, eq, h.2.2.2.trans g.2.2.2.symm⟩
  · exact (h.1 g.1).elim
  · exact (g.1 h.1).elim
  · have priv : M.erase (lab M) ⊆ N := by
      rw [h.2.2.1, ← g.2.2.1]
      exact erase_subset _ _
    have eq := (ok.2 M hM).2 N (ok.1 hN) priv
    subst N
    exact ⟨rfl, rfl, h.2.2.2.trans g.2.2.2.symm⟩

private lemma not_maximum (ha : IsAntichain (· ⊆ ·) (F : Set (Finset (Fin n))))
    {T M : Finset (Fin n)} {j : Fin n} (hm : M ∈ F) (sub : T ⊆ M)
    (inside : j ∈ M) (outside : j ∉ T) : T ∉ F := by
  intro ht
  exact outside ((ha.eq ht hm sub).symm ▸ inside)

/-- Write two adjacent words as their common part plus the two swapped letters. -/
private lemma swap_parts {M S : Finset (Fin n)} {r : ℕ}
    (cm : M.card = r+1) (cs : S.card = r+1) (adj : (M \ S).card = 1) :
    ∃ (T : Finset (Fin n)) (a b : Fin n),
      T.card = r ∧ a ∉ T ∧ b ∉ T ∧ a ≠ b ∧ a ∉ S ∧ b ∉ M ∧
      M = insert a T ∧ S = insert b T := by
  obtain ⟨a, ha⟩ := card_eq_one.mp adj
  obtain ⟨b, hb⟩ := card_eq_one.mp ((card_sdiff_comm (cm.trans cs.symm)).symm.trans adj)
  have ⟨am, as'⟩ := mem_sdiff.mp (show a ∈ M \ S by rw [ha]; simp only [mem_singleton])
  have ⟨bs, bm⟩ := mem_sdiff.mp (show b ∈ S \ M by rw [hb]; simp only [mem_singleton])
  have bt : b ∉ M.erase a := fun h => bm (mem_erase.mp h).2
  have ct : (M.erase a).card = r := by rw [card_erase_of_mem am, cm]; omega
  refine ⟨M.erase a, a, b, ct, notMem_erase _ _, bt, fun e => bm (e ▸ am),
    as', bm, (insert_erase am).symm, ?_⟩
  symm
  apply eq_of_subset_of_card_le (insert_subset bs ?_)
  · rw [cs, card_insert_of_notMem bt, ct]
  intro x hx
  obtain ⟨ne, mem⟩ := mem_erase.mp hx
  by_contra miss
  have h := mem_sdiff.mpr ⟨mem, miss⟩
  rw [ha] at h
  exact ne (mem_singleton.mp h)

set_option maxHeartbeats 600000 in
/-- Test whether the swapped word S is still a face. In either case
we obtain an exit of a free face on layer r. -/
private lemma record_exists (ha : IsAntichain (· ⊆ ·) (F : Set (Finset (Fin n))))
    (ok : labelsOk F B lab) {j : Fin n} {r : ℕ} {M S : Finset (Fin n)}
    (hs : (M,S) ∈ outgoing j r (marked B lab j r)) :
    ∃ T ∈ freeFaces F B lab, T.card = r ∧
      ∃ b ∈ exits F T, ∃ c, records B lab j M S T b c := by
  obtain ⟨hpair, adj⟩ := mem_filter.mp hs
  obtain ⟨hM, hS⟩ := mem_product.mp hpair
  obtain ⟨hm, lj, cm⟩ := mem_filter.mp hM
  obtain ⟨layer, miss⟩ := mem_sdiff.mp hS
  obtain ⟨_, js, cs⟩ := mem_filter.mp layer
  change M ∈ B at hm
  change lab M = j at lj
  change M.card = r + 1 at cm
  change j ∈ S at js
  change S.card = r + 1 at cs
  have mf := ok.1 hm
  have ⟨jm, priv⟩ := ok.2 M hm
  rw [lj] at jm priv
  obtain ⟨T, a, b, ct, at', bt, ab, as', bm, em, es⟩ := swap_parts cm cs adj
  have aj : a ≠ j := fun e => as' (e.symm ▸ js)
  have bj : b ≠ j := fun e => bm (e.symm ▸ jm)
  have jt : j ∈ T := by
    rw [em] at jm
    exact (mem_insert.mp jm).resolve_left (Ne.symm aj)
  by_cases face : ∃ W ∈ F, S ⊆ W
  · obtain ⟨W, hw, sw⟩ := face
    have uw : S.erase j ⊆ W := (erase_subset _ _).trans sw
    have bu : b ∈ S.erase j := mem_erase.mpr ⟨bj, by rw [es]; simp only [mem_insert, true_or]⟩
    have cu : (S.erase j).card = r := by rw [card_erase_of_mem js, cs]; omega
    have recov : M.erase j = insert a ((S.erase j).erase b) := by
      have bt' : b ∉ T.erase j := fun h => bt (mem_erase.mp h).2
      rw [em, es, erase_insert_of_ne aj, erase_insert_of_ne bj, erase_insert bt']
    refine ⟨S.erase j, mem_filter.mpr ⟨mem_univ _, ⟨W, hw, uw⟩,
      not_maximum ha hw uw (sw js) (notMem_erase _ _), ?_⟩, cu,
      a, mem_filter.mpr ⟨mem_univ _, ?_⟩, b, hm, lj, Ne.symm ab,
      .inr ⟨bu, notMem_erase _ _, recov, (insert_erase js).symm⟩⟩
    · intro N hn eq
      have hwN : W = N := (ok.2 N hn).2 W hw (eq ▸ uw)
      subst W
      have cn : (N.erase (lab N)).card = N.card - 1 :=
        card_erase_of_mem (ok.2 N hn).1
      have size := congrArg Finset.card eq
      have sn : S = N := eq_of_subset_of_card_le sw (by omega)
      subst N
      have jl := (erase_inj S js).mp eq
      exact miss (mem_filter.mpr ⟨hn, jl.symm, cs⟩)
    · rintro ⟨N, hn, hsub⟩
      have hin : M.erase j ⊆ N := by
        rw [recov]
        exact (insert_subset (mem_insert_self _ _)
          ((erase_subset _ _).trans (subset_insert _ _))).trans hsub
      have eq := priv N hn hin
      exact bm (eq ▸ hsub (mem_insert_of_mem bu))
  · have tm : T ⊆ M := by rw [em]; exact subset_insert _ _
    refine ⟨T, mem_filter.mpr ⟨mem_univ _, ⟨M, mf, tm⟩,
      not_maximum ha mf tm (by rw [em]; exact mem_insert_self _ _) at', ?_⟩, ct,
      b, mem_filter.mpr ⟨mem_univ _, by rwa [← es]⟩, a, hm, lj, ab,
      .inl ⟨at', jt, em, es⟩⟩
    intro N hn eq
    have mn : M = N := (ok.2 N hn).2 M mf (eq ▸ tm)
    subst N
    rw [lj] at eq
    exact (notMem_erase j M) (eq ▸ jt)


private lemma allocate {α β : Type} {s : Finset α} {t : Finset β} (R : α → β → Prop)
    (exists_record : ∀ a ∈ s, ∃ b ∈ t, R a b)
    (unique : ∀ a a' b, R a b → R a' b → a = a') : s.card ≤ t.card := by
  let f : s → t := fun a =>
    ⟨(exists_record _ a.property).choose, (exists_record _ a.property).choose_spec.1⟩
  have hf (a : s) : R a (f a) := (exists_record _ a.property).choose_spec.2
  apply card_le_card_of_injective (f := f)
  intro a a' eq
  apply Subtype.ext
  exact unique a a' (f a') (by rw [← eq]; exact hf a) (hf a')

/-- Each directed swap receives a distinct record in the sum of the
allowed letter sets over all free boundary edges at this rank. -/
private lemma record_bound (ha : IsAntichain (· ⊆ ·) (F : Set (Finset (Fin n))))
    (ok : labelsOk F B lab) (r : ℕ) (J : Finset (Fin n))
    (K : Finset (Fin n) → Fin n → Finset (Fin n)) (d : ℕ)
    (letters : ∀ j ∈ J, ∀ T b c, c ≠ b → (c ∈ T ↔ j ∉ T) → c ∈ K T b)
    (size : ∀ T ∈ freeFaces F B lab, T.card = r → ∀ b ∈ exits F T, (K T b).card ≤ d) :
    (∑ j ∈ J, (outgoing j r (marked B lab j r)).card) ≤
      d * (∑ T ∈ (freeFaces F B lab).filter (fun T => T.card = r), (exits F T).card) := by
  let H := (freeFaces F B lab).filter (fun T => T.card = r)
  let src := J.sigma (α := fun _ => Finset (Fin n) × Finset (Fin n))
    (fun j => outgoing j r (marked B lab j r))
  let dst := H.sigma (α := fun _ => Σ _ : Fin n, Fin n)
    (fun T => (exits F T).sigma (α := fun _ => Fin n) (K T))
  have le : src.card ≤ dst.card := by
    refine allocate (fun e x => records B lab e.1 e.2.1 e.2.2 x.1 x.2.1 x.2.2) ?_ ?_
    · rintro ⟨j, M, S⟩ he
      obtain ⟨hj, hs⟩ := mem_sigma.mp he
      obtain ⟨T, ht, ct, b, hb, c, hrec⟩ := record_exists ha ok hs
      have side : c ∈ T ↔ j ∉ T := by
        rcases hrec.2.2.2 with h|h
        · exact ⟨fun h' => (h.1 h').elim, fun h' => (h' h.2.1).elim⟩
        · exact ⟨fun _ => h.2.1, fun _ => h.1⟩
      have hc := letters j hj T b c hrec.2.2.1 side
      exact ⟨⟨T, b, c⟩, mem_sigma.mpr ⟨mem_filter.mpr ⟨ht,ct⟩,
        mem_sigma.mpr ⟨hb,hc⟩⟩, hrec⟩
    · rintro ⟨j,M,S⟩ ⟨k,N,U⟩ ⟨T,b,c⟩ h₁ h₂
      obtain ⟨ej, em, es⟩ := record_unique ok h₁ h₂
      change j = k at ej
      change M = N at em
      change S = U at es
      rw [ej,em,es]
  rw [← card_sigma]
  refine le.trans ?_
  dsimp only [dst, H]
  rw [card_sigma, mul_sum]
  refine sum_le_sum fun T hT => ?_
  obtain ⟨ht, ct⟩ := mem_filter.mp hT
  rw [card_sigma]
  calc
    _ ≤ ∑ _b ∈ exits F T, d := sum_le_sum (size T ht ct)
    _ = _ := by rw [sum_const_nat (fun _ _ => rfl), mul_comm]

/-- At fixed label j the two kinds of records use disjoint sets of
boundary edges, according to whether the lower endpoint contains j. -/
theorem charge_class (ha : IsAntichain (· ⊆ ·) (F : Set (Finset (Fin n))))
    (ok : labelsOk F B lab) (j : Fin n) (r : ℕ) (_hr : r ≤ n-1) :
    (outgoing j r (marked B lab j r)).card ≤ max r (n-1-r) *
      (∑ T ∈ (freeFaces F B lab).filter (fun T => T.card = r), (exits F T).card) := by
  let K (T : Finset (Fin n)) (b : Fin n) := if j ∈ T then (insert b T)ᶜ else T
  rw [← sum_singleton (a := j) (f := fun k => (outgoing k r (marked B lab k r)).card)]
  refine record_bound ha ok r {j} K _ ?_ ?_
  · intro k hk T b c ne side
    have eq := mem_singleton.mp hk
    subst k
    unfold K
    split
    · rename_i h
      exact mem_compl.mpr (fun hin => (mem_insert.mp hin).elim ne (fun he => side.mp he h))
    · rename_i h
      exact side.mpr h
  · intro T ht ct b hb
    unfold K
    split
    · have nb : b ∉ T := by
        intro hin
        obtain ⟨M, hm, sub⟩ := (mem_filter.mp ht).2.1
        exact (mem_filter.mp hb).2 ⟨M, hm, insert_subset (sub hin) sub⟩
      rw [card_compl, Fintype.card_fin, card_insert_of_notMem nb, ct]
      omega
    · rw [ct]
      exact Nat.le_max_left _ _

/-- Across all labels, c may be any letter except the exiting letter b. -/
theorem charge_total (ha : IsAntichain (· ⊆ ·) (F : Set (Finset (Fin n))))
    (ok : labelsOk F B lab) (r : ℕ) (_hr : r ≤ n-1) :
    (∑ j, (outgoing j r (marked B lab j r)).card) ≤ (n-1) *
      (∑ T ∈ (freeFaces F B lab).filter (fun T => T.card = r), (exits F T).card) := by
  refine record_bound ha ok r univ (fun _ b => univ.erase b) _ ?_ ?_
  · intro j hj T b c ne _
    exact mem_erase.mpr ⟨ne, mem_univ _⟩
  · intro T ht ct b hb
    rw [card_erase_of_mem (mem_univ b), card_univ, Fintype.card_fin]

end PrivateTags

namespace PrivateTags
open Finset
variable {n : ℕ} {F B : Finset (Finset (Fin n))} {lab : Finset (Fin n) → Fin n}

/-- Central ranks on the ground set with one distinguished letter removed. -/
def I (n : ℕ) : Finset ℕ :=
  (range n).filter fun r => r ≤ n-1-r+1 ∧ n-1-r ≤ r+1

def charge (F : Finset (Finset (Fin n))) (T : Finset (Fin n)) : ℚ :=
  ((n-1).choose ((n-1)/2) : ℚ) *
    ((exits F T).card / ((n : ℚ) * ((n-1).choose T.card : ℚ)))

theorem no_full (ha : IsAntichain (· ⊆ ·) (F : Set (Finset (Fin n))))
    (hm : 1 < F.card) : univ ∉ F := by
  intro hall
  apply not_le_of_gt hm
  exact card_le_one.mpr fun A hA D hD =>
    (ha.eq hA hall (subset_univ A)).trans (ha.eq hD hall (subset_univ D)).symm

/-- Deleting the chosen letter is injective on the marked words and never
produces a maximal word. These are precisely the extra faces charged to B. -/
theorem decompose (ha : IsAntichain (· ⊆ ·) (F : Set (Finset (Fin n))))
    (hm : 1 < F.card) (ok : labelsOk F B lab) :
    (∑ T ∈ freeFaces F B lab, charge F T) +
      ((∑ M ∈ F \ B, charge F M) +
       ∑ M ∈ B, (charge F M + charge F (M.erase (lab M)))) =
      ((n-1).choose ((n-1)/2) : ℚ) := by
  let D (M : Finset (Fin n)) := M.erase (lab M)
  let H := univ.filter (fun T => ∃ M ∈ F, T ⊆ M)
  have hinj : Set.InjOn D B := by
    intro M hM N hN h
    apply ((ok.2 M hM).2 N (ok.1 hN) _).symm
    change D M ⊆ N
    rw [h]
    exact erase_subset _ _
  have hdis : Disjoint F (B.image D) := by
    refine disjoint_left.mpr ?_
    intro T ht hd
    obtain ⟨M, hM, rfl⟩ := mem_image.mp hd
    exact (erase_ne_self.mpr (ok.2 M hM).1)
      (ha.eq ht (ok.1 hM) (erase_subset _ _))
  have hs : F ∪ B.image D ⊆ H := by
    intro T ht
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rcases mem_union.mp ht with h|h
    · exact ⟨T, h, Subset.rfl⟩
    · obtain ⟨M, hM, rfl⟩ := mem_image.mp h
      exact ⟨M, ok.1 hM, erase_subset _ _⟩
  have he : H \ (F ∪ B.image D) = freeFaces F B lab := by
    ext T
    simp only [mem_sdiff, H, mem_filter, mem_univ, true_and, mem_union, mem_image,
      not_or, not_exists, not_and, D, freeFaces]
    simp only [ne_eq, eq_comm]
  have hw : (∑ T ∈ H, charge F T) = ((n-1).choose ((n-1)/2) : ℚ) := by
    unfold charge H
    rw [← mul_sum, boundary_sum F (card_pos.mp (by omega)) (no_full ha hm), mul_one]
  have sp := sum_sdiff (f := charge F) hs
  rw [he, sum_union hdis, sum_image hinj, ← sum_sdiff (f := charge F) ok.1, hw,
    add_assoc (∑ M ∈ F \ B, charge F M), ← sum_add_distrib] at sp
  exact sp

/-- Regroup the central marked words by rank and label. -/
theorem marked_count (ok : labelsOk F B lab) :
    (∑ r ∈ I n, ∑ j : Fin n, ((marked B lab j r).card : ℚ)) =
      ((B.filter fun M => M.card - 1 ∈ I n).card : ℚ) := by
  calc
    _ = ∑ r ∈ I n, ∑ M ∈ B.filter (fun M => M.card - 1 = r), (1 : ℚ) := by
      refine sum_congr rfl fun r _ => ?_
      rw [← sum_fiberwise _ lab (fun _ => (1 : ℚ))]
      refine sum_congr rfl fun j _ => ?_
      have he : marked B lab j r =
          (B.filter fun M => M.card - 1 = r).filter (fun M => lab M = j) := by
        ext M
        simp only [marked, mem_filter]
        by_cases h : M ∈ B
        · have pos := card_pos.mpr (show M.Nonempty from ⟨_, (ok.2 M h).1⟩)
          have iff : M.card - 1 = r ↔ M.card = r+1 := by omega
          simp only [iff, h, true_and, and_comm]
        · simp only [h, false_and]
      rw [he, sum_const, nsmul_eq_mul, mul_one]
    _ = _ := by
      rw [sum_fiberwise_eq_sum_filter B (I n) (fun M => M.card - 1) (fun _ => (1 : ℚ)),
        sum_const, nsmul_eq_mul, mul_one]

set_option maxHeartbeats 600000 in
theorem pay_free (hn : 7 ≤ n) (F B : Finset (Finset (Fin n)))
    (lab : Finset (Fin n) → Fin n) :
    (∑ r ∈ I n, ((∑ T ∈ (freeFaces F B lab).filter (fun T => T.card = r),
        (exits F T).card : ℕ) : ℚ) / (n : ℚ)) ≤
      ∑ T ∈ freeFaces F B lab, charge F T := by
  let G := freeFaces F B lab
  calc
    _ = ∑ r ∈ I n, ∑ T ∈ G.filter (fun T => T.card = r), ((exits F T).card : ℚ) / n := by
      refine sum_congr rfl fun r _ => ?_
      rw [Nat.cast_sum]
      simp only [G, div_eq_mul_inv, sum_mul]
    _ = ∑ T ∈ G.filter (fun T => T.card ∈ I n), ((exits F T).card : ℚ) / n :=
      sum_fiberwise_eq_sum_filter G (I n) Finset.card (fun T => ((exits F T).card : ℚ) / n)
    _ ≤ ∑ T ∈ G.filter (fun T => T.card ∈ I n), charge F T := by
      refine sum_le_sum fun T hT => ?_
      have ht : T.card < n := mem_range.mp (mem_filter.mp (mem_filter.mp hT).2).1
      have hc : 0 < ((n-1).choose T.card : ℚ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
      have hp : (0 : ℚ) < n := Nat.cast_pos.mpr (by omega)
      have hr : ((n-1).choose T.card : ℚ) ≤ ((n-1).choose ((n-1)/2) : ℚ) := by
        exact_mod_cast Nat.choose_le_middle T.card (n-1)
      rw [charge, ← mul_div_assoc]
      field_simp
      simpa only [mul_comm] using
        mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (α := ℚ) (exits F T).card)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by
      unfold charge
      positivity

end PrivateTags

namespace PrivateTags
open Finset
variable {n : ℕ} {F B : Finset (Finset (Fin n))} {lab : Finset (Fin n) → Fin n}

def nc (B : Finset (Finset (Fin n))) :=
  (B.filter fun M => M.card - 1 ∉ I n).card

def oddCost (F B : Finset (Finset (Fin n))) :=
  ((F \ B).filter fun M => M.card ≠ 4).card

def bill (F B : Finset (Finset (Fin n))) (lab : Finset (Fin n) → Fin n) (r : ℕ) :=
  ∑ T ∈ (freeFaces F B lab).filter (fun T => T.card = r), (exits F T).card

def totalBill (F B : Finset (Finset (Fin n))) (lab : Finset (Fin n) → Fin n) :=
  ∑ r ∈ I n, bill F B lab r

theorem tally (ok : labelsOk F B lab) :
    (∑ r ∈ I n, ∑ j : Fin n, (marked B lab j r).card) + nc B = B.card := by
  have h := marked_count ok
  have eq : (∑ r ∈ I n, ∑ j : Fin n, (marked B lab j r).card) =
      (B.filter fun M => M.card - 1 ∈ I n).card := by exact_mod_cast h
  rw [eq]
  exact card_filter_add_card_filter_not _

theorem bill_bound (hn : 7 ≤ n) (F B : Finset (Finset (Fin n)))
    (lab : Finset (Fin n) → Fin n) :
    (totalBill F B lab : ℚ) ≤ n * ∑ T ∈ freeFaces F B lab, charge F T := by
  have h := pay_free hn F B lab
  rw [← sum_div] at h
  unfold totalBill bill
  rw [Nat.cast_sum, mul_comm]
  exact (div_le_iff₀ (by positivity : (0 : ℚ) < n)).mp h

set_option maxHeartbeats 800000 in
lemma min_nonmark (hn : n = 7 ∨ n = 8) (a : ℕ) (ha : a < n) :
    (if n = 7 then (4 : ℚ) else 4 + (if a = 4 then 0 else 1)) ≤
      (n : ℚ) * (((n-1).choose ((n-1)/2) : ℚ) * (1 / (n.choose a : ℚ))) := by
  rcases hn with rfl|rfl <;> interval_cases a <;> norm_num [Nat.choose]

set_option maxHeartbeats 800000 in
lemma min_mark (hn : n = 7 ∨ n = 8) (a : ℕ) (ha : a < n) :
    (n : ℚ) + (if a ∉ I n then if n = 7 then (7 : ℚ)/3 else 16/3 else 0) ≤
      (n : ℚ) * (((n-1).choose ((n-1)/2) : ℚ) * (1 / ((n-1).choose a : ℚ))) := by
  rcases hn with rfl|rfl <;> interval_cases a <;> norm_num [I, Nat.choose]

set_option maxHeartbeats 800000 in
theorem small_budget (hn : n = 7 ∨ n = 8)
    (ha : IsAntichain (· ⊆ ·) (F : Set (Finset (Fin n))))
    (hm : 1 < F.card) (ok : labelsOk F B lab) :
    3 * totalBill F B lab + (if n = 7 then 7 else 16) * nc B +
      3 * (if n = 7 then 0 else oddCost F B) +
      12 * (F.card - B.card) + 3 * n * B.card ≤ 3 * n * (n-1).choose ((n-1)/2) := by
  have hp := no_full ha hm
  have cf (M : Finset (Fin n)) (hM : M ∈ F) : M.card < n := by
    simpa only [Fintype.card_fin] using (card_lt_iff_ne_univ M).mpr (fun e => hp (e ▸ hM))
  have low := sum_le_sum (s := F \ B) (fun M hM =>
      min_nonmark hn _ (cf M (mem_sdiff.mp hM).1))
  have um : (∑ M ∈ F \ B, (n : ℚ) * (((n-1).choose ((n-1)/2) : ℚ) *
      (1 / (n.choose M.card : ℚ)))) = n * ∑ M ∈ F \ B, charge F M := by
    rw [mul_sum]
    refine sum_congr rfl fun M hm' => ?_
    rw [charge, max_weight F ha hp M (mem_sdiff.mp hm').1]
  rw [um] at low
  have mb (M : Finset (Fin n)) (hM : M ∈ B) :
      (n : ℚ) + (if M.card - 1 ∉ I n then if n = 7 then (7 : ℚ)/3 else 16/3 else 0) ≤
        n * (charge F M + charge F (M.erase (lab M))) := by
    obtain ⟨hj,hp'⟩ := ok.2 M hM
    rw [charge, charge, ← mul_add, marked_weight F ha hp M (ok.1 hM) (lab M) hj hp',
        card_erase_of_mem hj]
    exact min_mark hn _ (lt_of_le_of_lt (Nat.sub_le ..) (cf M (ok.1 hM)))
  have high := sum_le_sum mb
  rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, ← mul_sum] at high
  have cost := bill_bound (by omega) F B lab
  have budget := congrArg (fun t : ℚ => (n : ℚ) * t) (decompose ha hm ok)
  unfold nc oddCost
  rcases hn with rfl|rfl
  · simp only [if_true, sum_const, nsmul_eq_mul, card_sdiff_of_subset ok.1] at low high ⊢
    norm_num only [Nat.cast_ofNat, Nat.cast_one] at cost high low budget
    exact_mod_cast (by linarith : 3 * (totalBill F B lab : ℚ) +
      7 * ((B.filter fun M => M.card - 1 ∉ I 7).card : ℚ) + 3 * 0 +
      12 * ((F.card - B.card : ℕ) : ℚ) + 3 * 7 * B.card ≤ 3 * 7 * ((7-1 : ℕ).choose ((7-1)/2) : ℚ))
  · simp only [show (8:ℕ) ≠ 7 by decide, if_false, sum_add_distrib,
      sum_const, nsmul_eq_mul, card_sdiff_of_subset ok.1] at low high ⊢
    have ef : (∑ M ∈ F \ B, (if M.card = 4 then 0 else 1 : ℚ)) =
      (((F \ B).filter fun M => M.card ≠ 4).card : ℚ) := by
      rw [← sum_boole]
      simp
    rw [ef] at low
    norm_num only [Nat.cast_ofNat, Nat.cast_one] at cost high low budget
    rw [← sum_add_distrib] at high
    exact_mod_cast (by linarith : 3 * (totalBill F B lab : ℚ) +
      16 * ((B.filter fun M => M.card - 1 ∉ I 8).card : ℚ) +
      3 * (((F \ B).filter fun M => M.card ≠ 4).card : ℚ) +
      12 * ((F.card - B.card : ℕ) : ℚ) + 3 * 8 * B.card ≤ 3 * 8 * ((8-1 : ℕ).choose ((8-1)/2) : ℚ))

end PrivateTags

namespace PrivateTags
open Finset
variable {n : ℕ} {F B : Finset (Finset (Fin n))} {lab : Finset (Fin n) → Fin n}

def cells (n : ℕ) := I n ×ˢ (univ : Finset (Fin n))
def pop (B : Finset (Finset (Fin n))) (lab : Finset (Fin n) → Fin n)
    (x : ℕ × Fin n) := (marked B lab x.2 x.1).card
def flow (B : Finset (Finset (Fin n))) (lab : Finset (Fin n) → Fin n)
    (x : ℕ × Fin n) := (outgoing x.2 x.1 (marked B lab x.2 x.1)).card

theorem flows (hn : n = 7 ∨ n = 8)
    (ha : IsAntichain (· ⊆ ·) (F : Set (Finset (Fin n))))
    (ok : labelsOk F B lab) :
    (∑ x ∈ cells n, flow B lab x) ≤ (n-1) * totalBill F B lab ∧
    (∑ x ∈ cells n, pop B lab x) + nc B = B.card ∧
    ∀ x ∈ cells n,
      flow B lab x ≤ (n/2) * bill F B lab x.1 ∧
      (n-1) * pop B lab x * ((n-1).choose ((n-1)/2) - pop B lab x) ≤
        (n-1).choose ((n-1)/2) * flow B lab x := by
  unfold cells pop flow totalBill
  rw [sum_product, sum_product, mul_sum]
  refine ⟨sum_le_sum (fun r hr => charge_total ha ok r (by
    have := mem_range.mp (mem_filter.mp hr).1
    omega)), tally ok, ?_⟩
  rintro ⟨r,j⟩ h
  obtain ⟨hr,h1,h2⟩ := mem_filter.mp (mem_product.mp h).1
  have := mem_range.mp hr
  have eq : max r (n-1-r) = n/2 := by omega
  have eq' : (n-1).choose r = (n-1).choose ((n-1)/2) := by
    rcases hn with rfl|rfl
    · rw [show r = (7-1)/2 by omega]
    · rcases (show r = 3 ∨ r = 4 by omega) with rfl|rfl <;> decide
  have cl := charge_class ha ok j r (by omega)
  rw [eq] at cl
  have lo := (layer_bound j r (by omega) (by omega) _ (marked_sub ok)).1
  rw [eq'] at lo
  exact ⟨cl,lo⟩

theorem choose_marks {h : ℕ} [NeZero n] (F : Finset (Finset (Fin n)))
    (hb : h ≤ (F.filter fun M => ∃ i ∈ M, ∀ N ∈ F, M.erase i ⊆ N → N = M).card) :
    ∃ B : Finset (Finset (Fin n)), ∃ lab : Finset (Fin n) → Fin n,
      labelsOk F B lab ∧ B.card = h := by
  obtain ⟨B,sub,num⟩ := exists_subset_card_eq hb
  have pick (M : Finset (Fin n)) :
      ∃ i : Fin n, M ∈ B → i ∈ M ∧ ∀ N ∈ F, M.erase i ⊆ N → N = M := by
    by_cases hm : M ∈ B
    · obtain ⟨_,i,hi,p⟩ := mem_filter.mp (sub hm)
      exact ⟨i,fun _ => ⟨hi,p⟩⟩
    · exact ⟨0,fun hi => (hm hi).elim⟩
  exact ⟨B,fun M => Classical.choose (pick M),
    ⟨sub.trans (filter_subset _ _),fun M => Classical.choose_spec (pick M)⟩,num⟩

theorem within_budget {r : ℕ} (hr : r ∈ I n) :
    bill F B lab r ≤ totalBill F B lab :=
  single_le_sum (f := bill F B lab) (fun _ _ => Nat.zero_le _) hr

set_option maxHeartbeats 600000 in
lemma cell7 (a d : ℕ) (size : a ≤ 15) (cap : d ≤ 21)
    (iso : 6 * a * (20-a) ≤ 20*d) : 3*a ≤ d := by
  by_cases tiny : a ≤ 10
  · have := Nat.mul_le_mul_left (6*a) (show 10 ≤ 20-a by omega)
    omega
  interval_cases a <;> omega

/-- Seven letters need no finite search. -/
theorem seven (F : Finset (Finset (Fin 7)))
    (ha : IsAntichain (· ⊆ ·) (F : Set (Finset (Fin 7)))) (hf : F.card = 22) :
    (F.filter fun M => ∃ i ∈ M, ∀ N ∈ F, M.erase i ⊆ N → N = M).card ≤ 14 := by
  by_contra! big
  obtain ⟨B,lab,ok,hb⟩ := choose_marks (h := 15) F big
  have budget := small_budget (.inl rfl) ha (by omega) ok
  rw [hf,hb] at budget
  norm_num [show Nat.choose 6 3 = 20 by decide] at budget
  obtain ⟨hi,eq,lo⟩ := flows (.inl rfl) ha ok
  rw [hb] at eq
  have each (x) (hx : x ∈ cells 7) : 3 * pop B lab x ≤ flow B lab x := by
    have hs := card_le_card (show marked B lab x.2 x.1 ⊆ B from filter_subset _ _)
    have h := (lo x hx).1
    have i := within_budget (F:=F) (B:=B) (lab:=lab) (mem_product.mp hx).1
    exact cell7 _ _ (hs.trans hb.le) (by omega) (lo x hx).2
  have h := sum_le_sum each
  rw [← mul_sum] at h
  omega


variable {α : Type}

theorem minority_flow (S : Finset α) (p d : α → ℕ)
    (hyp : ∀ x ∈ S, 7 * p x * (35 - p x) ≤ 35 * d x)
    (a : ℕ) (cap : ∀ x ∈ S, p x ≤ a) :
    (35-a) * (∑ x ∈ S, p x) ≤ 5 * (∑ x ∈ S, d x) := by
  rw [mul_sum, mul_sum]
  refine sum_le_sum fun x hx => ?_
  have h := Nat.mul_le_mul_left (7*p x) (Nat.sub_le_sub_left (cap x hx) 35)
  rw [mul_comm (35-a)]
  linarith only [h, hyp x hx]

set_option maxHeartbeats 600000 in
lemma two_parts (a b x y z c : ℕ) (count : a + b + z = 29)
    (lead : 16 ≤ a) (cost : 3*c + 16*z ≤ 48) (total : x + y ≤ 7*c)
    (first : 7*a*(35-a) ≤ 35*x) (second : (35-b)*b ≤ 5*y) (single : x ≤ 4*c) :
    19 ≤ a ∧ (z = 0 ∨ a = 28) := by
  have p : a*(6+z+b) ≤ 5*x := by
    rw [show 6+z+b = 35-a by omega]; linarith
  rw [show 35-b = 6+z+a by omega] at second
  have r : 6*(29-z) + z*(29-z) + 2*(a*b) ≤ 35*c := by
    rw [show 29-z = a+b by omega]
    nlinarith only [p,second,total]
  have m : 16*b ≤ a*b := Nat.mul_le_mul_right b lead
  have z3 : z ≤ 3 := by omega
  by_cases h : z = 0
  · subst z
    constructor
    · by_contra! h
      have h1 : 16 ≤ a := lead
      interval_cases a <;> simp only [Nat.reduceMul] at * <;> omega
    · exact .inl rfl
  have pa := Nat.mul_le_mul_right (6+z+b) lead
  have e : a + b = 29-z := by omega
  have zp : 1 ≤ z := by omega
  interval_cases z <;> norm_num at r p cost ⊢ <;> first | omega | skip
  have mg := Nat.mul_le_mul_right (7+b) (show 22 ≤ a by omega)
  have ae : 25 ≤ a := by omega
  have ag := Nat.mul_le_mul_right (7+b) (show 26 ≤ a by omega)
  have lg := Nat.mul_le_mul_right (7+b) ae
  have hh : b ≤ 1 := by omega
  interval_cases b <;> simp only [Nat.reduceAdd, Nat.reduceMul] at * <;> omega

set_option maxHeartbeats 600000 in
theorem dominant [DecidableEq α] (S : Finset α) (p d : α → ℕ) (z c : ℕ)
    (count : (∑ x ∈ S, p x) + z = 29) (cost : 3*c + 16*z ≤ 48)
    (total : (∑ x ∈ S, d x) ≤ 7*c)
    (hyp : ∀ x ∈ S, 7 * p x * (35 - p x) ≤ 35 * d x)
    (cap : ∀ x ∈ S, d x ≤ 4*c) :
    ∃ x ∈ S, 19 ≤ p x ∧ (z = 0 ∨ p x = 28) := by
  have large : ∃ x ∈ S, 16 ≤ p x := by
    by_contra! small
    have := minority_flow S p d hyp 15 (fun x hx => Nat.le_of_lt_succ (small x hx))
    omega
  obtain ⟨x,hx,hp⟩ := large
  refine ⟨x,hx,?_⟩
  have eq := add_sum_erase S p hx
  have de := add_sum_erase S d hx
  refine two_parts _ (∑ i ∈ S.erase x, p i) (d x) (∑ i ∈ S.erase x, d i) z c
    (by rw [eq]; exact count) hp cost (by rw [de]; exact total) (hyp x hx) ?_ (cap x hx)
  exact minority_flow _ p d (fun i hi => hyp i (mem_of_mem_erase hi)) _
    (fun i hi => single_le_sum (f := p) (fun _ _ => Nat.zero_le _) hi)

theorem eight (F : Finset (Finset (Fin 8)))
    (ha : IsAntichain (· ⊆ ·) (F : Set (Finset (Fin 8)))) (hf : F.card = 37)
    (h : 29 ≤ (F.filter fun M => ∃ i ∈ M, ∀ N ∈ F, M.erase i ⊆ N → N = M).card) :
    ∃ (B : Finset (Finset (Fin 8))) (lab : Finset (Fin 8) → Fin 8) (j : Fin 8) (r : ℕ),
      labelsOk F B lab ∧ B.card = 29 ∧ (r = 3 ∨ r = 4) ∧
      19 ≤ (marked B lab j r).card ∧ (nc B = 0 ∨ (marked B lab j r).card = 28) ∧
      3 * (outgoing j r (marked B lab j r)).card + 64 * nc B + 12 * oddCost F B ≤ 192 := by
  obtain ⟨B,lab,ok,hb⟩ := choose_marks F h
  have budget := small_budget (.inr rfl) ha (by omega) ok
  rw [hf,hb] at budget
  norm_num [show Nat.choose 7 3 = 35 by decide] at budget
  obtain ⟨hi,eq,lo⟩ := flows (.inr rfl) ha ok
  rw [hb] at eq
  have each (x) (hx : x ∈ cells 8) : flow B lab x ≤ 4 * totalBill F B lab :=
    (lo x hx).1.trans (Nat.mul_le_mul_left _ (within_budget (mem_product.mp hx).1))
  obtain ⟨⟨r,j⟩,hx,hp,hz⟩ := dominant (cells 8) (pop B lab) (flow B lab) (nc B)
    (totalBill F B lab) eq (by omega) hi (fun x hx => (lo x hx).2) each
  refine ⟨B,lab,j,r,ok,hb,?_,hp,hz,?_⟩
  · obtain ⟨_,a,b⟩ := mem_filter.mp (mem_product.mp hx).1
    change r ≤ 8-1-r+1 at a
    change 8-1-r ≤ r+1 at b
    omega
  · have hh := each (r,j) hx
    change 3 * flow B lab (r,j) + 64 * nc B + 12 * oddCost F B ≤ 192
    omega

end PrivateTags

namespace Triples
open Finset
abbrev Face := Finset (Fin 7)
abbrev Fam := Finset Face

def sep (S T : Fam) : Prop := ∀ s ∈ S, ∀ t ∈ T, ¬ s ⊆ t
def off (S T : Fam) : Prop := sep S T ∧ sep T S ∧ ∀ t ∈ T, t.card ≠ 3
def moved (i j : Fin 7) (a : Face) := UV.compress {i} {j} a
def shift (i j : Fin 7) (S : Fam) := UV.compression {i} {j} S

lemma retained {i j : Fin 7} {S : Fam} {s : Face} (h : s ∈ shift i j S) :
    s ∈ S ∧ moved i j s ∈ S ∨ ∃ a ∈ S, i ∉ a ∧ j ∈ a ∧ s = insert i (a.erase j) := by
  rcases UV.mem_compression.mp h with good|⟨out,a,ha,e⟩
  · exact .inl good
  right
  have neq : UV.compress {i} {j} a ≠ a := fun k => out ((k.symm.trans e) ▸ ha)
  simp only [UV.compress, ite_ne_right_iff, disjoint_singleton_left, singleton_subset_iff] at neq
  refine ⟨a,ha,neq.1.1,neq.1.2,?_⟩
  rw [← e,UV.compress,if_pos ⟨disjoint_singleton_left.mpr neq.1.1, singleton_subset_iff.mpr neq.1.2⟩]
  ext x
  simp only [sup_eq_union,mem_sdiff,mem_union,mem_singleton,mem_insert,mem_erase]
  grind

lemma shifted_mem {i j : Fin 7} {s : Face} (hi : i ∉ s) (hj : j ∈ s) :
    moved i j s = insert i (s.erase j) := by
  rw [moved, UV.compress,if_pos ⟨disjoint_singleton_left.mpr hi, singleton_subset_iff.mpr hj⟩]
  have ne : i ≠ j := by grind
  ext x
  simp only [sup_eq_union,mem_sdiff,mem_union,mem_singleton,mem_insert,mem_erase]
  grind

set_option maxHeartbeats 500000 in
lemma cross {S T : Fam} (i j : Fin 7) (h : sep S T) : sep (shift i j S) (shift j i T) := by
  intro s hs t ht sub
  rcases retained hs with ⟨a,_b⟩|⟨u,hu,iu,ju,rfl⟩ <;>
    rcases retained ht with ⟨c,d⟩|⟨v,hv,jv,iv,rfl⟩
  · exact h s a t c sub
  · by_cases js : j ∈ s
    · have is : i ∉ s := by
        have ne : i ≠ j := by grind
        intro hin
        have := sub hin
        simp [ne] at this
      rw [shifted_mem is js] at _b
      apply h _ _b v hv
      intro x hx
      rcases mem_insert.mp hx with rfl|hx
      · exact iv
      · exact (mem_erase.mp ((mem_insert.mp (sub (mem_erase.mp hx).2)).resolve_left
          (mem_erase.mp hx).1)).2
    · apply h _ a v hv
      intro x hx
      exact (mem_erase.mp ((mem_insert.mp (sub hx)).resolve_left (by grind))).2
  · have it := sub (mem_insert_self _ _)
    by_cases jt : j ∈ t
    · apply h u hu _ c
      intro x hx
      by_cases eq : x = j
      · exact eq.symm ▸ jt
      exact sub (mem_insert_of_mem (mem_erase.mpr ⟨eq,hx⟩))
    · rw [shifted_mem jt it] at d
      apply h u hu _ d
      intro x hx
      by_cases eq : x = j
      · exact mem_insert.mpr (.inl eq)
      exact mem_insert_of_mem (mem_erase.mpr ⟨by grind,
        sub (mem_insert_of_mem (mem_erase.mpr ⟨eq,hx⟩))⟩)
  · have ne : i ≠ j := by grind
    have := sub (mem_insert_self _ _)
    simp [ne] at this

def wt (S : Fam) : ℕ := ∑ x ∈ S, ∑ i ∈ x, i.val

-- The descent proof adapts Mathlib.Combinatorics.SetFamily.KruskalKatona,
-- Bhavik Mehta and Yaël Dillies, Apache 2.0, using a linear weight.
lemma drop {i j : Fin 7} (h : i < j) {S : Fam} (a : shift i j S ≠ S) :
    wt (shift i j S) < wt S := by
  rw [shift, UV.compression] at a ⊢
  have q : ∀ Q ∈ {A ∈ S | UV.compress {i} {j} A ∉ S}, UV.compress {i} {j} Q ≠ Q := by grind
  have uA : {A ∈ S | UV.compress {i} {j} A ∈ S} ∪ {A ∈ S | UV.compress {i} {j} A ∉ S} = S :=
    filter_union_filter_not_eq _ _
  have ne : {A ∈ S | UV.compress {i} {j} A ∉ S}.Nonempty := by
    contrapose! a
    rw [filter_image, a, image_empty, union_empty]
    rwa [a, union_empty] at uA
  rw [wt, wt, sum_union UV.compress_disjoint]
  conv_rhs => rw [← uA]
  rw [sum_union (disjoint_filter_filter_not _ _ _), add_lt_add_iff_left, filter_image,
    sum_image UV.compress_injOn]
  refine sum_lt_sum_of_nonempty ne fun A hA => ?_
  have hh := q _ hA
  simp only [UV.compress, ite_ne_right_iff, disjoint_singleton_left, singleton_subset_iff] at hh
  rw [show UV.compress {i} {j} A = _ from shifted_mem hh.1.1 hh.1.2,
    sum_insert (fun ht => hh.1.1 (mem_erase.mp ht).2)]
  have := add_sum_erase A (fun x : Fin 7 => x.val) hh.1.2
  omega

def packed (S : Fam) := ∀ i j : Fin 7, i < j → shift i j S = S

theorem compress_families (S T : Fam) (sz : ∀ s ∈ S, s.card = 3) (ok : off S T) :
    ∃ A B : Fam, A.card = S.card ∧ B.card = T.card ∧ (∀ s ∈ A, s.card = 3) ∧
      off A B ∧ packed A ∧ ((∃ x ∈ B, x.card = 5) → ∃ y ∈ T, y.card = 5) := by
  by_cases h : packed S
  · exact ⟨S,T,rfl,rfl,sz,ok,h,id⟩
  unfold packed at h
  push Not at h
  obtain ⟨i,j,lt,ne⟩ := h
  have keep (u v : Fin 7) {X : Fam} {x : Face} (hx : x ∈ shift u v X) :
      ∃ a ∈ X, x.card = a.card := by
    rcases UV.mem_compression.mp hx with hs|⟨_,a,ha,rfl⟩
    · exact ⟨x,hs.1,rfl⟩
    · exact ⟨a,ha,UV.card_compress (by simp) _⟩
  have sa : ∀ s ∈ shift i j S, s.card = 3 := by
    intro s hs
    obtain ⟨a,ha,e⟩ := keep i j hs
    exact e.trans (sz _ ha)
  have ob : off (shift i j S) (shift j i T) := by
    refine ⟨cross i j ok.1,cross j i ok.2.1,?_⟩
    intro t ht
    obtain ⟨a,ha,e⟩ := keep j i ht
    rw [e]
    exact ok.2.2 _ ha
  obtain ⟨A,B,ca,cb,ss,oo,pk,fg⟩ := compress_families _ _ sa ob
  refine ⟨A,B,ca.trans (UV.card_compression ..),cb.trans (UV.card_compression ..),ss,oo,pk,?_⟩
  intro hex
  obtain ⟨t,ht,e⟩ := fg hex
  obtain ⟨a,ha,f⟩ := keep j i ht
  exact ⟨a,ha,f.symm.trans e⟩
termination_by wt S
decreasing_by exact drop lt ne

end Triples

namespace Triples
open Finset

abbrev Row := ℕ × List (ℕ × Fin 6)

def rows : List Row := [
  (7,[]),
  (11,[(7,2)]),
  (13,[(11,1)]),
  (14,[(13,0)]),
  (19,[(11,3)]),
  (21,[(19,1), (13,3)]),
  (22,[(21,0), (14,3)]),
  (25,[(21,2)]),
  (26,[(25,0), (22,2)]),
  (28,[(26,1)]),
  (35,[(19,4)]),
  (37,[(35,1), (21,4)]),
  (38,[(37,0), (22,4)]),
  (41,[(37,2), (25,4)]),
  (42,[(41,0), (38,2), (26,4)]),
  (44,[(42,1), (28,4)]),
  (49,[(41,3)]),
  (50,[(49,0), (42,3)]),
  (52,[(50,1), (44,3)]),
  (56,[(52,2)]),
  (67,[(35,5)]),
  (69,[(67,1), (37,5)]),
  (70,[(69,0), (38,5)]),
  (73,[(69,2), (41,5)]),
  (74,[(73,0), (70,2), (42,5)]),
  (76,[(74,1), (44,5)]),
  (81,[(73,3), (49,5)]),
  (82,[(81,0), (74,3), (50,5)]),
  (84,[(82,1), (76,3), (52,5)]),
  (88,[(84,2), (56,5)]),
  (97,[(81,4)]),
  (98,[(97,0), (82,4)]),
  (100,[(98,1), (84,4)]),
  (104,[(100,2), (88,4)]),
  (112,[(104,3)])]

def outside : List ℕ := [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 17, 18, 20, 23, 24, 27, 29, 30, 31, 32, 33, 34, 36, 39, 40, 43, 45, 46, 47, 48, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 68, 71, 72, 75, 77, 78, 79, 80, 83, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 99, 101, 102, 103, 105, 106, 107, 108, 109, 110, 111, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127]

def face (x : ℕ) : Face := univ.filter fun i => x.testBit i.val

def legal (r : Row) : Bool :=
  r.2.all fun d => decide (face d.1 = moved d.2.castSucc d.2.succ (face r.1))

def compatible (x y : ℕ) : Bool := (x &&& y != x) && (x &&& y != y)

def probe : List Row → ℕ → List ℕ → List ℕ → Bool
  | [], a, _, T =>
    a < 19 || 29 < a || a + T.length < 31 ||
      (a == 25 && a + T.length == 31 && T.any (fun x => (face x).card == 5))
  | r::rs, a, no, T =>
    a + rs.length + 1 < 19 || 29 < a ||
      (probe rs a (r.1::no) T &&
       (r.2.any (fun p => no.contains p.1) ||
        probe rs (a+1) no (T.filter (compatible r.1))))

set_option maxHeartbeats 2000000 in
theorem checked : probe rows 0 [] outside = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem rules : rows.all legal = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem cover : (rows.map fun r => face r.1).Nodup ∧
    (rows.map fun r => face r.1).toFinset = univ.powersetCard 3 := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem exterior : (outside.map face).toFinset = univ.filter (fun x : Face => x.card ≠ 3) := by
  decide +kernel

end Triples

namespace Triples
open Finset

lemma face_mono {x y : ℕ} (eq : x &&& y = x) : face x ⊆ face y := by
  intro i hi
  have h := congrArg (fun a : ℕ => a.testBit i.val) eq
  have m := (mem_filter.mp hi).2
  simp only [Nat.testBit_and, m, Bool.true_and] at h
  exact mem_filter.mpr ⟨mem_univ _,h⟩

def num (S : Fam) (rs : List Row) :=
  ((rs.map fun r => face r.1).filter fun t => decide (t ∈ S)).length

theorem num_start (S : Fam) (sz : ∀ s ∈ S, s.card = 3) : num S rows = S.card := by
  have hh := cover.1.filter (fun t => decide (t ∈ S))
  unfold num
  rw [← List.toFinset_card_of_nodup hh]
  congr 1
  ext t
  have ok : t ∈ S → t ∈ rows.map (fun r => face r.1) := by
    intro ht
    rw [← List.mem_toFinset, cover.2]
    exact mem_powersetCard_univ.mpr (sz _ ht)
  simp only [List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
  exact and_iff_right_of_imp ok

set_option maxHeartbeats 900000 in
theorem probe_sound (S T : Fam) (pk : packed S) (ok : off S T)
    (lo : 19 ≤ S.card) (hi : S.card ≤ 29) (need : 31 ≤ S.card + T.card)
    (rs : List Row) (a : ℕ) (no ts : List ℕ) (vl : rs.all legal = true)
    (count : a + num S rs = S.card) (out : ∀ x ∈ no, face x ∉ S)
    (sub : T ⊆ (ts.map face).toFinset)
    (ch : probe rs a no ts = true) :
    S.card = 25 ∧ S.card + T.card = 31 ∧ ∃ t ∈ T, t.card = 5 := by
  induction rs generalizing a no ts with
  | nil =>
    have ca : a = S.card := by simpa [num] using count
    subst a
    have small : (ts.map face).toFinset.card ≤ ts.length :=
      by simpa only [List.length_map] using List.toFinset_card_le (ts.map face)
    have room := card_le_card sub
    simp only [probe,Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true,beq_iff_eq,
      List.any_eq_true] at ch
    rcases ch with bad|⟨⟨eq,bnd⟩,x,hx,hc⟩
    · omega
    have same := eq_of_subset_of_card_le sub (by omega)
    refine ⟨eq,by omega,face x,?_,hc⟩
    rw [same]; exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨x,hx,rfl⟩)
  | cons r rs ih =>
    have room : num S (r::rs) ≤ rs.length + 1 := by
      simpa only [num,List.length_map,List.length_cons] using
        (List.length_filter_le (fun t => decide (t ∈ S)) ((r::rs).map fun x => face x.1))
    simp only [probe,Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true] at ch
    rcases ch with bad|⟨noBranch,yesBranch⟩
    · omega
    rw [List.all_cons,Bool.and_eq_true] at vl
    by_cases mem : face r.1 ∈ S
    · have h : probe rs (a+1) no (ts.filter (compatible r.1)) = true := by
        rcases yesBranch with skip|h
        · obtain ⟨p,hp,ex⟩ := List.any_eq_true.mp skip
          have e := of_decide_eq_true ((List.all_eq_true.mp vl.1) p hp)
          apply False.elim
          apply out p.1 (List.contains_iff_mem.mp ex)
          rw [e,← pk p.2.castSucc p.2.succ (by simp)]
          exact UV.compress_mem_compression mem
        · exact h
      refine ih (a+1) no _ vl.2 ?_ out ?_ h
      · simp only [num,List.map_cons,List.filter_cons,decide_eq_true mem,if_true,
          List.length_cons] at count ⊢
        omega
      · intro t ht
        obtain ⟨y,hy,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (sub ht))
        refine List.mem_toFinset.mpr (List.mem_map.mpr ⟨y,List.mem_filter.mpr ⟨hy,?_⟩,rfl⟩)
        have left : r.1 &&& y ≠ r.1 := fun e => ok.1 _ mem _ ht (face_mono e)
        have right : r.1 &&& y ≠ y := fun e => ok.2.1 _ ht _ mem
          (face_mono (show y &&& r.1 = y by rw [Nat.and_comm]; exact e))
        simp [compatible,left,right]
    · refine ih a (r.1::no) ts vl.2 ?_ ?_ sub noBranch
      · simpa [num,mem] using count
      · intro x hx
        rcases List.mem_cons.mp hx with rfl|hx
        · exact mem
        · exact out x hx

theorem sharp (S T : Fam) (sz : ∀ s ∈ S, s.card = 3) (ok : off S T)
    (lo : 19 ≤ S.card) (hi : S.card ≤ 29) (need : 31 ≤ S.card + T.card) :
    S.card = 25 ∧ S.card + T.card = 31 ∧ ∃ t ∈ T, t.card = 5 := by
  obtain ⟨A,B,ca,cb,sa,ob,pk,five⟩ := compress_families S T sz ok
  have su : B ⊆ (outside.map face).toFinset := by
    rw [exterior]
    exact fun x hx => mem_filter.mpr ⟨mem_univ _,ob.2.2 _ hx⟩
  obtain ⟨eq,ct,fg⟩ := probe_sound A B pk ob (by omega) (by omega) (by omega)
    rows 0 [] outside rules (by rw [num_start A sa, zero_add]) (by simp) su checked
  exact ⟨by omega,by omega,five fg⟩

end Triples

namespace Triples
open Finset

def thirds (L : Fam) := L.filter fun x => x.card = 3

def UniqueBelow (A B : Fam) : Prop :=
  ∀ y ∈ B, ∀ x ∈ A, ∀ z ∈ A, x ⊂ y → z ⊂ y → x = z

lemma subset_smaller {x y : Face} (h : x ⊆ y) (lt : x.card < y.card) : x ⊂ y :=
  ⟨h,fun g => (not_le.mpr lt) (card_le_card g)⟩

lemma missing3 {L H : Fam} (sm : UniqueBelow L H) {y : Face} (hy : y ∈ H)
    (cy : y.card = 4) : 3 ≤ (y.powersetCard 3 \ L).card := by
  have low : (y.powersetCard 3 ∩ L).card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro u hu v hv
    obtain ⟨⟨su,cu⟩,au⟩ := And.imp_left mem_powersetCard.mp (mem_inter.mp hu)
    obtain ⟨⟨sv,cv⟩,av⟩ := And.imp_left mem_powersetCard.mp (mem_inter.mp hv)
    exact sm y hy u au v av (subset_smaller su (by omega)) (subset_smaller sv (by omega))
  have hd := card_sdiff_add_card_inter (y.powersetCard 3) L
  rw [card_powersetCard,cy,show Nat.choose 4 3 = 4 by decide] at hd
  omega

theorem missing5 {L H : Fam} (sm : UniqueBelow L H)
    {u v : Face} (hu : u ∈ H) (hv : v ∈ H) (cu : u.card = 4) (cv : v.card = 4)
    (ne : u ≠ v) : (thirds L).card ≤ 30 := by
  let X := u.powersetCard 3 \ L
  let Y := v.powersetCard 3 \ L
  have cx : 3 ≤ X.card := missing3 sm hu cu
  have cy : 3 ≤ Y.card := missing3 sm hv cv
  have ci : (u ∩ v).card < 4 := by
    rw [← cu]
    exact card_lt_card ⟨inter_subset_left,fun sub => ne
      (eq_of_subset_of_card_le (sub.trans inter_subset_right) (by omega))⟩
  have one : (X ∩ Y).card ≤ 1 := by
    have each (x : Face) (hx : x ∈ X ∩ Y) : x = u ∩ v := by
      obtain ⟨h1,h2⟩ := mem_inter.mp hx
      obtain ⟨s1,c1⟩ := mem_powersetCard.mp (mem_sdiff.mp h1).1
      have s2 := (mem_powersetCard.mp (mem_sdiff.mp h2).1).1
      exact eq_of_subset_of_card_le (subset_inter s1 s2) (by omega)
    exact card_le_one.mpr fun x hx z hz => (each x hx).trans (each z hz).symm
  have b := card_union_add_card_inter X Y
  let W := (univ : Face).powersetCard 3
  have sub : thirds L ⊆ W := fun x hx => mem_powersetCard_univ.mpr (mem_filter.mp hx).2
  have full : W.card = 35 := by
    unfold W; rw [card_powersetCard, card_univ, Fintype.card_fin]
    decide
  have outside : X ∪ Y ⊆ W \ thirds L := by
    intro x hx
    rcases mem_union.mp hx with h|h <;>
      exact mem_sdiff.mpr ⟨mem_powersetCard_univ.mpr (mem_powersetCard.mp (mem_sdiff.mp h).1).2,
        fun e => (mem_sdiff.mp h).2 (mem_filter.mp e).1⟩
  have := card_le_card outside
  have := card_sdiff_add_card_eq_card sub
  omega

def isolated (P L : Fam) :=
  ∀ x ∈ P, ∀ y ∈ L, x ⊆ y ∨ y ⊆ x → x = y

theorem consumeMore {G H : Fam} (cap : G.card + H.card = 66)
    (bound : (thirds (G ∩ H)).card ≤ 29) (large : 19 ≤ (thirds (G ∩ H)).card)
    (iso : isolated (G ∩ H) (G ∪ H)) (small : UniqueBelow G (G ∪ H))
    (sm : UniqueBelow (G ∪ H) H) : False := by
  let L := G ∪ H
  let P := G ∩ H
  let R := thirds L
  let S := thirds P
  let T := L.filter fun x => x.card ≠ 3
  have le : P ⊆ L := fun _ hx => mem_union.mpr (.inl (mem_inter.mp hx).1)
  have sepP : IsAntichain (· ⊆ ·) (↑(P ∪ R) : Set Face) := by
    intro x hx y hy ne sub
    rcases mem_union.mp hx with h1|h1 <;> rcases mem_union.mp hy with h2|h2
    · exact ne (iso x h1 y (le h2) (.inl sub))
    · exact ne (iso x h1 y (mem_filter.mp h2).1 (.inl sub))
    · exact ne (iso y h2 x (mem_filter.mp h1).1 (.inr sub)).symm
    · exact ne (eq_of_subset_of_card_le sub
        ((mem_filter.mp h2).2.trans (mem_filter.mp h1).2.symm).le)
  have sp : (P ∪ R).card ≤ 35 := by
    have h := sepP.sperner
    rw [Fintype.card_fin] at h; exact h
  have overlap : P ∩ R = S := by
    ext x
    simp only [R,S,thirds,mem_inter,mem_filter]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,le h.1,h.2⟩⟩
  have cnt := card_union_add_card_inter P R
  rw [overlap] at cnt
  have allsize : L.card + P.card = 66 := (card_union_add_card_inter G H).trans cap
  have rr : R.card + T.card = L.card := card_filter_add_card_filter_not _
  have sc : S.card ≤ 29 := bound
  have sz : ∀ s ∈ S, s.card = 3 := fun _ hs => (mem_filter.mp hs).2
  have alone (s) (hs : s ∈ S) (t) (ht : t ∈ T) : ¬ (s ⊆ t ∨ t ⊆ s) := by
    intro hh
    have eq := iso s (mem_filter.mp hs).1 t (mem_filter.mp ht).1 hh
    exact (mem_filter.mp ht).2 (eq ▸ sz s hs)
  have ok : off S T := ⟨fun s hs t ht h => alone s hs t ht (.inl h),
    fun t ht s hs h => alone s hs t ht (.inr h),fun _ ht => (mem_filter.mp ht).2⟩
  obtain ⟨e,ct,y,hy,cy⟩ := sharp S T sz ok large sc (by omega)
  have sub : y.powersetCard 4 ⊆ T := by
    intro x hx
    obtain ⟨xy,cx⟩ := mem_powersetCard.mp hx
    by_contra absent
    have extend : off S (insert x T) := by
      refine ⟨?_,?_,?_⟩
      · intro s hs t ht
        rcases mem_insert.mp ht with rfl|ht
        · exact fun h => ok.1 s hs y hy (h.trans xy)
        · exact ok.1 s hs t ht
      · intro t ht s hs
        rcases mem_insert.mp ht with rfl|ht
        · have := sz s hs
          exact fun h => by have := card_le_card h; omega
        · exact ok.2.1 t ht s hs
      · intro t ht
        rcases mem_insert.mp ht with rfl|ht
        · omega
        · exact ok.2.2 t ht
    have inc := card_insert_of_notMem absent
    have := (sharp S _ sz extend large sc (by omega)).2.1
    omega
  have one : (y.powersetCard 4 ∩ G).card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro u hu v hv
    obtain ⟨⟨su,cu⟩,au⟩ := And.imp_left mem_powersetCard.mp (mem_inter.mp hu)
    obtain ⟨⟨sv,cv⟩,av⟩ := And.imp_left mem_powersetCard.mp (mem_inter.mp hv)
    exact small y (mem_filter.mp hy).1 u au v av (subset_smaller su (by omega))
      (subset_smaller sv (by omega))
  have d := card_sdiff_add_card_inter (y.powersetCard 4) G
  rw [card_powersetCard,cy,show Nat.choose 5 4 = 5 by decide] at d
  obtain ⟨u,hu,v,hv,uv⟩ := one_lt_card.mp (show 1 < (y.powersetCard 4 \ G).card by omega)
  have lift (x) (hx : x ∈ y.powersetCard 4 \ G) : x ∈ H ∧ x.card = 4 :=
    ⟨(mem_union.mp (mem_filter.mp (sub (mem_sdiff.mp hx).1)).1).resolve_left (mem_sdiff.mp hx).2,
      (mem_powersetCard.mp (mem_sdiff.mp hx).1).2⟩
  have fin : R.card ≤ 30 := missing5 sm (lift u hu).1 (lift v hv).1 (lift u hu).2 (lift v hv).2 uv
  have exactT : insert y (y.powersetCard 4) = T := by
    refine eq_of_subset_of_card_le (insert_subset hy sub) ?_
    have ny : y ∉ y.powersetCard 4 := fun yy => by
      have := (mem_powersetCard.mp yy).2
      omega
    rw [card_insert_of_notMem ny, card_powersetCard,cy,show Nat.choose 5 4 = 5 by decide]
    omega
  have pp : P ⊆ S := by
    intro x hx
    refine mem_filter.mpr ⟨hx,?_⟩
    by_contra nt
    have xt : x ∈ T := mem_filter.mpr ⟨le hx,nt⟩
    rw [← exactT] at xt
    have yl : y ∈ L := (mem_filter.mp hy).1
    rcases mem_insert.mp xt with rfl|xx
    · have eq := iso x hx u (mem_union.mpr (.inr (lift u hu).1))
        (.inr (mem_powersetCard.mp (mem_sdiff.mp hu).1).1)
      have := congrArg card eq
      have := (lift u hu).2
      omega
    · have eq := iso x hx y yl (.inl (mem_powersetCard.mp xx).1)
      have := congrArg card eq
      have := (mem_powersetCard.mp xx).2
      omega
  have ltP := card_le_card pp
  omega

end Triples


namespace Triples
open Finset
abbrev Word := Finset (Fin 8)
abbrev Words := Finset Word

def thin (E : Words) :=
  ∀ x ∈ E, ∀ y ∈ E, ∀ z ∈ E, (x ⊂ y ∧ x ⊂ z ∨ y ⊂ x ∧ z ⊂ x) → y = z

def proj (j : Fin 8) (w : Word) : Face := univ.filter fun i => j.succAbove i ∈ w
def low (j : Fin 8) (x : Face) : Word := x.map j.succAboveEmb
def high (j : Fin 8) (x : Face) : Word := insert j (low j x)
def gside (j : Fin 8) (E : Words) : Fam := univ.filter fun x => low j x ∈ E
def hside (j : Fin 8) (E : Words) : Fam := univ.filter fun x => high j x ∈ E

variable {j : Fin 8} {x y : Face} {w : Word} {E : Words}

theorem low_proj (j : Fin 8) (w : Word) : low j (proj j w) = w.erase j := by
  ext k
  constructor
  · intro hk
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hk
    exact mem_erase.mpr ⟨Fin.succAbove_ne j i,(mem_filter.mp hi).2⟩
  · intro hk
    obtain ⟨ne,mem⟩ := mem_erase.mp hk
    obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq ne
    exact mem_map.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,mem⟩,rfl⟩

lemma low_free (j : Fin 8) (x : Face) : j ∉ low j x := by
  intro h
  obtain ⟨i,_,eq⟩ := mem_map.mp h
  exact Fin.succAbove_ne j i eq

lemma high_proj (hw : j ∈ w) : high j (proj j w) = w := by
  rw [high,low_proj,insert_erase hw]

lemma proj_low (j : Fin 8) (x : Face) : proj j (low j x) = x := by
  apply map_injective j.succAboveEmb
  exact (low_proj j _).trans (erase_eq_of_notMem (low_free j x))

lemma proj_high (j : Fin 8) (x : Face) : proj j (high j x) = x := by
  apply map_injective j.succAboveEmb
  rw [show (proj j (high j x)).map _ = _ from low_proj j (high j x),high,erase_insert (low_free j x)]
  rfl

lemma proj_mono (j : Fin 8) {v w : Word} (h : v ⊆ w) : proj j v ⊆ proj j w :=
  fun _ hm => mem_filter.mpr ⟨mem_univ _,h (mem_filter.mp hm).2⟩

lemma step (j : Fin 8) (x : Face) : low j x ⊂ high j x :=
  ⟨subset_insert _ _,fun h => low_free j x (h (mem_insert_self _ _))⟩

lemma lift_word (h : y ∈ gside j E ∪ hside j E) :
    ∃ w ∈ E, proj j w = y ∧ low j y ⊆ w ∧ w ⊆ high j y := by
  rcases mem_union.mp h with a|a
  · exact ⟨low j y,(mem_filter.mp a).2,proj_low j y,Subset.rfl,(step j y).1⟩
  · exact ⟨high j y,(mem_filter.mp a).2,proj_high j y,(step j y).1,Subset.rfl⟩

lemma strict_low (sub : x ⊂ y) (p : proj j w = y) (h : low j y ⊆ w) : low j x ⊂ w := by
  refine ⟨(map_subset_map.mpr sub.1).trans h,fun neg => sub.2 ?_⟩
  have hh := proj_mono j neg
  rwa [proj_low,p] at hh

lemma strict_high (sub : x ⊂ y) (p : proj j w = x) (h : w ⊆ high j x) : w ⊂ high j y := by
  refine ⟨h.trans (insert_subset_insert j (map_subset_map.mpr sub.1)),fun neg => sub.2 ?_⟩
  have hh := proj_mono j neg
  rwa [proj_high,p] at hh

theorem projected (ht : thin E) (j : Fin 8) :
    isolated (gside j E ∩ hside j E) (gside j E ∪ hside j E) ∧
    UniqueBelow (gside j E) (gside j E ∪ hside j E) ∧
    UniqueBelow (gside j E ∪ hside j E) (hside j E) := by
  refine ⟨?_,?_,?_⟩
  · intro x hx y hy sub
    obtain ⟨a,b⟩ := mem_inter.mp hx
    have l := (mem_filter.mp a).2
    have u := (mem_filter.mp b).2
    obtain ⟨v,hv,p,d,e⟩ := lift_word hy
    by_contra ne
    rcases sub with h|h
    · have lt : x ⊂ y := ⟨h,fun g => ne (Subset.antisymm h g)⟩
      have eq := ht _ l _ u _ hv (.inl ⟨step j x,strict_low lt p d⟩)
      exact ne ((proj_high j x).symm.trans ((congrArg (proj j) eq).trans p))
    · have lt : y ⊂ x := ⟨h,fun g => ne (Subset.antisymm g h)⟩
      have eq := ht _ u _ l _ hv (.inr ⟨step j x,strict_high lt p e⟩)
      exact ne ((proj_low j x).symm.trans ((congrArg (proj j) eq).trans p))
  · intro y hy x hx z hz lt lt'
    obtain ⟨v,hv,p,d,_⟩ := lift_word hy
    exact map_injective j.succAboveEmb (ht v hv _ (mem_filter.mp hx).2 _ (mem_filter.mp hz).2
      (.inr ⟨strict_low lt p d,strict_low lt' p d⟩))
  · intro y hy x hx z hz lt lt'
    obtain ⟨v,hv,p,_,d⟩ := lift_word hx
    obtain ⟨w,hw,q,_,e⟩ := lift_word hz
    have eq := ht _ (mem_filter.mp hy).2 v hv w hw (.inr ⟨strict_high lt p d,strict_high lt' q e⟩)
    exact p.symm.trans ((congrArg (proj j) eq).trans q)

lemma partition_sides (j : Fin 8) (E : Words) :
    (gside j E).card + (hside j E).card = E.card := by
  have lo : (gside j E).image (low j) = E.filter (fun w => j ∉ w) := by
    ext w
    constructor
    · intro hw
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
      exact mem_filter.mpr ⟨(mem_filter.mp hx).2,low_free _ _⟩
    · intro hw
      obtain ⟨mem,f⟩ := mem_filter.mp hw
      have eq := (low_proj j w).trans (erase_eq_of_notMem f)
      exact mem_image.mpr ⟨proj j w,mem_filter.mpr ⟨mem_univ _,eq.symm ▸ mem⟩,eq⟩
  have hi : (hside j E).image (high j) = E.filter (fun w => j ∈ w) := by
    ext w
    constructor
    · intro hw
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
      exact mem_filter.mpr ⟨(mem_filter.mp hx).2,mem_insert_self _ _⟩
    · intro hw
      obtain ⟨mem,f⟩ := mem_filter.mp hw
      have eq := high_proj f
      exact mem_image.mpr ⟨proj j w,mem_filter.mpr ⟨mem_univ _,eq.symm ▸ mem⟩,eq⟩
  have l : Function.Injective (low j) := Function.LeftInverse.injective (g := proj j) (proj_low j)
  have u : Function.Injective (high j) := Function.LeftInverse.injective (g := proj j) (proj_high j)
  rw [← card_image_of_injective _ l,← card_image_of_injective _ u,lo,hi,add_comm]
  exact card_filter_add_card_filter_not _

theorem forbid (ht : thin E) (ce : E.card = 66) (j : Fin 8)
    (small : (thirds (gside j E ∩ hside j E)).card ≤ 29)
    (large : 19 ≤ (thirds (gside j E ∩ hside j E)).card) : False := by
  obtain ⟨hi,hg,hh⟩ := projected ht j
  exact consumeMore ((partition_sides j E).trans ce) small large hi hg hh

end Triples


namespace Triples
open Finset PrivateTags

theorem flip_thin {E : Words} (t : thin E) : thin (E.image (fun x => xᶜ)) := by
  intro x hx y hy z hz h
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
  simp only [compl_ssubset_compl] at h
  exact congrArg (fun a : Word => aᶜ) (t u hu v hv w hw h.symm)

lemma positions {E M : Words} (j : Fin 8)
    (h : ∀ w ∈ M, j ∈ w ∧ w.card = 4 ∧ w ∈ E ∧ w.erase j ∈ E) :
    M.card ≤ (thirds (gside j E ∩ hside j E)).card := by
  refine card_le_card_of_injOn (proj j) ?_ ?_
  · intro w hw
    obtain ⟨jw,cw,mem,e⟩ := h w hw
    refine mem_filter.mpr ⟨mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,
      mem_filter.mpr ⟨mem_univ _,?_⟩⟩,?_⟩
    · rwa [low_proj]
    · rwa [high_proj jw]
    · have := congrArg Finset.card (low_proj j w)
      rw [low,card_map,card_erase_of_mem jw,cw] at this
      exact this
  · intro x hx y hy he
    exact (high_proj (h x hx).1).symm.trans ((congrArg (high j) he).trans (high_proj (h y hy).1))

theorem concentrate8 (F B : Words) (lab : Word → Fin 8) (j : Fin 8) (r : ℕ)
    (ha : IsAntichain (· ⊆ ·) (F : Set Word)) (cf : F.card + B.card = 66)
    (ok : labelsOk F B lab)  (hr : r = 3 ∨ r = 4)
    (big : 19 ≤ (marked B lab j r).card) : 30 ≤ (marked B lab j r).card := by
  by_contra! few
  let del (w : Word) := w.erase (lab w)
  let D := B.image del
  let E := F ∪ D
  have priv (x) (hx : x ∈ B) (y) (hy : y ∈ F) (h : del x ⊆ y) : y = x :=
    (ok.2 x hx).2 y hy h
  have inj : Set.InjOn del B := by
    intro x hx y hy e
    exact (priv x hx y (ok.1 hy) (e ▸ erase_subset _ _)).symm
  have cd : D.card = B.card := card_image_of_injOn inj
  have dis : Disjoint F D := by
    refine disjoint_left.mpr ?_
    intro x hx hd
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hd
    exact erase_ne_self.mpr (ok.2 w hw).1 (ha.eq hx (ok.1 hw) (erase_subset _ _))
  have ce : E.card = 66 := (card_union_of_disjoint dis).trans (by omega)
  have pair (x) (hx : x ∈ E) (y) (hy : y ∈ E) (lt : x ⊂ y) : y ∈ B ∧ x = del y := by
    obtain ⟨w,hw,yw⟩ : ∃ w ∈ F, y ⊆ w := by
      rcases mem_union.mp hy with h|h
      · exact ⟨y,h,Subset.rfl⟩
      obtain ⟨w,hw,rfl⟩ := mem_image.mp h
      exact ⟨w,ok.1 hw,erase_subset _ _⟩
    rcases mem_union.mp hx with h|h
    · have e := ha.eq h hw (lt.1.trans yw)
      exact (lt.2 (yw.trans e.ge)).elim
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    have wz := priv z hz w hw (lt.1.trans yw)
    have hlt := card_lt_card lt
    unfold del at hlt; rw [card_erase_of_mem (ok.2 z hz).1] at hlt
    have eq := eq_of_subset_of_card_le (yw.trans wz.le) (by omega)
    exact eq.symm ▸ (show z ∈ B ∧ del z = del z from ⟨hz,rfl⟩)
  have t : thin E := by
    intro x hx y hy z hz h
    rcases h with ⟨a,b⟩|⟨a,b⟩
    · obtain ⟨m,e⟩ := pair _ hx _ hy a
      obtain ⟨p,f⟩ := pair _ hx _ hz b
      exact inj m p (e.symm.trans f)
    · exact (pair _ hy _ hx a).2.trans (pair _ hz _ hx b).2.symm
  have pts (w) (hw : w ∈ marked B lab j r) :
      j ∈ w ∧ w.card = r+1 ∧ w ∈ E ∧ w.erase j ∈ E := by
    obtain ⟨h,e,c⟩ := mem_filter.mp hw
    exact ⟨e ▸ (ok.2 w h).1,c,mem_union.mpr (.inl (ok.1 h)),
      mem_union.mpr (.inr (mem_image.mpr ⟨w,h,by unfold del; rw [e]⟩))⟩
  have recognize (x y : Word) (hx : x ∈ E) (hy : y ∈ E) (lt : x ⊂ y)
      (je : j ∈ y) (rem : y.erase j = x) (size : y.card = r+1) : y ∈ marked B lab j r := by
    obtain ⟨hb,eq⟩ := pair x hx y hy lt
    exact mem_filter.mpr ⟨hb,((erase_inj y je).mp (rem.trans eq)).symm,size⟩
  have hlow (x : Face) : (high j x).erase j = low j x := erase_insert (low_free _ _)
  rcases hr with rfl|rfl
  · refine forbid t ce j (le_trans ?_ (Nat.le_of_lt_succ few)) (big.trans (positions j pts))
    refine card_le_card_of_injOn (high j) ?_ (Function.LeftInverse.injective
      (g := proj j) (proj_high j)).injOn
    intro x hx
    obtain ⟨both,cx⟩ := mem_filter.mp hx
    obtain ⟨l,h⟩ := mem_inter.mp both
    refine recognize _ _ (mem_filter.mp l).2 (mem_filter.mp h).2 (step j x)
      (mem_insert_self _ _) (hlow x) ?_
    rw [high,card_insert_of_notMem (low_free _ _),low,card_map,cx]
  let rev (w : Word) := wᶜ
  have ri : Function.Injective rev := fun x y e => compl_injective e
  let A := E.image rev
  have ca : A.card = 66 := (card_image_of_injective E ri).trans ce
  refine forbid (E:=A) (flip_thin t) ca j (le_trans ?_ (Nat.le_of_lt_succ few)) ?_
  · refine card_le_card_of_injOn (fun x => rev (low j x)) ?_ (ri.comp
      (Function.LeftInverse.injective (g := proj j) (proj_low j))).injOn
    intro x hx
    obtain ⟨both,cx⟩ := mem_filter.mp hx
    obtain ⟨l,h⟩ := mem_inter.mp both
    have inv (x : Word) (mem : x ∈ A) : rev x ∈ E := by
      obtain ⟨v,hv,rfl⟩ := mem_image.mp mem
      simpa only [rev,compl_compl] using hv
    refine recognize _ _ (inv _ (mem_filter.mp h).2) (inv _ (mem_filter.mp l).2)
      (compl_ssubset_compl.mpr (step j x)) (mem_compl.mpr (low_free _ _)) ?_ ?_
    · ext i
      simp [rev,high,eq_comm]
    · unfold rev low
      rw [card_compl,Fintype.card_fin,card_map,cx]
  have ne (w : Word) (h : w ∈ marked B lab j 4) : j ∉ wᶜ := by
    exact fun e => mem_compl.mp e (pts w h).1
  let f (w : Word) := rev (w.erase j)
  have back (w : Word) (h : w ∈ marked B lab j 4) : (f w).erase j = rev w := by
    ext i
    by_cases e : i = j
    · subst i
      simp only [rev, notMem_erase, ne w h]
    · simp [f,rev,e]
  have fi : Set.InjOn f (marked B lab j 4) := by
    intro x hx y hy e
    apply ri
    rw [← back x hx,← back y hy,e]
  rw [← card_image_of_injOn fi] at big
  refine big.trans (positions j ?_)
  intro u hu
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hu
  obtain ⟨jw,cw,mw,dw⟩ := pts w hw
  refine ⟨mem_compl.mpr (notMem_erase _ _),?_,mem_image.mpr ⟨_,dw,rfl⟩,?_⟩
  · unfold f rev; rw [card_compl,Fintype.card_fin,card_erase_of_mem jw,cw]
  · rw [back w hw]
    exact mem_image.mpr ⟨_,mw,rfl⟩

end Triples

namespace PrivateTags
open Finset

variable {n : ℕ} {F B : Finset (Finset (Fin n))} {lab : Finset (Fin n) → Fin n}

def active (F : Finset (Finset (Fin n))) :=
  F.filter fun M => ∃ i ∈ M, ∀ N ∈ F, M.erase i ⊆ N → N = M

lemma knownLabels [NeZero n] (F : Finset (Finset (Fin n))) :
    ∃ lab, labelsOk F (active F) lab := by
  have pick (M : Finset (Fin n)) :
      ∃ i : Fin n, M ∈ active F → i ∈ M ∧ ∀ N ∈ F, M.erase i ⊆ N → N = M := by
    by_cases hm : M ∈ active F
    · obtain ⟨_,i,hi,p⟩ := mem_filter.mp hm
      exact ⟨i,fun _ => ⟨hi,p⟩⟩
    exact ⟨0,fun hi => (hm hi).elim⟩
  exact ⟨fun M => Classical.choose (pick M), filter_subset _ _,
    fun M => Classical.choose_spec (pick M)⟩

lemma dense7 (F : Finset (Finset (Fin 7)))
    (ha : IsAntichain (· ⊆ ·) (F : Set (Finset (Fin 7)))) (hf : F.card = 21)
    (h : 16 ≤ (active F).card) :
    ∃ B lab j, labelsOk F B lab ∧ B.card = 16 ∧
      15 ≤ (marked B lab j 3).card := by
  obtain ⟨B,lab,ok,hb⟩ := choose_marks (h := 16) F h
  have budget := small_budget (.inl rfl) ha (by omega) ok
  rw [hf,hb] at budget
  norm_num [show Nat.choose 6 3 = 20 by decide] at budget
  obtain ⟨hi,eq,lo⟩ := flows (.inl rfl) ha ok
  rw [hb] at eq
  by_contra! fail
  have each (x) (hx : x ∈ cells 7) : 4 * pop B lab x ≤ flow B lab x := by
    have h1 := (lo x hx).1
    have i := within_budget (F:=F) (B:=B) (lab:=lab) (mem_product.mp hx).1
    have r : x.1 = 3 := by
      obtain ⟨_,a,b⟩ := mem_filter.mp (mem_product.mp hx).1
      omega
    have size : pop B lab x ≤ 14 := by
      unfold pop
      rw [r]
      exact Nat.le_of_lt_succ (fail B lab x.2 ok hb)
    have cap : flow B lab x ≤ 24 := by omega
    have iso : 6 * pop B lab x * (20-pop B lab x) ≤ 20*flow B lab x := (lo x hx).2
    generalize pop B lab x = a at size iso ⊢
    interval_cases a <;> omega
  have hh := sum_le_sum each
  rw [← mul_sum] at hh
  omega

theorem thirty {α : Type} [DecidableEq α] (S : Finset α) (p d : α → ℕ) (z c : ℕ)
    (count : (∑ x ∈ S, p x) + z = 30) (cost : 3*c + 16*z ≤ 48)
    (total : (∑ x ∈ S, d x) ≤ 7*c)
    (hyp : ∀ x ∈ S, 7 * p x * (35 - p x) ≤ 35 * d x) :
    ∃ x ∈ S, 19 ≤ p x := by
  have large : ∃ x ∈ S, 17 ≤ p x := by
    by_contra! small
    have := minority_flow S p d hyp 16 (fun x hx => Nat.le_of_lt_succ (small x hx))
    omega
  obtain ⟨x,hx,hp⟩ := large
  refine ⟨x,hx,?_⟩
  by_contra! sm
  have eq := add_sum_erase S p hx
  have de := add_sum_erase S d hx
  have bound := minority_flow (S.erase x) p d (fun i hi => hyp i (mem_of_mem_erase hi))
    (∑ i ∈ S.erase x, p i) (fun i hi => single_le_sum (f:=p) (fun _ _ => Nat.zero_le _) hi)
  have hv := hyp x hx
  generalize p x = a at hp sm eq hv
  generalize (∑ i ∈ S.erase x, p i) = b at eq bound
  have b1 : 9 ≤ b := by omega
  have b2 : b ≤ 13 := by omega
  interval_cases a <;> interval_cases b <;> omega

theorem dense8 (F : Finset (Finset (Fin 8)))
    (ha : IsAntichain (· ⊆ ·) (F : Set (Finset (Fin 8)))) (hf : F.card = 36)
    (h : 30 ≤ (active F).card) :
    ∃ B lab j r, labelsOk F B lab ∧ B.card = 30 ∧
      (r = 3 ∨ r = 4) ∧ 30 ≤ (marked B lab j r).card := by
  obtain ⟨B,lab,ok,hb⟩ := choose_marks (h := 30) F h
  have budget := small_budget (.inr rfl) ha (by omega) ok
  rw [hf,hb] at budget
  norm_num [show Nat.choose 7 3 = 35 by decide] at budget
  obtain ⟨hi,eq,lo⟩ := flows (.inr rfl) ha ok
  rw [hb] at eq
  obtain ⟨⟨r,j⟩,hx,hp⟩ := thirty (cells 8) (pop B lab) (flow B lab) (nc B)
    (totalBill F B lab) eq (by omega) hi (fun x hx => (lo x hx).2)
  have hr : r = 3 ∨ r = 4 := by
    obtain ⟨_,a,b⟩ := mem_filter.mp (mem_product.mp hx).1
    change r ≤ 8-1-r+1 at a
    change 8-1-r ≤ r+1 at b
    omega
  exact ⟨B,lab,j,r,ok,hb,hr,Triples.concentrate8 F B lab j r ha (by omega) ok hr hp⟩

theorem upper8 (F : Finset (Finset (Fin 8)))
    (ha : IsAntichain (· ⊆ ·) (F : Set (Finset (Fin 8)))) (hf : F.card = 37) :
    (active F).card ≤ 28 := by
  by_contra! bad
  obtain ⟨B,lab,j,r,ok,hb,hr,hp,_⟩ := eight F ha hf bad
  have h := Triples.concentrate8 F B lab j r ha (by omega) ok hr hp
  have := card_le_card (show marked B lab j r ⊆ B from filter_subset _ _)
  omega
end PrivateTags

namespace Densely
open Finset
variable {n r : ℕ} {V x y : Finset (Fin n)} {K : Finset (Finset (Fin n))}

def dims (m r : ℕ) : Prop :=
  (m = 6 ∧ r = 3) ∨ (m = 7 ∧ r = 3) ∨ (m = 7 ∧ r = 4)

def piece (V : Finset (Fin n)) (r : ℕ) (x : Finset (Fin n)) :=
  if x.card < r then (V.powersetCard r).filter (x ⊆ ·) else x.powersetCard r

lemma tiny (d : dims V.card r) (sx : x ⊆ V) (ne : x.card ≠ r)
    (cap : (piece V r x).card ≤ 5) :
    4 ≤ (piece V r x).card ∧
      ((x.card + 1 = r ∧ (piece V r x).card = V.card + 1 - r) ∨
       (x.card = r+1 ∧ (piece V r x).card = r+1)) := by
  have le := card_le_card sx
  unfold piece at cap ⊢
  split <;> rename_i h
  · rw [if_pos h] at cap; rw [card_filter_powersetCard_subset x V _ sx h.le] at cap ⊢
    rcases d with ⟨e,rfl⟩|⟨e,rfl⟩|⟨e,rfl⟩ <;>
      rw [e] at cap ⊢ <;> interval_cases x.card <;> norm_num [Nat.choose] at *
  · rw [if_neg h] at cap; rw [card_powersetCard] at cap ⊢
    have gt : r+1 ≤ x.card := by omega
    rcases d with ⟨e,rfl⟩|⟨e,rfl⟩|⟨e,rfl⟩ <;>
      rw [e] at le <;> interval_cases x.card <;> norm_num [Nat.choose] at *

lemma one_sub (hx : x.card = r+1) (hy : y.card = r+1) (ne : x ≠ y) :
    (x.powersetCard r ∩ y.powersetCard r).card ≤ 1 := by
  have ci : (x ∩ y).card ≤ r := by
    have := card_lt_card (show x ∩ y ⊂ x from
      ⟨inter_subset_left,fun s => ne (eq_of_subset_of_card_le (s.trans inter_subset_right) (by omega))⟩)
    omega
  have key (t) (ht : t ∈ x.powersetCard r ∩ y.powersetCard r) : t = x ∩ y := by
    obtain ⟨a,b⟩ := mem_inter.mp ht
    exact eq_of_subset_of_card_le (subset_inter (mem_powersetCard.mp a).1
      (mem_powersetCard.mp b).1) (ci.trans (mem_powersetCard.mp a).2.ge)
  exact card_le_one.mpr fun u hu v hv => (key u hu).trans (key v hv).symm

lemma one_super (V : Finset (Fin n)) (hx : x.card+1 = r) (hy : y.card+1 = r) (ne : x ≠ y) :
    (((V.powersetCard r).filter (x ⊆ ·)) ∩ ((V.powersetCard r).filter (y ⊆ ·))).card ≤ 1 := by
  have ci : r ≤ (x ∪ y).card := by
    have := card_lt_card (show x ⊂ x ∪ y from
      ⟨subset_union_left,fun s => ne (eq_of_subset_of_card_le (subset_union_right.trans s)
        (by omega)).symm⟩)
    omega
  have key (t) (ht : t ∈ ((V.powersetCard r).filter (x ⊆ ·)) ∩
      ((V.powersetCard r).filter (y ⊆ ·))) : x ∪ y = t := by
    obtain ⟨⟨a,b⟩,c⟩ := And.imp_left mem_filter.mp (mem_inter.mp ht)
    exact eq_of_subset_of_card_le (union_subset b (mem_filter.mp c).2)
      ((mem_powersetCard.mp a).2.le.trans ci)
  exact card_le_one.mpr fun u hu v hv => (key u hu).symm.trans (key v hv)

lemma two_between (V : Finset (Fin n)) (hx : x.card+1 = r) (hy : y.card = r+1) :
    (((V.powersetCard r).filter (x ⊆ ·)) ∩ y.powersetCard r).card ≤ 2 := by
  by_cases sub : x ⊆ y
  · have incl : ((V.powersetCard r).filter (x ⊆ ·)) ∩ y.powersetCard r ⊆
        (y.powersetCard r).filter (x ⊆ ·) := fun _ h =>
      mem_filter.mpr ⟨(mem_inter.mp h).2,(mem_filter.mp (mem_inter.mp h).1).2⟩
    apply (card_le_card incl).trans
    rw [card_filter_powersetCard_subset _ _ _ sub (by omega),
      show y.card-x.card=2 by omega,show r-x.card=1 by omega]
    decide
  have emp : ((V.powersetCard r).filter (x ⊆ ·)) ∩ y.powersetCard r = ∅ := by
    apply eq_empty_of_forall_notMem
    intro t ht
    obtain ⟨a,b⟩ := mem_inter.mp ht
    exact sub ((mem_filter.mp a).2.trans (mem_powersetCard.mp b).1)
  rw [emp,card_empty]
  omega

theorem uniqueOff (d : dims V.card r) (ck : K.card ≤ 5) (sx : x ⊆ V) (sy : y ⊆ V)
    (nx : x.card ≠ r) (ny : y.card ≠ r)
    (hx : piece V r x ⊆ K) (hy : piece V r y ⊆ K) : x = y := by
  by_contra ne
  obtain ⟨a,ax⟩ := tiny d sx nx ((card_le_card hx).trans ck)
  obtain ⟨b,ay⟩ := tiny d sy ny ((card_le_card hy).trans ck)
  have common : (piece V r x ∩ piece V r y).card ≤ 2 := by
    unfold piece
    rcases ax with ⟨x1,_⟩|⟨x1,_⟩ <;> rcases ay with ⟨y1,_⟩|⟨y1,_⟩
    · rw [if_pos (by omega),if_pos (by omega)]
      exact (one_super V x1 y1 ne).trans (by decide)
    · rw [if_pos (by omega),if_neg (by omega)]
      exact two_between V x1 y1
    · rw [if_neg (by omega),if_pos (by omega),inter_comm]
      exact two_between V y1 x1
    · rw [if_neg (by omega),if_neg (by omega)]
      exact (one_sub x1 y1 ne).trans (by decide)
  have := card_le_card (union_subset hx hy)
  have := card_union_add_card_inter (piece V r x) (piece V r y)
  omega

end Densely

namespace Densely
open Finset PrivateTags
variable {n r : ℕ} {j : Fin n} {F B : Finset (Finset (Fin n))}
  {lab : Finset (Fin n) → Fin n} {M N : Finset (Fin n)}

lemma rebuild (h : M.erase j ⊆ N.erase j) (hj : j ∈ N) : M ⊆ N := by
  intro x hx
  by_cases eq : x = j
  · exact eq.symm ▸ hj
  exact (mem_erase.mp (h (mem_erase.mpr ⟨eq,hx⟩))).2

lemma omit_sub (h : M.erase j ⊆ N.erase j) (hj : j ∉ M) : M ⊆ N := by
  rw [erase_eq_of_notMem hj] at h
  exact h.trans (erase_subset _ _)

lemma inj_omit (ha : IsAntichain (· ⊆ ·) (F : Set (Finset (Fin n)))) (j : Fin n) :
    Set.InjOn (fun M : Finset (Fin n) => M.erase j) (F : Set (Finset (Fin n))) := by
  intro M hm N hn e
  by_cases hj : j ∈ N
  · exact ha.eq hm hn (rebuild e.le hj)
  exact (ha.eq hn hm (omit_sub e.ge hj)).symm

def rest (j : Fin n) := univ.erase j

lemma inside (j : Fin n) (M : Finset (Fin n)) : M.erase j ⊆ rest j :=
  fun _ h => mem_erase.mpr ⟨(mem_erase.mp h).1,mem_univ _⟩

lemma apart (ok : labelsOk F B lab) (hN : N ∈ B) (hn : lab N = j)
    (hM : M ∈ F) (L : Finset (Fin n)) (lm : L ⊆ M)
    (only : ∀ w ∈ F, L ⊆ w → w = M)
    (full : L = M ∨ (M ∈ B ∧ L = M.erase (lab M)))
    (comp : N.erase j ⊆ L.erase j ∨ L.erase j ⊆ N.erase j) :
    N.erase j = L.erase j := by
  obtain ⟨i,priv⟩ := ok.2 N hN
  rw [hn] at i priv
  have eq : M = N := by
    rcases comp with s|s
    · exact priv M hM (s.trans ((erase_subset _ _).trans lm))
    · exact (only N (ok.1 hN) (rebuild s i)).symm
  subst M
  rcases full with h|⟨_,h⟩
  · rw [h]
  rw [h,hn,erase_idem]

def avoids (j : Fin n) (r : ℕ) (B : Finset (Finset (Fin n)))
    (lab : Finset (Fin n) → Fin n) :=
  (rest j).powersetCard r \ (marked B lab j r).image (fun M => M.erase j)

lemma missed (ok : labelsOk F B lab)
    (hM : M ∈ F) (L : Finset (Fin n)) (lm : L ⊆ M)
    (only : ∀ w ∈ F, L ⊆ w → w = M)
    (full : L = M ∨ (M ∈ B ∧ L = M.erase (lab M)))
    (ne : (L.erase j).card ≠ r) :
    piece (rest j) r (L.erase j) ⊆ avoids j r B lab := by
  intro a ha
  have facts : a ∈ (rest j).powersetCard r ∧ (a ⊆ L.erase j ∨ L.erase j ⊆ a) := by
    unfold piece at ha
    split at ha
    · exact ⟨(mem_filter.mp ha).1,.inr (mem_filter.mp ha).2⟩
    obtain ⟨s,c⟩ := mem_powersetCard.mp ha
    exact ⟨mem_powersetCard.mpr ⟨s.trans (inside ..),c⟩,.inl s⟩
  refine mem_sdiff.mpr ⟨facts.1,?_⟩
  rintro h
  obtain ⟨N,hN,rfl⟩ := mem_image.mp h
  obtain ⟨b,e,_⟩ := mem_filter.mp hN
  have eq := apart ok b e hM L lm only full facts.2
  exact ne ((congrArg card eq.symm).trans (mem_powersetCard.mp facts.1).2)

lemma piece_info {x y : Finset (Fin n)} (hx : x ⊆ rest j) (h : y ∈ piece (rest j) r x) :
    y ∈ (rest j).powersetCard r ∧ (y ⊆ x ∨ x ⊆ y) := by
  unfold piece at h
  split at h
  · exact ⟨(mem_filter.mp h).1,.inr (mem_filter.mp h).2⟩
  obtain ⟨s,c⟩ := mem_powersetCard.mp h
  exact ⟨mem_powersetCard.mpr ⟨s.trans hx,c⟩,.inl s⟩

lemma unique_label (ha : IsAntichain (· ⊆ ·) (F : Set (Finset (Fin n))))
    (ok : labelsOk F B lab) (hm : M ∈ B) (hn : N ∈ F)
    (e : N.erase j = (M.erase (lab M)).erase j) : lab M = j := by
  have eq : N = M := by
    by_cases h : j ∈ M
    · apply ha.eq hn (ok.1 hm)
      apply rebuild (j:=j) _ h
      rw [e]
      exact erase_subset_erase _ (erase_subset _ _)
    · exact (ok.2 M hm).2 N hn (omit_sub e.ge (fun a => h (mem_erase.mp a).2))
  subst N
  by_contra ne
  have h := mem_erase.mpr ⟨ne,(ok.2 M hm).1⟩
  rw [e] at h
  exact notMem_erase _ _ (mem_erase.mp h).2

set_option maxHeartbeats 900000 in
theorem picture (ha : IsAntichain (· ⊆ ·) (F : Set (Finset (Fin n))))
    (ok : labelsOk F B lab) (j : Fin n) (r : ℕ) (d : dims (rest j).card r)
    (hf : F.card = ((rest j).powersetCard r).card + 1)
    (big : ((rest j).powersetCard r).card ≤ (marked B lab j r).card + 5) :
    ∃ y, y ⊆ rest j ∧ y.card ≠ r ∧ (piece (rest j) r y).card ≤ 5 ∧
      F.image (fun M => M.erase j) = insert y ((rest j).powersetCard r) ∧
      ∀ M ∈ B, lab M = j ∧ (M.erase j).card = r := by
  let X := (rest j).powersetCard r
  let K := avoids j r B lab
  let R := F.image (fun M => M.erase j)
  have ck : K.card ≤ 5 := by
    have sub : (marked B lab j r).image (fun M => M.erase j) ⊆ X := by
      intro t ht
      obtain ⟨M,h,rfl⟩ := mem_image.mp ht
      obtain ⟨_,hj,c⟩ := mem_filter.mp (marked_sub ok h)
      exact mem_powersetCard.mpr ⟨inside ..,by rw [card_erase_of_mem hj,c];omega⟩
    unfold K avoids
    rw [card_sdiff_of_subset sub,card_image_of_injOn ((inj_omit ha j).mono
      (show (marked B lab j r : Set (Finset (Fin n))) ⊆ F from
        fun _ hm => ok.1 (mem_filter.mp hm).1))]
    change X.card ≤ (marked B lab j r).card + 5 at big; change X.card - _ ≤ 5; omega
  have cr : R.card = X.card + 1 := (card_image_of_injOn (inj_omit ha j)).trans hf
  have fail : ¬ R ⊆ X := fun h => by have := card_le_card h; omega
  obtain ⟨y,hy,ny⟩ := not_subset.mp fail
  have miss (x) (h : x ∈ R) (out : x ∉ X) :
      x ⊆ rest j ∧ x.card ≠ r ∧ piece (rest j) r x ⊆ K := by
    obtain ⟨M,hm,rfl⟩ := mem_image.mp h
    have ne : (M.erase j).card ≠ r := fun e => out (mem_powersetCard.mpr ⟨inside ..,e⟩)
    exact ⟨inside ..,ne,missed ok hm M Subset.rfl
      (fun w hw le => (ha.eq hm hw le).symm) (.inl rfl) ne⟩
  obtain ⟨sy,cy,py⟩ := miss y hy ny
  have all (x) (sx : x ⊆ rest j) (nx : x.card ≠ r → piece (rest j) r x ⊆ K) :
      x ∈ insert y X := by
    by_cases h : x.card = r
    · exact mem_insert_of_mem (mem_powersetCard.mpr ⟨sx,h⟩)
    exact mem_insert.mpr (.inl (uniqueOff d ck sx sy h cy (nx h) py))
  have eq : R = insert y X := by
    refine eq_of_subset_of_card_le ?_ (by rw [card_insert_of_notMem ny,cr])
    intro x hx
    by_cases h : x ∈ X
    · exact mem_insert_of_mem h
    exact all x (miss x hx h).1 (fun _ => (miss x hx h).2.2)
  have height := (card_le_card py).trans ck
  refine ⟨y,sy,cy,height,eq,?_⟩
  intro M hm
  have pr := (ok.2 M hm).2
  have full : (M.erase (lab M)).erase j ∈ R := by
    rw [eq]
    exact all _ (inside ..) (missed ok (ok.1 hm) _ (erase_subset _ _) pr (.inr ⟨hm,rfl⟩))
  obtain ⟨N,hn,e⟩ := mem_image.mp full
  have mj := unique_label ha ok hm hn e
  refine ⟨mj,?_⟩
  have w : M.erase j ∈ insert y X := eq ▸ (show M.erase j ∈ R from mem_image_of_mem _ (ok.1 hm))
  rcases mem_insert.mp w with my|mx
  · obtain ⟨t,ht⟩ := card_pos.mp (show 0 < (piece (rest j) r y).card by
      have := (tiny d sy cy height).1;omega)
    obtain ⟨tx,cp⟩ := piece_info sy ht
    have tr : t ∈ R := by rw [eq]; exact mem_insert_of_mem tx
    obtain ⟨P,hp,rfl⟩ := mem_image.mp tr
    have eq' := apart ok hm mj hp P Subset.rfl (fun w hw h => (ha.eq hp hw h).symm)
      (.inl rfl) (by rw [my]; exact cp.symm)
    rw [my] at eq'
    exact (congrArg card (my.trans eq')).trans (mem_powersetCard.mp tx).2
  · exact (mem_powersetCard.mp mx).2

end Densely

namespace Densely
open Finset PrivateTags
variable {n r : ℕ} {j : Fin n} {F B : Finset (Finset (Fin n))}
  {lab : Finset (Fin n) → Fin n} {V A y : Finset (Fin n)} {Z : Finset (Finset (Fin n))}

lemma avoiding (d : dims V.card r) (sub : y ⊆ V) (pos : 0 < y.card) :
    ∃ A ⊆ V, A.card = r+2 ∧ ¬ y ⊆ A := by
  obtain ⟨i,hi⟩ := card_pos.mp pos
  have fit : r+2 ≤ (V.erase i).card := by
    rw [card_erase_of_mem (sub hi)]
    unfold dims at d
    omega
  obtain ⟨A,s,c⟩ := exists_subset_card_eq fit
  exact ⟨A,s.trans (erase_subset _ _),c,fun h => notMem_erase _ _ (s (h hi))⟩

lemma avoidingZ (d : dims V.card r) (sub : Z ⊆ V.powersetCard r) (cz : Z.card ≤ 1) :
    ∃ A ⊆ V, A.card = r+2 ∧ ∀ x ∈ Z, ¬ x ⊆ A := by
  by_cases h : Z.Nonempty
  · obtain ⟨z,hz⟩ := h
    obtain ⟨sz,c⟩ := mem_powersetCard.mp (sub hz)
    obtain ⟨A,s,ca,b⟩ := avoiding d sz (by unfold dims at d; omega)
    exact ⟨A,s,ca,fun x hx => (card_le_one.mp cz x hx z hz).symm ▸ b⟩
  obtain ⟨A,s,c⟩ := exists_subset_card_eq (show r+2 ≤ V.card by unfold dims at d;omega)
  exact ⟨A,s,c,fun x hx => (h ⟨x,hx⟩).elim⟩

lemma chooseI (d : dims V.card r) (ca : A.card = r+2)
    (sub : Z ⊆ V.powersetCard r) (cz : Z.card ≤ 1)
    (good : ∀ x ∈ Z, x ⊆ A → r = 4) :
    ∃ I ⊆ A, I.card = 4 ∧ ∀ i ∈ I, ∀ x ∈ Z, ¬ x ⊆ A.erase i := by
  by_cases h : ∃ x ∈ Z, x ⊆ A
  · obtain ⟨x,hx,s⟩ := h
    refine ⟨x,s,(mem_powersetCard.mp (sub hx)).2.trans (good _ hx s),?_⟩
    intro i hi y hy k
    rw [card_le_one.mp cz y hy x hx] at k
    exact notMem_erase _ _ (k hi)
  obtain ⟨I,s,c⟩ := exists_subset_card_eq (show 4 ≤ A.card by unfold dims at d;omega)
  exact ⟨I,s,c,fun i _ x hx k => h ⟨x,hx,k.trans (erase_subset _ _)⟩⟩

set_option maxHeartbeats 800000 in
theorem lifted (ha : IsAntichain (· ⊆ ·) (F : Set (Finset (Fin n))))
    (ok : labelsOk F B lab) (j : Fin n) (r : ℕ) (d : dims (rest j).card r)
    (hf : F.card = ((rest j).powersetCard r).card + 1)
    (big : ((rest j).powersetCard r).card ≤ (marked B lab j r).card + 5)
    (hb : B.card + (rest j).card = ((rest j).powersetCard r).card + 2) :
    (∀ M ∈ F, (M.erase j).card ≤ r+1) ∧
    ∃ A ⊆ rest j, A.card = r+2 ∧ ∃ I ⊆ A, I.card = 4 ∧
      ∀ i ∈ I, ∀ x ∈ (A.erase i).powersetCard r, insert j x ∈ F := by
  obtain ⟨y,sy,cy,cap,eq,all⟩ := picture ha ok j r d hf big
  let V := rest j
  let X := V.powersetCard r
  let K := avoids j r B lab
  let P := piece V r y
  let Z := K \ P
  have desc : 4 ≤ P.card ∧ ((y.card+1 = r ∧ P.card = V.card+1-r) ∨
      (y.card = r+1 ∧ P.card = r+1)) := tiny d sy cy cap
  have source : y ∈ F.image (fun M => M.erase j) := by rw [eq]; exact mem_insert_self _ _
  obtain ⟨Y,hY,ey⟩ := mem_image.mp source
  have pk : P ⊆ K := by
    unfold P
    rw [← ey]
    exact missed ok hY Y Subset.rfl (fun N hn s => (ha.eq hY hn s).symm) (.inl rfl)
      (by rw [ey]; exact cy)
  have kx : K ⊆ X := sdiff_subset
  have zx : Z ⊆ X := sdiff_subset.trans kx
  have ck : K.card + 2 = V.card := by
    have mk : marked B lab j r = B := by
      apply filter_true_of_mem
      intro M hm
      obtain ⟨mj,cm⟩ := all M hm
      have jM := (ok.2 M hm).1
      rw [mj] at jM
      rw [card_erase_of_mem jM] at cm
      have := card_pos.mpr (show M.Nonempty from ⟨_,jM⟩)
      exact ⟨mj,by omega⟩
    have s : B.image (fun M => M.erase j) ⊆ (rest j).powersetCard r := by
      intro x hx
      obtain ⟨M,hm,rfl⟩ := mem_image.mp hx
      exact mem_powersetCard.mpr ⟨inside ..,(all M hm).2⟩
    unfold K avoids V
    rw [mk,card_sdiff_of_subset s,card_image_of_injOn ((inj_omit ha j).mono
      (show (B : Set (Finset (Fin n))) ⊆ F from fun _ h => ok.1 h))]
    unfold dims at d
    omega
  have cz : Z.card ≤ 1 := by
    unfold Z
    rw [card_sdiff_of_subset pk]
    change dims V.card r at d
    unfold dims at d
    omega
  have raise (x) (hx : x ∈ X) (fail : insert j x ∉ F) : x ∈ K := by
    refine mem_sdiff.mpr ⟨hx,?_⟩
    intro h
    obtain ⟨M,hm,rfl⟩ := mem_image.mp h
    have b := (mem_filter.mp hm).1
    have jm := (ok.2 M b).1
    rw [(all M b).1] at jm
    rw [insert_erase jm] at fail
    exact fail (ok.1 b)
  have upper (x) (hx : x ∈ X) (s : x ⊆ y) : insert j x ∈ F := by
    have h : x ∈ F.image (fun M => M.erase j) := by rw [eq]; exact mem_insert_of_mem hx
    obtain ⟨M,hm,rfl⟩ := mem_image.mp h
    by_cases jm : j ∈ M
    · rw [insert_erase jm]; exact hm
    rw [← ey] at s
    have same := ha.eq hm hY (omit_sub s jm)
    exact (cy (by rw [← ey,← same];exact (mem_powersetCard.mp hx).2)).elim
  constructor
  · intro M hm
    have h : M.erase j ∈ insert y X := by rw [← show F.image (fun M => M.erase j) = insert y X from eq]; exact mem_image_of_mem _ hm
    rcases mem_insert.mp h with e|e
    · rw [e];omega
    have := (mem_powersetCard.mp e).2;omega
  have takeA : ∃ A ⊆ V, A.card = r+2 ∧
      (∀ x ∈ Z, x ⊆ A → r = 4) ∧ (∀ x ∈ P, x ⊆ A → insert j x ∈ F) := by
    change dims V.card r at d
    rcases desc.2 with ⟨lo,cp⟩|⟨hi,cp⟩
    · obtain ⟨A,s,c,no⟩ := avoiding d sy (by unfold dims at d;omega)
      refine ⟨A,s,c,?_,?_⟩
      · intro x hx _
        have pos : 0 < Z.card := card_pos.mpr ⟨_,hx⟩
        unfold Z at pos
        rw [card_sdiff_of_subset pk] at pos
        unfold dims at d
        omega
      · intro x hx sx
        unfold P piece at hx
        rw [if_pos (by omega)] at hx
        exact (no ((mem_filter.mp hx).2.trans sx)).elim
    obtain ⟨A,s,c,no⟩ := avoidingZ d zx cz
    refine ⟨A,s,c,fun x hx sx => (no x hx sx).elim,?_⟩
    intro x hx _
    apply upper _ (kx (pk hx))
    unfold P piece at hx
    rw [if_neg (by omega)] at hx
    exact (mem_powersetCard.mp hx).1
  obtain ⟨A,s,c,g,t⟩ := takeA
  obtain ⟨I,si,ci,k⟩ := chooseI d c zx cz g
  refine ⟨A,s,c,I,si,ci,?_⟩
  intro i hi x hx
  obtain ⟨sx,cx⟩ := mem_powersetCard.mp hx
  have xa := sx.trans (erase_subset _ _)
  by_contra fail
  have xk := raise x (mem_powersetCard.mpr ⟨xa.trans s,cx⟩) fail
  exact k i hi x (mem_sdiff.mpr ⟨xk,fun h => fail (t x h xa)⟩) sx

end Densely

namespace Densely
open Finset PrivateTags

-- Credit: @PythonProgrammer77, trim and cofacets from the reduction below.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/406480
/-- Private deletions persist in subfamilies containing the marked word. -/
lemma trim {n W m : ℕ} (F : Finset (Finset (Fin n)))
    (big : W + 2 ≤ F.card)
    (many : W - m < (F.filter fun M => ∃ i ∈ M, ∀ N ∈ F, M.erase i ⊆ N → N = M).card) :
    ∃ G ⊆ F, G.card = W + 2 ∧
      W - m < (G.filter fun M => ∃ i ∈ M, ∀ N ∈ G, M.erase i ⊆ N → N = M).card := by
  obtain ⟨J,sub,num⟩ := exists_subset_card_eq (Nat.succ_le_of_lt many)
  obtain ⟨G,jg,gf,cg⟩ :=
    exists_subsuperset_card_eq (sub.trans (filter_subset _ _)) (by omega) big
  refine ⟨G,gf,cg,lt_of_lt_of_le (show W-m < J.card by omega) (card_le_card ?_)⟩
  intro M hm
  obtain ⟨_,i,hi,only⟩ := mem_filter.mp (sub hm)
  exact mem_filter.mpr ⟨jg hm,i,hi,fun N hn => only N (gf hn)⟩

lemma cofacets {n w : ℕ} (F : Finset (Finset (Fin n))) (S I : Finset (Fin n))
    (sub : I ⊆ S) (size : I.card = 4) (bound : F.card ≤ w + 2)
    (pairs : ∀ P ∈ I.powersetCard 2, S \ P ∈ F)
    (ext : ∀ i ∈ I, ∀ M ∈ F, ∃ N ∈ F, M ∩ S.erase i ⊆ N ∧ N ⊆ S.erase i) :
    ∃ T : Fin w → Finset (Fin n),
      (∀ M ∈ F, ∀ i ∉ M, ∃ j, M ⊆ T j ∧ i ∉ T j) ∧
      ∀ M ∈ F, ∀ j, ∀ i ∉ M ∩ T j, ∃ N ∈ F, M ∩ T j ⊆ N ∧ i ∉ N := by
  let D := (I.powersetCard 2).image fun P => S \ P
  have df : D ⊆ F := by
    intro M h
    obtain ⟨P,hP,rfl⟩ := mem_image.mp h
    exact pairs P hP
  have cd : D.card = 6 := by
    unfold D
    rw [card_image_of_injOn, card_powersetCard, size]
    · decide
    intro P hp Q hq eq
    exact (Finset.sdiff_sdiff_eq_self ((mem_powersetCard.mp hp).1.trans sub)).symm.trans
      ((congrArg (fun R => S \ R) eq).trans
        (Finset.sdiff_sdiff_eq_self ((mem_powersetCard.mp hq).1.trans sub)))
  let V := (F \ D) ∪ I.image S.erase
  have cv : V.card ≤ w := by
    have cu := card_union_le (F \ D) (I.image S.erase)
    rw [card_sdiff_of_subset df] at cu
    have ci : (I.image S.erase).card ≤ I.card := card_image_le
    have := card_le_card df
    unfold V
    omega
  let T (j : Fin w) : Finset (Fin n) :=
    if h : j.val < V.card then (V.equivFin.symm ⟨j.val,h⟩).val else univ
  have listed (A) (ha : A ∈ V) : ∃ j, T j = A := by
    let a : V := ⟨A,ha⟩
    let k := V.equivFin a
    refine ⟨⟨k.val,lt_of_lt_of_le k.isLt cv⟩,?_⟩
    change (if h : k.val < V.card then (V.equivFin.symm ⟨k.val,h⟩).val else univ) = A
    rw [dif_pos k.isLt]
    exact congrArg Subtype.val (V.equivFin.symm_apply_apply a)
  have valid (j) (M) (hm : M ∈ F) : ∃ N ∈ F, M ∩ T j ⊆ N ∧ N ⊆ T j := by
    unfold T
    split
    · rename_i h
      rcases mem_union.mp (V.equivFin.symm ⟨j.val,h⟩).property with hF|hI
      · exact ⟨_,(mem_sdiff.mp hF).1,inter_subset_right,Subset.rfl⟩
      obtain ⟨i,hi,e⟩ := mem_image.mp hI
      rw [← e]
      exact ext i hi M hm
    exact ⟨M,hm,inter_subset_left,subset_univ _⟩
  refine ⟨T,?_,?_⟩
  · intro M hm i hi
    by_cases hd : M ∈ D
    · obtain ⟨P,hP,rfl⟩ := mem_image.mp hd
      have hps := (mem_powersetCard.mp hP).1
      obtain ⟨x,hx,avoid⟩ : ∃ x ∈ P, i ∉ S.erase x := by
        by_cases ins : i ∈ S
        · exact ⟨i,Classical.byContradiction fun h => hi (mem_sdiff.mpr ⟨ins,h⟩),notMem_erase _ _⟩
        obtain ⟨x,hx⟩ := card_pos.mp (show 0 < P.card by rw [(mem_powersetCard.mp hP).2]; decide)
        exact ⟨x,hx,fun h => ins (mem_erase.mp h).2⟩
      obtain ⟨j,hj⟩ := listed _ (mem_union_right _ (mem_image_of_mem S.erase (hps hx)))
      refine ⟨j,?_,by rw [hj]; exact avoid⟩
      rw [hj]
      intro y hy
      exact mem_erase.mpr ⟨fun e => (mem_sdiff.mp hy).2 (e.symm ▸ hx),(mem_sdiff.mp hy).1⟩
    obtain ⟨j,hj⟩ := listed M (mem_union_left _ (mem_sdiff.mpr ⟨hm,hd⟩))
    exact ⟨j,hj.ge,hj.symm ▸ hi⟩
  intro M hm j i hi
  by_cases im : i ∈ M
  · obtain ⟨N,hn,sm,nt⟩ := valid j M hm
    exact ⟨N,hn,sm,fun h => hi (mem_inter.mpr ⟨im,nt h⟩)⟩
  exact ⟨M,hm,inter_subset_left,im⟩

variable {n r w : ℕ} {F B : Finset (Finset (Fin n))}
  {lab : Finset (Fin n) → Fin n} {j : Fin n} {A I : Finset (Fin n)}

def covered (F : Finset (Finset (Fin n))) (w : ℕ) :=
    ∃ T : Fin w → Finset (Fin n),
      (∀ M ∈ F, ∀ i ∉ M, ∃ j, M ⊆ T j ∧ i ∉ T j) ∧
      ∀ M ∈ F, ∀ j, ∀ i ∉ M ∩ T j, ∃ N ∈ F, M ∩ T j ⊆ N ∧ i ∉ N

theorem getCover (cap : ∀ M ∈ F, (M.erase j).card ≤ r+1)
    (s : A ⊆ rest j) (c : A.card = r+2) (si : I ⊆ A) (ci : I.card = 4)
    (up : ∀ i ∈ I, ∀ x ∈ (A.erase i).powersetCard r, insert j x ∈ F)
    (hf : F.card ≤ w+2) : covered F w := by
  have out : j ∉ A := fun h => notMem_erase _ _ (s h)
  apply cofacets F (insert j A) I (si.trans (subset_insert _ _)) ci hf
  · intro P hp
    obtain ⟨pi,cp⟩ := mem_powersetCard.mp hp
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < P.card by omega)
    have jp : j ∉ P := fun h => out (si (pi h))
    have eq : insert j A \ P = insert j (A \ P) := by
      ext x
      simp only [mem_sdiff,mem_insert]
      by_cases e : x = j
      · simp [e,jp]
      simp [e]
    rw [eq]
    apply up i (pi hi)
    refine mem_powersetCard.mpr ⟨?_,?_⟩
    · intro x hx
      exact mem_erase.mpr ⟨fun e => (mem_sdiff.mp hx).2 (e.symm ▸ hi),(mem_sdiff.mp hx).1⟩
    rw [card_sdiff_of_subset (pi.trans si)];omega
  intro i hi M hm
  have ne : j ≠ i := fun e => out (e.symm ▸ si hi)
  have eq : (insert j A).erase i = insert j (A.erase i) := by
    ext x
    simp only [mem_erase,mem_insert]
    by_cases e : x = j
    · simp [e,ne]
    simp [e]
  rw [eq]
  have ca : (A.erase i).card = r+1 := by rw [card_erase_of_mem (si hi)];omega
  by_cases le : A.erase i ⊆ M
  · have t : A.erase i ⊆ M.erase j := fun _ h =>
      mem_erase.mpr ⟨fun e => out (e ▸ (mem_erase.mp h).2),le h⟩
    have eq' := eq_of_subset_of_card_le t ((cap M hm).trans ca.ge)
    refine ⟨M,hm,inter_subset_left,?_⟩
    rw [eq']
    intro x hx
    by_cases e : x = j
    · exact mem_insert.mpr (.inl e)
    exact mem_insert_of_mem (mem_erase.mpr ⟨e,hx⟩)
  obtain ⟨x,hx,nx⟩ := not_subset.mp le
  have ct : ((A.erase i).erase x).card = r := by rw [card_erase_of_mem hx,ca];omega
  refine ⟨_,up i hi _ (mem_powersetCard.mpr ⟨erase_subset _ _,ct⟩),?_,insert_subset_insert j (erase_subset _ _)⟩
  intro z hz
  obtain ⟨zm,zt⟩ := mem_inter.mp hz
  rcases mem_insert.mp zt with e|za
  · exact mem_insert.mpr (.inl e)
  exact mem_insert_of_mem (mem_erase.mpr ⟨fun e => nx (e ▸ zm),za⟩)

lemma rest_size (j : Fin n) : (rest j).card = n-1 := by
  rw [rest,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]

theorem many_cover (ha : IsAntichain (· ⊆ ·) (F : Set (Finset (Fin n))))
    (ok : labelsOk F B lab) (j : Fin n) (r : ℕ) (d : dims (n-1) r)
    (hf : F.card = w+1) (hw : (n-1).choose r = w)
    (big : w ≤ (marked B lab j r).card + 5)
    (hb : B.card + (n-1) = w + 2) : covered F w := by
  have eq : ((rest j).powersetCard r).card = w := by rw [card_powersetCard,rest_size,hw]
  obtain ⟨cap,A,s,c,I,si,ci,up⟩ := lifted ha ok j r (by rw [rest_size];exact d)
    (by rw [eq];exact hf) (by rw [eq];exact big) (by rw [eq,rest_size];exact hb)
  exact getCover cap s c si ci up (by omega)

theorem heavy (m : ℕ) (hm : m = 6 ∨ m = 7) (F : Finset (Finset (Fin (m+1))))
    (ha : IsAntichain (· ⊆ ·) (F : Set (Finset (Fin (m+1)))))
    (hf : F.card = m.choose (m/2)+1) (h : m.choose (m/2)-m+2 ≤ (active F).card) :
    covered F (m.choose (m/2)) := by
  rcases hm with rfl|rfl
  · obtain ⟨B,l,j,ok,b,k⟩ := dense7 F ha hf h
    exact many_cover ha ok j 3 (by unfold dims;omega) hf rfl (by change 20 ≤ _; omega)
      (by change B.card + 6 = 20 + 2;omega)
  obtain ⟨B,l,j,r,ok,b,hr,k⟩ := dense8 F ha hf h
  exact many_cover ha ok j r (by unfold dims;omega) hf (by rcases hr with rfl|rfl <;> decide)
    (by change 35 ≤ _;omega) (by change B.card + 7 = 35 + 2;omega)

end Densely

namespace PrivateTags
open Finset
variable {n : ℕ} {F B : Finset (Finset (Fin n))} {lab : Finset (Fin n) → Fin n}
  {M : Finset (Fin n)}

lemma secondMax (ha : IsAntichain (· ⊆ ·) (F : Set (Finset (Fin n))))
    (hm : M ∈ F \ active F) (i) (hi : i ∈ M) :
    ∃ N ∈ F, M.erase i ⊆ N ∧ i ∉ N ∧ M.card ≤ N.card := by
  obtain ⟨hM,no⟩ := mem_sdiff.mp hm
  have ex : ¬ ∀ N ∈ F, M.erase i ⊆ N → N = M := fun h =>
    no (mem_filter.mpr ⟨hM,i,hi,h⟩)
  push Not at ex
  obtain ⟨N,hn,s,e⟩ := ex
  have k : ¬ N ⊆ M := fun h => e (ha.eq hn hM h)
  have ino : i ∉ N := by
    intro h
    apply e
    apply Eq.symm
    apply ha.eq hM hn
    rw [← insert_erase hi]
    exact insert_subset h s
  have lt := card_lt_card (show M.erase i ⊂ N from ⟨s,fun h => k (h.trans (erase_subset _ _))⟩)
  rw [card_erase_of_mem hi] at lt
  exact ⟨N,hn,s,ino,by omega⟩

lemma witness_count (ha : IsAntichain (· ⊆ ·) (F : Set (Finset (Fin n))))
    (hm : M ∈ F \ active F) (S : Finset (Finset (Fin n)))
    (inside : ∀ i ∈ M, ∀ N ∈ F, M.erase i ⊆ N → i ∉ N → M.card ≤ N.card → N ∈ S) :
    M.card ≤ S.card := by
  classical
  have ex (i : Fin n) : ∃ N ∈ insert ∅ S, i ∈ M → M.erase i ⊆ N ∧ i ∉ N ∧ N ∈ S := by
    by_cases hi : i ∈ M
    · obtain ⟨N,hn,s,k,c⟩ := secondMax ha hm i hi
      have h := inside i hi N hn s k c
      exact ⟨N,mem_insert_of_mem h,fun _ => ⟨s,k,h⟩⟩
    exact ⟨_,mem_insert_self _ _,fun e => (hi e).elim⟩
  let f (i) := Classical.choose (ex i)
  have prop (i) (hi : i ∈ M) : M.erase i ⊆ f i ∧ i ∉ f i ∧ f i ∈ S :=
    (Classical.choose_spec (ex i)).2 hi
  apply card_le_card_of_injOn f (fun i hi => (prop i hi).2.2)
  intro i hi j hj e
  by_contra ne
  exact (prop i hi).2.1 (e.symm ▸ (prop j hj).1 (mem_erase.mpr ⟨ne,hi⟩))

def large (F : Finset (Finset (Fin n))) := F.filter fun M => n-2 ≤ M.card

set_option maxHeartbeats 800000 in
lemma least_charge (hn : n = 7 ∨ n = 8) (a : ℕ) (ha : a < n) :
    (4 : ℚ) + (if n-2 ≤ a then ((n-5 : ℕ) : ℚ) else 0) ≤
      (n : ℚ) * (((n-1).choose ((n-1)/2) : ℚ) * (1 / (n.choose a : ℚ))) ∧
    (n : ℚ) + (if n-2 ≤ a then ((n-5 : ℕ) : ℚ) else 0) ≤
      (n : ℚ) * (((n-1).choose ((n-1)/2) : ℚ) * (1 / ((n-1).choose (a-1) : ℚ))) := by
  rcases hn with rfl|rfl <;> interval_cases a <;> norm_num [Nat.choose]

set_option maxHeartbeats 800000 in
lemma large_cost (hn : n = 7 ∨ n = 8)
    (ha : IsAntichain (· ⊆ ·) (F : Set (Finset (Fin n))))
    (hm : 1 < F.card) (ok : labelsOk F B lab) :
    4 * (F.card - B.card) + n * B.card + (large F).card * (n-5) ≤
      n * (n-1).choose ((n-1)/2) := by
  let extra (M : Finset (Fin n)) := if n-2 ≤ M.card then ((n-5 : ℕ) : ℚ) else 0
  have hp := no_full ha hm
  have cf (M : Finset (Fin n)) (hM : M ∈ F) : M.card < n := by
    simpa only [Fintype.card_fin] using (card_lt_iff_ne_univ M).mpr (fun e => hp (e ▸ hM))
  have low : (∑ M ∈ F \ B, (4 + extra M)) ≤ n * ∑ M ∈ F \ B, charge F M := by
    rw [mul_sum]
    refine sum_le_sum fun M hM => ?_
    rw [charge, max_weight F ha hp M (mem_sdiff.mp hM).1]
    exact (least_charge hn _ (cf M (mem_sdiff.mp hM).1)).1
  have high : (∑ M ∈ B, ((n : ℚ) + extra M)) ≤
      n * ∑ M ∈ B, (charge F M + charge F (M.erase (lab M))) := by
    rw [mul_sum]
    refine sum_le_sum fun M hM => ?_
    obtain ⟨hj,hp'⟩ := ok.2 M hM
    rw [charge, charge, ← mul_add, marked_weight F ha hp M (ok.1 hM) (lab M) hj hp',
        card_erase_of_mem hj]
    exact (least_charge hn _ (cf M (ok.1 hM))).2
  have pay : (∑ M ∈ F \ B, extra M) + (∑ M ∈ B, extra M) =
      ((large F).card : ℚ) * ((n-5 : ℕ) : ℚ) := by
    rw [sum_sdiff ok.1]
    unfold large extra
    rw [← sum_filter,sum_const,nsmul_eq_mul]
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_sdiff_of_subset ok.1] at low
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at high
  have cost := bill_bound (by omega) F B lab
  have nonneg : (0 : ℚ) ≤ totalBill F B lab := by positivity
  have budget := congrArg (fun t : ℚ => (n : ℚ) * t) (decompose ha hm ok)
  exact_mod_cast (by linarith only [low, high, pay, cost, nonneg, budget] :
    4 * ((F.card - B.card : ℕ) : ℚ) + n * (B.card : ℚ) +
      (large F).card * ((n-5 : ℕ) : ℚ) ≤ n * ((n-1).choose ((n-1)/2) : ℚ))

lemma residualSmall (hn : n = 7 ∨ n = 8)
    (ha : IsAntichain (· ⊆ ·) (F : Set (Finset (Fin n))))
    (hf : F.card = (n-1).choose ((n-1)/2) + 1)
    (hb : (active F).card = F.card - (n-1)) (hm : M ∈ F \ active F) :
    M.card ≤ n-3 := by
  have ne : NeZero n := ⟨by omega⟩
  obtain ⟨l,ok⟩ := knownLabels F
  have bound := large_cost hn ha (by rcases hn with rfl|rfl <;> rw [hf] <;> decide) ok
  by_contra! fail
  have ml : M ∈ large F := mem_filter.mpr ⟨(mem_sdiff.mp hm).1,by omega⟩
  have hi : M.card ≤ ((large F).erase M).card := by
    apply witness_count ha hm
    intro i hi N hN _ no big
    exact mem_erase.mpr ⟨fun e => no (e.symm ▸ hi),mem_filter.mpr ⟨hN,by omega⟩⟩
  rw [card_erase_of_mem ml] at hi
  rw [hb,hf] at bound
  rcases hn with rfl|rfl <;> norm_num [Nat.choose] at bound <;> omega
end PrivateTags

namespace PrivateTags
open Finset

lemma biggest {F B : Finset (Finset (Fin 8))} {lab : Finset (Fin 8) → Fin 8}
    (ha : IsAntichain (· ⊆ ·) (F : Set (Finset (Fin 8))))
    (hf : F.card = 36) (ok : labelsOk F B lab) (hb : B.card = 29)
    (odd : oddCost F B = 7) :
    ∃ j r, 25 ≤ (marked B lab j r).card ∧ nc B = 0 := by
  have budget := small_budget (.inr rfl) ha (by omega) ok
  rw [hf,hb,odd] at budget
  norm_num [show Nat.choose 7 3 = 35 by decide] at budget
  obtain ⟨hi,eq,lo⟩ := flows (.inr rfl) ha ok
  rw [hb] at eq
  have each (x) (hx : x ∈ cells 8) : flow B lab x ≤ 4 * totalBill F B lab :=
    (lo x hx).1.trans (Nat.mul_le_mul_left _ (within_budget (mem_product.mp hx).1))
  obtain ⟨x,hx,hp,hz⟩ := dominant (cells 8) (pop B lab) (flow B lab) (nc B)
    (totalBill F B lab) eq (by omega) hi (fun x hx => (lo x hx).2) each
  have cap := each x hx
  have bound : 7 * pop B lab x * (35-pop B lab x) ≤ 35 * flow B lab x := (lo x hx).2
  refine ⟨x.2,x.1,?_⟩
  change 25 ≤ pop B lab x ∧ nc B = 0
  generalize pop B lab x = a at hp hz bound ⊢
  constructor
  · by_contra! h
    interval_cases a <;> omega
  rcases hz with h|h
  · exact h
  rw [h] at bound
  omega

variable {F : Finset (Finset (Fin 8))} {M N : Finset (Fin 8)}

lemma separate (five : ∀ M ∈ F \ active F, M.card = 5)
    (sep : ∀ M ∈ F \ active F, ∀ N ∈ F \ active F, M ≠ N → (M ∩ N).card ≤ 3)
    (hm : M ∈ F \ active F) (i : Fin 8) (hi : i ∈ M) (hn : N ∈ F)
    (s : M.erase i ⊆ N) (no : i ∉ N) : N ∈ active F := by
  by_contra h
  have b := sep M hm N (mem_sdiff.mpr ⟨hn,h⟩) (fun e => no (e ▸ hi))
  have le := card_le_card (subset_inter (erase_subset i M) s)
  rw [card_erase_of_mem hi, five M hm] at le
  omega

set_option maxHeartbeats 800000 in
theorem exceptional (ha : IsAntichain (· ⊆ ·) (F : Set (Finset (Fin 8))))
    (hf : F.card = 36) (hb : (active F).card = 29)
    (five : ∀ M ∈ F \ active F, M.card = 5)
    (sep : ∀ M ∈ F \ active F, ∀ N ∈ F \ active F, M ≠ N → (M ∩ N).card ≤ 3) :
    False := by
  obtain ⟨lab,ok⟩ := knownLabels F
  have count : (F \ active F).card = 7 := by rw [card_sdiff_of_subset ok.1,hf,hb]
  have odd : oddCost F (active F) = 7 := by
    unfold oddCost
    rw [filter_true_of_mem (fun M hm => show M.card ≠ 4 by rw [five M hm];decide)]
    exact count
  obtain ⟨j,r,high,z⟩ := biggest ha hf ok hb odd
  let G := marked (active F) lab j r
  let S := active F \ G
  have small : S.card ≤ 4 := by
    unfold S G
    rw [card_sdiff_of_subset (show marked (active F) lab j r ⊆ active F from filter_subset _ _)]
    omega
  have max5 (N) (hn : N ∈ active F) : N.card ≤ 5 := by
    have hr : N.card - 1 ∈ I 8 := by
      by_contra no
      have pos := card_pos.mpr (show ((active F).filter fun M => M.card-1 ∉ I 8).Nonempty from
        ⟨N,mem_filter.mpr ⟨hn,no⟩⟩)
      unfold nc at z
      omega
    obtain ⟨_,a,b⟩ := mem_filter.mp hr
    omega
  have common (M) (hm : M ∈ F \ active F) : j ∈ M := by
    by_contra jm
    have h : M.card ≤ S.card := by
      apply witness_count ha hm
      intro i hi N hn s no ge
      have an := separate five sep hm i hi hn s no
      refine mem_sdiff.mpr ⟨an,?_⟩
      intro g
      obtain ⟨_,e,_⟩ := mem_filter.mp g
      obtain ⟨jn,priv⟩ := ok.2 N an
      rw [e] at jn priv
      have sub : M.erase i ⊆ N.erase j :=
        fun x hx => mem_erase.mpr ⟨fun eq => jm (eq ▸ (mem_erase.mp hx).2),s hx⟩
      have eq := eq_of_subset_of_card_le sub (by
        rw [card_erase_of_mem hi, card_erase_of_mem jn, five M hm]
        have := max5 N an
        omega)
      have mn := priv M (mem_sdiff.mp hm).1 (eq.ge.trans (erase_subset _ _))
      exact no (mn ▸ hi)
    rw [five M hm] at h
    omega
  have pick (M) : ∃ N : Finset (Fin 8), M ∈ F \ active F →
      N ∈ S ∧ M.erase j ⊆ N ∧ j ∉ N := by
    by_cases hm : M ∈ F \ active F
    · obtain ⟨N,hn,s,no,_⟩ := secondMax ha hm j (common M hm)
      have an := separate five sep hm j (common M hm) hn s no
      exact ⟨N,fun _ => ⟨mem_sdiff.mpr ⟨an,fun g => no (mem_filter.mp (marked_sub ok g)).2.1⟩,s,no⟩⟩
    exact ⟨∅,fun h => (hm h).elim⟩
  let f (M) := Classical.choose (pick M)
  have prop (M) (hm : M ∈ F \ active F) : f M ∈ S ∧ M.erase j ⊆ f M ∧ j ∉ f M :=
    Classical.choose_spec (pick M) hm
  have sub (M) (hm : M ∈ F \ active F) : M ⊆ insert j (f M) := by
    have h := insert_subset_insert j (prop M hm).2.1
    rwa [insert_erase (common M hm)] at h
  have more : (F \ active F).card ≤ S.card := by
    apply card_le_card_of_injOn f (fun M hm => (prop M hm).1)
    intro M hm N hn e
    by_contra ne
    have both := card_le_card (union_subset (sub M hm) (show N ⊆ insert j (f M) by rw [e];exact sub N hn))
    rw [card_insert_of_notMem (prop M hm).2.2] at both
    have size := max5 (f M) (mem_sdiff.mp (prop M hm).1).1
    have eq := card_union_add_card_inter M N
    rw [five M hm,five N hn] at eq
    have := sep M hm N hn ne
    omega
  omega
end PrivateTags

namespace PrivateTags
open Finset
variable {n : ℕ} {F R : Finset (Finset (Fin n))} {M : Finset (Fin n)}

def blocked (M : Finset (Fin n)) :=
  M.powersetCard (n/2) ∪ (M.powersetCard (n-n/2)).image (fun x => xᶜ)

lemma blocked_size (hn : n = 7 ∨ n = 8) (sm : M.card ≤ n-3) :
    (blocked M).card ≤ (if n = 7 then 5 else 10) ∧
    ((blocked M).card ≥ 10 → M.card = 5) := by
  have le : (blocked M).card ≤ M.card.choose (n/2) + M.card.choose (n-n/2) := by
    unfold blocked
    rw [← card_powersetCard, ← card_powersetCard]
    exact (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
  generalize (blocked M).card = t at le ⊢
  rcases hn with rfl|rfl <;> norm_num at sm <;>
    interval_cases M.card <;> norm_num [Nat.choose] at le ⊢ <;> omega

lemma blocked_count (hn : n = 7 ∨ n = 8) (sm : ∀ M ∈ R, M.card ≤ n-3) :
    (R.biUnion blocked).card ≤ R.card * (if n = 7 then 5 else 10) := by
  apply card_biUnion_le.trans
  have h := sum_le_sum fun M hM => (blocked_size hn (sm M hM)).1
  rw [sum_const,smul_eq_mul] at h
  exact h

lemma tight {R : Finset (Finset (Fin 8))} (sm : ∀ M ∈ R, M.card ≤ 8-3)
    (size : R.card = 7) (low : 70 ≤ (R.biUnion blocked).card) (M) (hm : M ∈ R) :
    M.card = 5 ∧ ∀ N ∈ R, M ≠ N → (M ∩ N).card ≤ 3 := by
  let D := (R.erase M).biUnion blocked
  have cap : D.card ≤ 60 := by
    have h := blocked_count (.inr rfl) (R:=R.erase M) (fun x hx => sm _ (mem_of_mem_erase hx))
    rw [card_erase_of_mem hm,size] at h
    exact h
  have e : R.biUnion blocked = blocked M ∪ D := by
    unfold D
    rw [← biUnion_insert, insert_erase hm]
  have h := card_union_add_card_inter (blocked M) D
  rw [← e] at h
  obtain ⟨c1,c2⟩ := blocked_size (.inr rfl) (sm M hm)
  change (blocked M).card ≤ 10 at c1
  refine ⟨c2 (by omega),?_⟩
  intro N hn ne
  by_contra! big
  obtain ⟨t,s,c⟩ := exists_subset_card_eq (show 4 ≤ (M ∩ N).card by omega)
  have tb : t ∈ blocked M := mem_union_left _ (mem_powersetCard.mpr ⟨s.trans inter_subset_left,c⟩)
  have td : t ∈ D := mem_biUnion.mpr ⟨N,mem_erase.mpr ⟨ne.symm,hn⟩,
    mem_union_left _ (mem_powersetCard.mpr ⟨s.trans inter_subset_right,c⟩)⟩
  have pos := card_pos.mpr (show (blocked M ∩ D).Nonempty from ⟨t,mem_inter.mpr ⟨tb,td⟩⟩)
  omega

theorem color (hn : n = 7 ∨ n = 8)
    (ha : IsAntichain (· ⊆ ·) (F : Set (Finset (Fin n))))
    (hf : F.card = (n-1).choose ((n-1)/2) + 1)
    (hb : (active F).card = F.card - (n-1)) :
    ∃ X : Finset (Fin n), X.Nonempty ∧ Xᶜ.Nonempty ∧
      ∀ M ∈ F \ active F, (X \ M).Nonempty ∧ (Xᶜ \ M).Nonempty := by
  let R := F \ active F
  let L := (univ : Finset (Fin n)).powersetCard (n/2)
  have size : R.card = n-1 := by
    unfold R
    rw [card_sdiff_of_subset (show active F ⊆ F from filter_subset _ _),hb,hf]
    rcases hn with rfl|rfl <;> decide
  have sm : ∀ M ∈ R, M.card ≤ n-3 := fun _ hm => residualSmall hn ha hf hb hm
  have fail : ¬ L ⊆ R.biUnion blocked := by
    intro sub
    have h := card_le_card sub
    unfold L at h
    rw [card_powersetCard,card_univ,Fintype.card_fin] at h
    rcases hn with rfl|rfl
    · have c := blocked_count (.inl rfl) sm
      rw [size] at c
      exact (show ¬ Nat.choose 7 (7/2) ≤ (7-1) * (if 7 = 7 then 5 else 10) by decide) (h.trans c)
    have info := tight sm size h
    exact exceptional ha hf (by rw [hb,hf];decide) (fun M hM => (info M hM).1)
      (fun M hM => (info M hM).2)
  obtain ⟨X,hx,no⟩ := not_subset.mp fail
  have cx := (mem_powersetCard.mp hx).2
  have cy : Xᶜ.card = n-n/2 := by rw [card_compl,Fintype.card_fin,cx]
  refine ⟨X,card_pos.mp (by omega),card_pos.mp (by omega),?_⟩
  intro M hm
  have h : M ∈ R := hm
  constructor
  · apply sdiff_nonempty.mpr
    intro sub
    exact no (mem_biUnion.mpr ⟨M,h,mem_union_left _ (mem_powersetCard.mpr ⟨sub,cx⟩)⟩)
  apply sdiff_nonempty.mpr
  intro sub
  exact no (mem_biUnion.mpr ⟨M,h,mem_union_right _ (mem_image.mpr
    ⟨Xᶜ,mem_powersetCard.mpr ⟨sub,cy⟩,compl_compl _⟩)⟩)

end PrivateTags

section
-- Credit: @PythonProgrammer77
-- Source: R. Amzi Jeffs, arXiv:2111.01010v2, closed case of Conjecture 6.2.
-- The general score construction adapts the proof of freeExtension from
-- https://github.com/lefttosolve2/open-math-agents/pull/401068.

open OMA.S_neural_code_max_closed_dimension_grows
open OMA.R_neural_code_max_closed_dimension_grows_R1_H1_R2
open Set Module
open scoped Classical

namespace Curve

variable {n k r d : ℕ} {C B : Set (Finset (Fin n))}

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Common linear scores whose maximizing letters at each new point
are exactly the members of the corresponding word. -/
def exposed (C B : Set (Finset (Fin n))) (r : ℕ) :=
  ∃ (P : Fin n → E r →ₗ[ℝ] ℝ) (q : Finset (Fin n) → E r),
    ∀ a ∈ C, a ∉ B → ∀ i ∈ a, ∀ j,
      P j (q a) ≤ P i (q a) ∧ (P j (q a) = P i (q a) → j ∈ a)

/-- Any family of exposing scores in r variables suffices for attachment. -/
theorem extend (he : ∅ ∈ B) (nf : Finset.univ ∉ C) (sub : B ⊆ C)
    (h : RealizableIn B d) (free : ∀ a ∈ C, a ∉ B → ∀ b ⊆ a, b ∈ C)
    (scores : exposed C B r) : RealizableIn C (d+r) := by
  obtain ⟨P,p,hp⟩ := scores
  obtain ⟨U,hu,geo⟩ := compactModel he h
  let G := E r
  let X := E d × G
  let L (i : Fin n) := (P i).comp (LinearMap.snd ℝ (E d) G)
  let q (s : Finset (Fin n)) : X := (0,p s)
  have score (s) (hs : s ∈ C) (hb : s ∉ B) (i) (hi : i ∈ s) (j) :
      L j (q s) ≤ L i (q s) ∧ (L j (q s) = L i (q s) → j ∈ s) := hp s hs hb i hi j
  let A (i) := U i ×ˢ ({0} : Set G)
  let R (i : Fin n) := q '' {s | s ∈ C ∧ s ∉ B ∧ i ∈ s}
  let V (i) := convexHull ℝ (A i ∪ R i)
  have cv (i) : Convex ℝ (A i) := (geo i).2.prod (convex_singleton _)
  have cc (i) : IsClosed (V i) :=
    (compactPlus ((geo i).1.prod isCompact_singleton) (cv i)
      (Set.Finite.image q (Set.toFinite _))).isClosed
  have height (i z) (hz : z ∈ A i) (j) : L j z = 0 := by
    change P j z.2 = 0
    rw [show z.2 = 0 from hz.2,map_zero]
  have control (i) (a : Finset (Fin n)) (bad : a ∉ C) :
      V i ⊆ {z | (∀ j, L j z ≤ L i z) ∧ ((∀ j ∈ a, L j z = L i z) → z ∈ A i)} := by
    apply convexHull_min
    · rintro z (hz|⟨s,⟨sc,sb,si⟩,rfl⟩)
      · exact ⟨fun j => le_of_eq ((height i z hz j).trans (height i z hz i).symm),fun _ => hz⟩
      · refine ⟨fun j => (score s sc sb i si j).1,fun ties => ?_⟩
        exact False.elim (bad (free s sc sb a (fun j hj => (score s sc sb i si j).2 (ties j hj))))
    · apply convex_iff_forall_pos.mpr
      rintro x ⟨tx,ax⟩ y ⟨ty,ay⟩ u w up wp sum
      have val (j) : L j (u • x + w • y) = u * L j x + w * L j y := by
        rw [map_add,map_smul,map_smul]; rfl
      refine ⟨fun j => ?_,fun ties => ?_⟩
      · rw [val,val]
        exact add_le_add (mul_le_mul_of_nonneg_left (tx j) up.le)
          (mul_le_mul_of_nonneg_left (ty j) wp.le)
      · apply cv i (ax ?_) (ay ?_) up.le wp.le sum
        · intro j hj
          have e := ties j hj
          rw [val,val] at e
          exact le_antisymm (tx j) (le_of_not_gt fun lt =>
            (add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left lt up)
              (mul_le_mul_of_nonneg_left (ty j) wp.le)).ne e)
        · intro j hj
          have e := ties j hj
          rw [val,val] at e
          exact le_antisymm (ty j) (le_of_not_gt fun lt =>
            (add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (tx j) up.le)
              (mul_lt_mul_of_pos_left lt wp)).ne e)
  have old (x : E d) (i) : (x,(0 : G)) ∈ V i ↔ x ∈ U i := by
    constructor
    · intro hx
      have ties (j) (_ : j ∈ (Finset.univ : Finset (Fin n))) :
          L j (x,0) = L i (x,0) := by change P j 0 = P i 0; simp
      exact ((control i _ nf hx).2 ties).1
    · exact fun hx => subset_convexHull ℝ _ (Or.inl ⟨hx,rfl⟩)
  let e : EuclideanSpace ℝ (Fin (d+r)) ≃ₗ[ℝ] X :=
    LinearEquiv.ofFinrankEq _ _ (by simp [X,G,E,finrank_prod])
  refine ⟨fun i => e ⁻¹' V i,?_,fun i =>
    ⟨(cc i).preimage e.toLinearMap.continuous_of_finiteDimensional,
      (convex_convexHull ℝ _).linear_preimage e.toLinearMap⟩⟩
  intro a
  constructor
  · intro ha
    by_cases hb : a ∈ B
    · obtain ⟨x,hx⟩ := (hu a).mp hb
      exact ⟨e.symm (x,0),fun i => by rw [mem_preimage,e.apply_symm_apply,old,hx]⟩
    obtain ⟨j,hj⟩ := Finset.nonempty_iff_ne_empty.mpr
      (show a ≠ ∅ from fun eq => hb (eq ▸ he))
    refine ⟨e.symm (q a),fun i => ?_⟩
    rw [mem_preimage,e.apply_symm_apply]
    constructor
    · intro hi
      have le := (control i _ nf hi).1 j
      exact (score a ha hb j hj i).2 (le_antisymm (score a ha hb j hj i).1 le)
    · exact fun hi => subset_convexHull ℝ _ (Or.inr ⟨a,⟨ha,hb,hi⟩,rfl⟩)
  · rintro ⟨x,hx⟩
    let z := e x
    change ∀ i, z ∈ V i ↔ i ∈ a at hx
    by_contra bad
    obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr
      (show a ≠ ∅ from fun eq => bad (eq ▸ sub he))
    have ties (j) (hj : j ∈ a) : L j z = L i z :=
      le_antisymm ((control i a bad ((hx i).mpr hi)).1 j)
        ((control j a bad ((hx j).mpr hj)).1 i)
    have z0 : z.2 = 0 := ((control i a bad ((hx i).mpr hi)).2 ties).2
    have eq : (z.1,(0 : G)) = z := Prod.ext rfl z0.symm
    exact bad (sub ((hu a).mpr ⟨z.1,fun j => by rw [← old,eq,hx]⟩))

end Curve
end

-- Credit: @PythonProgrammer77
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/401068
-- Opposite blocks of scores save a coordinate when all words added
-- omit a letter in each block.

namespace Curve
open Finset Module
variable {n : ℕ}

def groupTotal (X : Finset (Fin n)) : (Fin n → ℝ) →ₗ[ℝ] ℝ where
  toFun v := ∑ i ∈ X, v i
  map_add' := by intros; simp [sum_add_distrib]
  map_smul' := by intros; simp [mul_sum]

def panel (X : Finset (Fin n)) := (groupTotal X).prod (groupTotal Xᶜ)

theorem panel_onto (X : Finset (Fin n)) (h : X.Nonempty) (k : Xᶜ.Nonempty) :
    Function.Surjective (panel X) := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨j,hj⟩ := k
  intro p
  refine ⟨fun b => (if i = b then p.1 else 0) + (if j = b then p.2 else 0),?_⟩
  apply Prod.ext <;> simp [panel,groupTotal,sum_add_distrib,hi,mem_compl.mp hj]

theorem panel_rank (X : Finset (Fin n)) (h : X.Nonempty) (k : Xᶜ.Nonempty) :
    finrank ℝ (LinearMap.ker (panel X)) = n - 2 := by
  have e := (panel X).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (panel_onto X h k)] at e
  simp [finrank_prod] at e
  omega

noncomputable def scorePart (X a : Finset (Fin n)) (i : Fin n) : ℝ :=
  1 - if i ∈ a then 0 else (X.card : ℝ) / ((X \ a).card : ℝ)

theorem sum_part (X a : Finset (Fin n)) (h : (X \ a).Nonempty) :
    ∑ i ∈ X, scorePart X a i = 0 := by
  have p : (0 : ℝ) < (X \ a).card := Nat.cast_pos.mpr (card_pos.mpr h)
  unfold scorePart
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one]
  have ee : X.filter (fun i => i ∉ a) = X \ a := by ext; simp
  have e (i : Fin n) (c : ℝ) : (if i ∈ a then 0 else c) = if i ∉ a then c else 0 := by simp
  simp_rw [e]
  rw [← sum_filter,ee,sum_const,nsmul_eq_mul]
  field_simp
  ring

noncomputable def scores (X a : Finset (Fin n)) (i : Fin n) :=
  if i ∈ X then scorePart X a i else scorePart Xᶜ a i

theorem in_panel (X a : Finset (Fin n)) (h : (X \ a).Nonempty) (k : (Xᶜ \ a).Nonempty) :
    scores X a ∈ LinearMap.ker (panel X) := by
  apply LinearMap.mem_ker.mpr
  apply Prod.ext
  · change (∑ i ∈ X, scores X a i) = 0
    rw [← sum_part X a h]
    exact sum_congr rfl fun i hi => if_pos hi
  · change (∑ i ∈ Xᶜ, scores X a i) = 0
    rw [← sum_part Xᶜ a k]
    exact sum_congr rfl fun i hi => if_neg (mem_compl.mp hi)

theorem split_scores {C B : Set (Finset (Fin n))}
    (X : Finset (Fin n)) (hx : X.Nonempty) (hk : Xᶜ.Nonempty)
    (miss : ∀ a ∈ C, a ∉ B → (X \ a).Nonempty ∧ (Xᶜ \ a).Nonempty) : exposed C B (n-2) := by
  classical
  let K := LinearMap.ker (panel X)
  let e : E (n-2) ≃ₗ[ℝ] K := LinearEquiv.ofFinrankEq _ _ (by
    simp [E,K,panel_rank X hx hk])
  let pt (a : Finset (Fin n)) : K :=
    if h : a ∈ C ∧ a ∉ B then ⟨scores X a,in_panel X a (miss a h.1 h.2).1 (miss a h.1 h.2).2⟩ else 0
  let P (i : Fin n) := (LinearMap.proj i : (Fin n → ℝ) →ₗ[ℝ] ℝ).comp
    (K.subtype.comp e.toLinearMap)
  refine ⟨P,fun a => e.symm (pt a),?_⟩
  intro a ha hb i hi j
  have pe (b : Fin n) : P b (e.symm (pt a)) = scores X a b := by
    change ((e (e.symm (pt a))) : Fin n → ℝ) b = _
    rw [e.apply_symm_apply,show pt a = _ from dif_pos (And.intro ha hb)]
  have top (k) (mem : k ∈ a) : scores X a k = 1 := by simp [scores,scorePart,mem]
  rw [pe,pe,top _ hi]
  by_cases hj : j ∈ a
  · exact ⟨(top j hj).le,fun _ => hj⟩
  have lt (Y : Finset (Fin n)) (hm : (Y \ a).Nonempty) : scorePart Y a j < 1 := by
    rw [scorePart,if_neg hj]
    have p : 0 < (Y \ a).card := card_pos.mpr hm
    have q : 0 < Y.card := lt_of_lt_of_le p (card_le_card sdiff_subset)
    exact sub_lt_self _ (by positivity)
  have h : scores X a j < 1 := by
    unfold scores
    split
    · exact lt _ (miss a ha hb).1
    · exact lt _ (miss a ha hb).2
  exact ⟨h.le,fun eq => (h.ne eq).elim⟩

end Curve

namespace Curve
open OMA.S_neural_code_max_closed_dimension_grows
open OMA.R_neural_code_max_closed_dimension_grows_R1_H1_R2
variable {n d : ℕ}

-- Adapt fewCritical to use the two blocks of scores.
lemma attachGroups {C : Set (Finset (Fin (n+1)))} (he : ∅ ∈ C) (nf : Finset.univ ∉ C)
    (hi : ∀ s : Finset (Fin (n+1)), s ≠ Finset.univ →
      (∀ i ∉ s, ∃ M, Maximal (· ∈ C) M ∧ s ⊆ M ∧ i ∉ M) → s ∈ C)
    (H : Finset (Finset (Fin (n+1)))) (hne : H.Nonempty)
    (hm : ∀ M ∈ H, Maximal (· ∈ C) M)
    (rest : ∀ M, Maximal (· ∈ C) M → M ∉ H → ∀ a ⊆ M, a ∈ C)
    (X : Finset (Fin (n+1))) (hx : X.Nonempty) (hy : Xᶜ.Nonempty)
    (miss : ∀ M, Maximal (· ∈ C) M → M ∉ H → (X \ M).Nonempty ∧ (Xᶜ \ M).Nonempty)
    (hd : 2 ≤ d) (card : H.card ≤ d+1) : RealizableIn C (d+(n+1-2)) := by
  let B := {s ∈ C | ∃ M ∈ H, s ⊆ M}
  have sub : B ⊆ C := fun _ hb => hb.1
  obtain ⟨M,hM⟩ := hne
  have be : ∅ ∈ B := ⟨he,M,hM,Finset.empty_subset _⟩
  have mem (N) (hn : N ∈ H) : N ∈ B := ⟨(hm N hn).1,N,hn,Finset.Subset.refl _⟩
  have spec (N) : N ∈ H ↔ Maximal (· ∈ B) N := by
    constructor
    · intro hn
      exact ⟨mem N hn,fun _ hb le => (hm N hn).2 (sub hb) le⟩
    · intro hn
      obtain ⟨T,ht,nt⟩ := hn.1.2
      rwa [Finset.Subset.antisymm nt (hn.2 (mem T ht) nt)]
  have complete (s : Finset (Fin (n+1))) (ne : s ≠ Finset.univ)
      (omitOne : ∀ i ∉ s, ∃ N, Maximal (· ∈ B) N ∧ s ⊆ N ∧ i ∉ N) : s ∈ B := by
    obtain ⟨j,hj⟩ : ∃ j, j ∉ s := by
      by_contra! all; exact ne (Finset.eq_univ_of_forall all)
    obtain ⟨N,hN,sn,_⟩ := omitOne j hj
    refine ⟨hi s ne ?_,N,(spec _).mpr hN,sn⟩
    intro i hh
    obtain ⟨T,ht,st,it⟩ := omitOne i hh
    exact ⟨T,hm _ ((spec T).mpr ht),st,it⟩
  have base := maxBound be (fun h => nf (sub h)) H spec complete hd card
  apply extend be nf sub base
  · intro a ha notB t ta
    obtain ⟨N,an,hN⟩ := (Set.toFinite C).exists_le_maximal ha
    exact rest N hN (fun h => notB ⟨ha,N,h,an⟩) t (Finset.Subset.trans ta an)
  apply split_scores X hx hy
  intro a ha notB
  obtain ⟨N,an,hN⟩ := (Set.toFinite C).exists_le_maximal ha
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := miss N hN (fun h => notB ⟨ha,N,h,an⟩)
  exact ⟨⟨i,Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hi).1,fun h => (Finset.mem_sdiff.mp hi).2 (an h)⟩⟩,
    ⟨j,Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hj).1,fun h => (Finset.mem_sdiff.mp hj).2 (an h)⟩⟩⟩
end Curve

open Finset PrivateTags

set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_neural_code_max_closed_dimension_grows_R1_H1_R2.H2 := by
  intro m hm C he nf complete F maxF many no
  have ac : IsAntichain (· ⊆ ·) (F : Set (Finset (Fin (m+1)))) := by
    intro A ha B hb ne ab
    exact ne (Finset.Subset.antisymm ab (((maxF _).mp ha).2 ((maxF _).mp hb).1 ab))
  let W := m.choose (m/2)
  change W < F.card at many
  have room : m + 4 ≤ W :=
    OMA.R_neural_code_max_closed_dimension_grows_R1_H1_R2.room m (by omega)
  have low : W-m < (active F).card := by
    by_contra! few
    apply no
    left
    obtain ⟨H,hs,hn,hc,contain⟩ :
        ∃ H ⊆ F, H.Nonempty ∧ H.card ≤ W-m ∧ active F ⊆ H := by
      by_cases ne : (active F).Nonempty
      · exact ⟨_,filter_subset _ _,ne,few,Subset.rfl⟩
      obtain ⟨M,hm'⟩ := card_pos.mp (by omega : 0 < F.card)
      exact ⟨{M},singleton_subset_iff.mpr hm',singleton_nonempty _,by rw [card_singleton]; omega,
        fun N h => (ne ⟨N,h⟩).elim⟩
    refine ⟨H,hs,hn,hc,?_⟩
    intro M hM out i im
    obtain ⟨N,hn',s,ino,_⟩ := secondMax ac
      (mem_sdiff.mpr ⟨hM,fun h => out (contain h)⟩) i im
    exact ⟨N,hn',s,ino⟩
  have exactSize : F.card = W+1 := by
    by_contra h
    obtain ⟨G,gf,cg,lg⟩ := Densely.trim F (by omega : W+2 ≤ F.card) low
    have ag : IsAntichain (· ⊆ ·) (G : Set (Finset (Fin (m+1)))) :=
      fun _ hx _ hy hxy => ac (gf hx) (gf hy) hxy
    apply lg.not_ge
    unfold W at cg ⊢
    rcases hm with rfl|rfl
    · exact seven G ag cg
    exact upper8 G ag cg
  have borderline : (active F).card = W-m+1 := by
    by_contra h
    exact no (.inr (Densely.heavy m hm F ac exactSize (by change W-m+2 ≤ _;omega)))
  obtain ⟨X,x,y,split⟩ := color (n:=m+1) (by omega) ac
    (by rw [Nat.add_sub_cancel];exact exactSize) (by omega)
  refine ⟨W-m+(m+1-2),by change _ < W;omega,?_⟩
  have just (M) (hm' : Maximal (· ∈ C) M) (out : M ∉ active F) :
      M ∈ F \ active F := mem_sdiff.mpr ⟨(maxF M).mpr hm',out⟩
  refine Curve.attachGroups he nf complete (active F) (card_pos.mp (by omega))
    (fun M hM => (maxF M).mp (mem_filter.mp hM).1) ?_ X x y
    (fun M hM out => split M (just M hM out)) (by omega) (by omega)
  intro M hM out a sa
  apply complete a
  · intro e
    exact nf ((eq_univ_of_forall fun i => sa (show i ∈ a by rw [e];exact mem_univ _)) ▸ hM.1)
  intro i hi
  by_cases im : i ∈ M
  · obtain ⟨N,hn,sub,ino,_⟩ := secondMax ac (just M hM out) i im
    exact ⟨N,(maxF N).mp hn,fun j hj =>
      sub (mem_erase.mpr ⟨fun e => hi (e ▸ hj),sa hj⟩),ino⟩
  exact ⟨M,hM,sa,im⟩
