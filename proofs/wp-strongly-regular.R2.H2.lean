import OMAReductions.R_wp_strongly_regular_R2

/-!
# Tarry's theorem on the 36 officers

This known result is due to G. Tarry. We follow the incidence argument
of D. R. Stinson, A short proof of the nonexistence of a pair of
orthogonal Latin squares of order six, JCTA 36 (1984), 373–376.
https://doi.org/10.1016/0097-3165(84)90044-X

A constant row makes the augmented incidence columns self-orthogonal.
After reducing the parity relation to two marks per group, the final
argument uses the missing pairs among the unmarked symbols.
-/

namespace Officers
open Finset Matrix
abbrev I := Fin 4
abbrev A := Fin 6
abbrev K := ZMod 2
variable {X : Type} [Fintype X]

structure Design (X : Type) where
  f : I → X → A
  pair : ∀ i j, i ≠ j → Function.Bijective (fun x => (f i x, f j x))

namespace Design
variable (D : Design X)
lemma pairsum {R : Type} [AddCommMonoid R] {i j : I} (h : i ≠ j) (a : A) (g : A → R) :
    (∑ x, if D.f i x = a then g (D.f j x) else 0) = ∑ b, g b := by
  let e := Equiv.ofBijective _ (D.pair i j h)
  refine (e.sum_comp (fun p => if p.1 = a then g p.2 else 0)).trans ?_
  rw [Fintype.sum_prod_type]
  simp [Finset.sum_ite_irrel]

lemma six (i : I) (a : A) : #{x | D.f i x = a} = 6 := by
  obtain ⟨j,hj⟩ := exists_ne i
  simpa [sum_boole] using D.pairsum hj.symm a (fun _ => (1 : ℕ))

def inc : Matrix (X ⊕ I ⊕ Unit) (I × A) K :=
  Matrix.of fun u p => Sum.elim (fun x => if D.f p.1 x = p.2 then 1 else 0)
    (Sum.elim (fun i => if i = p.1 then 1 else 0) (fun _ => 1)) u

lemma ortho : D.incᵀ * D.inc = 0 := by
  ext ⟨i,a⟩ ⟨j,b⟩
  rw [mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [transpose_apply, inc, of_apply, Sum.elim_inl, Sum.elim_inr,
    ite_mul, one_mul, zero_mul, Fintype.sum_unique, Matrix.zero_apply]
  rw [Finset.sum_ite_eq', if_pos (mem_univ i)]
  by_cases h : i = j
  · subst j
    by_cases e : a = b
    · subst b
      have z (x : X) : (if D.f i x = a then (if D.f i x = a then (1 : K) else 0) else 0) = (if D.f i x = a then 1 else 0) := by split <;> simp_all
      simp only [z, ↓reduceIte, sum_boole, six]
      decide
    · have z (x : X) : (if D.f i x = a then (if D.f i x = b then (1 : K) else 0) else 0) = 0 := by
        split <;> simp_all
      simp only [z, sum_const_zero, ↓reduceIte]
      decide
  · rw [D.pairsum h a (fun c => if c = b then (1 : K) else 0)]
    simp only [Finset.sum_ite_eq', if_pos (mem_univ b), if_neg h]
    decide

omit [Fintype X] in
lemma blockzero (v : ↥(LinearMap.ker D.inc.mulVecLin)) (x : X) :
    ∑ i, v.val (i,D.f i x) = 0 := by
  have e := congrFun (LinearMap.mem_ker.mp v.property) (Sum.inl x)
  simpa [mulVec, dotProduct, Fintype.sum_prod_type, inc, ite_mul] using e

lemma relation (n : Fintype.card X = 36) :
    ∃ v : I × A → K, (∀ i, ∑ a, v (i,a) = 0) ∧ (∀ x, ∑ i, v (i,D.f i x) = 0) ∧
      ∃ i a, v (i,a) ≠ v (i,0) := by
  have bound := rank_add_rank_le_card_of_mul_eq_zero D.ortho
  rw [rank_transpose] at bound
  simp [I,n] at bound
  let U := LinearMap.ker D.inc.mulVecLin
  have dim : 4 ≤ Module.finrank K U := by
    have h := D.inc.mulVecLin.finrank_range_add_finrank_ker
    change D.inc.rank + Module.finrank K U = _ at h
    rw [Module.finrank_pi] at h
    norm_num [A,I] at h
    omega
  let r : U →ₗ[K] (Fin 3 → K) :=
    { toFun := fun v j => v.val (j.castSucc,0)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have small : ¬ Function.Injective r := by
    intro h
    have := dim.trans (LinearMap.finrank_le_finrank_of_injective h)
    simp at this
  obtain ⟨v,w,h,ne⟩ := Function.not_injective_iff.mp small
  let u := v - w
  have z : r u = 0 := by simp [u,h]
  refine ⟨u.val, fun i => ?_, D.blockzero u, ?_⟩
  · have e := congrFun (LinearMap.mem_ker.mp u.property) (Sum.inr (Sum.inl i))
    simp only [mulVecLin_apply, mulVec, dotProduct, Fintype.sum_prod_type, inc, of_apply, Sum.elim_inr, Sum.elim_inl, ite_mul, one_mul, zero_mul, Pi.zero_apply] at e
    rw [sum_comm] at e
    simpa using e
  · by_contra! c
    obtain ⟨x⟩ := Fintype.card_pos_iff.mp (n.symm ▸ (by decide : 0 < 36))
    have t := D.blockzero u x
    simp only [Fin.sum_univ_four, c] at t
    have a : u.val (0,0) = 0 := congrFun z 0
    have b : u.val (1,0) = 0 := congrFun z 1
    have d : u.val (2,0) = 0 := congrFun z 2
    rw [a,b,d,zero_add,zero_add,zero_add] at t
    apply ne
    apply sub_eq_zero.mp
    apply Subtype.ext
    change u.val = 0
    funext ⟨i,j⟩
    rw [c]
    fin_cases i
    · exact a
    · exact b
    · exact d
    · exact t

def bit (S : Finset A) (a : A) : ℕ := if a ∈ S then 1 else 0

lemma bit_le (S : Finset A) (a : A) : bit S a ≤ 1 := by unfold bit; split <;> decide

lemma flip (v : A → K) (h : ∑ a, v a = 0) :
    ∃ (S : Finset A) (b : K), S.card ≤ 2 ∧ ∀ a, (bit S a : K) = v a + b := by
  let S := univ.filter fun a => v a = 1
  have z (x : K) : x = 0 ∨ x = 1 := by revert x; decide
  have e : (S.card : K) = 0 := by
    rw [← h]
    unfold S
    rw [← sum_boole]
    apply sum_congr rfl
    intro a _
    rcases z (v a) with t|t <;> rw [t] <;> decide
  have ev := (ZMod.natCast_eq_zero_iff _ _).mp e
  by_cases l : S.card ≤ 2
  · refine ⟨S,0,l,fun a => ?_⟩
    simp only [bit,S,mem_filter,mem_univ,true_and]
    rcases z (v a) with t|t <;> rw [t] <;> decide
  · refine ⟨Sᶜ,1,?_,fun a => ?_⟩
    · rw [card_compl, Fintype.card_fin]
      omega
    · simp only [bit,mem_compl,S,mem_filter,mem_univ,true_and]
      rcases z (v a) with t|t <;> rw [t] <;> decide

def wt (S : I → Finset A) (x : X) := ∑ i, bit (S i) (D.f i x)

lemma smallMarks (n : Fintype.card X = 36) :
    ∃ (S : I → Finset A) (p : K), (∀ i, (S i).card ≤ 2) ∧
      (∃ i, (S i).Nonempty) ∧ ∀ x, (D.wt S x : K) = p := by
  obtain ⟨v,h,k,i,a,ne⟩ := D.relation n
  choose S b l e using fun j => flip (fun a => v (j,a)) (h j)
  refine ⟨S,∑ j, b j,l,⟨i,?_⟩,fun x => ?_⟩
  · by_contra! he
    apply ne
    apply add_right_cancel (b := b i)
    rw [← e, ← e]
    simp [bit,he]
  · unfold wt
    rw [Nat.cast_sum]
    simp_rw [e]
    rw [sum_add_distrib,k,zero_add]

lemma marg (S : I → Finset A) (i j : I) (a : A) (h : j ≠ i) :
    (∑ x ∈ univ.filter (fun x => D.f i x = a), bit (S j) (D.f j x)) = (S j).card := by
  rw [sum_filter, D.pairsum h.symm a (bit (S j))]
  simp [bit]

/-- If the mark of a symbol differs from the block parity, each of
its six blocks needs a mark elsewhere. This uses up all available marks. -/
lemma tight (S : I → Finset A) (l : ∀ i, (S i).card ≤ 2) (p : K)
    (par : ∀ x, (D.wt S x : K) = p) (i : I) (a : A) (hi : (bit (S i) a : K) ≠ p) :
    (∀ j, j ≠ i → (S j).card = 2) ∧
    ∀ x, D.f i x = a → D.wt S x = 1 + bit (S i) a := by
  let F := univ.filter fun x => D.f i x = a
  let J := univ.erase i
  let g := fun x => ∑ j ∈ J, bit (S j) (D.f j x)
  have add (x) (hx : D.f i x = a) : D.wt S x = g x + bit (S i) a := by
    unfold wt g J
    rw [← sum_erase_add _ _ (mem_univ i),hx]
  have lo (x) (hx : x ∈ F) : 1 ≤ g x := by
    by_contra! h
    apply hi
    rw [← par x,add x (mem_filter.mp hx).2,show g x = 0 by omega,zero_add]
  have mid : (∑ x ∈ F, g x) = ∑ j ∈ J, (S j).card := by
    unfold g
    rw [sum_comm]
    exact sum_congr rfl fun j hj => D.marg S i j a (mem_erase.mp hj).1
  have up (j) (_ : j ∈ J) := l j
  have bot : (∑ _x ∈ F, 1 : ℕ) = 6 := by simp [F,six]
  have top : (∑ _j ∈ J, 2 : ℕ) = 6 := by simp [J,I]
  have h1 := sum_le_sum lo
  have h2 := sum_le_sum up
  constructor
  · exact fun j hj => (sum_eq_sum_iff_of_le up).mp (by omega) j (mem_erase.mpr ⟨hj,mem_univ _⟩)
  · intro x hx
    have e := (sum_eq_sum_iff_of_le lo).mp (by omega) x (mem_filter.mpr ⟨mem_univ _,hx⟩)
    rw [add x hx,e]

lemma mark2 (n : Fintype.card X = 36) :
    ∃ S : I → Finset A, (∀ i, (S i).card = 2) ∧ ∀ x, D.wt S x = 0 ∨ D.wt S x = 2 := by
  obtain ⟨S,p,l,⟨i,a,ha⟩,par⟩ := D.smallMarks n
  have un (j) : ∃ b, b ∉ S j := by
    by_contra! h
    have := l j
    rw [eq_univ_of_forall h,card_univ,Fintype.card_fin] at this
    omega
  have pos {j} (hj : (S j).card = 2) : (S j).Nonempty := card_pos.mp (by omega)
  have zero : p = 0 := by
    by_contra h
    have t (j) (b) (hb : b ∉ S j) := D.tight S l p par j b (by simpa [bit,hb] using Ne.symm h)
    obtain ⟨j,ji⟩ := exists_ne i
    obtain ⟨b,hb⟩ := un i
    obtain ⟨c,hc⟩ := pos ((t i b hb).1 j ji)
    obtain ⟨x,hx⟩ := (D.pair i j ji.symm).2 (a,c)
    change (D.f i x,D.f j x) = (a,c) at hx
    obtain ⟨ei,ej⟩ := Prod.mk.inj hx
    have two : 2 ≤ D.wt S x := by
      have z := sum_le_sum_of_subset (subset_univ ({i,j} : Finset I))
        (f := fun k => bit (S k) (D.f k x))
      rw [sum_insert (by simp [ji.symm]),sum_singleton,ei,ej] at z
      simpa [wt,bit,ha,hc] using z
    have all (k) : D.f k x ∈ S k := by
      by_contra hk
      have e := (t k _ hk).2 x rfl
      simp [bit,hk] at e
      omega
    have e := par x
    simp only [wt,bit,if_pos (all _),sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at e
    exact h (e.symm.trans (by decide))
  have t (j) (b) (hb : b ∈ S j) := D.tight S l p par j b (by rw [zero]; simp [bit,hb])
  refine ⟨S,fun k => ?_,fun x => ?_⟩
  · obtain ⟨j,ji⟩ := exists_ne i
    obtain ⟨c,hc⟩ := pos ((t i a ha).1 j ji)
    by_cases ki : k = i
    · exact (t j c hc).1 k (ki ▸ ji.symm)
    · exact (t i a ha).1 k ki
  · by_cases h : ∃ j, D.f j x ∈ S j
    · obtain ⟨j,hj⟩ := h
      right
      simpa [bit,hj] using (t j _ hj).2 x rfl
    · push Not at h
      left
      simp [wt,bit,h]

structure Marking (D : Design X) where
  S : I → Finset A
  size : ∀ i, (S i).card = 2
  wt : ∀ x, D.wt S x = 0 ∨ D.wt S x = 2

namespace Marking
variable {D : Design X} (M : Marking D)
abbrev U (i : I) := ↥((M.S i)ᶜ)
def good (x : X) := D.wt M.S x = 0
omit [Fintype X] in
lemma clear {x : X} (hx : M.good x) (i : I) : D.f i x ∉ M.S i := by
  have t := single_le_sum (f := fun j => bit (M.S j) (D.f j x))
    (fun _ _ => Nat.zero_le _) (mem_univ i)
  change _ ≤ D.wt M.S x at t
  rw [show D.wt M.S x = 0 from hx] at t
  simpa [bit] using t

lemma match_unique {i j : I} (h : i ≠ j) (a : A) (ha : a ∉ M.S i) :
    ∃! x, D.f i x = a ∧ ¬ M.good x ∧ D.f j x ∉ M.S j := by
  classical
  let F := univ.filter fun x => D.f i x = a
  let B := F.filter fun x => ¬ M.good x
  have t : ∑ x ∈ F, D.wt M.S x = 6 := by
    unfold Design.wt
    rw [sum_comm, ← sum_erase_add _ _ (mem_univ i)]
    have z : ∑ x ∈ F, bit (M.S i) (D.f i x) = 0 := by
      apply sum_eq_zero
      intro x hx
      simp [bit,(mem_filter.mp hx).2,ha]
    rw [z,add_zero,sum_const_nat (m := 2) (by
      intro k hk
      exact (D.marg M.S i k a (mem_erase.mp hk).1).trans (M.size k))]
    simp [I]
  have b : B.card = 3 := by
    have eq : ∑ x ∈ F, D.wt M.S x = ∑ x ∈ B, 2 := by
      unfold B
      rw [sum_filter (fun x => ¬ M.good x)]
      apply sum_congr rfl
      intro x _
      rcases M.wt x with h|h <;> simp [good,h]
    rw [sum_const,smul_eq_mul] at eq
    omega
  have c : (B.filter fun x => D.f j x ∈ M.S j).card = 2 := by
    have e := D.marg M.S i j a h.symm
    rw [M.size] at e
    simp only [bit,sum_boole,Nat.cast_id] at e
    refine Eq.trans (congrArg Finset.card ?_) e
    ext x
    simp only [B,mem_filter,F]
    exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,fun q => M.clear q j h.2⟩,h.2⟩⟩
  have e := card_filter_add_card_filter_not (s := B) (fun x => D.f j x ∈ M.S j)
  obtain ⟨x,hx⟩ := card_eq_one.mp
    (show (B.filter fun x => D.f j x ∉ M.S j).card = 1 by omega)
  have iff (y) := Finset.ext_iff.mp hx y
  simp only [B,F,mem_filter,mem_univ,true_and,mem_singleton,and_assoc] at iff
  exact ⟨x,(iff x).mpr rfl,fun y => (iff y).mp⟩

omit [Fintype X] in
lemma sizeU (i : I) : Fintype.card (M.U i) = 4 := by
  simp [U,M.size,A]

/-- An unmarked symbol in one group misses one in each other group
when only entirely unmarked blocks are used. -/
lemma align : ∃ e : ∀ i, I ≃ M.U i,
    ∀ j, j ≠ 0 → ∀ r : I, ∃ x, D.f 0 x = (e 0 r).val ∧
      D.f j x = (e j r).val ∧ ¬ M.good x := by
  classical
  let q := (Fintype.equivFinOfCardEq (M.sizeU 0)).symm
  have step (j : I) (hj : j ≠ 0) : ∃ e : I ≃ M.U j, ∀ r : I, ∃ x,
      D.f 0 x = (q r).val ∧ D.f j x = (e r).val ∧ ¬ M.good x := by
    choose x hit using fun r => (M.match_unique hj.symm (q r).val (mem_compl.mp (q r).property)).exists
    let g : I → M.U j := fun r => ⟨D.f j (x r),mem_compl.mpr (hit r).2.2⟩
    have inj : Function.Injective g := by
      intro r s e
      have eq : D.f j (x r) = D.f j (x s) := congrArg Subtype.val e
      have ex := M.match_unique hj _ (hit s).2.2
      have hr (t) : D.f 0 (x t) ∉ M.S 0 := by
        rw [(hit t).1]
        exact mem_compl.mp (q t).property
      have ee := ex.unique ⟨eq,(hit r).2.1,hr r⟩ ⟨rfl,(hit s).2.1,hr s⟩
      apply q.injective
      apply Subtype.ext
      rw [← (hit r).1,← (hit s).1,ee]
    let e := Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr
      ⟨inj,(by rw [M.sizeU]; rfl)⟩)
    exact ⟨e,fun r => ⟨x r,(hit r).1,rfl,(hit r).2.1⟩⟩
  choose p hp using step
  let e : ∀ i, I ≃ M.U i := fun i => if h : i = 0 then h.symm ▸ q else p i h
  refine ⟨e,fun j hj r => ?_⟩
  simpa [e,hj] using hp j hj r

omit [Fintype X] in
lemma other {i j k : I} (hi : i ≠ 0) (hj : j ≠ 0) (hk : k ≠ 0)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (x : X) (h : ¬ M.good x) (a b : I) (ab : a ≠ b)
    (aa : a ∈ ({0,i,j} : Finset I)) (bb : b ∈ ({0,i,j} : Finset I))
    (ha : D.f a x ∉ M.S a) (hb : D.f b x ∉ M.S b) : D.f k x ∈ M.S k := by
  have e := (M.wt x).resolve_left h
  have eq : ({0,i,j,k} : Finset I) = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    simp [I,hi.symm,hj.symm,hk.symm,ij,ik,jk]
  unfold Design.wt at e
  rw [← eq] at e
  simp only [mem_insert,mem_singleton] at aa bb
  simp [hi.symm,hj.symm,hk.symm,ij,ik,jk] at e
  by_contra hn
  rcases aa with rfl|rfl|rfl <;> rcases bb with rfl|rfl|rfl <;>
    first | contradiction | (simp [bit,hn,ha,hb] at e; split at e <;> omega)

structure Labels (M : Marking D) where
  e : ∀ i, I ≃ M.U i
  missing : ∀ j, j ≠ 0 → ∀ r : I, ∃ x, D.f 0 x = (e 0 r).val ∧
      D.f j x = (e j r).val ∧ ¬ M.good x

namespace Labels
variable {M : Marking D} (L : M.Labels)
def lab (i r : I) := (L.e i r).val

omit [Fintype X] in
lemma clean (i r : I) : L.lab i r ∉ M.S i := mem_compl.mp (L.e i r).property

omit [Fintype X] in
lemma inj (i : I) : Function.Injective (L.lab i) :=
  fun _ _ e => (L.e i).injective (Subtype.ext e)

omit [Fintype X] in
lemma diff {j : I} (hj : j ≠ 0) {x : X} (g : M.good x) {r s : I}
    (hr : D.f 0 x = L.lab 0 r) (hs : D.f j x = L.lab j s) : s ≠ r := by
  rintro rfl
  obtain ⟨y,a,b,c⟩ := L.missing j hj s
  have e : x = y := (D.pair 0 j hj.symm).1 (Prod.ext (hr.trans a.symm) (hs.trans b.symm))
  exact c (e ▸ g)

omit [Fintype X] in
/-- Missing pairs form no triangle. Three such blocks would require
three different marks in the fourth group. -/
lemma diagonal {i j k : I} (hi : i ≠ 0) (hj : j ≠ 0) (hk : k ≠ 0)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (r : I) :
    ∃ x, M.good x ∧ D.f i x = L.lab i r ∧ D.f j x = L.lab j r := by
  obtain ⟨z,ez⟩ := (D.pair i j ij).2 (L.lab i r,L.lab j r)
  obtain ⟨zi,zj⟩ := Prod.mk.inj ez
  refine ⟨z,?_,zi,zj⟩
  by_contra hz
  obtain ⟨x,x0,xi,hx⟩ := L.missing i hi r
  obtain ⟨y,y0,yj,hy⟩ := L.missing j hj r
  have key := M.other hi hj hk ij ik jk
  have mx := key x hx 0 i hi.symm (by simp) (by simp) (x0.symm ▸ L.clean 0 r) (xi.symm ▸ L.clean i r)
  have my := key y hy 0 j hj.symm (by simp) (by simp) (y0.symm ▸ L.clean 0 r) (yj.symm ▸ L.clean j r)
  have mz := key z hz i j ij (by simp) (by simp) (zi.symm ▸ L.clean i r) (zj.symm ▸ L.clean j r)
  have xy : x ≠ y := by
    rintro rfl
    have e := M.other hi hk hj ik ij jk.symm x hx 0 i hi.symm (by simp) (by simp)
      (x0.symm ▸ L.clean 0 r) (xi.symm ▸ L.clean i r)
    rw [yj] at e
    exact L.clean j r e
  have xz : x ≠ z := by
    rintro rfl
    apply xy
    exact (D.pair 0 j hj.symm).1 (Prod.ext (x0.trans y0.symm) (zj.trans yj.symm))
  have yz : y ≠ z := by
    rintro rfl
    apply xy
    exact (D.pair 0 i hi.symm).1 (Prod.ext (x0.trans y0.symm) (xi.trans zi.symm))
  have a : D.f k x ≠ D.f k y := fun e => xy
    ((D.pair 0 k hk.symm).1 (Prod.ext (x0.trans y0.symm) e))
  have b : D.f k x ≠ D.f k z := fun e => xz
    ((D.pair i k ik).1 (Prod.ext (xi.trans zi.symm) e))
  have c : D.f k y ≠ D.f k z := fun e => yz
    ((D.pair j k jk).1 (Prod.ext (yj.trans zj.symm) e))
  have le := card_le_card (show ({D.f k x,D.f k y,D.f k z} : Finset A) ⊆ M.S k from
    insert_subset mx (insert_subset my (singleton_subset_iff.mpr mz)))
  simp [a,b,c,M.size] at le

/-- Read an unmarked block by its first two labels. Equal labels
give the missing pair, so complete each permutation by a fixed point. -/
lemma readRows :
    ∃ p q : I → I → I, ∀ r,
      p r r = r ∧ q r r = r ∧ Function.Injective (p r) ∧ Function.Injective (q r) ∧
      ∀ s, s ≠ r → ∃ x, M.good x ∧ D.f 0 x = L.lab 0 r ∧ D.f 1 x = L.lab 1 s ∧
        D.f 2 x = L.lab 2 (p r s) ∧ D.f 3 x = L.lab 3 (q r s) := by
  classical
  have ex (r s : I) : ∃ x, D.f 0 x = L.lab 0 r ∧ D.f 1 x = L.lab 1 s := by
    obtain ⟨x,e⟩ := (D.pair 0 1 (by decide)).2 (L.lab 0 r,L.lab 1 s)
    exact ⟨x,Prod.mk.inj e⟩
  choose x h0 h1 using ex
  have g (r s) (ne : s ≠ r) : M.good (x r s) := by
    by_contra h
    obtain ⟨y,a,b,c⟩ := L.missing 1 (by decide) r
    have u := M.match_unique (i := 0) (j := 1) (by decide) _ (L.clean 0 r)
    have e := u.unique ⟨h0 r s,h,by rw [h1]; exact L.clean _ _⟩
      ⟨a,c,by rw [b]; exact L.clean _ _⟩
    exact ne (L.inj 1 ((h1 r s).symm.trans ((congrArg (D.f 1) e).trans b)))
  have col (i : I) (hi : i ≠ 0) : ∃ p : I → I → I, ∀ r, p r r = r ∧
      Function.Injective (p r) ∧ ∀ s, s ≠ r → D.f i (x r s) = L.lab i (p r s) := by
    let p := fun r s => if h : s = r then r else
      (L.e i).symm ⟨D.f i (x r s),mem_compl.mpr (M.clear (g r s h) i)⟩
    have e (r s) (ne : s ≠ r) : D.f i (x r s) = L.lab i (p r s) := by
      simp [lab,p,ne]
    have d (r s) (ne : s ≠ r) := L.diff hi (g r s ne) (h0 r s) (e r s ne)
    refine ⟨p,fun r => ⟨by simp [p],?_,e r⟩⟩
    intro s t eq
    have fix : p r r = r := by simp [p]
    by_cases sr : s = r
    · by_contra st
      exact d r t (by grind) (by rw [← eq,sr,fix])
    by_cases tr : t = r
    · exact (d r s sr (by rw [eq,tr,fix])).elim
    have xx : x r s = x r t := (D.pair 0 i hi.symm).1 (Prod.ext
      ((h0 r s).trans (h0 r t).symm) (by change D.f i (x r s) = D.f i (x r t); rw [e r s sr,e r t tr,eq]))
    exact L.inj 1 ((h1 r s).symm.trans ((congrArg (D.f 1) xx).trans (h1 r t)))
  obtain ⟨p,hp⟩ := col 2 (by decide)
  obtain ⟨q,hq⟩ := col 3 (by decide)
  exact ⟨p,q,fun r => ⟨(hp r).1,(hq r).1,(hp r).2.1,(hq r).2.1,fun s ne =>
    ⟨x r s,g r s ne,h0 r s,h1 r s,(hp r).2.2 s ne,(hq r).2.2 s ne⟩⟩⟩

end Labels
end Marking
end Design

/- Each of the four rows contains three triples. Its first entry runs
through the labels different from the row, the other two entries permute
these labels. Store the three projections of the triples in three 4 × 4
bit tables. The final check branches only on disjoint rows. -/
def choices (r : I) : List (I → I) :=
  if r = 0 then [![0,1,2,3],![0,1,3,2],![0,2,1,3],![0,2,3,1],![0,3,1,2],![0,3,2,1]] else
  if r = 1 then [![0,1,2,3],![0,1,3,2],![2,1,0,3],![2,1,3,0],![3,1,0,2],![3,1,2,0]] else
  if r = 2 then [![0,1,2,3],![0,3,2,1],![1,0,2,3],![1,3,2,0],![3,0,2,1],![3,1,2,0]] else
  [![0,1,2,3],![0,2,1,3],![1,0,2,3],![1,2,0,3],![2,0,1,3],![2,1,0,3]]

lemma choices_complete (r : I) (p : I → I) (fix : p r = r) (inj : Function.Injective p) :
    p ∈ choices r := by
  have t : ∀ r a b c d : I, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      ![a,b,c,d] r = r → ∃ q ∈ choices r, q 0 = a ∧ q 1 = b ∧ q 2 = c ∧ q 3 = d := by
    intro i
    fin_cases i <;> decide +kernel
  have e : ![p 0,p 1,p 2,p 3] = p := by funext i; fin_cases i <;> rfl
  obtain ⟨q,hq,h0,h1,h2,h3⟩ := t r (p 0) (p 1) (p 2) (p 3)
    (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide))
    (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide)) (by rw [e,fix])
  have : q = p := by
    funext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  exact this ▸ hq

def slot (a b c : I) : ℕ := 2^(4*a.val + b.val) |||
  2^(16 + 4*a.val + c.val) ||| 2^(32 + 4*b.val + c.val)

def allBits (f : I → ℕ) := f 0 ||| f 1 ||| f 2 ||| f 3

def row (r : I) (p q : I → I) := allBits fun s => if s = r then 0 else slot s (p s) (q s)

def goalBits := allBits fun s => slot s s s

def rows (r : I) := (choices r).flatMap fun p => (choices r).map fun q => row r p q

def search : List I → ℕ → Bool
  | [], m => m &&& goalBits == goalBits
  | i :: is, m => (rows i).any fun a => (a &&& m == 0) && search is (a ||| m)

/-- Split the first row into six cases to bound kernel memory. -/
def start (p : I → I) := ((choices 0).map fun q => row 0 p q).any
  fun a => (a &&& 0 == 0) && search [1,2,3] (a ||| 0)

private theorem case0 : start ![0,1,2,3] = false := by decide +kernel
private theorem case1 : start ![0,1,3,2] = false := by decide +kernel
private theorem case2 : start ![0,2,1,3] = false := by decide +kernel
private theorem case3 : start ![0,2,3,1] = false := by decide +kernel
private theorem case4 : start ![0,3,1,2] = false := by decide +kernel
private theorem case5 : start ![0,3,2,1] = false := by decide +kernel

theorem exhausted : search [0,1,2,3] 0 = false := by
  rw [search,rows,List.any_flatMap]
  change ((choices 0).any start) = false
  have e : choices 0 = [![0,1,2,3],![0,1,3,2],![0,2,1,3],![0,2,3,1],![0,3,1,2],![0,3,2,1]] := rfl
  rw [e]
  simp only [List.any_cons,List.any_nil,case0,case1,case2,case3,case4,case5,Bool.false_or]

lemma allBits_iff (f : I → ℕ) (k : ℕ) :
    (allBits f).testBit k = true ↔ ∃ s, (f s).testBit k = true := by
  simp only [allBits,Nat.testBit_or,Bool.or_eq_true]
  constructor
  · rintro (((h|h)|h)|h)
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
    · exact ⟨3,h⟩
  · rintro ⟨s,h⟩
    fin_cases s
    · exact .inl (.inl (.inl h))
    · exact .inl (.inl (.inr h))
    · exact .inl (.inr h)
    · exact .inr h

lemma row_iff (r : I) (p q : I → I) (k : ℕ) :
    (row r p q).testBit k = true ↔ ∃ s, s ≠ r ∧ (slot s (p s) (q s)).testBit k = true := by
  rw [row,allBits_iff]
  apply exists_congr
  intro s
  by_cases e : s = r <;> simp [e]

lemma slot_iff (a b c : I) (k : ℕ) : (slot a b c).testBit k = true ↔
    (4*a.val + b.val = k ∨ 16 + 4*a.val + c.val = k) ∨ 32 + 4*b.val + c.val = k := by
  simp [slot,Nat.testBit_or,Nat.testBit_two_pow]

lemma collision {a b c d e f : I} {k : ℕ} (h : (slot a b c).testBit k = true)
    (g : (slot d e f).testBit k = true) :
    (a = d ∧ b = e) ∨ (a = d ∧ c = f) ∨ (b = e ∧ c = f) := by
  rw [slot_iff] at h g
  have uniq (u v w z : I) (e : 4*u.val + v.val = 4*w.val + z.val) : u = w ∧ v = z := by
    have eq : u.val = w.val := by omega
    exact ⟨Fin.ext eq,Fin.ext (by omega)⟩
  rcases h with (h|h)|h <;> rcases g with (g|g)|g
  · exact .inl (uniq _ _ _ _ (h.trans g.symm))
  · omega
  · omega
  · omega
  · exact .inr (.inl (uniq _ _ _ _ (by omega)))
  · omega
  · omega
  · omega
  · exact .inr (.inr (uniq _ _ _ _ (by omega)))

lemma feasible (b : I → ℕ) (hb : ∀ i, b i ∈ rows i)
    (sep : ∀ k i j, (b i).testBit k = true → (b j).testBit k = true → i = j)
    (cov : ∀ k, goalBits.testBit k = true → ∃ i, (b i).testBit k = true) : False := by
  have step (l : List I) (m : ℕ) (nd : l.Nodup)
      (away : ∀ k i, i ∈ l → (b i).testBit k = true → m.testBit k = false)
      (cover : ∀ k, goalBits.testBit k = true →
        m.testBit k = true ∨ ∃ i ∈ l, (b i).testBit k = true) : search l m = true := by
    induction l generalizing m with
    | nil =>
      rw [search,beq_iff_eq]
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_and]
      cases h : goalBits.testBit k with
      | false => simp
      | true => simpa using cover k h
    | cons i l ih =>
      rw [List.nodup_cons] at nd
      rw [search,List.any_eq_true]
      refine ⟨b i,hb i,?_⟩
      rw [Bool.and_eq_true]
      refine ⟨?_,ih _ nd.2 ?_ ?_⟩
      · rw [beq_iff_eq]
        apply Nat.eq_of_testBit_eq
        intro k
        rw [Nat.testBit_and]
        cases e : (b i).testBit k with
        | false => simp
        | true => simp [away k i (by simp) e]
      · intro k j hj h
        have no : (b i).testBit k = false := by
          by_contra! e
          exact nd.1 ((sep k j i h (by simpa using e)) ▸ hj)
        simp [Nat.testBit_or,no,away k j (by simp [hj]) h]
      · intro k h
        rw [Nat.testBit_or,Bool.or_eq_true]
        rcases cover k h with e|⟨j,hj,e⟩
        · exact .inl (.inr e)
        rcases List.mem_cons.mp hj with rfl|hj
        · exact .inl (.inl e)
        exact .inr ⟨j,hj,e⟩
  have e := step [0,1,2,3] 0 (by decide) (by simp) (by
    intro k h
    obtain ⟨i,hi⟩ := cov k h
    exact .inr ⟨i,by fin_cases i <;> decide,hi⟩)
  rw [exhausted] at e
  contradiction

namespace Design
namespace Marking
namespace Labels
variable {D : Design X} {M : Marking D}

omit [Fintype X] in
lemma read (L : M.Labels) (x : X) (g : M.good x) (i : I) :
    ∃ r, D.f i x = L.lab i r := by
  obtain ⟨r,e⟩ := (L.e i).surjective ⟨D.f i x,mem_compl.mpr (M.clear g i)⟩
  exact ⟨r,congrArg Subtype.val e.symm⟩

theorem impossible (L : M.Labels) : False := by
  obtain ⟨p,q,H⟩ := L.readRows
  have blocks (r) := (H r).2.2.2.2
  have cover (x : X) (g : M.good x) :
      ∃ r s, s ≠ r ∧ D.f 1 x = L.lab 1 s ∧
        D.f 2 x = L.lab 2 (p r s) ∧ D.f 3 x = L.lab 3 (q r s) := by
    obtain ⟨r,hr⟩ := L.read x g 0
    obtain ⟨s,hs⟩ := L.read x g 1
    have sr := L.diff (by decide) g hr hs
    obtain ⟨y,_,a,b,c,d⟩ := blocks r s sr
    have xy : x = y := (D.pair 0 1 (by decide)).1 (Prod.ext (hr.trans a.symm) (hs.trans b.symm))
    exact ⟨r,s,sr,hs,xy.symm ▸ c,xy.symm ▸ d⟩
  apply feasible (fun r => row r (p r) (q r))
  · intro r
    obtain ⟨a,b,c,d,_⟩ := H r
    exact List.mem_flatMap.mpr ⟨p r,choices_complete r _ a c,
      List.mem_map.mpr ⟨q r,choices_complete r _ b d,rfl⟩⟩
  · intro k r t hr ht
    obtain ⟨s,ne,h⟩ := (row_iff _ _ _ _).mp hr
    obtain ⟨u,nu,j⟩ := (row_iff _ _ _ _).mp ht
    obtain ⟨x,_,a,b,c,d⟩ := blocks r s ne
    obtain ⟨y,_,e,f,g,l⟩ := blocks t u nu
    have xy : x = y := by
      rcases collision h j with ⟨v,w⟩|⟨v,w⟩|⟨v,w⟩
      · apply (D.pair 1 2 (by decide)).1
        change (D.f 1 x,D.f 2 x) = (D.f 1 y,D.f 2 y)
        rw [b,c,f,g,w,v]
      · apply (D.pair 1 3 (by decide)).1
        change (D.f 1 x,D.f 3 x) = (D.f 1 y,D.f 3 y)
        rw [b,d,f,l,w,v]
      · apply (D.pair 2 3 (by decide)).1
        change (D.f 2 x,D.f 3 x) = (D.f 2 y,D.f 3 y)
        rw [c,d,g,l,v,w]
    exact L.inj 0 (a.symm.trans ((congrArg (D.f 0) xy).trans e))
  · intro k hk
    obtain ⟨v,hv⟩ := (allBits_iff _ _).mp hk
    rcases (slot_iff _ _ _ _).mp hv with (h|h)|h
    · obtain ⟨x,g,a,b⟩ := L.diagonal (i := 1) (j := 2) (k := 3)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) v
      obtain ⟨r,s,ne,c,d,_⟩ := cover x g
      refine ⟨r,(row_iff _ _ _ _).mpr ⟨s,ne,(slot_iff _ _ _ _).mpr (.inl (.inl ?_))⟩⟩
      rw [L.inj 2 (d.symm.trans b),L.inj 1 (c.symm.trans a)]
      exact h
    · obtain ⟨x,g,a,b⟩ := L.diagonal (i := 1) (j := 3) (k := 2)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) v
      obtain ⟨r,s,ne,c,_,d⟩ := cover x g
      refine ⟨r,(row_iff _ _ _ _).mpr ⟨s,ne,(slot_iff _ _ _ _).mpr (.inl (.inr ?_))⟩⟩
      rw [L.inj 3 (d.symm.trans b),L.inj 1 (c.symm.trans a)]
      exact h
    · obtain ⟨x,g,a,b⟩ := L.diagonal (i := 2) (j := 3) (k := 1)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) v
      obtain ⟨r,s,ne,_,c,d⟩ := cover x g
      refine ⟨r,(row_iff _ _ _ _).mpr ⟨s,ne,(slot_iff _ _ _ _).mpr (.inr ?_)⟩⟩
      rw [L.inj 2 (c.symm.trans a),L.inj 3 (d.symm.trans b)]
      exact h

end Labels
end Marking

theorem no_design (D : Design X) (n : Fintype.card X = 36) : False := by
  obtain ⟨S,l,w⟩ := D.mark2 n
  let M : Marking D := ⟨S,l,w⟩
  obtain ⟨e,h⟩ := M.align
  exact Marking.Labels.impossible (M := M) ⟨e,h⟩
end Design

/-- The ambient labels and the indexing of the 36 blocks are immaterial. -/
theorem tarry {Y : Type} [DecidableEq Y] (n : Fintype.card X = 36)
    (f : I → X → Y) (small : ∀ i, (univ.image (f i)).card ≤ 6)
    (pair : ∀ i j, i ≠ j → ∀ x y, f i x = f i y → f j x = f j y → x = y) : False := by
  classical
  have em (i) : Nonempty (↥(univ.image (f i)) ↪ A) :=
    Function.Embedding.nonempty_of_card_le (by simpa [A] using small i)
  let e := fun i => Classical.choice (em i)
  let g := fun i x => e i ⟨f i x,mem_image_of_mem _ (mem_univ x)⟩
  apply Design.no_design (X := X) ⟨g,?_⟩ n
  intro i j ne
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,by simp [A,n]⟩
  intro x y eq
  obtain ⟨a,b⟩ := Prod.mk.inj eq
  exact pair i j ne x y (congrArg Subtype.val ((e i).injective a))
    (congrArg Subtype.val ((e j).injective b))
end Officers

theorem OMA.solution : OMA.R_wp_strongly_regular_R2.H2 := by
  intro s f hs small pair
  apply Officers.tarry (X := ↥s) (by simpa using hs) (fun i x => f i x.val)
  · intro i
    apply le_trans _ (small i)
    apply Finset.card_le_card
    intro y hy
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_image_of_mem _ x.property
  · intro i j ne x y a b
    exact Subtype.ext (pair i j ne _ x.property _ y.property a b)
