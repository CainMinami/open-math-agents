import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1
import Mathlib

-- Sliced leaf H4 (>=24) (max_g=24..34) of 4-way split from PR #414030.

/-!
# Matchings admitting a three-element cut

The original degree-seven problem is by @thatoneguy006.

First convert the assumed matchings into ordered rational rows, columns
and symbols. Order the rows within the two blocks and order all seven
columns together. Equal symbols on a block can force one adjacent tie.
The four-row block yields a decreasing five-clique with a possible
repetition. Extend it to six matchings and insert the complementary
three-row block. A pair of opposite four-cycles rules out some records
by cancellation. The others force a member of a finite list of linear
charts. The chart certificates exclude the required distinct coordinates.

All table tests below are proved in Lean. Occurrence and adjacency masks
are verified as upper bounds, so the search need not construct exact masks.
-/

section
namespace J
open Finset Function Module
open scoped Classical


/- In a linear system, record all coincidences of a nonzero solution with
at most dim−1 additional equations. Each new equation cuts dimension. -/
theorem compress {D C : Type} [AddCommGroup D] [Module ℚ D] [FiniteDimensional ℚ D]
    (w : C → D →ₗ[ℚ] ℚ) (x : D) (nx : x ≠ 0)
    (d : ℕ) (V : Submodule ℚ D) (xv : x ∈ V) (bound : finrank ℚ V ≤ d) :
    ∃ B : Finset (C × C), B.card < d ∧
      (∀ e ∈ B, w e.1 x = w e.2 x) ∧
      ∀ i j, w i x = w j x ↔
        ∀ y ∈ V, (∀ e ∈ B, w e.1 y = w e.2 y) → w i y = w j y := by
  induction d generalizing V with
  | zero =>
    have pos : 0 < finrank ℚ V :=
      finrank_pos_iff_exists_ne_zero.mpr ⟨⟨x,xv⟩,fun h => nx (congrArg Subtype.val h)⟩
    omega
  | succ n ih =>
    by_cases done : ∀ i j, w i x = w j x → ∀ y ∈ V, w i y = w j y
    · refine ⟨∅,by simp,by simp,fun i j => ⟨?_,?_⟩⟩
      · exact fun h y hy _ => done i j h y hy
      · exact fun h => h x xv (by simp)
    push Not at done
    obtain ⟨i,j,hij,y,hy,ne⟩ := done
    let U := V ⊓ LinearMap.ker (w i - w j)
    have mem (z : D) : z ∈ U ↔ z ∈ V ∧ w i z = w j z := by
      simp only [U, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
    have lt : U < V := lt_of_le_not_ge inf_le_left fun le => ne ((mem _).mp (le hy)).2
    have rank := Submodule.finrank_lt_finrank_of_lt lt
    obtain ⟨B,card,allB,force⟩ := ih U ((mem _).mpr ⟨xv,hij⟩) (by omega)
    refine ⟨insert (i,j) B, lt_of_le_of_lt (card_insert_le _ _) (by omega), ?_, ?_⟩
    · intro e he
      rcases mem_insert.mp he with rfl | h
      · exact hij
      · exact allB e h
    · intro a b
      constructor
      · intro eq z hz seed
        exact (force a b).mp eq z ((mem z).mpr ⟨hz,seed _ (mem_insert_self _ _)⟩)
          (fun e h => seed e (mem_insert_of_mem h))
      · intro f
        apply f x xv
        intro e he
        rcases mem_insert.mp he with rfl | h
        · exact hij
        · exact allB e h


theorem has_seed (R : Finset (Fin 7)) (S : Fin 6 → Equiv.Perm (Fin 7))
    (inj : Injective (fun X : Fin 7 → ℚ =>
      ((fun h i => X i - X (S h i)), fun i:R => X i))) :
    R.Nonempty := by
  by_contra ne
  have h : (fun _ : Fin 7 => (0:ℚ)) = (fun _ => 1) := by
    apply inj
    refine Prod.ext ?_ ?_
    · funext a b
      exact (sub_self (0:ℚ)).trans (sub_self 1).symm
    · funext i
      exact (ne ⟨i,i.property⟩).elim
  exact zero_ne_one (congrFun h 0)

theorem recover (R : Finset (Fin 7)) (S : Fin 6 → Equiv.Perm (Fin 7))
    (inj : Injective (fun X : Fin 7 → ℚ =>
      ((fun h i => X i - X (S h i)), fun i:R => X i)))
    (r : Fin 7) {X Y : Fin 7 → ℚ}
    (dx : ∀ h i, X i - X (S h i) = Y i - Y (S h i))
    (zero : X r = Y r) (agree : ∀ i ∈ R.erase r, X i = Y i) : X = Y := by
  apply inj
  refine Prod.ext (funext fun h => funext fun i => dx h i) ?_
  funext i
  by_cases e : i.val = r
  · exact show X i.val = Y i.val from e ▸ zero
  · exact agree i.val (mem_erase.mpr ⟨e,i.property⟩)

set_option maxHeartbeats 1600000 in
theorem closure (P S : Fin 6 → Equiv.Perm (Fin 7)) (R Q : Finset (Fin 7))
    (ri : Injective (fun X : Fin 7 → ℚ =>
      ((fun h i => X i - X (S h i)), fun i:R => X i)))
    (qi : Injective (fun W : Fin 7 → ℚ =>
      ((fun h i => W i - W (S h ((P h).symm i))), fun i:Q => W i)))
    (X Y Z W : Fin 7 → ℚ) (yn : Injective Y)
    (aa : ∀ h i, X i + Y (P h i) = X (S h i) + Y (S h i))
    (bb : ∀ h i, Z i + W (P h i) = Z (S h i) + W (S h i)) :
    let cell := Fin 6 × Fin 7
    let u := fun t : cell => Z t.2 + Y (P t.1 t.2)
    ∃ B : Finset (cell × cell), B.card < 10 + R.card + Q.card ∧
      ∀ i j, u i = u j ↔
        ∀ A B' C D : Fin 7 → ℚ,
          (∀ h k, A k + B' (P h k) = A (S h k) + B' (S h k)) →
          (∀ h k, C k + D (P h k) = C (S h k) + D (S h k)) →
          let w := fun t : cell => C t.2 + B' (P t.1 t.2)
          (∀ e ∈ B, w e.1 = w e.2) → w i = w j := by
  let E := fun h => (P h).symm.trans (S h)
  obtain ⟨r,hr⟩ := has_seed R S ri
  obtain ⟨q,hq⟩ := has_seed Q E qi

  let cell := Fin 6 × Fin 7
  let V : Submodule ℚ (Fin 4 → Fin 7 → ℚ) := {
    carrier := {v | v 0 r = 0 ∧ v 1 0 = 0 ∧ v 2 0 = 0 ∧ v 3 q = 0 ∧
      (∀ h i, v 0 i + v 1 (P h i) = v 0 (S h i) + v 1 (S h i)) ∧
      (∀ h i, v 2 i + v 3 (P h i) = v 2 (S h i) + v 3 (S h i))}
    zero_mem' := by simp
    add_mem' := by
      rintro v w ⟨a,b,c,d,e,f⟩ ⟨i,j,k,l,m,n⟩
      simp only [Set.mem_ofPred_eq, Pi.add_apply,a,b,c,d,i,j,k,l,zero_add,true_and]
      constructor
      · intro h t
        rw [add_add_add_comm, e, m, add_add_add_comm]
      · intro h t
        rw [add_add_add_comm, f, n, add_add_add_comm]
    smul_mem' := by
      rintro t v ⟨a,b,c,d,e,f⟩
      simp only [Set.mem_ofPred_eq, Pi.smul_apply,a,b,c,d,smul_zero,true_and]
      constructor
      · intro h i
        rw [← smul_add, ← smul_add, e]
      · intro h i
        rw [← smul_add, ← smul_add, f] }
  let T := (univ : Finset (Fin 7)).erase 0
  let φ : V →ₗ[ℚ] ((T → ℚ) × (T → ℚ) × (↥(R.erase r) → ℚ) × (↥(Q.erase q) → ℚ)) := {
    toFun := fun v => (fun i => v.val 1 i, fun i => v.val 2 i,
      fun i => v.val 0 i, fun i => v.val 3 i)
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  have φinj : Injective φ := by
    intro v w eq
    obtain ⟨a,b,c,d,e,f⟩ := v.property
    obtain ⟨i,j,k,l,m,n⟩ := w.property
    have vb : v.val 1 = w.val 1 := by
      funext t
      by_cases z : t = 0
      · rw [z,b,j]
      · exact congrFun (congrArg Prod.fst eq) ⟨t,mem_erase.mpr ⟨z,mem_univ _⟩⟩
    have vc : v.val 2 = w.val 2 := by
      funext t
      by_cases z : t = 0
      · rw [z,c,k]
      · exact congrFun (congrArg Prod.fst (congrArg Prod.snd eq)) ⟨t,mem_erase.mpr ⟨z,mem_univ _⟩⟩
    have va : v.val 0 = w.val 0 := by
      apply recover R S ri r _ (a.trans i.symm)
      · exact fun t ht => congrFun (congrArg Prod.fst (congrArg Prod.snd
          (congrArg Prod.snd eq))) ⟨t,ht⟩
      · intro h t
        have et := e h t
        rw [vb] at et
        linarith only [et,m h t]
    have vd : v.val 3 = w.val 3 := by
      apply recover Q E qi q _ (d.trans l.symm)
      · exact fun t ht => congrFun (congrArg Prod.snd (congrArg Prod.snd
          (congrArg Prod.snd eq))) ⟨t,ht⟩
      · intro h t
        have ft := f h ((P h).symm t)
        have nt := n h ((P h).symm t)
        rw [vc, Equiv.apply_symm_apply] at ft
        rw [Equiv.apply_symm_apply] at nt
        simp only [E,Equiv.trans_apply]
        linarith only [ft,nt]
    apply Subtype.ext
    funext a
    fin_cases a
    · exact va
    · exact vb
    · exact vc
    · exact vd
  have cap : finrank ℚ V ≤ 10 + R.card + Q.card := by
    have h := LinearMap.finrank_le_finrank_of_injective φinj
    simp only [finrank_prod,finrank_pi,Fintype.card_coe,T,card_erase_of_mem (mem_univ _),
      card_erase_of_mem hr,card_erase_of_mem hq,card_univ,Fintype.card_fin] at h
    have pr := card_pos.mpr (show R.Nonempty from ⟨r,hr⟩)
    have pq := card_pos.mpr (show Q.Nonempty from ⟨q,hq⟩)
    omega
  let norm := fun A B C F : Fin 7 → ℚ => ![fun i => A i - A r, fun i => B i - B 0,
    fun i => C i - C 0, fun i => F i - F q]
  have good (A B C F : Fin 7 → ℚ)
      (ab : ∀ h k, A k + B (P h k) = A (S h k) + B (S h k))
      (cd : ∀ h k, C k + F (P h k) = C (S h k) + F (S h k)) : norm A B C F ∈ V := by
    refine ⟨sub_self _,sub_self _,sub_self _,sub_self _,?_,?_⟩
    · intro h k
      change A k - A r + (B (P h k) - B 0) = A (S h k) - A r + (B (S h k) - B 0)
      linarith only [ab h k]
    · intro h k
      change C k - C 0 + (F (P h k) - F q) = C (S h k) - C 0 + (F (S h k) - F q)
      linarith only [cd h k]
  have nz : norm X Y Z W ≠ 0 := by
    intro e
    have e' : Y 1 - Y 0 = 0 := congrFun (congrFun e 1) 1
    exact one_ne_zero (yn (sub_eq_zero.mp e'))
  let w : cell → (Fin 4 → Fin 7 → ℚ) →ₗ[ℚ] ℚ := fun t => {
    toFun := fun v => v 2 t.2 + v 1 (P t.1 t.2)
    map_add' := fun _ _ => add_add_add_comm _ _ _ _
    map_smul' := by intros; simp [mul_add] }
  have eval (A B C F : Fin 7 → ℚ) (i j : cell) :
      w i (norm A B C F) = w j (norm A B C F) ↔
      C i.2 + B (P i.1 i.2) = C j.2 + B (P j.1 j.2) := by
    change C i.2 - C 0 + (B (P i.1 i.2) - B 0) =
      C j.2 - C 0 + (B (P j.1 j.2) - B 0) ↔ _
    constructor <;> intro h <;> linarith only [h]
  obtain ⟨B,card,ok,force⟩ := compress w _ nz _ V (good X Y Z W aa bb) cap
  refine ⟨B,card,fun i j => ⟨?_,?_⟩⟩
  · intro eq A B' C F ab cd _ hyp
    apply (eval A B' C F i j).mp
    apply (force i j).mp ((eval X Y Z W i j).mpr eq) _ (good A B' C F ab cd)
    exact fun e he => (eval A B' C F e.1 e.2).mpr (hyp e he)
  · intro hyp
    exact hyp X Y Z W aa bb (fun e he => (eval X Y Z W e.1 e.2).mp (ok e he))


/- Disjoint spare values force linear independence of the six incidence
tables. Cancelling the target part would force twice the original mass. -/
set_option maxHeartbeats 1200000 in
theorem no_trade (u : Fin 6 → Fin 7 → ℚ) (c : Fin 6 → ℚ)
    (ci : Injective c)
    (cover : ∀ h j, (∃ i, u h i = c j) ↔ j ≠ h)
    (apart : ∀ h k, h ≠ k → ∀ i,
      ((∀ j, c j ≠ u h i) ∨ ∃ a b, a ≠ b ∧ u h a = u h i ∧ u h b = u h i) →
      (∃ b, u k b = u h i) →
      ((∀ j, c j ≠ u h i) ∨ ∃ a b, a ≠ b ∧ u k a = u h i ∧ u k b = u h i) → False)
    (t : Fin 6 → ℚ) (total : ∑ h,t h = 0)
    (cancel : ∀ f : ℚ → ℚ, ∑ h, t h * ∑ i, f (u h i) = 0) : ∀ h, t h = 0 := by
  let C := univ.image c
  let V := C ∪ univ.image (fun p : Fin 6 × Fin 7 => u p.1 p.2)
  let I := fun h z => univ.filter fun i => u h i = z
  let occ := fun h z => ((I h z).card : ℚ)
  let required := fun (h : Fin 6) (z : ℚ) => if z ∈ C.erase (c h) then (1:ℚ) else 0
  let spill := fun h z => occ h z - required h z
  have have_cell (h z) (hz : z ∈ C.erase (c h)) : (I h z).Nonempty := by
    obtain ⟨ne,mem⟩ := mem_erase.mp hz
    obtain ⟨j,_,rfl⟩ := mem_image.mp mem
    obtain ⟨i,hi⟩ := (cover h j).mpr (fun e => ne (congrArg c e))
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  have nonneg (h z) : 0 ≤ spill h z := by
    dsimp only [spill,occ,required]
    by_cases hz : z ∈ C.erase (c h)
    · rw [if_pos hz,sub_nonneg]
      exact_mod_cast card_pos.mpr (have_cell h z hz)
    · rw [if_neg hz,sub_zero]
      positivity
  have active (h z) (nz : spill h z ≠ 0) :
      (∃ i, u h i = z) ∧ ((∀ j, c j ≠ z) ∨ ∃ a b, a ≠ b ∧ u h a = z ∧ u h b = z) := by
    have pos := lt_of_le_of_ne (nonneg h z) (Ne.symm nz)
    change 0 < ((I h z).card : ℚ) - (if z ∈ C.erase (c h) then 1 else 0) at pos
    have hit : 0 < (I h z).card := by
      have hh : 0 < ((I h z).card : ℚ) := by split at pos <;> linarith only [pos]
      exact_mod_cast hh
    obtain ⟨i,hi⟩ := card_pos.mp hit
    have e := (mem_filter.mp hi).2
    refine ⟨⟨i,e⟩,?_⟩
    by_cases hz : z ∈ C
    · right
      have ne : z ≠ c h := fun he => (cover h h).mp ⟨i,e.trans he⟩ rfl
      rw [if_pos (mem_erase.mpr ⟨ne,hz⟩), sub_pos] at pos
      obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp (show 1 < (I h z).card by exact_mod_cast pos)
      exact ⟨a,b,ab,(mem_filter.mp ha).2,(mem_filter.mp hb).2⟩
    · exact Or.inl fun j eq => hz (mem_image.mpr ⟨j,mem_univ _,eq⟩)
  have separate (z : ℚ) :
      (∑ h, |t h| * spill h z) = |∑ h, t h * spill h z| := by
    by_cases live : ∃ h, spill h z ≠ 0
    · obtain ⟨h,hh⟩ := live
      obtain ⟨⟨i,e⟩,eh⟩ := active h z hh
      have unique (k) (ne : k ≠ h) : spill k z = 0 := by
        by_contra hk
        obtain ⟨hit,ek⟩ := active k z hk
        subst z
        exact apart h k ne.symm i eh hit ek
      rw [sum_eq_single h (fun k _ ne => by rw [unique k ne,mul_zero]) (by simp),
          sum_eq_single h (fun k _ ne => by rw [unique k ne,mul_zero]) (by simp),
          abs_mul,abs_of_nonneg (nonneg _ _)]
    · push Not at live
      simp [live]
  have occ_sum (h z) : occ h z = ∑ i, if u h i = z then (1:ℚ) else 0 := by
    rw [sum_boole]
  have mass (h) : ∑ z ∈ V, spill h z = 2 := by
    dsimp only [spill,required]
    simp_rw [occ_sum]
    rw [sum_sub_distrib,sum_comm]
    have val (i) : ∑ z ∈ V, (if u h i = z then (1:ℚ) else 0) = 1 := by
      have m : u h i ∈ V := mem_union_right _ (mem_image.mpr ⟨(h,i),mem_univ _,rfl⟩)
      simp [m]
    have subset : C.erase (c h) ⊆ V := fun x hx => mem_union_left _ (mem_erase.mp hx).2
    have size : C.card = 6 := by rw [show C = univ.image c from rfl,card_image_of_injective _ ci]; simp
    have cm : c h ∈ C := mem_image_of_mem _ (mem_univ _)
    simp_rw [val]
    rw [sum_boole,filter_mem_eq_inter,inter_eq_right.mpr subset,card_erase_of_mem cm,size]
    norm_num
  have erase (z) : (∑ h, t h * spill h z) =
      ∑ h, if c h = z then t h else 0 := by
    have zero := cancel (fun x => if x = z then 1 else 0)
    dsimp only [spill]
    simp_rw [occ_sum,mul_sub]
    rw [sum_sub_distrib,zero]
    have part (h) : t h * required h z =
        t h * (if z ∈ C then 1 else 0) - (if c h = z then t h else 0) := by
      by_cases e : c h = z
      · have hz : z ∈ C := mem_image.mpr ⟨h,mem_univ _,e⟩
        simp [required,e,hz]
      · simp [required,mem_erase,e,Ne.symm e]
    simp_rw [part]
    rw [sum_sub_distrib,← sum_mul,total,zero_mul,zero_sub,zero_sub,neg_neg]
  have abs_part (z) : |∑ h, if c h = z then t h else 0| =
      ∑ h, if c h = z then |t h| else 0 := by
    by_cases hz : ∃ h, c h = z
    · obtain ⟨h,rfl⟩ := hz
      simp [ci.eq_iff]
    · push Not at hz
      simp [hz]
  have v (h) : c h ∈ V := mem_union_left _ (mem_image_of_mem _ (mem_univ _))
  have net : ∑ h, |t h| * 2 = ∑ h, |t h| := by
    calc
      _ = ∑ h, ∑ z ∈ V, |t h| * spill h z := sum_congr rfl fun h _ => by rw [← mul_sum,mass]
      _ = ∑ z ∈ V, ∑ h, if c h = z then |t h| else 0 := by
        rw [sum_comm]
        exact sum_congr rfl fun z _ => by rw [separate,erase,abs_part]
      _ = _ := by rw [sum_comm]; exact sum_congr rfl fun h _ => by simp [v h]
  rw [← sum_mul] at net
  have eq : ∑ h, |t h| = 0 := by linarith only [net]
  exact fun h => abs_eq_zero.mp ((sum_eq_zero_iff_of_nonneg (fun i _ => abs_nonneg (t i))).mp eq h (mem_univ _))


theorem grid_trade (L : Fin 6 → Equiv.Perm (Fin 7)) (f : Fin 7 → Fin 7 → ℚ)
    (t : Fin 6 → ℚ) (vanish : ∀ i j, (∑ h, if L h i = j then t h else 0) = 0) :
    (∑ h, t h * ∑ i, f i (L h i)) = 0 := by
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro i _
  calc
    _ = ∑ h, ∑ j, (if L h i = j then t h else 0) * f i j :=
      sum_congr rfl fun h _ => by simp [ite_mul]
    _ = _ := by
      rw [sum_comm]
      exact sum_eq_zero fun j _ => by rw [← sum_mul,vanish,zero_mul]

theorem three_trades (X Y Z W : Fin 7 → ℚ)
    (P S : Fin 6 → Equiv.Perm (Fin 7))
    (add : ∀ h i, X i + Y (P h i) = X (S h i) + Y (S h i))
    (dual : ∀ h i, Z i + W (P h i) = Z (S h i) + W (S h i))
    (sep : ∀ t : Fin 6 → ℚ, ∑ h, t h = 0 →
      (∀ f : ℚ → ℚ, ∑ h, t h * ∑ i, f (Z i + Y (P h i)) = 0) → ∀ h, t h = 0) :
    let independent := fun L : Fin 6 → Equiv.Perm (Fin 7) =>
      ∀ t : Fin 6 → ℚ, ∑ h, t h = 0 →
        (∀ i j, (∑ h, if L h i = j then t h else 0) = 0) → ∀ h, t h = 0
    independent P ∧ independent S ∧ independent (fun h => (P h).symm.trans (S h)) := by
  refine ⟨?_,?_,?_⟩
  · intro t total vanish
    exact sep t total fun f => grid_trade P (fun i j => f (Z i + Y j)) t vanish
  · intro t total vanish
    apply sep t total
    intro f
    have eq (h i) : Z i + Y (P h i) = Z i - X i + (X (S h i) + Y (S h i)) := by
      linarith only [add h i]
    simp_rw [eq]
    exact grid_trade S (fun i j => f (Z i - X i + (X j + Y j))) t vanish
  · intro t total vanish
    apply sep t total
    intro f
    let E := fun h => (P h).symm.trans (S h)
    have eq (h) : (∑ i, f (Z i + Y (P h i))) =
        ∑ i, f (Z ((P h).symm i) + Y i) := by
      rw [← Equiv.sum_comp (P h) (fun i => f (Z ((P h).symm i) + Y i))]
      simp
    simp_rw [eq]
    have transform (h i) : Z ((P h).symm i) + Y i =
        Z (E h i) + W (E h i) - W i + Y i := by
      have z := dual h ((P h).symm i)
      rw [Equiv.apply_symm_apply] at z
      simp only [E,Equiv.trans_apply]
      linarith only [z]
    simp_rw [transform]
    exact grid_trade E (fun i j => f (Z j + W j - W i + Y i)) t vanish
end J
end

section
namespace J
open Finset Function Module
open scoped Classical


theorem forced_pair (u : Fin 6 → Fin 7 → ℚ) (c : Fin 6 → ℚ)
    (cover : ∀ h j, (∃ i, u h i = c j) ↔ j ≠ h)
    (apart : ∀ h k, h ≠ k → ∀ i,
      ((∀ j, c j ≠ u h i) ∨ ∃ a b, a ≠ b ∧ u h a = u h i ∧ u h b = u h i) →
      (∃ b, u k b = u h i) →
      ((∀ j, c j ≠ u h i) ∨ ∃ a b, a ≠ b ∧ u k a = u h i ∧ u k b = u h i) → False)
    (T : Finset (Fin 6)) (a b : ℚ)
    (pair : ∀ h ∈ T, ∃ i j, i ≠ j ∧ u h i = a ∧ u h j = b) :
    T.card ≤ 4 ∧
    (2 ≤ T.card → ∃ r s : Fin 6, r ∉ T ∧ s ∉ T ∧ r ≠ s ∧ c r = a ∧ c s = b) := by
  by_cases size : 2 ≤ T.card
  · obtain ⟨h,hh,k,hk,ne⟩ := one_lt_card.mp size
    obtain ⟨i,j,ij,hi,hj⟩ := pair h hh
    obtain ⟨v,w,vw,kv,kw⟩ := pair k hk
    have diff : a ≠ b := by
      intro eq
      exact apart h k ne i (Or.inr ⟨i,j,ij,rfl,hj.trans (eq.symm.trans hi.symm)⟩)
        ⟨v,kv.trans hi.symm⟩
        (Or.inr ⟨v,w,vw,kv.trans hi.symm,kw.trans (eq.symm.trans hi.symm)⟩)
    have target (i j) (e : u h i = u k j) : ∃ t, c t = u h i := by
      by_contra! no
      exact apart h k ne i (Or.inl no) ⟨j,e.symm⟩ (Or.inl no)
    obtain ⟨r,hr⟩ := target i v (hi.trans kv.symm)
    obtain ⟨s,hs⟩ := target j w (hj.trans kw.symm)
    have ca := hr.trans hi
    have cb := hs.trans hj
    have rs : r ≠ s := fun e => diff (ca.symm.trans ((congrArg c e).trans cb))
    have nr : r ∉ T := by
      intro yes
      obtain ⟨m,_,_,hm,_⟩ := pair r yes
      exact (cover r r).mp ⟨m,hm.trans ca.symm⟩ rfl
    have ns : s ∉ T := by
      intro yes
      obtain ⟨_,m,_,_,hm⟩ := pair s yes
      exact (cover s s).mp ⟨m,hm.trans cb.symm⟩ rfl
    have bound : 1 < (univ \ T).card := one_lt_card.mpr
      ⟨r,mem_sdiff.mpr ⟨mem_univ _,nr⟩,s,mem_sdiff.mpr ⟨mem_univ _,ns⟩,rs⟩
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin] at bound
    exact ⟨by omega,fun _ => ⟨r,s,nr,ns,rs,ca,cb⟩⟩
  · exact ⟨by omega,fun h => (size h).elim⟩

theorem two_cut (u : Fin 6 → Fin 7 → ℚ) (c : Fin 6 → ℚ)
    (cover : ∀ h j, (∃ i, u h i = c j) ↔ j ≠ h)
    (apart : ∀ h k, h ≠ k → ∀ i,
      ((∀ j, c j ≠ u h i) ∨ ∃ a b, a ≠ b ∧ u h a = u h i ∧ u h b = u h i) →
      (∃ b, u k b = u h i) →
      ((∀ j, c j ≠ u h i) ∨ ∃ a b, a ≠ b ∧ u k a = u h i ∧ u k b = u h i) → False)
    (L : Fin 6 → Equiv.Perm (Fin 7))
    (F : Fin 6 → Equiv.Perm (Fin 7)) (a b : Fin 7 → ℚ)
    (form : ∀ h i, u h (F h i) = a i + b (L h i))
    (i j : Fin 7) (ij : i ≠ j) (closed : ∀ h, L h i ∈ ({i,j} : Finset (Fin 7)) ∧
      L h j ∈ ({i,j} : Finset (Fin 7))) :
    let T := univ.filter fun h => L h i = i
    2 ≤ T.card ∧ T.card ≤ 4 ∧
    ∃ r s t v : Fin 6, r ∉ T ∧ s ∉ T ∧ r ≠ s ∧ t ∈ T ∧ v ∈ T ∧ t ≠ v ∧
      c r + c s = c t + c v ∧
      (∀ h ∈ T, u h (F h i) = c r ∧ u h (F h j) = c s) ∧
      (∀ h ∉ T, u h (F h i) = c t ∧ u h (F h j) = c v) := by
  intro T
  have stay (h) (hh : h ∈ T) : u h (F h i) = a i + b i ∧ u h (F h j) = a j + b j := by
    have e := (mem_filter.mp hh).2
    have f : L h j = j := by
      rcases mem_insert.mp (closed h).2 with f | f
      · exact (ij ((L h).injective (e.trans f.symm))).elim
      · exact mem_singleton.mp f
    rw [form,form,e,f]
    exact ⟨rfl,rfl⟩
  have flip (h) (hh : h ∉ T) : u h (F h i) = a i + b j ∧ u h (F h j) = a j + b i := by
    have e : L h i = j := by
      rcases mem_insert.mp (closed h).1 with f | f
      · exact (hh (mem_filter.mpr ⟨mem_univ _,f⟩)).elim
      · exact mem_singleton.mp f
    have f : L h j = i := by
      rcases mem_insert.mp (closed h).2 with f | f
      · exact f
      · exact (ij ((L h).injective (e.trans (mem_singleton.mp f).symm))).elim
    rw [form,form,e,f]
    exact ⟨rfl,rfl⟩
  obtain ⟨lo,diagonal⟩ := forced_pair u c cover apart T (a i + b i) (a j + b j)
    (fun h hh => ⟨_,_,(F h).injective.ne ij,stay h hh⟩)
  obtain ⟨hi,cross⟩ := forced_pair u c cover apart (univ \ T) (a i + b j) (a j + b i)
    (fun h hh => ⟨_,_,(F h).injective.ne ij,flip h (mem_sdiff.mp hh).2⟩)
  have count : (univ \ T).card = 6 - T.card := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
  obtain ⟨r,s,nr,ns,rs,cr,cs⟩ := diagonal (by omega)
  obtain ⟨t,v,nt,nv,tv,ct,cv⟩ := cross (by omega)
  simp only [mem_sdiff,mem_univ,true_and,not_not] at nt nv
  refine ⟨by omega,lo,r,s,t,v,nr,ns,rs,nt,nv,tv,?_⟩
  rw [cr,cs,ct,cv]
  exact ⟨by ring,stay,flip⟩

end J
end

section
namespace J
open Finset Function Module
open scoped Classical


theorem support_lb (u : Fin 6 → Fin 7 → ℚ) (c : Fin 6 → ℚ)
    (cover : ∀ h j, (∃ i, u h i = c j) ↔ j ≠ h)
    (apart : ∀ h k, h ≠ k → ∀ i,
      ((∀ j, c j ≠ u h i) ∨ ∃ a b, a ≠ b ∧ u h a = u h i ∧ u h b = u h i) →
      (∃ b, u k b = u h i) →
      ((∀ j, c j ≠ u h i) ∨ ∃ a b, a ≠ b ∧ u k a = u h i ∧ u k b = u h i) → False)
    (L : Fin 6 → Equiv.Perm (Fin 7)) (F : Fin 6 → Equiv.Perm (Fin 7))
    (a b : Fin 7 → ℚ) (form : ∀ h i, u h (F h i) = a i + b (L h i)) :
    18 ≤ (univ.image (fun p : Fin 6 × Fin 7 => (p.2,L p.1 p.2))).card := by
  let A := univ.image (fun p : Fin 6 × Fin 7 => (p.2,L p.1 p.2))
  let v := fun p : Fin 7 × Fin 7 => a p.1 + b p.2
  let Z := A.image v
  let C := univ.image c
  let I := fun h z => univ.filter fun i => u h i = z
  let D := fun z => A.filter fun p => v p = z
  have used (h i) : u h i ∈ Z := by
    let j := (F h).symm i
    refine mem_image.mpr ⟨(j,L h j),mem_image.mpr ⟨(h,j),mem_univ _,rfl⟩,?_⟩
    exact (form h j).symm.trans (congrArg (u h) ((F h).apply_symm_apply i))
  have bound (h z) : (I h z).card ≤ (D z).card := by
    let f := fun i => ((F h).symm i,L h ((F h).symm i))
    have inj : Injective f := fun i j e => (F h).symm.injective (congrArg Prod.fst e)
    rw [← card_image_of_injective (I h z) inj]
    apply card_le_card
    intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    exact mem_filter.mpr ⟨mem_image.mpr ⟨(h,(F h).symm i),mem_univ _,rfl⟩,
      (form h ((F h).symm i)).symm.trans
        ((congrArg (u h) ((F h).apply_symm_apply i)).trans (mem_filter.mp hi).2)⟩
  have localBound (z : ℚ) :
      ∑ h, (I h z).card ≤ (D z).card + (if z ∈ C then 4 else 0) := by
    obtain ⟨h,_,top⟩ := exists_max_image (univ : Finset (Fin 6))
      (fun h => (I h z).card) univ_nonempty
    rw [← add_sum_erase _ _ (mem_univ h)]
    apply Nat.add_le_add (bound h z)
    by_cases seen : z ∈ C
    · rw [if_pos seen]
      obtain ⟨j,_,rfl⟩ := mem_image.mp seen
      have miss : I j (c j) = ∅ := by
        apply eq_empty_of_forall_notMem
        exact fun i hi => (cover j j).mp ⟨i,(mem_filter.mp hi).2⟩ rfl
      have hj : h ≠ j := by
        obtain ⟨k,ne⟩ := exists_ne j
        obtain ⟨i,hi⟩ := (cover k j).mpr ne.symm
        intro e
        subst h
        have high := top k (mem_univ k)
        have positive : 0 < (I k (c j)).card :=
          card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
        rw [miss,card_empty] at high
        omega
      rw [← add_sum_erase _ _ (mem_erase.mpr ⟨hj.symm,mem_univ j⟩),miss,card_empty,zero_add]
      have small (k) (hk : k ∈ ((univ : Finset (Fin 6)).erase h).erase j) :
          (I k (c j)).card ≤ 1 := by
        have kh := (mem_erase.mp (mem_erase.mp hk).2).1
        by_contra! big
        obtain ⟨i,hi,t,ht,it⟩ := one_lt_card.mp big
        obtain ⟨r,hr,s,hs,rs⟩ := one_lt_card.mp (big.trans_le (top k (mem_univ k)))
        have e := (mem_filter.mp hi).2
        have fr := (mem_filter.mp hr).2.trans e.symm
        exact apart k h kh i (Or.inr ⟨i,t,it,rfl,(mem_filter.mp ht).2.trans e.symm⟩)
          ⟨r,fr⟩ (Or.inr ⟨r,s,rs,fr,(mem_filter.mp hs).2.trans e.symm⟩)
      apply le_trans (sum_le_sum small)
      rw [sum_const,smul_eq_mul,mul_one,
        card_erase_of_mem (mem_erase.mpr ⟨hj.symm,mem_univ j⟩),
        card_erase_of_mem (mem_univ h),card_univ,Fintype.card_fin]
    · rw [if_neg seen]
      apply le_of_eq
      apply sum_eq_zero
      intro k hk
      by_contra neq
      have pos := Nat.pos_of_ne_zero neq
      obtain ⟨i,hi⟩ := card_pos.mp pos
      obtain ⟨r,hr⟩ := card_pos.mp (pos.trans_le (top k (mem_univ k)))
      have e := (mem_filter.mp hi).2
      have no : ∀ j, c j ≠ u k i := fun j eq => seen (mem_image.mpr ⟨j,mem_univ _,eq.trans e⟩)
      exact apart k h (mem_erase.mp hk).1 i (Or.inl no)
        ⟨r,(mem_filter.mp hr).2.trans e.symm⟩ (Or.inl no)
  have allI (h) : ∑ z ∈ Z, (I h z).card = 7 := by
    have h' := card_eq_sum_card_fiberwise (s := univ) (t := Z) (f := u h)
      (fun i _ => used h i)
    rw [card_univ,Fintype.card_fin] at h'
    exact h'.symm
  have allD : ∑ z ∈ Z, (D z).card = A.card :=
    (card_eq_sum_card_fiberwise (s := A) (t := Z) (f := v)
      (fun _ hp => mem_image_of_mem _ hp)).symm
  have total := sum_le_sum (s := Z) (fun z _ => localBound z)
  rw [sum_comm,sum_add_distrib,allD,← sum_filter,sum_const,smul_eq_mul] at total
  simp_rw [allI] at total
  have cap : (Z.filter fun z => z ∈ C).card ≤ 6 := by
    rw [filter_mem_eq_inter]
    exact (card_le_card inter_subset_right).trans ((card_image_le (s := univ) (f := c)).trans (by simp))
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at total
  change 18 ≤ A.card
  omega


theorem all_support (X Y Z W : Fin 7 → ℚ) (c : Fin 6 → ℚ)
    (P S : Fin 6 → Equiv.Perm (Fin 7))
    (aa : ∀ h i, X i + Y (P h i) = X (S h i) + Y (S h i))
    (bb : ∀ h i, Z i + W (P h i) = Z (S h i) + W (S h i))
    (u : Fin 6 → Fin 7 → ℚ)
    (hh : ∀ h i, u h i = Z i + Y (P h i))
    (cover : ∀ h j, (∃ i, u h i = c j) ↔ j ≠ h)
    (apart : ∀ h k, h ≠ k → ∀ i,
      ((∀ j, c j ≠ u h i) ∨ ∃ a b, a ≠ b ∧ u h a = u h i ∧ u h b = u h i) →
      (∃ b, u k b = u h i) →
      ((∀ j, c j ≠ u h i) ∨ ∃ a b, a ≠ b ∧ u k a = u h i ∧ u k b = u h i) → False) :
    let enough := fun L : Fin 6 → Equiv.Perm (Fin 7) =>
      18 ≤ (univ.image (fun p : Fin 6 × Fin 7 => (p.2,L p.1 p.2))).card
    enough P ∧ enough S ∧ enough (fun h => (P h).symm.trans (S h)) := by
  let idp := fun _ : Fin 6 => Equiv.refl (Fin 7)
  refine ⟨support_lb u c cover apart P idp Z Y hh,?_,?_⟩
  · apply support_lb u c cover apart S idp (fun i => Z i-X i) (fun i => X i+Y i)
    intro h i
    change u h i = _
    rw [hh]
    linarith only [aa h i]
  · let E := fun h => (P h).symm.trans (S h)
    apply support_lb u c cover apart E (fun h => (P h).symm) (fun i => Y i-W i)
      (fun i => Z i+W i)
    intro h i
    have e := bb h ((P h).symm i)
    simp only [hh, E,Equiv.trans_apply,Equiv.apply_symm_apply] at e ⊢
    linarith only [e]


end J
end

section
namespace J
open Finset Function Module
open scoped Classical


/- In a three-element grid with fixed rows and prescribed symbols, two
different matchings on a common column set must use the same cyclic
translates. In particular, at most one column set admits two matchings. -/
set_option maxHeartbeats 900000 in
theorem triple_shape (x y z a b c u v w d : ℚ)
    (xy : x ≠ y) (yz : y ≠ z) (zx : z ≠ x)
    (ab : a ≠ b) (bc : b ≠ c) (ca : c ≠ a)
    (uv : u ≠ v) (vw : v ≠ w) (wu : w ≠ u)
    (ua : u = a ∨ u = b ∨ u = c) (va : v = a ∨ v = b ∨ v = c)
    (wa : w = a ∨ w = b ∨ w = c)
    (ne : ¬(u=a ∧ v=b ∧ w=c))
    (p : x+u=x+a ∨ x+u=y+b ∨ x+u=z+c)
    (q : y+v=x+a ∨ y+v=y+b ∨ y+v=z+c)
    (r : z+w=x+a ∨ z+w=y+b ∨ z+w=z+c)
    (moment : (x+a)^2 + (y+b)^2 + (z+c)^2 = (x+u)^2 + (y+v)^2 + (z+w)^2)
    (shift : a+b+c = x+y+z+3*d) :
    ((a = y+d ∧ b = z+d ∧ c = x+d) ∧ (u = z+d ∧ v = x+d ∧ w = y+d)) ∨
    ((a = z+d ∧ b = x+d ∧ c = y+d) ∧ (u = y+d ∧ v = z+d ∧ w = x+d)) := by
  have perm : (u=a ∧ v=c ∧ w=b) ∨ (u=b ∧ v=a ∧ w=c) ∨
      (u=c ∧ v=b ∧ w=a) ∨ (u=b ∧ v=c ∧ w=a) ∨ (u=c ∧ v=a ∧ w=b) := by
    grind only
  rcases perm with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
    ⟨e,f,g⟩ | ⟨e,f,g⟩
  · exfalso
    apply mul_ne_zero (sub_ne_zero.mpr yz) (sub_ne_zero.mpr bc)
    linear_combination moment / 2
  · exfalso
    apply mul_ne_zero (sub_ne_zero.mpr xy) (sub_ne_zero.mpr ab)
    linear_combination moment / 2
  · exfalso
    apply mul_ne_zero (sub_ne_zero.mpr zx) (sub_ne_zero.mpr ca)
    linear_combination moment / 2
  · have s : x+u=z+c := p.resolve_left (by rw [e]; exact fun h => ab (add_left_cancel h).symm)
        |>.resolve_left (by rw [e]; exact fun h => xy (add_right_cancel h))
    have t : y+v=x+a := q.resolve_right (by
      rw [f]
      exact not_or.mpr ⟨fun h => bc (add_left_cancel h).symm,fun h => yz (add_right_cancel h)⟩)
    left
    refine ⟨⟨?_,?_,?_⟩,⟨?_,?_,?_⟩⟩ <;> linarith only [s,t,e,f,g,shift]
  · have s : x+u=y+b := (p.resolve_left (by rw [e]; exact fun h => ca (add_left_cancel h))).resolve_right
      (by rw [e]; exact fun h => zx (add_right_cancel h).symm)
    have t : z+w=x+a := r.resolve_right (by
      rw [g]
      exact not_or.mpr ⟨fun h => yz (add_right_cancel h).symm,fun h => bc (add_left_cancel h)⟩)
    right
    refine ⟨⟨?_,?_,?_⟩,⟨?_,?_,?_⟩⟩ <;> linarith only [s,t,e,f,g,shift]

theorem three_perm {α : Type} (x y z : α) (r s t : α)
    (rs : r ≠ s) (st : s ≠ t) (tr : t ≠ r)
    (ir : r = x ∨ r = y ∨ r = z) (is' : s = x ∨ s = y ∨ s = z)
    (it : t = x ∨ t = y ∨ t = z) :
    (r=x ∧ s=y ∧ t=z) ∨ (r=x ∧ s=z ∧ t=y) ∨ (r=y ∧ s=x ∧ t=z) ∨
    (r=y ∧ s=z ∧ t=x) ∨ (r=z ∧ s=x ∧ t=y) ∨ (r=z ∧ s=y ∧ t=x) := by
  grind only

theorem cycle_anchor (S : Fin 6 → Equiv.Perm (Fin 7)) (id : S 0 = Equiv.refl _)
    (mv : ∀ i, ∃ h, S h i ≠ i)
    (i j k : Fin 7) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (st : ∀ h l, S h l ∈ ({i,j,k} : Finset (Fin 7)) ↔ l ∈ ({i,j,k} : Finset (Fin 7))) :
    ∃ h g, S h i ≠ S g i ∧ S h j ≠ S g j ∧ S h k ≠ S g k := by
  have p (h) (l) (hl : l ∈ ({i,j,k} : Finset (Fin 7))) :
      S h l = i ∨ S h l = j ∨ S h l = k := by
    simpa only [mem_insert,mem_singleton] using (st h l).mpr hl
  have perm (h) := three_perm i j k _ _ _ ((S h).injective.ne ij) ((S h).injective.ne jk)
    ((S h).injective.ne ki) (p h i (by simp)) (p h j (by simp)) (p h k (by simp))
  by_contra! bad
  have base (h) : S h i = i ∨ S h j = j ∨ S h k = k := by
    have a := bad h 0
    rw [id] at a
    change S h i ≠ i → S h j ≠ j → S h k = k at a
    exact or_iff_not_imp_left.mpr fun b => or_iff_not_imp_left.mpr (a b)
  obtain ⟨a,ha⟩ := mv i
  obtain ⟨b,hb⟩ := mv j
  obtain ⟨c,hc⟩ := mv k
  have p1 := perm a
  have p2 := perm b
  have p3 := perm c
  have b1 := base a
  have b2 := base b
  have b3 := base c
  have ab := bad a b
  have ac := bad a c
  have bc := bad b c
  grind only

/- A four-position complement determines the cyclic order of the remaining
three labels, up to the two possible orientations. -/
set_option maxHeartbeats 1400000 in
theorem same_complement (P S : Fin 6 → Equiv.Perm (Fin 7))
    (X Y : Fin 7 → ℚ) (xi : Injective X) (yi : Injective Y) (inj : Injective P)
    (add : ∀ h i, X i + Y (P h i) = X (S h i) + Y (S h i))
    (i j k : Fin 7) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (st : ∀ h l, S h l ∈ ({i,j,k} : Finset (Fin 7)) ↔ l ∈ ({i,j,k} : Finset (Fin 7)))
    (g h : Fin 6) (gh : g ≠ h)
    (same : ∀ l, l ∉ ({i,j,k} : Finset (Fin 7)) → P g l = P h l) :
    let d := (Y i+Y j+Y k-(X i+X j+X k))/3
    let plus := fun f => Y (P f i) = X j+d ∧ Y (P f j) = X k+d ∧ Y (P f k) = X i+d
    let minus := fun f => Y (P f i) = X k+d ∧ Y (P f j) = X i+d ∧ Y (P f k) = X j+d
    (plus g ∧ minus h) ∨ (minus g ∧ plus h) := by
  intro d plus minus
  let T : Finset (Fin 7) := {i,j,k}
  have im (f : Fin 6) : T.image (S f) = T := by
    ext l
    constructor
    · intro ht
      obtain ⟨m,hm,rfl⟩ := mem_image.mp ht
      exact (st f m).mpr hm
    · intro hl
      exact mem_image.mpr ⟨(S f).symm l,(st f _).mp (by rwa [Equiv.apply_symm_apply]),
        (S f).apply_symm_apply l⟩
  have sum (f : Fin 6) (F : ℚ → ℚ) :
      F (X i + Y (P f i)) + F (X j + Y (P f j)) + F (X k + Y (P f k)) =
      F (X i + Y i) + F (X j + Y j) + F (X k + Y k) := by
    let a := fun m => F (X m + Y m)
    have e := sum_image (f := a) (show Set.InjOn (S f) ↑T from (S f).injective.injOn)
    rw [im] at e
    simp only [T,sum_insert (show i ∉ ({j,k} : Finset (Fin 7)) by simp [ij,ki.symm]),
      sum_pair jk,a] at e
    simp only [add,add_assoc]
    exact e.symm
  have rel (l) (hl : l ∈ T) :
      Y (P h l)=Y (P g i) ∨ Y (P h l)=Y (P g j) ∨ Y (P h l)=Y (P g k) := by
    let m := (P g).symm (P h l)
    have e : P g m = P h l := (P g).apply_symm_apply _
    have hm : m ∈ T := by
      by_contra n
      have z := (P h).injective ((same m n).symm.trans e)
      exact n (z.symm ▸ hl)
    rw [← e]
    simp only [T,mem_insert,mem_singleton] at hm
    rcases hm with a|a|a <;> simp [a]
  have sr (l) (hl : l ∈ T) :
      X l + Y (P h l) = X i + Y (P g i) ∨
      X l + Y (P h l) = X j + Y (P g j) ∨
      X l + Y (P h l) = X k + Y (P g k) := by
    have ht : S h l ∈ T.image (S g) := by rw [im]; exact (st h l).mpr hl
    obtain ⟨m,hm,e⟩ := mem_image.mp ht
    simp only [T,mem_insert,mem_singleton] at hm
    simp only [add,← e]
    rcases hm with a|a|a <;> simp [a]
  have ne : ¬(Y (P h i) = Y (P g i) ∧ Y (P h j) = Y (P g j) ∧ Y (P h k) = Y (P g k)) := by
    rintro ⟨a,b,c⟩
    apply gh
    apply inj
    apply Equiv.ext
    intro l
    by_cases hl : l ∈ T
    · simp only [T,mem_insert,mem_singleton] at hl
      rcases hl with rfl|rfl|rfl
      · exact yi a.symm
      · exact yi b.symm
      · exact yi c.symm
    · exact same l hl
  have s := sum g (fun t => t)
  have shift : Y (P g i) + Y (P g j) + Y (P g k) = X i + X j + X k + 3*d := by
    dsimp only [d]
    linarith only [s]
  have moment := (sum g (fun x => x^2)).trans (sum h (fun x => x^2)).symm
  have pg : Injective (fun x => Y (P g x)) := yi.comp (P g).injective
  have ph : Injective (fun x => Y (P h x)) := yi.comp (P h).injective
  exact triple_shape _ _ _ _ _ _ _ _ _ d (xi.ne ij) (xi.ne jk) (xi.ne ki)
    (pg.ne ij) (pg.ne jk) (pg.ne ki) (ph.ne ij) (ph.ne jk) (ph.ne ki)
    (rel i (by simp [T])) (rel j (by simp [T])) (rel k (by simp [T])) ne
    (sr i (by simp [T])) (sr j (by simp [T])) (sr k (by simp [T])) moment shift

/- A four-term trade would give a nonzero affine relation. -/
theorem no_rectangle (P : Fin 6 → Equiv.Perm (Fin 7))
    (ind : ∀ t : Fin 6 → ℚ, ∑ h, t h = 0 →
      (∀ i j, (∑ h, if P h i = j then t h else 0) = 0) → ∀ h, t h = 0)
    (a b c d : Fin 6) (ab : a ≠ b)
    (switches : ∀ i, (P a i = P b i ∧ P c i = P d i) ∨
      (P a i = P c i ∧ P b i = P d i)) : a = c := by
  let δ := fun h k : Fin 6 => if h=k then (1:ℚ) else 0
  let t := fun h => δ h a - δ h b - δ h c + δ h d
  have zero : ∑ h, t h = 0 := by
    simp [t,δ,sum_sub_distrib,sum_add_distrib]
  have val (i j k) : (∑ h, if P h i = j then δ h k else 0) =
      (if P k i = j then (1:ℚ) else 0) := by
    rw [sum_eq_single k]
    · simp [δ]
    · intro l _ lk
      simp [δ,lk]
    · simp
  have rel (i j) : (∑ h, if P h i = j then t h else 0) = 0 := by
    have expand (h : Fin 6) :
        (if P h i = j then t h else 0) =
          (if P h i = j then δ h a else 0) - (if P h i = j then δ h b else 0) -
          (if P h i = j then δ h c else 0) + (if P h i = j then δ h d else 0) := by
      by_cases e : P h i = j <;> simp [t,e]
    simp_rw [expand]
    rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib,val,val,val,val]
    rcases switches i with ⟨p,q⟩|⟨p,q⟩ <;> rw [p,q] <;> ring
  have h := ind t zero rel a
  by_contra ac
  by_cases ad : a = d
  · subst d
    norm_num [t,δ,ab,ac] at h
  · norm_num [t,δ,ab,ac,ad] at h

set_option maxHeartbeats 1400000 in
theorem five_large (P S : Fin 6 → Equiv.Perm (Fin 7))
    (X Y : Fin 7 → ℚ) (xi : Injective X) (yi : Injective Y) (inj : Injective P)
    (add : ∀ h i, X i + Y (P h i) = X (S h i) + Y (S h i))
    (i j k : Fin 7) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (st : ∀ h l, S h l ∈ ({i,j,k} : Finset (Fin 7)) ↔ l ∈ ({i,j,k} : Finset (Fin 7)))
    (ind : ∀ t : Fin 6 → ℚ, ∑ h, t h = 0 →
      (∀ i j, (∑ h, if P h i = j then t h else 0) = 0) → ∀ h, t h = 0) :
    let T := ({i,j,k} : Finset (Fin 7))
    let big := fun h (a : ↥(univ \ T)) => P h a
    5 ≤ (univ.image big).card := by
  intro T big
  let d := (Y i+Y j+Y k-(X i+X j+X k))/3
  let plus := fun f => Y (P f i) = X j+d ∧ Y (P f j) = X k+d ∧ Y (P f k) = X i+d
  let minus := fun f => Y (P f i) = X k+d ∧ Y (P f j) = X i+d ∧ Y (P f k) = X j+d
  have outside {p q} (h : big p = big q) (l : Fin 7) (hl : l ∉ T) : P p l = P q l :=
    congrFun h ⟨l,mem_sdiff.mpr ⟨mem_univ _,hl⟩⟩
  have orient {p q} (ne : p ≠ q) (same : big p = big q) :
      (plus p ∧ minus q) ∨ (minus p ∧ plus q) :=
    same_complement P S X Y xi yi inj add i j k ij jk ki st p q ne (outside same)
  have left {p q} (hp : plus p) (hq : plus q) (l : Fin 7) (hl : l ∈ T) : P p l = P q l := by
    apply yi
    simp only [T,mem_insert,mem_singleton] at hl
    rcases hl with rfl | rfl | rfl
    · exact hp.1.trans hq.1.symm
    · exact hp.2.1.trans hq.2.1.symm
    · exact hp.2.2.trans hq.2.2.symm
  have right {p q} (hp : minus p) (hq : minus q) (l : Fin 7) (hl : l ∈ T) :
      P p l = P q l := by
    apply yi
    simp only [T,mem_insert,mem_singleton] at hl
    rcases hl with rfl | rfl | rfl
    · exact hp.1.trans hq.1.symm
    · exact hp.2.1.trans hq.2.1.symm
    · exact hp.2.2.trans hq.2.2.symm
  have unique {a b c e} (ab : a ≠ b) (ha : plus a) (hb : minus b)
      (same : big a = big b) (hc : plus c) (he : minus e) (same' : big c = big e) :
      a = c := by
    apply no_rectangle P ind a b c e ab
    intro l
    by_cases mem : l ∈ T
    · exact Or.inr ⟨left ha hc l mem,right hb he l mem⟩
    · exact Or.inl ⟨outside same l mem,outside same' l mem⟩
  have finish (a b) (ab : a ≠ b) (ha : plus a) (hb : minus b) (same : big a = big b) :
      5 ≤ (univ.image big).card := by
    have ib : Set.InjOn big ↑(univ.erase a) := by
      intro c hc e he eq
      by_contra ce
      rcases orient ce eq with ⟨u,v⟩ | ⟨u,v⟩
      · exact (mem_erase.mp hc).1 (unique ab ha hb same u v eq).symm
      · exact (mem_erase.mp he).1 (unique ab ha hb same v u eq.symm).symm
    have le := card_le_card (image_mono (f := big) (erase_subset a univ))
    rwa [card_image_iff.mpr ib,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at le
  by_cases ok : Function.Injective big
  · rw [card_image_of_injective _ ok,card_univ,Fintype.card_fin]
    decide
  · unfold Function.Injective at ok
    push Not at ok
    obtain ⟨a,b,same,ab⟩ := ok
    rcases orient ab same with ⟨u,v⟩|⟨u,v⟩
    · exact finish a b ab u v same
    · exact finish b a ab.symm v u same.symm
end J
end

section
namespace J
open Finset Function Module
open scoped Classical


theorem cut_total {T : Finset (Fin 7)} {p : Equiv.Perm (Fin 7)} (Y : Fin 7 → ℚ)
    (st : ∀ l, p l ∈ T ↔ l ∈ T) :
    (∑ l ∈ T, Y (p l)) = ∑ l ∈ T, Y l := by
  have im : T.image p = T := by
    ext l
    constructor
    · intro ht
      obtain ⟨m,hm,rfl⟩ := mem_image.mp ht
      exact (st m).mpr hm
    · intro hl
      exact mem_image.mpr ⟨p.symm l,(st _).mp (by rwa [Equiv.apply_symm_apply]),
        p.apply_symm_apply l⟩
  have a := sum_image (f := Y) (show Set.InjOn p ↑T from p.injective.injOn)
  rw [im] at a
  exact a.symm

theorem stable_sum {T : Finset (Fin 7)} {p s : Equiv.Perm (Fin 7)}
    (X Y : Fin 7 → ℚ) (add : ∀ l, X l + Y (p l) = X (s l) + Y (s l))
    (st : (∀ l, p l ∈ T ↔ l ∈ T) ∨ (∀ l, s l ∈ T ↔ l ∈ T)) :
    (∑ l ∈ T, Y (p l)) = ∑ l ∈ T, Y l := by
  rcases st with st|st
  · exact cut_total Y st
  · have a := cut_total (fun l => X l + Y l) st
    simp only [←add,sum_add_distrib,add_right_inj] at a
    exact a

end J
end

section
namespace J
open Finset Function
open scoped Classical


theorem avoid {I : Type} (s : Finset (I → ℚ)) :
    ∃ f : (I → ℚ) →ₗ[ℚ] ℚ, ∀ x ∈ s, x ≠ 0 → f x ≠ 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert x s _ ih =>
    obtain ⟨f,hf⟩ := ih
    by_cases hz : x = 0
    · refine ⟨f,?_⟩
      intro y hy ny
      exact hf y ((mem_insert.mp hy).resolve_left (fun e => ny (e.trans hz))) ny
    have a : ∃ i, x i ≠ 0 := by
      by_contra! h
      exact hz (funext h)
    obtain ⟨i,hi⟩ := a
    let b := (insert x s).image (fun z => -(f z) / z i)
    obtain ⟨t,ht⟩ := Infinite.exists_notMem_finset b
    refine ⟨f + t • (LinearMap.proj i : (I → ℚ) →ₗ[ℚ] ℚ),?_⟩
    intro y hy ny eq
    change f y + t * y i = 0 at eq
    by_cases yi : y i = 0
    · rw [yi,mul_zero,add_zero] at eq
      exact hf y ((mem_insert.mp hy).resolve_left (fun e => hi (e ▸ yi))) ny eq
    · apply ht
      exact mem_image.mpr ⟨y,hy, (div_eq_iff yi).mpr (by linarith only [eq])⟩

theorem rational_projection {I : Type} (s : Finset (I → ℚ)) :
    ∃ f : (I → ℚ) →ₗ[ℚ] ℚ, Set.InjOn f ↑s := by
  obtain ⟨f,hf⟩ := avoid ((s ×ˢ s).image (fun z => z.1 - z.2))
  refine ⟨f,?_⟩
  intro x hx y hy hxy
  by_contra ne
  exact hf (x-y) (mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩)
    (sub_ne_zero.mpr ne) (by rw [map_sub,hxy,sub_self])

end J
end

section
namespace J.Projection
open Function
open scoped Classical

abbrev H := Fin 6
abbrev I := Fin 7
abbrev Tab (D : Type) := H → I → D

variable {D : Type} {u : Tab D} {e : D → ℚ} {c : H → ℚ}

structure Fits (u : Tab D) (e : D → ℚ) (c : H → ℚ) : Prop where
  cover : ∀ h j, (∃ i, e (u h i) = c j) ↔ j ≠ h
  apart : ∀ h k, h ≠ k → ∀ i,
      ((∀ j, c j ≠ e (u h i)) ∨
        ∃ a b, a ≠ b ∧ e (u h a) = e (u h i) ∧ e (u h b) = e (u h i)) →
      (∃ b, e (u k b) = e (u h i)) →
      ((∀ j, c j ≠ e (u h i)) ∨
        ∃ a b, a ≠ b ∧ e (u k a) = e (u h i) ∧ e (u k b) = e (u h i)) → False

def hit (u : Tab D) (x : D) (h : H) : Prop := ∃ i, u h i = x
def twice (u : Tab D) (x : D) (h : H) : Prop :=
  ∃ i j, i ≠ j ∧ u h i = x ∧ u h j = x
def shared (u : Tab D) (x : D) : Prop :=
  ∃ h k, h ≠ k ∧ hit u x h ∧ hit u x k
def exactMask (u : Tab D) (x : D) (a : H) : Prop :=
  ∀ h, hit u x h ↔ a ≠ h
def single (u : Tab D) (x : D) (a : H) : Prop :=
  ∀ h, hit u x h ↔ a = h
def repeatMask (u : Tab D) (x y : D) (h : H) : Prop :=
  twice u x h ∨ twice u y h ∨ hit u x h ∧ hit u y h
def okMerge (u : Tab D) (x y : D) : Prop :=
  (∃ h, ¬hit u x h ∧ ¬hit u y h) ∧
  ∀ h k, repeatMask u x y h → repeatMask u x y k → h = k

theorem target (m : Fits u e c) {x : D} (hs : shared u x) : ∃ a, e x = c a := by
  obtain ⟨h,k,hk,⟨i,hi⟩,⟨j,hj⟩⟩ := hs
  by_contra! n
  have out : ∀ a, c a ≠ e (u h i) := fun a => by rw [hi]; exact (n a).symm
  exact m.apart h k hk i (.inl out) ⟨j,by rw [hi,hj]⟩ (.inl out)

theorem missing (m : Fits u e c) {x : D} {a : H} (ha : e x = c a) : ¬hit u x a := by
  rintro ⟨i,hi⟩
  exact (m.cover a a).mp ⟨i, by rw [hi,ha]⟩ rfl

theorem no_full (m : Fits u e c) (x : D) (hs : ∀ h, hit u x h) : False := by
  obtain ⟨a,ha⟩ := target m (x:=x) ⟨0,1,by decide,hs _,hs _⟩
  exact missing m ha (hs _)

theorem twice_unique (m : Fits u e c) {x : ℚ} (h k : H)
    (lh : ∃ i j, i ≠ j ∧ e (u h i) = x ∧ e (u h j) = x)
    (lk : ∃ i j, i ≠ j ∧ e (u k i) = x ∧ e (u k j) = x) : h = k := by
  obtain ⟨i,j,ij,hi,hj⟩ := lh
  obtain ⟨a,b,ab,ka,kb⟩ := lk
  by_contra hk
  exact m.apart h k hk i (.inr ⟨i,j,ij,rfl,hj.trans hi.symm⟩)
    ⟨a,ka.trans hi.symm⟩ (.inr ⟨a,b,ab,ka.trans hi.symm,kb.trans hi.symm⟩)

theorem merge_ok (m : Fits u e c) {x y : D} (ne : x ≠ y) (eq : e x = e y) :
    okMerge u x y := by
  constructor
  · by_cases h : ∃ a, e x = c a
    · obtain ⟨a,ha⟩ := h
      exact ⟨a,missing m ha,missing m (eq.symm.trans ha)⟩
    · push Not at h
      have one : ∀ a, hit u x a ∨ hit u y a → ∃ i, e (u a i) = e x := by
        rintro a (⟨i,hi⟩|⟨i,hi⟩)
        · exact ⟨i,by rw [hi]⟩
        · exact ⟨i,by rw [hi,eq]⟩
      by_contra! bad
      have all (a : H) : hit u x a ∨ hit u y a := by
        by_cases hx : hit u x a
        · exact .inl hx
        · exact .inr (bad a hx)
      obtain ⟨i,hi⟩ := one 0 (all 0)
      obtain ⟨j,hj⟩ := one 1 (all 1)
      have out : ∀ a, c a ≠ e (u 0 i) := fun a => by rw [hi]; exact (h a).symm
      exact m.apart 0 1 (by decide) i (.inl out) ⟨j,hj.trans hi.symm⟩ (.inl out)
  · have rep (h) (r : repeatMask u x y h) :
        ∃ i j, i ≠ j ∧ e (u h i) = e x ∧ e (u h j) = e x := by
      rcases r with ⟨i,j,ij,hi,hj⟩|⟨i,j,ij,hi,hj⟩|⟨⟨i,hi⟩,⟨j,hj⟩⟩
      · exact ⟨i,j,ij,by rw [hi],by rw [hj]⟩
      · exact ⟨i,j,ij,by rw [hi,eq],by rw [hj,eq]⟩
      · exact ⟨i,j,by rintro rfl; exact ne (hi.symm.trans hj),by rw [hi],by rw [hj,eq]⟩
    exact fun h k hh hk => twice_unique m h k (rep h hh) (rep k hk)

theorem forced (m : Fits u e c) {x : D} {a : H} (hx : exactMask u x a) :
    e x = c a := by
  have two : ∀ a : H, ∃ h k : H, h ≠ k ∧ a ≠ h ∧ a ≠ k := by decide
  obtain ⟨h,k,hk,ah,ak⟩ := two a
  obtain ⟨b,hb⟩ := target m (x:=x) ⟨h,k,hk,(hx h).mpr ah,(hx k).mpr ak⟩
  have ab : a = b := by_contra fun n => missing m hb ((hx b).mpr n)
  rw [ab,hb]

theorem pair_forced (m : Fits u e c) {x y : D} {a : H}
    (hx : exactMask u x a) (hy : exactMask u y a) : e x = e y :=
  (forced m hx).trans (forced m hy).symm

theorem grow (m : Fits u e c) {x : D} (hs : shared u x)
    (p q : H) (pq : p ≠ q) (hp : ¬hit u x p) (hq : ¬hit u x q) :
    ∃ y, (hit u y p ∨ hit u y q) ∧ x ≠ y ∧ okMerge u x y ∧ e x = e y := by
  obtain ⟨a,ha⟩ := target m hs
  have one : ∃ h, (h = p ∨ h = q) ∧ a ≠ h := by
    by_cases ap : a = p
    · exact ⟨q,.inr rfl,ap.symm ▸ pq⟩
    · exact ⟨p,.inl rfl,ap⟩
  obtain ⟨h,hh,ah⟩ := one
  obtain ⟨i,hi⟩ := (m.cover h a).mpr ah
  have ne : x ≠ u h i := by
    rintro rfl
    rcases hh with rfl|rfl
    · exact hp ⟨i,rfl⟩
    · exact hq ⟨i,rfl⟩
  refine ⟨u h i,?_,ne,merge_ok m ne (ha.trans hi.symm),ha.trans hi.symm⟩
  rcases hh with rfl|rfl
  · exact .inl ⟨i,rfl⟩
  · exact .inr ⟨i,rfl⟩

theorem new_target (m : Fits u e c)
    (complete : ∀ x, shared u x → ∃ a, exactMask u x a)
    (a : H) (absent : ∀ x, ¬exactMask u x a)
    (p q : H) (pq : p ≠ q) (ap : a ≠ p) (aq : a ≠ q) :
    ∃ x y, single u x p ∧ single u y q ∧ x ≠ y ∧ okMerge u x y ∧ e x = e y := by
  have one (h : H) (ah : a ≠ h) : ∃ x, single u x h ∧ e x = c a := by
    obtain ⟨i,hi⟩ := (m.cover h a).mpr ah
    refine ⟨u h i,?_,hi⟩
    intro k
    constructor
    · intro hk
      by_contra ne
      obtain ⟨b,hb⟩ := complete (u h i) ⟨h,k,ne,⟨i,rfl⟩,hk⟩
      have ba : b = a := by_contra fun n => missing m hi ((hb a).mpr n)
      exact absent _ (ba ▸ hb)
    · rintro rfl
      exact ⟨i,rfl⟩
  obtain ⟨x,hx,xe⟩ := one p ap
  obtain ⟨y,hy,ye⟩ := one q aq
  have ne : x ≠ y := by
    rintro rfl
    exact pq ((hx q).mp ((hy q).mpr rfl))
  exact ⟨x,y,hx,hy,ne,merge_ok m ne (xe.trans ye.symm),xe.trans ye.symm⟩

theorem transfer {E : Type} (m : Fits u e c) (g : D → E) (e' : E → ℚ)
    (r : ℚ → ℚ) (ri : Injective r)
    (same : ∀ h i, e' (g (u h i)) = r (e (u h i))) :
    Fits (fun h i => g (u h i)) e' (r ∘ c) := by
  constructor
  · simp only [Function.comp_apply,same,ri.eq_iff]
    exact m.cover
  · simp only [Function.comp_apply,same,ri.eq_iff,Ne]
    exact m.apart

theorem no_repeats (m : Fits u e c) {x : D} {h k : H}
    (hh : twice u x h) (hk : twice u x k) : h = k := by
  have lift (p : H) (a : twice u x p) :
      ∃ i j, i ≠ j ∧ e (u p i) = e x ∧ e (u p j) = e x := by
    obtain ⟨i,j,ij,hi,hj⟩ := a
    exact ⟨i,j,ij,congrArg e hi,congrArg e hj⟩
  exact twice_unique m h k (lift h hh) (lift k hk)

-- Equality permits elimination by cross multiplication at any nonzero pivot.
variable {F : Type} [AddCommGroup F] [Module ℚ F]

def project (x y : F) (p : F → ℚ) (z : F) : F :=
  p (x - y) • z - p z • (x - y)

theorem pivot {v : Tab F} (f : F →ₗ[ℚ] ℚ) (m : Fits v f c)
    (x y : F) (eq : f x = f y) (p : F → ℚ) (good : p (x - y) ≠ 0) :
    Fits (fun h i => project x y p (v h i)) f (fun j => p (x-y) * c j) := by
  apply transfer m (project x y p) f (fun z => p (x-y) * z)
    (fun _ _ h => mul_left_cancel₀ good h)
  intro h i
  simp [project,map_sub,map_smul,eq]

/- Every nonterminal branch forces one admissible equality. -/
inductive Choice (u : Tab D) : (D → D → Prop) → Prop
  | forced (x y : D) (a : H) (ne : x ≠ y) (hx : exactMask u x a) (hy : exactMask u y a) :
      Choice u (fun l r => l = x ∧ r = y)
  | sparse (x : D) (hs : shared u x) (p q : H) (pq : p ≠ q)
      (hp : ¬hit u x p) (hq : ¬hit u x q) :
      Choice u (fun l r => l = x ∧ (hit u r p ∨ hit u r q))
  | fresh (complete : ∀ x, shared u x → ∃ a, exactMask u x a)
      (a : H) (absent : ∀ x, ¬exactMask u x a)
      (p q : H) (pq : p ≠ q) (ap : a ≠ p) (aq : a ≠ q) :
      Choice u (fun l r => single u l p ∧ single u r q)

theorem choose_branch {B : D → D → Prop} (m : Fits u e c) (b : Choice u B) :
    ∃ x y, B x y ∧ x ≠ y ∧ okMerge u x y ∧ e x = e y := by
  cases b with
  | forced x y a ne hx hy =>
    have eq := pair_forced m hx hy
    exact ⟨x,y,⟨rfl,rfl⟩,ne,merge_ok m ne eq,eq⟩
  | sparse x hs p q pq hp hq =>
    obtain ⟨y,hy,h⟩ := grow m hs p q pq hp hq
    exact ⟨x,y,⟨rfl,hy⟩,h⟩
  | fresh complete a absent p q pq ap aq =>
    obtain ⟨x,y,hx,hy,h⟩ := new_target m complete a absent p q pq ap aq
    exact ⟨x,y,⟨hx,hy⟩,h⟩

abbrev Legal (D : Type) := (D → ℚ) → Prop
def Refuted (u : Tab D) (L : Legal D) : Prop :=
  ∀ (e : D → ℚ) (c : H → ℚ), L e → Fits u e c → False

theorem full_stop (L : Legal D) (x : D) (every : ∀ h, hit u x h) :
    Refuted u L := fun _ _ _ m => no_full m x every

theorem repeated_stop (L : Legal D) (x : D) (h k : H) (ne : h ≠ k)
    (hh : twice u x h) (hk : twice u x k) :
    Refuted u L := fun _ _ _ m => ne (no_repeats m hh hk)

theorem impossible_stop (L : Legal D) (absurd : ∀ e, ¬L e) : Refuted u L :=
  fun e _ he _ => absurd e he

theorem branch {L : Legal D} {B : D → D → Prop}
    (b : Choice u B)
    (children : ∀ x y, B x y → x ≠ y → okMerge u x y →
      Refuted u (fun e => L e ∧ e x = e y)) :
    Refuted u L := by
  intro e c le m
  obtain ⟨x,y,hxy,ne,ok,eq⟩ := choose_branch m b
  exact children x y hxy ne ok e c ⟨le,eq⟩ m

theorem transition {E : Type} {L : Legal D} {M : Legal E}
    (g : D → E)
    (advance : ∀ e, L e → ∃ f r, M f ∧ Injective r ∧
      ∀ h i, f (g (u h i)) = r (e (u h i)))
    (child : Refuted (fun h i => g (u h i)) M) : Refuted u L := by
  intro e c le m
  obtain ⟨f,r,mf,ri,same⟩ := advance e le
  exact child f _ mf (transfer m g f r ri same)
end J.Projection
end

section
namespace J.Chart

open Function J.Projection

variable {A B C D : Type}
  [AddCommGroup A] [Module ℚ A] [AddCommGroup B] [Module ℚ B]
  [AddCommGroup C] [Module ℚ C] [AddCommGroup D] [Module ℚ D]

/- Projected values use independent linear functionals on row and column forms.
The extra relative shift of the two row blocks can be a row coordinate. -/
def Feasible (X : I → A) (Y : I → B) (P : Tab I) : Prop :=
  ∃ (f : A →ₗ[ℚ] ℚ) (g : B →ₗ[ℚ] ℚ) (c : H → ℚ),
    Injective (f ∘ X) ∧ Injective (g ∘ Y) ∧
    Fits (fun h i => f (X i) + g (Y (P h i))) id c

/- Relabelling the six matchings permutes the omissions. Each matching
may reorder its own seven entries. An injective transform preserves ties. -/
theorem reorder {u v : Tab ℚ} {c : H → ℚ} (m : Fits u id c)
    (p : Equiv.Perm H) (a : H → Equiv.Perm I)
    (r : ℚ → ℚ) (inj : Injective r)
    (h : ∀ k i, v k i = r (u (p k) (a k i))) :
    Fits v id (fun k => r (c (p k))) := by
  constructor
  · intro k j
    simp only [id_eq,h,inj.eq_iff]
    constructor
    · rintro ⟨i,hi⟩ eq
      exact (m.cover (p k) (p j)).mp ⟨a k i,hi⟩ (congrArg p eq)
    · intro ne
      obtain ⟨i,hi⟩ := (m.cover (p k) (p j)).mpr (p.injective.ne ne)
      exact ⟨(a k).symm i,by rw [Equiv.apply_symm_apply]; exact hi⟩
  · intro k l kl i h1 h2 h3
    simp only [id_eq,h,inj.eq_iff] at h1 h2 h3
    apply m.apart (p k) (p l) (p.injective.ne kl) (a k i)
    · rcases h1 with nt|⟨x,y,ne,hx,hy⟩
      · exact .inl (fun j => by simpa only [Equiv.apply_symm_apply,id_eq,ne_eq,inj.eq_iff] using nt (p.symm j))
      · exact .inr ⟨a k x,a k y,(a k).injective.ne ne,hx,hy⟩
    · obtain ⟨j,hj⟩ := h2
      exact ⟨a l j,hj⟩
    · rcases h3 with nt|⟨x,y,ne,hx,hy⟩
      · exact .inl (fun j => by simpa only [Equiv.apply_symm_apply,id_eq,ne_eq,inj.eq_iff] using nt (p.symm j))
      · exact .inr ⟨a l x,a l y,(a l).injective.ne ne,hx,hy⟩

/- A larger chart excludes every affine image that preserves the matching
pattern up to permutation. Neither map is required to be invertible. -/
theorem dominate {X : I → A} {Y : I → B} {P : Tab I}
    {U : I → C} {V : I → D} {Q : Tab I}
    (a b : Equiv.Perm I) (p : Equiv.Perm H)
    (F : C →ₗ[ℚ] A) (G : D →ₗ[ℚ] B) (x : A) (y : B)
    (hx : ∀ i, X (a i) = F (U i) + x)
    (hy : ∀ i, Y (b i) = G (V i) + y)
    (hp : ∀ h i, P (p h) (a i) = b (Q h i)) :
    Feasible X Y P → Feasible U V Q := by
  rintro ⟨f,g,c,xi,yi,m⟩
  refine ⟨f.comp F,g.comp G,fun k => c (p k) - (f x + g y),?_,?_,?_⟩
  · intro i j eq
    apply a.injective
    apply xi
    simp only [Function.comp_apply,hx,map_add,LinearMap.comp_apply] at eq ⊢
    rw [eq]
  · intro i j eq
    apply b.injective
    apply yi
    simp only [Function.comp_apply,hy,map_add,LinearMap.comp_apply] at eq ⊢
    rw [eq]
  · apply reorder m p (fun _ => a) (fun z => z - (f x + g y)) (fun _ _ eq => sub_left_inj.mp eq)
    intro k i
    simp only [LinearMap.comp_apply,hx,hp,hy,map_add]
    ring

end J.Chart
end

section
namespace J.Cut
open Finset Function Projection
abbrev Fam := H → Equiv.Perm I
abbrev Seq := I → ℚ
def obeys (P S : Fam) (X Y : Seq) : Prop :=
  ∀ h i, X i + Y (P h i) = X (S h i) + Y (S h i)
def same (A B X Y : Seq) : Prop :=
  ∀ i j k l, A i + B j = A k + B l → X i + Y j = X k + Y l

/- A rational chart retaining just the simultaneous ties. -/
theorem simultaneous (P S : Fam) (X Y Z W : Seq)
    (xi : Injective X) (yi : Injective Y)
    (add : obeys P S X Y) (dual : obeys P S Z W)
    (sz : 6 ≤ (univ.image fun i => (X i + Y i, Z i + W i)).card) :
    ∃ A B, obeys P S A B ∧ Injective A ∧ Injective B ∧
      6 ≤ (univ.image fun i => A i+B i).card ∧
      same A B X Y ∧ same A B Z W := by
  let r := fun i => ![X i,Z i]
  let c := fun j => ![Y j,W j]
  let s := univ.image fun p : I × I => r p.1 + c p.2
  obtain ⟨f,hf⟩ := rational_projection s
  have mem (i j) : r i + c j ∈ s := mem_image.mpr ⟨(i,j),mem_univ _,rfl⟩
  let A := f ∘ r
  let B := f ∘ c
  have law : obeys P S A B := by
    intro h i
    simp only [A,B,comp_apply,← map_add]
    apply congrArg f
    funext k
    fin_cases k
    · exact add h i
    · exact dual h i
  have both (i j k l) (he : A i + B j = A k + B l) : r i + c j = r k + c l :=
    hf (mem i j) (mem k l) (by rw [map_add,map_add]; exact he)
  have l : same A B X Y := fun i j k m he => congrFun (both i j k m he) 0
  have d : same A B Z W := fun i j k m he => congrFun (both i j k m he) 1
  have ai : Injective A := fun i j he =>
    xi (add_right_cancel (l i 0 j 0 (by rw [he])))
  have bi : Injective B := fun i j he =>
    yi (add_left_cancel (l 0 i 0 j (by rw [he])))
  let T := fun i => r i + c i
  let g := fun x : Fin 2 → ℚ => (x 0,x 1)
  have card : 6 ≤ (univ.image T).card := by
    have low : 6 ≤ ((univ.image T).image g).card := by rw [image_image]; exact sz
    exact low.trans card_image_le
  have sub : univ.image T ⊆ s := by
    intro v hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    exact mem i i
  refine ⟨A,B,law,ai,bi,?_,l,d⟩
  have e : (fun i => A i+B i) = f ∘ T := by
    funext i
    simp only [A,B,T,comp_apply,map_add]
  rw [e,←image_image,card_image_iff.mpr (hf.mono sub)]
  exact card

def stable (S : Fam) (T : Finset I) : Prop := ∀ h i, S h i ∈ T ↔ i ∈ T
def used (P : Fam) : Finset (I × I) := univ.image fun p : H × I => (p.2, P p.1 p.2)
def Independent (P : Fam) : Prop :=
  ∀ t : H → ℚ, ∑ h, t h = 0 →
    (∀ i j, (∑ h, if P h i = j then t h else 0) = 0) → ∀ h, t h = 0

structure Scene (T : Finset I) (P S : Fam) (A B X Y Z W : Seq) (c : H → ℚ) : Prop where
  cut : stable S T
  p0 : P 0 = Equiv.refl _
  s0 : S 0 = Equiv.refl _
  move : ∀ i, ∃ h, P h i ≠ i
  ai : Injective A
  bi : Injective B
  count : 6 ≤ (univ.image fun i => A i+B i).card
  law : obeys P S A B
  left : same A B X Y
  right : same A B Z W
  xi : Injective X
  yi : Injective Y
  zi : Injective Z
  wi : Injective W
  ci : Injective c
  fit : Fits (fun h i => Z i + Y (P h i)) id c

def Realised (T : Finset I) : Prop :=
  ∃ P S A B X Y Z W c, Scene T P S A B X Y Z W c

theorem central (T : Finset I) (P S : Fam) (p0 : P 0 = Equiv.refl _)
    (s0 : S 0 = Equiv.refl _) (move : ∀ i, ∃ h, P h i ≠ i)
    (cut : stable S T) (X Y Z W : Seq) (c : H → ℚ)
    (xi : Injective X) (yi : Injective Y) (zi : Injective Z) (wi : Injective W)
    (ci : Injective c) (add : obeys P S X Y) (dual : obeys P S Z W)
    (sz : 6 ≤ (univ.image fun i => (X i + Y i, Z i + W i)).card)
    (fit : Fits (fun h i => Z i + Y (P h i)) id c) : Realised T := by
  obtain ⟨A,B,law,ai,bi,count,l,r⟩ := simultaneous P S X Y Z W xi yi add dual sz
  exact ⟨P,S,A,B,X,Y,Z,W,c,cut,p0,s0,move,ai,bi,count,law,l,r,xi,yi,zi,wi,ci,fit⟩


end J.Cut
end

section
namespace J.Cut
open Finset Function
open scoped Pointwise

def hits (R C : Finset ℚ) (s : ℚ) := C.filter (fun y => s-y ∈ R)

theorem gap_bound (R C S : Finset ℚ) (k : ℕ) (hr : 2 ≤ R.card)
    (hs : S.Nonempty) (k2 : C.card + 2 ≤ 2*k)
    (rich : ∀ s ∈ S, k ≤ (hits R C s).card) :
    (S.card + S.card - 2) * (2*k-C.card) < R.card * R.card - R.card := by
  let D := (S - S).erase 0
  let P := R.offDiag
  let f := fun p : ℚ × ℚ => p.1-p.2
  have big : S.card + S.card - 2 ≤ D.card := by
    have ne : (-S).Nonempty := by simpa using hs
    have h := cauchy_davenport_of_isAddTorsionFree hs ne
    rw [card_neg, ←sub_eq_add_neg] at h
    have lo : (S - S).card - 1 ≤ D.card := pred_card_le_card_erase
    omega
  have weight (d) (hd : d ∈ D) : 2*k-C.card ≤ (P.filter fun p => f p = d).card := by
    obtain ⟨nz,m⟩ := mem_erase.mp hd
    obtain ⟨s,hs,t,ht,rfl⟩ := mem_sub.mp m
    let A := hits R C s
    let B := hits R C t
    have union : A ∪ B ⊆ C := union_subset (filter_subset ..) (filter_subset ..)
    have less := card_le_card union
    have eq := card_union_add_card_inter A B
    have lo : k ≤ A.card := rich s hs
    have hi : k ≤ B.card := rich t ht
    apply le_trans (show 2*k-C.card ≤ (A ∩ B).card by omega)
    apply card_le_card_of_injOn (fun y => (s-y,t-y))
    · intro y hy
      obtain ⟨a,b⟩ := mem_inter.mp hy
      refine mem_filter.mpr ⟨mem_offDiag.mpr ⟨(mem_filter.mp a).2,(mem_filter.mp b).2,?_⟩,?_⟩
      · intro he
        exact nz (sub_eq_zero.mpr (sub_left_inj.mp he))
      · simp only [f]
        ring
    · exact fun _ _ _ _ e => sub_right_inj.mp (congrArg Prod.fst e)
  have bound := sum_le_sum weight
  rw [sum_const,smul_eq_mul,sum_card_fiberwise_eq_card_filter] at bound
  have miss : (P.filter fun p => f p ∈ D) ⊂ P := by
    obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp hr
    obtain ⟨a,ha,bot⟩ := exists_min_image R id ⟨x,hx⟩
    obtain ⟨b,hb,top⟩ := exists_max_image R id ⟨x,hx⟩
    simp only [id_eq] at bot top
    have ab : a ≠ b := by
      intro eq
      exact ne (le_antisymm ((top x hx).trans (eq.ge.trans (bot y hy)))
        ((top y hy).trans (eq.ge.trans (bot x hx))))
    refine ⟨filter_subset ..,?_⟩
    intro full
    have hd : b-a ∈ D :=
      (mem_filter.mp (full (show (b,a) ∈ P from mem_offDiag.mpr ⟨hb,ha,ab.symm⟩))).2
    have one : (P.filter fun p => f p = b-a).card ≤ 1 := by
      apply card_le_one.mpr
      have sole (p : ℚ × ℚ) (hp : p ∈ P.filter fun p => f p = b-a) : p = (b,a) := by
        obtain ⟨mem,eq⟩ := mem_filter.mp hp
        obtain ⟨h1,h2,_⟩ := mem_offDiag.mp mem
        change p.1-p.2 = b-a at eq
        exact Prod.ext (by dsimp; linarith only [eq,top _ h1,bot _ h2])
          (by dsimp; linarith only [eq,top _ h1,bot _ h2])
      exact fun p hp q hq => (sole p hp).trans (sole q hq).symm
    have := weight (b-a) hd
    omega
  have strict := card_lt_card miss
  have step := (Nat.mul_le_mul_right (2*k-C.card) big).trans bound
  rw [show P = R.offDiag from rfl,offDiag_card] at strict
  exact lt_of_le_of_lt step strict

theorem four_gaps (R C S : Finset ℚ) (hr : R.card=4) (hc : C.card=4) (hs : S.card=4)
    (rich : ∀ s ∈ S, 3 ≤ (hits R C s).card) : False := by
  have bad := gap_bound R C S 3 (by omega) (card_pos.mp (by omega)) (by omega) rich
  rw [hr,hc,hs] at bad
  exact (by decide : ¬((4+4-2)*(2*3-4) < 4*4-4)) bad

variable {α β : Type} [DecidableEq α] {I : Finset α} {C : Finset ℚ}
    {T : Finset β} {X : α → ℚ} {p : β → α → ℚ}

/- A family of assignments using the same columns and same multiset
of sums. The row and assignment indices need not be numbers. -/
structure Deck (I : Finset α) (C : Finset ℚ) (T : Finset β)
    (X : α → ℚ) (p : β → α → ℚ) : Prop where
  xi : Injective X
  bij : ∀ h ∈ T, Set.InjOn (p h) ↑I
  maps : ∀ h ∈ T, ∀ i ∈ I, p h i ∈ C
  ext : ∀ h ∈ T, ∀ g ∈ T, (∀ i ∈ I, p h i = p g i) → h = g
  mult : ∀ h ∈ T, ∀ g ∈ T, ∀ s : ℚ, (I.filter fun i => X i + p h i = s).card =
    (I.filter fun i => X i + p g i = s).card

def fibre (T : Finset β) (p : β → α → ℚ) (i : α) (y : ℚ) :=
  T.filter fun h => p h i = y

theorem Deck.remove (a : Deck I C T X p) (i) (hi : i ∈ I) (y) :
    Deck (I.erase i) (C.erase y) (fibre T p i y) X p := by
  refine ⟨a.xi,?_,?_,?_,?_⟩
  · intro h hh
    exact (a.bij h (mem_filter.mp hh).1).mono (erase_subset ..)
  · intro h hh j hj
    obtain ⟨ht,eq⟩ := mem_filter.mp hh
    obtain ⟨ne,mem⟩ := mem_erase.mp hj
    exact mem_erase.mpr ⟨fun e => ne (a.bij h ht mem hi (e.trans eq.symm)),a.maps h ht j mem⟩
  · intro h hh g hg same
    obtain ⟨ht,e⟩ := mem_filter.mp hh
    obtain ⟨gt,f⟩ := mem_filter.mp hg
    apply a.ext h ht g gt
    intro j hj
    by_cases eq : j = i
    · subst j; exact e.trans f.symm
    · exact same j (mem_erase.mpr ⟨eq,hj⟩)
  · intro h hh g hg s
    obtain ⟨ht,e⟩ := mem_filter.mp hh
    obtain ⟨gt,f⟩ := mem_filter.mp hg
    have eq := a.mult h ht g gt s
    simp only [card_filter] at eq ⊢
    rw [← add_sum_erase _ _ hi, ← add_sum_erase _ (fun j => if X j + p g j = s then 1 else 0) hi,
      e,f,add_right_inj] at eq
    exact eq

omit [DecidableEq α] in
theorem Deck.mass (a : Deck I C T X p) (r : ℕ)
    (cap : ∀ i ∈ I, ∀ y ∈ C, (fibre T p i y).card ≤ r)
    (h) (hh : h ∈ T) (s) :
    T.card * (I.filter fun i => X i + p h i = s).card ≤
      (hits (I.image X) C s).card * r := by
  let H := hits (I.image X) C s
  let E := (T ×ˢ I).filter fun q => X q.2 + p q.1 q.2 = s
  let col := fun q : β × α => p q.1 q.2
  have sub : ∀ q ∈ E, col q ∈ H := by
    intro q hq
    obtain ⟨hm,eq⟩ := mem_filter.mp hq
    obtain ⟨ht,hi⟩ := mem_product.mp hm
    exact mem_filter.mpr ⟨a.maps _ ht _ hi,
      mem_image.mpr ⟨q.2,hi,eq_sub_iff_add_eq.mpr eq⟩⟩
  have sz (y) (hy : y ∈ H) : (E.filter fun q => col q = y).card ≤ r := by
    obtain ⟨yc,im⟩ := mem_filter.mp hy
    obtain ⟨i,hi,ei⟩ := mem_image.mp im
    have atRow (q) (hq : q ∈ E.filter fun q => col q = y) : q.2 = i := by
      obtain ⟨mem,e⟩ := mem_filter.mp hq
      have z := (mem_filter.mp mem).2
      change p q.1 q.2 = y at e
      rw [e] at z
      exact a.xi ((eq_sub_iff_add_eq.mpr z).trans ei.symm)
    apply le_trans _ (cap i hi y yc)
    apply card_le_card_of_injOn Prod.fst
    · intro q hq
      obtain ⟨mem,e⟩ := mem_filter.mp hq
      refine mem_filter.mpr ⟨(mem_product.mp (mem_filter.mp mem).1).1,?_⟩
      rw [←atRow q hq]
      exact e
    · exact fun q hq v hv eq => Prod.ext eq ((atRow q hq).trans (atRow v hv).symm)
  have ub := sum_le_sum sz
  rw [← card_eq_sum_card_fiberwise sub,sum_const,smul_eq_mul] at ub
  have eq : E.card = T.card * (I.filter fun i => X i + p h i = s).card := by
    have e : E.card = ∑ g ∈ T, (I.filter fun i => X i + p g i = s).card := by
      simp only [E,card_filter,sum_product]
    rw [e, sum_congr rfl (fun g hg => a.mult g hg h hh s),sum_const,smul_eq_mul]
  rw [eq] at ub
  exact ub

omit [DecidableEq α] in
theorem Deck.bound (a : Deck I C T X p) (eq : I.card=C.card)
    (small : 2 ≤ C.card) (r k : ℕ) (k2 : C.card + 2 ≤ 2*k)
    (high : C.card*C.card-C.card ≤ (C.card+C.card-2)*(2*k-C.card))
    (cap : ∀ i ∈ I, ∀ y ∈ C, (fibre T p i y).card ≤ r)
    (many : C.card * r < T.card*2) (mass : (k-1)*r < T.card) : False := by
  have ne : T.Nonempty := card_pos.mp (by omega)
  obtain ⟨h,hh⟩ := ne
  let u := fun i => X i + p h i
  have inj : Set.InjOn u ↑I := by
    intro i hi j hj same
    by_contra ij
    have repeats : 2 ≤ (I.filter fun t => X t + p h t = u i).card :=
      one_lt_card.mpr ⟨i,mem_filter.mpr ⟨hi,rfl⟩,j,mem_filter.mpr ⟨hj,same.symm⟩,ij⟩
    have step := (Nat.mul_le_mul_left T.card repeats).trans (a.mass r cap h hh (u i))
    have ub := Nat.mul_le_mul_right r (show (hits (I.image X) C (u i)).card ≤ C.card from
      card_filter_le ..)
    exact many.not_ge (step.trans ub)
  have sz : (I.image u).card = C.card := (card_image_iff.mpr inj).trans eq
  have sx : (I.image X).card = C.card := (card_image_of_injective _ a.xi).trans eq
  have rich (s) (hs : s ∈ I.image u) : k ≤ (hits (I.image X) C s).card := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hs
    have single : 1 ≤ (I.filter fun t => X t + p h t = u i).card :=
      card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,rfl⟩⟩
    have step := (Nat.mul_le_mul_left T.card single).trans (a.mass r cap h hh (u i))
    rw [Nat.mul_one] at step
    by_contra! bad
    exact mass.not_ge (step.trans (Nat.mul_le_mul_right r (by omega)))
  have z := gap_bound (I.image X) C (I.image u) k (by omega) (card_pos.mp (by omega)) k2 rich
  rw [sx,sz] at z
  exact high.not_gt z

omit [DecidableEq α] in
theorem Deck.one (a : Deck I C T X p) (hc : C.card = 1) : T.card ≤ 1 := by
  apply card_le_one.mpr
  intro h hh g hg
  apply a.ext h hh g hg
  intro i hi
  exact card_le_one.mp hc.le _ (a.maps _ hh i hi) _ (a.maps _ hg i hi)

theorem Deck.two (a : Deck I C T X p) (hi : I.card=2) (hc : C.card = 2) : T.card ≤ 1 := by
  by_contra! big
  apply a.bound (by omega) (by omega) 1 2 (by omega) (by rw [hc]; decide) _ (by omega) (by omega)
  exact fun i h y m => (a.remove i h y).one (by rw [card_erase_of_mem m,hc])

theorem Deck.three (a : Deck I C T X p) (hi : I.card=3) (hc : C.card = 3) : T.card ≤ 2 := by
  by_contra! big
  apply a.bound (by omega) (by omega) 1 3 (by omega) (by rw [hc]; decide) _ (by omega) (by omega)
  exact fun i h y m => (a.remove i h y).two (by rw [card_erase_of_mem h,hi])
    (by rw [card_erase_of_mem m,hc])

theorem Deck.four (a : Deck I C T X p) (hi : I.card=4) (hc : C.card = 4) : T.card ≤ 4 := by
  by_contra! big
  apply a.bound (by omega) (by omega) 2 3 (by omega) (by rw [hc]) _ (by omega) (by omega)
  exact fun i h y m => (a.remove i h y).three (by rw [card_erase_of_mem h,hi])
    (by rw [card_erase_of_mem m,hc])

end J.Cut
end

section
namespace J.Cut
open Finset Function Projection
open scoped Classical

variable {T : Finset I} {P S : Fam} {A B X Y Z W : Seq} {c : H → ℚ}

def block (T : Finset I) (P : Fam) (h : H) : ↥T → I := fun i => P h i
def columns (T : Finset I) (P : Fam) (B : Seq) (h : H) := T.image (B ∘ P h)
def colFam (T : Finset I) (P : Fam) (B : Seq) := univ.image (columns T P B)

theorem Scene.ind (a : Scene T P S A B X Y Z W c) : Independent P := by
  have add : obeys P S X Y := fun h i => a.left _ _ _ _ (a.law h i)
  have dual : obeys P S Z W := fun h i => a.right _ _ _ _ (a.law h i)
  exact (three_trades X Y Z W P S add dual (no_trade _ c a.ci a.fit.cover a.fit.apart)).1

theorem Scene.support (a : Scene T P S A B X Y Z W c) : 18 ≤ (used P).card := by
  have add : obeys P S X Y := fun h i => a.left _ _ _ _ (a.law h i)
  have dual : obeys P S Z W := fun h i => a.right _ _ _ _ (a.law h i)
  exact (all_support X Y Z W c P S add dual _ (fun _ _ => rfl) a.fit.cover a.fit.apart).1

theorem Scene.distinct (a : Scene T P S A B X Y Z W c) : Injective P := by
  intro h k eq
  by_contra ne
  obtain ⟨i,hi⟩ := (a.fit.cover h k).mpr (Ne.symm ne)
  rw [eq] at hi
  exact (a.fit.cover k k).mp ⟨i,hi⟩ rfl

theorem Scene.big (a : Scene T P S A B X Y Z W c) (n : T.card = 3) :
    5 ≤ (univ.image (block (univ \ T) P)).card := by
  obtain ⟨i,j,k,ij,ik,jk,rfl⟩ := card_eq_three.mp n
  exact five_large P S A B a.ai a.bi a.distinct a.law i j k ij jk ik.symm a.cut a.ind

theorem Scene.small (a : Scene T P S A B X Y Z W c) (n : T.card = 3) :
    2 ≤ (colFam T P B).card := by
  by_contra low
  have same : (colFam T P B).card ≤ 1 := by omega
  have eq (h : H) : columns T P B h = T.image B := by
    have t : columns T P B h = columns T P B 0 :=
      card_le_one.mp same _ (mem_image_of_mem (columns T P B) (mem_univ h)) _
        (mem_image_of_mem (columns T P B) (mem_univ (0:H)))
    simpa [columns,a.p0] using t
  let D := univ \ T
  have st (h : H) (i) : S h i ∈ D ↔ i ∈ D := by simp [D,a.cut h i]
  have maps (h : H) (i) (hi : i ∈ D) : P h i ∈ D := by
    refine mem_sdiff.mpr ⟨mem_univ _,fun mem => ?_⟩
    have bh : B (P h i) ∈ columns T P B h := by
      rw [eq]; exact mem_image_of_mem _ mem
    obtain ⟨j,hj,ho⟩ := mem_image.mp bh
    have ji := (P h).injective (a.bi ho)
    exact (mem_sdiff.mp hi).2 (ji ▸ hj)
  have tags (h : H) (s : ℚ) :
      (univ.filter fun i : ↥D => A i + B (P h i) = s).card =
      (D.filter fun i => A i+B i = s).card := by
    refine card_bij (fun i _ => S h i) ?_ ?_ ?_
    · intro i hi
      exact mem_filter.mpr ⟨(st h i).mpr i.property, (a.law h i).symm.trans (mem_filter.mp hi).2⟩
    · exact fun i _ j _ e => Subtype.ext ((S h).injective e)
    · intro i hi
      obtain ⟨j,rfl⟩ := (S h).surjective i
      obtain ⟨mem,l⟩ := mem_filter.mp hi
      exact ⟨⟨j,(st h j).mp mem⟩,mem_filter.mpr ⟨mem_univ _,(a.law h j).trans l⟩,rfl⟩
  have d : Deck (univ : Finset ↥D) (D.image B) (univ.image (block D P))
      (fun i => A i) (fun v i => B (v i)) := by
    refine ⟨a.ai.comp Subtype.val_injective,?_,?_,?_,?_⟩
    · intro v hv
      obtain ⟨h,_,rfl⟩ := mem_image.mp hv
      exact (a.bi.comp ((P h).injective.comp Subtype.val_injective)).injOn
    · intro v hv i _
      obtain ⟨h,_,rfl⟩ := mem_image.mp hv
      exact mem_image_of_mem _ (maps h i i.property)
    · exact fun v _ u _ he => funext fun i => a.bi (he i (mem_univ _))
    · intro v hv u hu s
      obtain ⟨h,_,rfl⟩ := mem_image.mp hv
      obtain ⟨k,_,rfl⟩ := mem_image.mp hu
      exact (tags h s).trans (tags k s).symm
  have m : D.card = 4 := by rw [card_sdiff_of_subset (subset_univ _),n,card_univ,Fintype.card_fin]
  have bound := d.four (by rw [card_univ,Fintype.card_coe,m]) (by rw [card_image_of_injective _ a.bi,m])
  exact (show ¬(5:ℕ) ≤ 4 by decide) ((a.big n).trans bound)

end J.Cut
namespace J.Cut
open Finset Function

/- In a seven-symbol alphabet, at most five triples have the same total.
    Each symbol occurs at most twice, apart from a unique possible centre. -/
theorem triple_cap (C : Finset ℚ) (F : Finset (Finset ℚ)) (σ : ℚ) (hc : C.card = 7)
    (fixed : ∀ t ∈ F, t ⊆ C ∧ t.card = 3 ∧ (∑ y ∈ t, y) = σ) :
    F.card ≤ 5 := by
  let a := (3*σ - ∑ z ∈ C, z)/2
  have degree (x : ℚ) (hx : x ∈ C) :
      (F.filter fun t => x ∈ t).card ≤ 2 + if x = a then 1 else 0 := by
    let D := F.filter fun t => x ∈ t
    have mem (t) (ht : t ∈ D) : x ∈ t := (mem_filter.mp ht).2
    have val (t) (ht : t ∈ D) :
        t ⊆ C ∧ (t.erase x).card = 2 ∧ (∑ y ∈ t.erase x, y) = σ - x := by
      obtain ⟨sub,n,s⟩ := fixed t (mem_filter.mp ht).1
      exact ⟨sub,by rw [card_erase_of_mem (mem t ht),n],
        eq_sub_iff_add_eq.mpr ((sum_erase_add t (fun z => z) (mem t ht)).trans s)⟩
    let W := D.biUnion fun t => t.erase x
    have sub : W ⊆ C.erase x := by
      intro y hy
      obtain ⟨t, ht, hy⟩ := mem_biUnion.mp hy
      exact mem_erase.mpr ⟨(mem_erase.mp hy).1,(val t ht).1 (mem_erase.mp hy).2⟩
    have dj : (D : Set (Finset ℚ)).PairwiseDisjoint (fun t => t.erase x) := by
      intro t ht u hu ne
      apply disjoint_left.mpr
      intro y hyt hyu
      have uniq (v) (hv : v ∈ D) (hy : y ∈ v.erase x) : v = insert x (insert y {σ-x-y}) := by
        obtain ⟨_,n,s⟩ := val v hv
        obtain ⟨z,hz⟩ := card_eq_one.mp (show ((v.erase x).erase y).card = 1 by
          rw [card_erase_of_mem hy,n])
        have e := sum_erase_add (v.erase x) (fun z => z) hy
        rw [hz,sum_singleton,s] at e
        rw [show σ-x-y = z by linarith only [e], ← hz,insert_erase hy,insert_erase (mem v hv)]
      exact ne ((uniq t ht hyt).trans (uniq u hu hyu).symm)
    have size : W.card = D.card * 2 := by
      rw [card_biUnion dj]
      exact (sum_congr rfl fun t ht => (val t ht).2.1).trans (by simp)
    have h6 : (C.erase x).card = 6 := by rw [card_erase_of_mem hx,hc]
    have le := card_le_card sub
    rw [size,h6] at le
    have sat (three : D.card = 3) : x = a := by
      have full := eq_of_subset_of_card_le sub (by rw [size,h6,three])
      have eq : (∑ y ∈ C.erase x, y) = 3*(σ-x) := by
        rw [← full,sum_biUnion dj]
        exact (sum_congr rfl fun t ht => (val t ht).2.2).trans (by simp [three,mul_sub])
      have e := sum_erase_add C (fun z => z) hx
      dsimp [a]
      linarith only [e,eq]
    change D.card ≤ _
    by_cases h : x = a
    · rw [if_pos h]; omega
    have ne : D.card ≠ 3 := mt sat h
    rw [if_neg h]
    omega
  have total : (∑ x ∈ C, (F.filter fun t => x ∈ t).card) = F.card * 3 := by
    simp_rw [card_filter]
    rw [sum_comm]
    have e (t) (ht : t ∈ F) : (∑ x ∈ C, if x ∈ t then 1 else 0 : ℕ) = 3 := by
      rw [← card_filter, filter_mem_eq_inter,inter_eq_right.mpr (fixed t ht).1,(fixed t ht).2.1]
    exact (sum_congr rfl e).trans (by simp)
  have le := sum_le_sum degree
  rw [total,sum_add_distrib,sum_const,nsmul_eq_mul,hc,sum_ite_eq'] at le
  split at le <;> omega
end J.Cut
namespace J.Cut
open Finset Function Projection
open scoped Classical
variable {T : Finset I} {P S : Fam} {A B X Y Z W : Seq} {c : H → ℚ}

theorem Scene.columns_bound (a : Scene T P S A B X Y Z W c) (n : T.card = 3) :
    2 ≤ (colFam T P B).card ∧ (colFam T P B).card ≤ 5 := by
  refine ⟨a.small n,triple_cap (univ.image B) _ (∑ i ∈ T, B i) ?_ ?_⟩
  · rw [card_image_of_injective _ a.bi,card_univ,Fintype.card_fin]
  intro t ht
  obtain ⟨h,_,rfl⟩ := mem_image.mp ht
  unfold columns
  refine ⟨?_,?_,?_⟩
  · intro y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    exact mem_image_of_mem _ (mem_univ _)
  · rw [card_image_of_injective _ (a.bi.comp (P h).injective),n]
  · rw [sum_image (a.bi.comp (P h).injective).injOn]
    exact stable_sum A B (a.law h) (Or.inr (a.cut h))

end J.Cut
end

section
namespace J.Pack

abbrev Vec (n : ℕ) := Fin n → ℕ
variable {n : ℕ}

def code (R : ℕ) (v : Vec n) : ℕ :=
  ∑ i, v i * R ^ i.val

def digit (R k x : ℕ) := x / R ^ k % R

def readVec (n R x : ℕ) : Vec n := fun i => digit R i.val x

theorem code_cons (R : ℕ) (v : Vec (n+1)) :
    code R v = v 0 + code R (fun i : Fin n => v i.succ) * R := by
  rw [code, Fin.sum_univ_succ, code, Finset.sum_mul]
  simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ, mul_assoc]

theorem digit_code {R : ℕ} (v : Vec n) (hv : ∀ i, v i < R) (k : Fin n) :
    digit R k.val (code R v) = v k := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    rw [code_cons]
    refine Fin.cases ?_ (fun i => ?_) k
    · simp only [digit, Fin.val_zero, pow_zero, Nat.div_one, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt (hv 0)]
    · have hr : 0 < R := lt_of_le_of_lt (Nat.zero_le _) (hv 0)
      rw [digit, Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_right _ _ hr, Nat.div_eq_of_lt (hv 0), zero_add]
      exact ih _ (fun j => hv j.succ) i

theorem read_code {R : ℕ} (v : Vec n) (hv : ∀ i, v i < R) :
    readVec n R (code R v) = v := funext (digit_code v hv)

theorem code_inj {R : ℕ} {u v : Vec n} (hu : ∀ i, u i < R) (hv : ∀ i, v i < R) :
    code R u = code R v ↔ u = v :=
  ⟨fun h => by simpa only [read_code _ hu,read_code _ hv] using congrArg (readVec n R) h,
    fun h => congrArg (code R) h⟩

def step (b : ℕ) (k : Fin n) (a c v : Vec n) : Vec n :=
  fun i => (a k - c k) * v i + v k * c i + b*b - v k * a i

def advance (R off k a c x : ℕ) : ℕ :=
  let α := digit R k a - digit R k c
  let β := digit R k x
  α*x + β*c + off - β*a

def offset (n R b : ℕ) : ℕ := code R (fun _ : Fin n => b*b)

theorem step_bound {b : ℕ} {a c v : Vec n} (ha : ∀ i, a i ≤ b) (hc : ∀ i, c i ≤ b)
    (hv : ∀ i, v i ≤ b) (k i : Fin n) :
    step b k a c v i ≤ 3*b*b := by
  have p := Nat.mul_le_mul ((Nat.sub_le (a k) (c k)).trans (ha k)) (hv i)
  have q := Nat.mul_le_mul (hv k) (hc i)
  unfold step
  rw [mul_assoc]
  omega

theorem code_step {R b : ℕ} (lt : b < R) {a c v : Vec n}
    (ha : ∀ i, a i ≤ b) (hc : ∀ i, c i ≤ b) (hv : ∀ i, v i ≤ b) (k : Fin n) :
    advance R (offset n R b) k.val (code R a) (code R c) (code R v) =
      code R (step b k a c v) := by
  simp only [advance, digit_code a (fun i => lt_of_le_of_lt (ha i) lt),
    digit_code c (fun i => lt_of_le_of_lt (hc i) lt),
    digit_code v (fun i => lt_of_le_of_lt (hv i) lt)]
  apply Nat.sub_eq_of_eq_add
  simp only [offset,code,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [← mul_assoc, ← add_mul, step]
  have h := Nat.mul_le_mul (hv k) (ha i)
  rw [Nat.sub_add_cancel (by omega)]

def castVec (v : Vec n) : Fin n → ℚ := fun i => (v i : ℚ)

theorem step_linear {b : ℕ} {a c v : Vec n}
    (ha : ∀ i, a i ≤ b) (hv : ∀ i, v i ≤ b) (k : Fin n) :
    castVec (step b k a c v) =
      ((a k - c k : ℕ) : ℚ) • castVec v + (v k : ℚ) • (castVec c - castVec a) +
        castVec (fun _ => b*b) := by
  funext i
  have h := Nat.mul_le_mul (hv k) (ha i)
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, castVec, step]
  rw [Nat.cast_sub (by omega)]
  simp only [Nat.cast_add, Nat.cast_mul]
  ring

def recover (n R b α : ℕ) (f : (Fin n → ℚ) →ₗ[ℚ] ℚ) (x : ℕ) : ℚ :=
  (f (castVec (readVec n R x)) - f (castVec (fun _ => b*b))) / α

theorem recover_advance {R b : ℕ} (small : 3*b*b < R) {a c v : Vec n}
    (ha : ∀ i, a i ≤ b) (hc : ∀ i, c i ≤ b) (hv : ∀ i, v i ≤ b)
    (k : Fin n) (pivot : c k < a k)
    (f : (Fin n → ℚ) →ₗ[ℚ] ℚ) (eq : f (castVec a) = f (castVec c)) :
    recover n R b (a k - c k) f
      (advance R (offset n R b) k.val (code R a) (code R c) (code R v)) = f (castVec v) := by
  have lt : b < R := by
    have pos : 1 ≤ b := by have h := ha k; omega
    nlinarith
  have nz : ((a k - c k : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (Nat.sub_pos_of_lt pivot).ne'
  rw [code_step lt ha hc hv, recover,
    read_code _ (fun i => lt_of_le_of_lt (step_bound ha hc hv k i) small),
    step_linear ha hv, map_add, map_add, map_smul, map_smul, map_sub, eq]
  simp only [sub_self, mul_zero, add_zero, add_sub_cancel_right, smul_eq_mul]
  exact mul_div_cancel_left₀ _ nz

end J.Pack
end

section
namespace J.Pack

def Good (n R b x : ℕ) : Prop := ∃ v : Vec n, (∀ i, v i ≤ b) ∧ code R v = x

abbrev Form (n : ℕ) := (Fin n → ℚ) →ₗ[ℚ] ℚ

def AffineEval (n R b : ℕ) (e : ℕ → ℚ) : Prop :=
  ∃ (f : Form n) (t : ℚ), ∀ v : Vec n, (∀ i, v i ≤ b) → e (code R v) = f (castVec v) + t

variable {n R b x y k : ℕ} {e : ℕ → ℚ}

theorem realise (f : Form n) (t : ℚ) (lt : b < R) :
    AffineEval n R b (fun z => f (castVec (readVec n R z)) + t) := by
  refine ⟨f,t,?_⟩
  intro v hv
  dsimp only
  rw [read_code v (fun i => lt_of_le_of_lt (hv i) lt)]

theorem advance_preserves (lt : b < R) (small : 3*b*b < R)
    (repr : AffineEval n R b e) (hx : Good n R b x) (hy : Good n R b y)
    (eq : e x = e y) (hk : k < n) (piv : digit R k y < digit R k x) :
    ∃ e' : ℕ → ℚ, AffineEval n R (3*b*b) e' ∧
      ∀ z, Good n R b z → Good n R (3*b*b) (advance R (offset n R b) k x y z) ∧
        e' (advance R (offset n R b) k x y z) = e z := by
  obtain ⟨a,ha,rfl⟩ := hx
  obtain ⟨c,hc,rfl⟩ := hy
  obtain ⟨f,t,hf⟩ := repr
  let i : Fin n := ⟨k,hk⟩
  have pivot : c i < a i := by
    simpa only [digit_code a (fun j => lt_of_le_of_lt (ha j) lt),
      digit_code c (fun j => lt_of_le_of_lt (hc j) lt)] using
      (show digit R i.val (code R c) < digit R i.val (code R a) from piv)
  rw [hf a ha, hf c hc, add_left_inj] at eq
  refine ⟨fun w => recover n R b (a i - c i) f w + t, ?_, ?_⟩
  · let u : ℚ := ((a i - c i : ℕ) : ℚ)⁻¹
    refine ⟨u • f, t - u * f (castVec (fun _ => b*b)), ?_⟩
    intro v hv
    dsimp only
    rw [recover,read_code v (fun j => lt_of_le_of_lt (hv j) small),
      LinearMap.smul_apply, smul_eq_mul]
    dsimp only [u]
    ring
  · rintro _ ⟨v,hv,rfl⟩
    refine ⟨⟨step b i a c v,step_bound ha hc hv i,(code_step lt ha hc hv i).symm⟩,?_⟩
    exact (congrArg (· + t) (recover_advance small ha hc hv i pivot f eq)).trans (hf v hv).symm

end J.Pack
end

section
namespace J.Projection
open J.Pack

abbrev Pairs := List (ℕ × ℕ)
def pushPairs (f : ℕ → ℕ) (s : Pairs) : Pairs :=
  s.map (fun p => (f p.1, f p.2))

structure Packed (n R b : ℕ) (u : Tab ℕ) (s : Pairs) (e : ℕ → ℚ) : Prop where
  aff : AffineEval n R b e
  codes : ∀ h i, Good n R b (u h i)
  distinct : ∀ p ∈ s,
    Good n R b p.1 ∧ Good n R b p.2 ∧ e p.1 ≠ e p.2

variable {n R b k x y : ℕ} {u : Tab ℕ} {s : Pairs}
def seen (u : Tab ℕ) (x : ℕ) : Prop := ∃ h, hit u x h

theorem Packed.member {e : ℕ → ℚ} (l : Packed n R b u s e) (hx : seen u x) :
    Good n R b x := by
  obtain ⟨h,i,rfl⟩ := hx
  exact l.codes h i

theorem Choice.members {B : ℕ → ℕ → Prop} (a : Choice u B) (h : B x y) :
    seen u x ∧ seen u y := by
  cases a with
  | forced l r j _ hl hr =>
    obtain ⟨rfl,rfl⟩ := h
    obtain ⟨p,hp⟩ := exists_ne j
    exact ⟨⟨p,(hl p).mpr hp.symm⟩,⟨p,(hr p).mpr hp.symm⟩⟩
  | sparse z hs p q _ _ _ =>
    obtain ⟨rfl,h⟩ := h
    obtain ⟨i,_,_,hi,_⟩ := hs
    refine ⟨⟨i,hi⟩,?_⟩
    rcases h with h|h
    · exact ⟨p,h⟩
    · exact ⟨q,h⟩
  | fresh _ _ _ p q _ _ _ =>
    exact ⟨⟨p,(h.1 p).mpr rfl⟩,⟨q,(h.2 q).mpr rfl⟩⟩

theorem packed_pivot (lt : b < R) (small : 3*b*b < R)
    (hx : seen u x) (hy : seen u y)
    (hk : k < n) (piv : digit R k y < digit R k x)
    (child :
      let g := advance R (offset n R b) k x y
      let v : Tab ℕ := fun h i => g (u h i)
      Refuted v (Packed n R (3*b*b) v (pushPairs g s))) :
    Refuted u (fun e => Packed n R b u s e ∧ e x = e y) := by
  let g := advance R (offset n R b) k x y
  let v : Tab ℕ := fun h i => g (u h i)
  apply transition (M := Packed n R (3*b*b) v (pushPairs g s)) g _ child
  rintro e ⟨l,eq⟩
  obtain ⟨f,hf,step⟩ := advance_preserves lt small l.aff (l.member hx) (l.member hy) eq hk piv
  refine ⟨f,id,⟨hf,?_,?_⟩,Function.injective_id,?_⟩
  · exact fun h i => (step _ (l.codes h i)).1
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    obtain ⟨ha,hb,ne⟩ := l.distinct q hq
    refine ⟨(step _ ha).1,(step _ hb).1,?_⟩
    exact fun eq' => ne ((step _ ha).2.symm.trans (eq'.trans (step _ hb).2))
  · exact fun h i => (step _ (l.codes h i)).2

theorem packed_clash (n R b : ℕ) (x : ℕ) (h : (x,x) ∈ s) :
    Refuted u (Packed n R b u s) :=
  impossible_stop _ fun _ he => (he.distinct _ h).2.2 rfl

theorem packed_forbid (n R b : ℕ) (h : (x,y) ∈ s ∨ (y,x) ∈ s) :
    Refuted u (fun e => Packed n R b u s e ∧ e x = e y) := by
  apply impossible_stop
  rintro e ⟨l,eq⟩
  rcases h with h|h
  · exact (l.distinct _ h).2.2 eq
  · exact (l.distinct _ h).2.2 eq.symm
end J.Projection
end

section
namespace J.Pack
variable {n m r b : ℕ}

theorem code_small {R : ℕ} (_pos : 0 < R) (v : Vec n) (hv : ∀ i, v i < R) :
    code R v < R^n := by
  induction n with
  | zero => simp [code]
  | succ n ih =>
    rw [code_cons, pow_succ]
    have h := Nat.mul_le_mul_right R (ih (fun j => v j.succ) (fun i => hv i.succ))
    rw [Nat.succ_mul] at h
    have low := hv 0
    omega

theorem and_lane {l x y : ℕ} (hx : x < 2^l) (hy : y < 2^l) (u v : ℕ) :
    ((x + u*2^l) &&& (y + v*2^l)) = (x &&& y) + (u &&& v)*2^l := by
  have h := Nat.mod_add_div ((x + u*2^l) &&& (y + v*2^l)) (2^l)
  have pos : 0 < (2:ℕ)^l := by positivity
  rw [Nat.and_mod_two_pow, Nat.and_div_two_pow, Nat.add_mul_mod_self_right,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy,
    Nat.add_mul_div_right _ _ pos, Nat.add_mul_div_right _ _ pos,
    Nat.div_eq_of_lt hx, Nat.div_eq_of_lt hy, zero_add, zero_add,
    Nat.mul_comm (2^l)] at h
  exact h.symm

theorem code_and {l : ℕ} (x y : Vec m) (hx : ∀ i, x i < 2^l) (hy : ∀ i, y i < 2^l) :
    (code (2^l) x &&& code (2^l) y) = code (2^l) (fun i => x i &&& y i) := by
  induction m with
  | zero => simp [code]
  | succ m ih =>
    rw [code_cons, code_cons _ y, code_cons _ (fun i => x i &&& y i),
      and_lane (hx 0) (hy 0), ih _ _ (fun i => hx i.succ) (fun i => hy i.succ)]

theorem masked_digit (k x : ℕ) :
    (x &&& ((2^r-1) * (2^r)^k)) = digit (2^r) k x * (2^r)^k := by
  rw [digit, ← pow_mul]
  have pos : 0 < (2:ℕ)^(r*k) := by positivity
  have h := Nat.mod_add_div (x &&& ((2^r-1)*2^(r*k))) (2^(r*k))
  rw [Nat.and_mod_two_pow,Nat.and_div_two_pow, Nat.mul_mod_left, Nat.and_zero,
    zero_add,Nat.mul_div_cancel _ pos, Nat.and_two_pow_sub_one_eq_mod,mul_comm] at h
  exact h.symm

def spread (L m : ℕ) := code L (fun _ : Fin m => 1)

theorem code_const (L m x : ℕ) : code L (fun _ : Fin m => x) = spread L m * x := by
  simp only [spread,code,Finset.sum_mul,one_mul]
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

def gather (L m R k w : ℕ) :=
  (w &&& (spread L m * ((R-1) * R^k))) / R^k

theorem gather_code (v : Fin m → Vec n) (hv : ∀ j i, v j i < 2^r) (k : Fin n) :
    gather ((2^r)^n) m (2^r) k.val
        (code ((2^r)^n) (fun j => code (2^r) (v j))) =
      code ((2^r)^n) (fun j => v j k) := by
  have pos : 0 < (2:ℕ)^r := by positivity
  have small : (2^r-1)*(2^r)^k.val < (2:ℕ)^(r*n) := by
    rw [pow_mul]
    refine lt_of_lt_of_le ?_ (Nat.pow_le_pow_right pos k.isLt)
    rw [pow_succ']
    exact Nat.mul_lt_mul_of_pos_right (Nat.sub_lt pos (by decide)) (by positivity)
  have big (j) := code_small pos (v j) (hv j)
  rw [gather, ← code_const, ← pow_mul]
  simp only [← pow_mul] at big
  rw [code_and _ _ big (fun _ => small)]
  simp only [masked_digit, digit_code _ (hv _)]
  have pp : 0 < ((2:ℕ)^r)^k.val := by positivity
  apply Nat.div_eq_of_eq_mul_right pp
  simp only [code, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

end J.Pack


namespace J.Pack
variable {m n r b x y k : ℕ}

def advanceMany (L m R off k a c w : ℕ) : ℕ :=
  let α := digit R k a - digit R k c
  let β := gather L m R k w
  α*w + β*c + spread L m * off - β*a

theorem advance_add {R : ℕ} (lt : b < R) (hx : Good n R b x)
    (z : ℕ) (hz : Good n R b z) (hk : k < n) :
    advance R (offset n R b) k x y z + digit R k z * x =
    (digit R k x - digit R k y) * z + digit R k z * y + offset n R b := by
  obtain ⟨a,ha,rfl⟩ := hx
  obtain ⟨v,hv,rfl⟩ := hz
  apply Nat.sub_add_cancel
  apply le_trans _ (Nat.le_add_left _ _)
  have digit_le : digit R k (code R v) ≤ b :=
    (digit_code v (fun i => lt_of_le_of_lt (hv i) lt) ⟨k,hk⟩).le.trans (hv _)
  simp only [offset,code,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul digit_le (ha i))

theorem advance_many {u : Vec m} (lt : b < 2^r) (hx : Good n (2^r) b x)
    (hk : k < n) (hu : ∀ i, Good n (2^r) b (u i)) :
    advanceMany ((2^r)^n) m (2^r) (offset n (2^r) b) k x y (code ((2^r)^n) u) =
      code ((2^r)^n) (fun i => advance (2^r) (offset n (2^r) b) k x y (u i)) := by
  have get : gather ((2^r)^n) m (2^r) k (code ((2^r)^n) u) =
      code ((2^r)^n) (fun i => digit (2^r) k (u i)) := by
    unfold Good at hu
    choose v h1 h2 using hu
    have ve : u = fun i => code (2^r) (v i) := funext fun i => (h2 i).symm
    have good (i j) := lt_of_le_of_lt (h1 i j) lt
    rw [ve, gather_code v good ⟨k,hk⟩]
    exact congrArg (code _) (funext fun i => (digit_code _ (good i) ⟨k,hk⟩).symm)
  rw [advanceMany]
  rw [get, ← code_const]
  apply Nat.sub_eq_of_eq_add
  simp only [code, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have p := congrArg (· * (((2:ℕ)^r)^n)^i.val) (advance_add (y:=y) lt hx _ (hu i) hk)
  apply Eq.trans _ (Eq.trans p.symm _)
  · ring
  · ring

theorem Good.small {R : ℕ} (lt : b < R) (hx : Good n R b x) :
    x < R^n := by
  obtain ⟨v,hv,rfl⟩ := hx
  exact code_small ((Nat.zero_le b).trans_lt lt) v fun i => (hv i).trans_lt lt

theorem read_advance {u : Vec m} (lt : b < 2^r) (small : 3*b*b < 2^r)
    (hx : Good n (2^r) b x) (hy : Good n (2^r) b y)
    (hk : k < n) (hu : ∀ i, Good n (2^r) b (u i)) :
    readVec m ((2^r)^n)
      (advanceMany ((2^r)^n) m (2^r) (offset n (2^r) b) k x y (code ((2^r)^n) u)) =
      (fun i => advance (2^r) (offset n (2^r) b) k x y (u i)) := by
  rw [advance_many lt hx hk hu]
  apply read_code
  intro i
  apply Good.small small
  obtain ⟨a,ha,rfl⟩ := hx
  obtain ⟨c,hc,rfl⟩ := hy
  obtain ⟨v,hv,e⟩ := hu i
  rw [← e]
  exact ⟨step b ⟨k,hk⟩ a c v,step_bound ha hc hv _,(code_step lt ha hc hv _).symm⟩

end J.Pack
end

section
namespace J.Probe
open J.Pack J.Projection

def slot (h : H) (i : I) : Fin 56 := ⟨h.val*7 + i.val, by unfold H at h; unfold I at i; omega⟩
def lab (t : Bool) (i : I) : Fin 56 :=
  if t then ⟨42+i.val,by unfold I at i; omega⟩ else ⟨49+i.val,by unfold I at i; omega⟩

def table (u : Vec 56) : Tab ℕ := fun h i => u (slot h i)

structure Model (n r b : ℕ) (u : Vec 56) (e : ℕ → ℚ) (c : H → ℚ) : Prop where
  aff : AffineEval n (2^r) b e
  codes : ∀ i, Good n (2^r) b (u i)
  distinct : ∀ t, Function.Injective (fun i => e (u (lab t i)))
  fits : Fits (table u) e c

variable {n r b x y k : ℕ} {u : Vec 56} {e : ℕ → ℚ} {c : H → ℚ}

def word (n r : ℕ) (u : Vec 56) := code ((2^r)^n) u

def transform (n r b k x y w : ℕ) :=
  advanceMany ((2^r)^n) 56 (2^r) (offset n (2^r) b) k x y w

theorem transform_ok (m : Model n r b u e c)
    (lt : b < 2^r) (small : 3*b*b < 2^r)
    (hx : Good n (2^r) b x) (hy : Good n (2^r) b y)
    (eq : e x = e y) (hk : k < n) (piv : digit (2^r) k y < digit (2^r) k x) :
    ∃ v f, Model n r (3*b*b) v f c ∧
      transform n r b k x y (word n r u) = word n r v := by
  obtain ⟨f,hf,step⟩ := advance_preserves lt small m.aff hx hy eq hk piv
  let g := advance (2^r) (offset n (2^r) b) k x y
  refine ⟨fun i => g (u i),f,⟨hf,?_,?_,?_⟩,advance_many lt hx hk m.codes⟩
  · exact fun i => (step _ (m.codes i)).1
  · intro t i j h
    exact m.distinct t ((step _ (m.codes _)).2.symm.trans (h.trans (step _ (m.codes _)).2))
  · exact transfer m.fits g f id Function.injective_id
      (fun h i => (step _ (m.codes (slot h i))).2)

def attempt (n r b w x y : ℕ) : Option ℕ :=
  let k := Nat.log2 (x ^^^ y) / r
  if k < n ∧ digit (2^r) k y < digit (2^r) k x then
    some (transform n r b k x y w)
  else none

def follow (n r b w x y : ℕ) : Option ℕ :=
  if y < x then attempt n r b w x y else attempt n r b w y x

theorem attempt_ok (m : Model n r b u e c)
    (lt : b < 2^r) (small : 3*b*b < 2^r)
    (hx : Good n (2^r) b x) (hy : Good n (2^r) b y)
    (eq : e x = e y) {z : ℕ} (h : attempt n r b (word n r u) x y = some z) :
    ∃ v f, Model n r (3*b*b) v f c ∧ z = word n r v := by
  unfold attempt at h
  dsimp only at h
  split at h
  · next step =>
    rw [← Option.some.inj h]
    exact transform_ok m lt small hx hy eq step.1 step.2
  · contradiction

theorem follow_ok (m : Model n r b u e c)
    (lt : b < 2^r) (small : 3*b*b < 2^r)
    (hx : Good n (2^r) b x) (hy : Good n (2^r) b y)
    (eq : e x = e y) {z : ℕ} (h : follow n r b (word n r u) x y = some z) :
    ∃ v f, Model n r (3*b*b) v f c ∧ z = word n r v := by
  unfold follow at h
  split at h
  · exact attempt_ok m lt small hx hy eq h
  · exact attempt_ok m lt small hy hx eq.symm h

abbrev Oracle := ℕ → Pairs

def Sound (n r : ℕ) (o : Oracle) : Prop :=
  ∀ {b u e c}, Model n r b u e c → 2*b < 2^r →
    ∃ x y, (x,y) ∈ o (word n r u) ∧ seen (table u) x ∧ seen (table u) y ∧ e x = e y

def verify (n r : ℕ) (o : Oracle) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel+1, b, w =>
    if 2*b < 2^r ∧ 3*b*b < 2^r then
      (o w).all fun p =>
        match follow n r b w p.1 p.2 with
        | some z => verify n r o fuel (3*b*b) z
        | none => false
    else false

theorem verify_sound {o : Oracle} (valid : Sound n r o) (fuel : ℕ)
    (m : Model n r b u e c) (ok : verify n r o fuel b (word n r u) = true) : False := by
  induction fuel generalizing b u e with
  | zero => simp [verify] at ok
  | succ fuel ih =>
    rw [verify] at ok
    split at ok
    · next bounds =>
      obtain ⟨x,y,hxy,⟨h,i,hx⟩,⟨k,j,hy⟩,eq⟩ := valid m bounds.1
      have check := List.all_eq_true.mp ok (x,y) hxy
      change u (slot h i) = x at hx
      change u (slot k j) = y at hy
      have ax := m.codes (slot h i)
      have ay := m.codes (slot k j)
      rw [hx] at ax
      rw [hy] at ay
      split at check
      · next z hz =>
        obtain ⟨v,f,m',out⟩ := follow_ok m (by omega) bounds.2 ax ay eq hz
        rw [out] at check
        exact ih m' check
      · contradiction
    · contradiction


def Claims (u : Vec 56) (e : ℕ → ℚ) (s : Pairs) : Prop :=
  ∃ x y, (x,y) ∈ s ∧ seen (table u) x ∧ seen (table u) y ∧ e x = e y

def fallback (u : Vec 56) : Pairs := [(table u 0 0,table u 0 0)]

theorem fallback_claims (u : Vec 56) (e : ℕ → ℚ) : Claims u e (fallback u) :=
  ⟨_,_,List.mem_singleton_self _,⟨0,0,rfl⟩,⟨0,0,rfl⟩,rfl⟩

def entries (v : Tab ℕ) : List ℕ :=
  (List.finRange 6).flatMap fun h => (List.finRange 7).map fun i => v h i

theorem seen_entries {v : Tab ℕ} (hx : seen v x) : x ∈ entries v := by
  obtain ⟨h,i,rfl⟩ := hx
  apply List.mem_flatMap.mpr
  exact ⟨h,List.mem_finRange _,List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩⟩

def options (v : Tab ℕ) : Pairs :=
  (entries v).flatMap fun x => (entries v).map fun y => (x,y)

theorem options_all {v : Tab ℕ} (hx : seen v x) (hy : seen v y) : (x,y) ∈ options v := by
  exact List.mem_flatMap.mpr ⟨x,seen_entries hx,List.mem_map.mpr ⟨y,seen_entries hy,rfl⟩⟩
end J.Probe
end

section
namespace J.Probe
open J.Pack J.Projection

variable {n r b x y : ℕ} {u : Vec 56} {e : ℕ → ℚ} {c : H → ℚ}

instance decHit (v : Tab ℕ) (x : ℕ) (h : H) : Decidable (hit v x h) := by
  unfold hit
  infer_instance
instance decTwice (v : Tab ℕ) (x : ℕ) (h : H) : Decidable (twice v x h) := by
  unfold twice
  infer_instance
instance decShared (v : Tab ℕ) (x : ℕ) : Decidable (shared v x) := by
  unfold shared
  infer_instance
instance decExact (v : Tab ℕ) (x : ℕ) (h : H) : Decidable (exactMask v x h) := by
  unfold exactMask
  infer_instance
instance decSingle (v : Tab ℕ) (x : ℕ) (h : H) : Decidable (single v x h) := by
  unfold single
  infer_instance
instance decRepeat (v : Tab ℕ) (x y : ℕ) (h : H) : Decidable (repeatMask v x y h) := by
  unfold repeatMask
  infer_instance
instance decOK (v : Tab ℕ) (x y : ℕ) : Decidable (okMerge v x y) := by
  unfold okMerge
  infer_instance

inductive Plan
  | clash (t : Bool) (i j : I)
  | full (x : ℕ)
  | repeatAt (x : ℕ) (h k : H)
  | force (x y : ℕ) (a : H)
  | growAt (x : ℕ) (p q : H)
  | newAt (a p q : H)
  | fail

def row (v : Tab ℕ) (h : H) := (List.finRange 7).map (v h)
def validNew (v : Tab ℕ) (a : H) (x : ℕ) :=
  decide ((shared v x → ∃ h, exactMask v x h) ∧ ¬exactMask v x a)

def select (u : Vec 56) (a : Plan) : Pairs :=
  let v := table u
  match a with
  | .clash t i j =>
    if i ≠ j ∧ u (lab t i) = u (lab t j) then [] else fallback u
  | .full x =>
    if ∀ h, hit v x h then [] else fallback u
  | .repeatAt x h k =>
    if h ≠ k ∧ twice v x h ∧ twice v x k then [] else fallback u
  | .force x y h =>
    if exactMask v x h ∧ exactMask v y h then [(x,y)] else fallback u
  | .growAt x p q =>
    if p ≠ q ∧ shared v x ∧ ¬hit v x p ∧ ¬hit v x q then
      ((row v p ++ row v q).filter fun y => decide (okMerge v x y)).map fun y => (x,y)
    else fallback u
  | .newAt a p q =>
    if p ≠ q ∧ a ≠ p ∧ a ≠ q ∧ (entries v).all (validNew v a) then
      (row v p).flatMap fun x =>
        ((row v q).filter fun y => decide (single v x p ∧ single v y q ∧ okMerge v x y)).map
          fun y => (x,y)
    else fallback u
  | .fail => fallback u

theorem row_mem {v : Tab ℕ} {h : H} (hx : hit v x h) : x ∈ row v h := by
  obtain ⟨i,hi⟩ := hx
  exact List.mem_map.mpr ⟨i,List.mem_finRange _,hi⟩

theorem exact_seen {v : Tab ℕ} {a : H} (hx : exactMask v x a) : seen v x := by
  obtain ⟨h,ha⟩ := exists_ne a
  exact ⟨h,(hx h).mpr ha.symm⟩

set_option maxHeartbeats 1000000 in
theorem select_ok (m : Model n r b u e c) (plan : Plan) : Claims u e (select u plan) := by
  cases plan <;> simp only [select]
  case clash t i j =>
    split
    · next h => exact False.elim (h.1 (m.distinct t (congrArg e h.2)))
    · exact fallback_claims u e
  case full x =>
    split
    · next h => exact False.elim (no_full m.fits x h)
    · exact fallback_claims u e
  case repeatAt x h k =>
    split
    · next a => exact False.elim (a.1 (no_repeats m.fits a.2.1 a.2.2))
    · exact fallback_claims u e
  case force x y a =>
    split
    · next h =>
      exact ⟨x,y,List.mem_singleton_self _,exact_seen h.1,exact_seen h.2,
        pair_forced m.fits h.1 h.2⟩
    · exact fallback_claims u e
  case growAt x p q =>
    split
    · next a =>
      obtain ⟨y,hy,_,ok,eq⟩ := grow m.fits a.2.1 p q a.1 a.2.2.1 a.2.2.2
      have mem : y ∈ row (table u) p ++ row (table u) q :=
        List.mem_append.mpr (hy.imp row_mem row_mem)
      obtain ⟨h,k,_,hx,_⟩ := a.2.1
      refine ⟨x,y,List.mem_map.mpr ⟨y,List.mem_filter.mpr ⟨mem,decide_eq_true ok⟩,rfl⟩,
        ⟨h,hx⟩,?_,eq⟩
      exact hy.elim (fun hp => ⟨p,hp⟩) (fun hq => ⟨q,hq⟩)
    · exact fallback_claims u e
  case newAt a p q =>
    split
    · next h =>
      have chk (x : ℕ) (hx : seen (table u) x) :
          (shared (table u) x → ∃ j, exactMask (table u) x j) ∧ ¬exactMask (table u) x a :=
        of_decide_eq_true (List.all_eq_true.mp h.2.2.2 x (seen_entries hx))
      have complete (x) (hx : shared (table u) x) : ∃ j, exactMask (table u) x j := by
        obtain ⟨j,k,jk,hj,hk⟩ := hx
        exact (chk x ⟨j,hj⟩).1 ⟨j,k,jk,hj,hk⟩
      have absent (x) (hx : exactMask (table u) x a) : False := (chk x (exact_seen hx)).2 hx
      obtain ⟨x,y,hx,hy,_,ok,eq⟩ := new_target m.fits complete a absent p q h.1 h.2.1 h.2.2.1
      have hp := (hx p).mpr rfl
      have hq := (hy q).mpr rfl
      refine ⟨x,y,?_,⟨p,hp⟩,⟨q,hq⟩,eq⟩
      exact List.mem_flatMap.mpr ⟨x,row_mem hp,List.mem_map.mpr
        ⟨y,List.mem_filter.mpr ⟨row_mem hq,decide_eq_true ⟨hx,hy,ok⟩⟩,rfl⟩⟩
    · exact fallback_claims u e
  case fail => exact fallback_claims u e

def guided (n r : ℕ) (guide : ℕ → Plan) : Oracle := fun w =>
  select (readVec 56 ((2^r)^n) w) (guide w)

theorem guided_ok (n r : ℕ) (guide : ℕ → Plan) : Sound n r (guided n r guide) := by
  intro b u e c m lt
  unfold guided word
  rw [read_code u (fun i => Good.small (by omega : b < 2^r) (m.codes i))]
  exact select_ok m _
end J.Probe
end

section
namespace J.Probe
open J.Pack J.Projection

/- A single uniform bridge from projected rational tables to the packed verifier.
   Nonnegative coordinates are stored with common bias 10. -/
structure Chart (n : ℕ) where
  Z : I → Vec n
  Y : I → Vec n
  P : Tab I

variable {n r : ℕ}

def Chart.C (a : Chart n) (h : H) (i : I) : Vec n :=
  fun j => a.Z i j + a.Y (a.P h i) j - 10

def Chart.lanes (a : Chart n) (t : Fin 56) : Vec n :=
  let i : I := ⟨t.val%7,Nat.mod_lt _ (by decide)⟩
  if h : t.val < 42 then a.C ⟨t.val/7,by omega⟩ i
  else if t.val < 49 then a.Z i
  else a.Y i

theorem Chart.lane_cell (a : Chart n) (h : H) (i : I) : a.lanes (slot h i) = a.C h i := by
  fin_cases h <;> fin_cases i <;> rfl

theorem Chart.lane_row (a : Chart n) (i : I) : a.lanes (lab true i) = a.Z i := by
  fin_cases i <;> rfl

theorem Chart.lane_col (a : Chart n) (i : I) : a.lanes (lab false i) = a.Y i := by
  fin_cases i <;> rfl

def Chart.valid (a : Chart n) : Prop :=
  (∀ i j, a.lanes i j ≤ 20) ∧ (∀ h i j, 10 ≤ a.Z i j + a.Y (a.P h i) j)
instance (a : Chart n) : Decidable a.valid := by unfold Chart.valid; infer_instance

def Chart.data (a : Chart n) (r : ℕ) : Vec 56 := fun i => code (2^r) (a.lanes i)
def Chart.packed (a : Chart n) (r : ℕ) : ℕ := word n r (a.data r)
def centre (z : Vec n) := castVec z - (fun _ => (10:ℚ))
def vals (f : Form n) (Z : I → Vec n) (i : I) := f (centre (Z i))
def Chart.cells (a : Chart n) (f : Form n) : Tab ℚ :=
  fun h i => vals f a.Z i + vals f a.Y (a.P h i)

theorem Chart.centre_cell (a : Chart n) (hv : a.valid) (h : H) (i : I) :
    centre (a.C h i) = centre (a.Z i) + centre (a.Y (a.P h i)) := by
  funext j
  simp only [centre,castVec,Pi.sub_apply,Pi.add_apply,C,Nat.cast_sub (hv.2 h i j),
    Nat.cast_add,Nat.cast_ofNat]
  ring

theorem Chart.model (a : Chart n) (hv : a.valid) (hr : 20 < 2^r) (f : Form n) (c : H → ℚ)
    (ri : Function.Injective (vals f a.Z)) (ci : Function.Injective (vals f a.Y))
    (m : Fits (a.cells f) id c) :
    ∃ e, Model n r 20 (a.data r) e c := by
  let e := fun z => f (castVec (readVec n (2^r) z)) + (-f (fun _ => (10:ℚ)))
  have value (i) : e (a.data r i) = f (centre (a.lanes i)) := by
    simp only [e,data,read_code _ (fun j => (hv.1 i j).trans_lt hr),centre,map_add,map_neg,sub_eq_add_neg]
  have row i : e (a.data r (lab true i)) = vals f a.Z i := by rw [value,lane_row]; rfl
  have col i : e (a.data r (lab false i)) = vals f a.Y i := by rw [value,lane_col]; rfl
  have cell h i : e (table (a.data r) h i) = a.cells f h i := by
    rw [table,value,lane_cell,centre_cell a hv,map_add]
    rfl
  refine ⟨e,realise f _ hr,fun i => ⟨a.lanes i,hv.1 i,rfl⟩,?_,?_⟩
  · intro t i j he
    cases t
    · exact ci ((col i).symm.trans (he.trans (col j)))
    · exact ri ((row i).symm.trans (he.trans (row j)))
  · constructor
    · simp only [cell]
      exact m.cover
    · simp only [cell]
      exact m.apart

def Chart.avoids (a : Chart n) : Prop :=
  ∀ (f : Form n) (c : H → ℚ), Function.Injective (vals f a.Z) →
    Function.Injective (vals f a.Y) → Fits (a.cells f) id c → False

theorem Chart.certify (a : Chart n) (hv : a.valid) (hr : 20 < 2^r)
    {guide : Oracle} (gs : Sound n r guide) (fuel : ℕ)
    (proof : verify n r guide fuel 20 (a.packed r) = true) : a.avoids := by
  intro f c ri ci m
  obtain ⟨e,me⟩ := a.model hv hr f c ri ci m
  exact verify_sound gs fuel me proof
end J.Probe
end

section
namespace J.Probe.Canonical
open J.Pack J.Projection

/- A hint contains a chart and a compact lookup table. Every suggested
   branch must pass the sound guide validator on its actual state. -/
structure Hint where
  q : ℕ
  n : ℕ
  r : ℕ
  fuel : ℕ
  assignments : ℕ
  labels : ℕ
  buckets : ℕ
  slots : ℕ
  offsets : ℕ
  count : ℕ
  dict : ℕ
  entries : ℕ

def toI (x : ℕ) : I := ⟨x%7,Nat.mod_lt _ (by decide)⟩
def toH (x : ℕ) : H := ⟨x%6,Nat.mod_lt _ (by decide)⟩

def Hint.chart (a : Hint) : Chart a.n where
  Z i j :=
    if j.val < a.n/2 then digit 21 ((a.n/2)*i.val+j.val) a.labels
    else if j.val+1 = a.n ∧ 7 ≤ i.val + a.q then 11 else 10
  Y i j :=
    if a.n/2 ≤ j.val ∧ j.val+1 < a.n then
      digit 21 ((a.n/2)*(i.val+6)+j.val) a.labels
    else 10
  P h i := toI (a.assignments / 7^(7*h.val+i.val))

def Hint.instruction (a : Hint) (w : ℕ) : ℕ :=
  let off := digit a.slots (w % a.buckets) a.offsets
  let j := (w / a.buckets + off) % a.slots
  if a.count = 0 then digit 16384 j a.entries else
    digit 16384 (digit a.count j a.entries) a.dict

def Hint.guide (a : Hint) (w : ℕ) : Plan :=
  let lane := fun i => digit (2^(a.n*a.r)) i w
  let t := a.instruction w
  if t < 10600 then .force (lane (t/252)) (lane (t/6%42)) (toH t)
  else if t < 12200 then
    let u := t-10600
    .growAt (lane (u/36)) (toH (u/6)) (toH u)
  else if t < 14000 then
    let u := t-12200
    .repeatAt (lane (u/36)) (toH (u/6)) (toH u)
  else if t < 14200 then
    let u := t-14000
    .clash (decide (70 ≤ u)) (toI (u%70/7)) (toI u)
  else .full (lane (t-14200))

def Hint.replay (a : Hint) : Bool :=
  (decide (20 < 2^a.r) && decide a.chart.valid) &&
    verify a.n a.r (guided a.n a.r a.guide) a.fuel 20 (a.chart.packed a.r)

theorem Hint.sound (a : Hint) (ok : a.replay = true) : a.chart.avoids := by
  simp only [replay,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact a.chart.certify ok.1.2 ok.1.1 (guided_ok a.n a.r a.guide) a.fuel ok.2

theorem group_sound (A : List Hint) (ok : A.all Hint.replay = true) :
    ∀ a ∈ A, a.chart.avoids :=
  fun a ha => a.sound (List.all_eq_true.mp ok a ha)
end J.Probe.Canonical
end

section
namespace J.Probe.Canonical
open J.Probe
def groupRest1942d351884b1e0 : List Hint := [
  ⟨3,5,188,5,0x178cf3dd8e40cc6fa06ef93eaf7804,0x4bb2b4e1c2803af208a7d324ba3d8d5,22,73,0x2d2a498495dfabb4ffb1cb074325314de,26,0xdbff6fcdbef6f9dbe36f7c2b3097c19305dc01aff4bf36faabea6bf1aabea5da8c2a2ba7ba9e4a6a699b17f8000,0x15deac60e918dea3f29979cb9efd50ee1d94df03871f69df21327f57dbfc82d997d7291825fcd1569593⟩]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem validatedRest1942d351884b1e0 : ∀ a ∈ groupRest1942d351884b1e0, a.chart.avoids := by
  apply group_sound
  decide +kernel


-- 3#21
def groupRest1942d351884b1e1 : List Hint := [
  ⟨3,5,188,5,0xf24708bcc963c8f006ecde21cc984,0x4bb2b4e1c2803af1e99f58f44949192,31,101,0x29760d735fc5c3f316930ffd7ce07bb44d4795189ae6e4fafc6,40,0xddfb710dc2b703dc0b6ffdbf36fbdbeb6f8dbdf6b9dadb6b3dacb08fc19f066c193016bfd2ff3bf36faab056bf6af4aabea976a30a8ae9eea77a9dca69a9a3a67299b17f8000,0x286699ae585ca395521bcb879d72ac340717a08c3e0a48bca769a403459f021cfe0a221a70f1c1ad4d22fb1f97152ca509b11671fd544eb1bbb4bd8331549f313395fe2⟩]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem validatedRest1942d351884b1e1 : ∀ a ∈ groupRest1942d351884b1e1, a.chart.avoids := by
  apply group_sound
  decide +kernel


-- 3#22
def groupRest1942d351884b1e2 : List Hint := [
  ⟨3,5,188,5,0x178cf3dd8e4280a2281ef6f75decd4,0x4bb2b4e1c2803af20894dca8c072ae1,29,105,0x4ff0d310ca7eb75ccbf05a95772032781986b2d6a3d04544,40,0xddf771fdc4370adc27702dc076ffdbf36fbdbeb6f8dbdf6badae76b3dacb090c23f089bfcefcdbeaec15afc6bcdaabea69a976a30a8aea19a7ba9e1a7729ada67299b1814000,0x482988a7985d58f6236bb3d4d926525dacfa9ea72649d4023c7d636c0b71477210c3f0336160f8217e0924411a8abb95a2af8b7df2ed3213bf31e06558fa7a952fc1e8c8201f⟩]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem validatedRest1942d351884b1e2 : ∀ a ∈ groupRest1942d351884b1e2, a.chart.avoids := by
  apply group_sound
  decide +kernel


-- 3#26
def groupRest1942d351884b1e3 : List Hint := [
  ⟨3,5,188,5,0x1b59e5029df3c86ae9cd1657d76a5c,0x4b187e7fb389c9a336ec25f659ab33e,37,123,0x4ca43a80c8dfe6c7465fbbdd83b88c179070dd5bfe352d3c6b2ead2e23c82b80,51,0x377edc3f708dc076ffdbf36fbdbeb6f9dbe36f7db476b4dacf6b2dac7088c11f040c0e7016c056ff3bfcaff1bf36cc9ae5eb96ae36b87ae16ad3a9eaa60a946a3ea8e6a2da8569e8a7729b9a65a994a5c860817fc5f91420000,0x1580c3cf3f5d45016bec9de702af2f9abb078286410bf65abf5d927c9e5557cc8d8c29f755ca60f9525e041f0a4476a261c86cd88a4cc69d964c31019679402eccd7a486f2333814236ce406b3b371a8231032aa607aba7⟩]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem validatedRest1942d351884b1e3 : ∀ a ∈ groupRest1942d351884b1e3, a.chart.avoids := by
  apply group_sound
  decide +kernel


-- 3#65
def groupShallow112 : List Hint := [
  ⟨3,3,46,3,0xcf90de12a13c46eb920a64c9c0aa8,0x1496b12565761db0,8,37,66708896217,16,0xdc27703dc0b6fcdbeb6f7c223047c102ff5b0e6ab1a9da9b9a5c4000,0xa90fe1b30e05ca7800900000060200fd0a46c⟩]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem validatedShallow112 : ∀ a ∈ groupShallow112, a.chart.avoids := by
  apply group_sound
  decide +kernel


-- 3#70
def groupThird8 : List Hint := [
  ⟨3,3,93,4,0xec71704234c1210bf0c366a060152,0x1496dc7d5c432ff6,17,47,0x64f668cce9c53fa75,19,0x377cdc3f702dbf36fbdbdf05dc123040bfc6fa9b502ab8aa52a56a8ca9e1a770000,0xa9d39b2334489df8c4e22f5a773596e5880278c2e0f266cdd2⟩]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem validatedThird8 : ∀ a ∈ groupThird8, a.chart.avoids := by
  apply group_sound
  decide +kernel


-- 3#37, 3#39
end J.Probe.Canonical
end

section
namespace J.Probe.Speed
open J.Projection J.Pack J.Probe.Canonical Finset
variable {u : Vec 56} {x y : ℕ} {v : Tab ℕ} {h : H}

def count (v : Tab ℕ) (x : ℕ) (h : H) : ℕ :=
  (if v h 0 = x then 1 else 0) + (if v h 1 = x then 1 else 0) +
  (if v h 2 = x then 1 else 0) + (if v h 3 = x then 1 else 0) +
  (if v h 4 = x then 1 else 0) + (if v h 5 = x then 1 else 0) +
  (if v h 6 = x then 1 else 0)

theorem count_eq (v : Tab ℕ) (x : ℕ) (h : H) :
    count v x h = (univ.filter fun i => v h i = x).card := by
  rw [card_filter]
  simp only [count, I, Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero, add_assoc]
  rfl

theorem count_hit : 1 ≤ count v x h ↔ hit v x h := by
  rw [count_eq,one_le_card]
  simp only [hit, Finset.Nonempty,mem_filter,mem_univ,true_and]

theorem count_twice : 2 ≤ count v x h ↔ twice v x h := by
  rw [count_eq]
  change 1 < _ ↔ _
  simp only [one_lt_card_iff,twice,mem_filter,mem_univ,true_and]
  exact exists_congr fun i => exists_congr fun j => by tauto

def indicator (a : ℕ) (f : H → ℕ) : ℕ :=
  (if a ≤ f 0 then 1 else 0) + (if a ≤ f 1 then 1 else 0) +
  (if a ≤ f 2 then 1 else 0) + (if a ≤ f 3 then 1 else 0) +
  (if a ≤ f 4 then 1 else 0) + (if a ≤ f 5 then 1 else 0)

theorem indicator_eq (a : ℕ) (f : H → ℕ) :
    indicator a f = (univ.filter fun h => a ≤ f h).card := by
  rw [card_filter]
  simp only [indicator,H,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero,add_assoc]
  rfl

def can (v : Tab ℕ) (x y : ℕ) : Bool :=
  let f := fun h => count v x h + count v y h
  decide (indicator 1 f < 6 ∧ indicator 2 f ≤ 1)

theorem can_spec (v : Tab ℕ) (x y : ℕ) : can v x y = decide (okMerge v x y) := by
  let f := fun h => count v x h + count v y h
  have full : indicator 1 f < 6 ↔ ∃ h, ¬hit v x h ∧ ¬hit v y h := by
    rw [indicator_eq]
    change _ < (univ : Finset H).card ↔ _
    rw [lt_iff_le_and_ne,and_iff_right (card_filter_le ..), Ne, card_filter_eq_iff]
    simp only [mem_univ,forall_const,not_forall,← count_hit]
    exact exists_congr fun h => by dsimp [f]; omega
  have dupe : indicator 2 f ≤ 1 ↔ ∀ h k, repeatMask v x y h → repeatMask v x y k → h = k := by
    have eq (h) : 2 ≤ f h ↔ repeatMask v x y h := by
      simp only [f,repeatMask,← count_twice,←count_hit]
      omega
    rw [indicator_eq,card_le_one]
    simp only [mem_filter,mem_univ,true_and,eq]
    exact ⟨fun p h k x y => p h x k y,fun p h x k y => p h k x y⟩
  apply Bool.eq_iff_iff.mpr
  unfold can
  dsimp only
  rw [decide_eq_true_eq,decide_eq_true_eq]
  exact and_congr full dupe

def quick (u : Vec 56) (a : Plan) : Pairs :=
  let v := table u
  match a with
  | .growAt x p q =>
    if p ≠ q ∧ shared v x ∧ ¬hit v x p ∧ ¬hit v x q then
      ((row v p ++ row v q).filter (can v x)).map fun y => (x,y)
    else fallback u
  | _ => select u a

theorem quick_eq (u : Vec 56) (a : Plan) : quick u a = select u a := by
  cases a <;> try rfl
  have eq (z : ℕ) : can (table u) z = fun y => decide (okMerge (table u) z y) :=
    funext (can_spec (table u) z)
  simp only [quick,select,eq]

def src (n r w : ℕ) (i : Fin 56) := (w >>> (r*n*i.val)) &&& ((1 <<< (r*n))-1)
theorem src_eq (n r w : ℕ) : src n r w = readVec 56 ((2^r)^n) w := by
  funext i
  simp only [src,readVec,digit,Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,one_mul,
    Nat.and_two_pow_sub_one_eq_mod,← pow_mul]

def oracle (n r : ℕ) (g : ℕ → Plan) : Oracle := fun w => quick (src n r w) (g w)
theorem ok (n r : ℕ) (g : ℕ → Plan) : Sound n r (oracle n r g) := by
  have eq : oracle n r g = guided n r g := by
    funext w
    rw [oracle,quick_eq,src_eq,guided]
  rw [eq]
  exact @guided_ok n r g

def replay (a : Hint) : Bool :=
  (decide (20 < 2^a.r) && decide a.chart.valid) &&
    verify a.n a.r (oracle a.n a.r a.guide) a.fuel 20 (a.chart.packed a.r)
theorem sound (a : Hint) (h : replay a = true) : a.chart.avoids := by
  simp only [replay,Bool.and_eq_true,decide_eq_true_eq] at h
  exact a.chart.certify h.1.2 h.1.1 (ok a.n a.r a.guide) a.fuel h.2
end J.Probe.Speed
namespace J.Probe.Canonical
theorem group_speed (A : List Hint) (good : A.all Speed.replay = true) :
    ∀ a ∈ A, a.chart.avoids :=
  fun a ha => Speed.sound a (List.all_eq_true.mp good a ha)
end J.Probe.Canonical
end

section
namespace J.Probe.Adaptive
open J.Pack J.Projection J.Probe.Canonical

variable {m n r b d x y k : ℕ} {u : Vec 56} {e : ℕ → ℚ} {c : H → ℚ}

def Near (a c : Vec n) (d : ℕ) := ∀ i, a i ≤ c i + d ∧ c i ≤ a i + d

def span (R x y : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => max (span R x y n) (max (digit R n x - digit R n y) (digit R n y - digit R n x))

theorem span_le (R x y j : ℕ) (lt : j < n) :
    digit R j x ≤ digit R j y + span R x y n ∧
    digit R j y ≤ digit R j x + span R x y n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [span]
    by_cases eq : j = n
    · subst j; omega
    · have := ih (by omega)
      omega

theorem span_symm (R x y n : ℕ) : span R x y n = span R y x n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [span,span,ih,max_comm (digit R n x - digit R n y)]

theorem span_ok {R : ℕ} (lt : b < R) {a c : Vec n}
    (ha : ∀ i, a i ≤ b) (hc : ∀ i, c i ≤ b) :
    Near a c (span R (code R a) (code R c) n) := by
  intro i
  have h := span_le R (code R a) (code R c) i.val i.isLt
  rwa [digit_code _ (fun j => lt_of_le_of_lt (ha j) lt),
    digit_code _ (fun j => lt_of_le_of_lt (hc j) lt)] at h

def step (b d : ℕ) (k : Fin n) (a c v : Vec n) : Vec n :=
  fun i => (a k - c k) * v i + v k * c i + b*d - v k * a i
def offset (n R b d : ℕ) : ℕ := code R (fun _ : Fin n => b*d)

theorem step_bound {a c v : Vec n} (hd : Near a c d)
    (hv : ∀ i, v i ≤ b) (k i : Fin n) : step b d k a c v i ≤ 3*b*d := by
  have p : (a k-c k)*v i ≤ b*d := by
    have := (hd k).1
    rw [mul_comm]
    exact Nat.mul_le_mul (hv i) (by omega)
  have q := Nat.mul_le_mul_left (v k) (hd i).2
  rw [mul_add] at q
  have := Nat.mul_le_mul_right d (hv k)
  unfold step
  rw [mul_assoc]
  omega

theorem offset_le {a c : Vec n} (hd : Near a c d) {v : ℕ} (hv : v ≤ b) (i) :
    v*a i ≤ v*c i + b*d := by
  have h := Nat.mul_le_mul_left v (hd i).1
  rw [mul_add] at h
  exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_right d hv) _)

theorem code_step {R b : ℕ} (lt : b < R) {a c v : Vec n} (hd : Near a c d)
    (ha : ∀ i, a i ≤ b) (hc : ∀ i, c i ≤ b) (hv : ∀ i, v i ≤ b) (k : Fin n) :
    advance R (offset n R b d) k.val (code R a) (code R c) (code R v) =
      code R (step b d k a c v) := by
  simp only [advance, digit_code a (fun i => lt_of_le_of_lt (ha i) lt),
    digit_code c (fun i => lt_of_le_of_lt (hc i) lt),
    digit_code v (fun i => lt_of_le_of_lt (hv i) lt)]
  apply Nat.sub_eq_of_eq_add
  simp only [offset,code,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [← mul_assoc, ← add_mul, step]
  have h := offset_le hd (hv k) i
  rw [Nat.sub_add_cancel (by omega)]


theorem step_linear {b : ℕ} {a c v : Vec n}
    (hd : Near a c d) (hv : ∀ i, v i ≤ b) (k : Fin n) :
    castVec (step b d k a c v) =
      ((a k - c k : ℕ) : ℚ) • castVec v + (v k : ℚ) • (castVec c - castVec a) +
        castVec (fun _ => b*d) := by
  funext i
  have h := offset_le hd (hv k) i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, castVec, step]
  rw [Nat.cast_sub (by omega)]
  simp only [Nat.cast_add, Nat.cast_mul]
  ring

def recover (n R b d α : ℕ) (f : (Fin n → ℚ) →ₗ[ℚ] ℚ) (x : ℕ) : ℚ :=
  (f (castVec (readVec n R x)) - f (castVec (fun _ => b*d))) / α

theorem recover_advance {R b : ℕ} (lt : b < R) (small : 3*b*d < R) {a c v : Vec n} (hd : Near a c d)
    (ha : ∀ i, a i ≤ b) (hc : ∀ i, c i ≤ b) (hv : ∀ i, v i ≤ b)
    (k : Fin n) (pivot : c k < a k)
    (f : (Fin n → ℚ) →ₗ[ℚ] ℚ) (eq : f (castVec a) = f (castVec c)) :
    recover n R b d (a k - c k) f
      (advance R (offset n R b d) k.val (code R a) (code R c) (code R v)) = f (castVec v) := by
  have nz : ((a k - c k : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (Nat.sub_pos_of_lt pivot).ne'
  rw [code_step lt hd ha hc hv, recover,
    read_code _ (fun i => lt_of_le_of_lt (step_bound hd hv k i) small),
    step_linear hd hv, map_add, map_add, map_smul, map_smul, map_sub, eq]
  simp only [sub_self, mul_zero, add_zero, add_sub_cancel_right, smul_eq_mul]
  exact mul_div_cancel_left₀ _ nz

theorem advance_preserves {R : ℕ} (lt : b < R) (small : 3*b*d < R)
    (dif : span R x y n = d)
    (repr : AffineEval n R b e) (hx : Good n R b x) (hy : Good n R b y)
    (eq : e x = e y) (hk : k < n) (piv : digit R k y < digit R k x) :
    ∃ e' : ℕ → ℚ, AffineEval n R (3*b*d) e' ∧
      ∀ z, Good n R b z → Good n R (3*b*d) (advance R (offset n R b d) k x y z) ∧
        e' (advance R (offset n R b d) k x y z) = e z := by
  obtain ⟨a,ha,rfl⟩ := hx
  obtain ⟨c,hc,rfl⟩ := hy
  have hd : Near a c d := dif ▸ span_ok lt ha hc
  obtain ⟨f,t,hf⟩ := repr
  let i : Fin n := ⟨k,hk⟩
  have pivot : c i < a i := by
    simpa only [digit_code a (fun j => lt_of_le_of_lt (ha j) lt),
      digit_code c (fun j => lt_of_le_of_lt (hc j) lt)] using
      (show digit R i.val (code R c) < digit R i.val (code R a) from piv)
  rw [hf a ha, hf c hc, add_left_inj] at eq
  refine ⟨fun w => recover n R b d (a i - c i) f w + t, ?_, ?_⟩
  · let u : ℚ := ((a i - c i : ℕ) : ℚ)⁻¹
    refine ⟨u • f, t - u * f (castVec (fun _ => b*d)), ?_⟩
    intro v hv
    dsimp only
    rw [recover,read_code v (fun j => lt_of_le_of_lt (hv j) small),
      LinearMap.smul_apply, smul_eq_mul]
    dsimp only [u]
    ring
  · rintro _ ⟨v,hv,rfl⟩
    refine ⟨⟨step b d i a c v,step_bound hd hv i,(code_step lt hd ha hc hv i).symm⟩,?_⟩
    exact (congrArg (· + t) (recover_advance lt small hd ha hc hv i pivot f eq)).trans (hf v hv).symm

theorem advance_add {R : ℕ} (lt : b < R) (dif : span R x y n = d)
    (hx : Good n R b x) (hy : Good n R b y)
    (z : ℕ) (hz : Good n R b z) (hk : k < n) :
    advance R (offset n R b d) k x y z + digit R k z * x =
    (digit R k x - digit R k y) * z + digit R k z * y + offset n R b d := by
  obtain ⟨a,ha,rfl⟩ := hx
  obtain ⟨c,hc,rfl⟩ := hy
  have hd : Near a c d := dif ▸ span_ok lt ha hc
  obtain ⟨v,hv,rfl⟩ := hz
  apply Nat.sub_add_cancel
  refine le_trans ?_ (Nat.add_le_add_right (Nat.le_add_left _ _) _)
  have digit_le : digit R k (code R v) ≤ b :=
    (digit_code v (fun i => lt_of_le_of_lt (hv i) lt) ⟨k,hk⟩).le.trans (hv _)
  simp only [offset,code,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  simp only [← mul_assoc,← add_mul]
  exact Nat.mul_le_mul_right _ (offset_le hd digit_le i)

theorem advance_many {u : Vec m} (lt : b < 2^r) (dif : span (2^r) x y n = d)
    (hx : Good n (2^r) b x) (hy : Good n (2^r) b y)
    (hk : k < n) (hu : ∀ i, Good n (2^r) b (u i)) :
    advanceMany ((2^r)^n) m (2^r) (offset n (2^r) b d) k x y (code ((2^r)^n) u) =
      code ((2^r)^n) (fun i => advance (2^r) (offset n (2^r) b d) k x y (u i)) := by
  have get : gather ((2^r)^n) m (2^r) k (code ((2^r)^n) u) =
      code ((2^r)^n) (fun i => digit (2^r) k (u i)) := by
    unfold Good at hu
    choose v h1 h2 using hu
    have ve : u = fun i => code (2^r) (v i) := funext fun i => (h2 i).symm
    have good (i j) := lt_of_le_of_lt (h1 i j) lt
    rw [ve, gather_code v good ⟨k,hk⟩]
    exact congrArg (code _) (funext fun i => (digit_code _ (good i) ⟨k,hk⟩).symm)
  rw [advanceMany]
  rw [get, ← code_const]
  apply Nat.sub_eq_of_eq_add
  simp only [code, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have p := congrArg (· * (((2:ℕ)^r)^n)^i.val) (advance_add (y:=y) lt dif hx hy _ (hu i) hk)
  apply Eq.trans _ (Eq.trans p.symm _)
  · ring
  · ring

def transform (n r b d k x y w : ℕ) :=
  advanceMany ((2^r)^n) 56 (2^r) (offset n (2^r) b d) k x y w

theorem transform_ok (m : Model n r b u e c)
    (dif : span (2^r) x y n = d) (lt : b < 2^r) (small : 3*b*d < 2^r)
    (hx : Good n (2^r) b x) (hy : Good n (2^r) b y)
    (eq : e x = e y) (hk : k < n) (piv : digit (2^r) k y < digit (2^r) k x) :
    ∃ v f, Model n r (3*b*d) v f c ∧
      transform n r b d k x y (word n r u) = word n r v := by
  obtain ⟨f,hf,step⟩ := advance_preserves lt small dif m.aff hx hy eq hk piv
  let g := advance (2^r) (offset n (2^r) b d) k x y
  refine ⟨fun i => g (u i),f,⟨hf,?_,?_,?_⟩,advance_many lt dif hx hy hk m.codes⟩
  · exact fun i => (step _ (m.codes i)).1
  · intro t i j h
    exact m.distinct t ((step _ (m.codes _)).2.symm.trans (h.trans (step _ (m.codes _)).2))
  · exact transfer m.fits g f id Function.injective_id
      (fun h i => (step _ (m.codes (slot h i))).2)

def attempt (n r b d w x y : ℕ) : Option ℕ :=
  let k := Nat.log2 (x ^^^ y) / r
  if k < n ∧ digit (2^r) k y < digit (2^r) k x then
    some (transform n r b d k x y w)
  else none

def follow (n r b d w x y : ℕ) : Option ℕ :=
  if y < x then attempt n r b d w x y else attempt n r b d w y x

theorem attempt_ok (m : Model n r b u e c)
    (dif : span (2^r) x y n = d) (lt : b < 2^r) (small : 3*b*d < 2^r)
    (hx : Good n (2^r) b x) (hy : Good n (2^r) b y)
    (eq : e x = e y) {z : ℕ} (h : attempt n r b d (word n r u) x y = some z) :
    ∃ v f, Model n r (3*b*d) v f c ∧ z = word n r v := by
  unfold attempt at h
  dsimp only at h
  split at h
  · next step =>
    rw [← Option.some.inj h]
    exact transform_ok m dif lt small hx hy eq step.1 step.2
  · contradiction

theorem follow_ok (m : Model n r b u e c)
    (dif : span (2^r) x y n = d) (lt : b < 2^r) (small : 3*b*d < 2^r)
    (hx : Good n (2^r) b x) (hy : Good n (2^r) b y)
    (eq : e x = e y) {z : ℕ} (h : follow n r b d (word n r u) x y = some z) :
    ∃ v f, Model n r (3*b*d) v f c ∧ z = word n r v := by
  unfold follow at h
  split at h
  · exact attempt_ok m dif lt small hx hy eq h
  · exact attempt_ok m ((span_symm ..).trans dif) lt small hy hx eq.symm h

def verify (n r : ℕ) (o : Oracle) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel+1, b, w =>
    if 2*b < 2^r then
      (o w).all fun p =>
        let d := span (2^r) p.1 p.2 n
        if 3*b*d < 2^r then
          match follow n r b d w p.1 p.2 with
          | some z => verify n r o fuel (3*b*d) z
          | none => false
        else false
    else false

theorem verify_sound {o : Oracle} (valid : Sound n r o) (fuel : ℕ)
    (m : Model n r b u e c) (ok : verify n r o fuel b (word n r u) = true) : False := by
  induction fuel generalizing b u e with
  | zero => simp [verify] at ok
  | succ fuel ih =>
    rw [verify] at ok
    split at ok
    · next bounds =>
      obtain ⟨x,y,hxy,⟨h,i,hx⟩,⟨k,j,hy⟩,eq⟩ := valid m bounds
      have check := List.all_eq_true.mp ok (x,y) hxy
      change u (slot h i) = x at hx
      change u (slot k j) = y at hy
      have ax := m.codes (slot h i)
      have ay := m.codes (slot k j)
      rw [hx] at ax
      rw [hy] at ay
      dsimp only at check
      split at check
      · next small =>
        split at check
        · next z hz =>
          obtain ⟨v,f,m',out⟩ := follow_ok m rfl (by omega) small ax ay eq hz
          rw [out] at check
          exact ih m' check
        · contradiction
      · contradiction
    · contradiction

def replay (a : Hint) : Bool :=
  (decide (20 < 2^a.r) && decide a.chart.valid) &&
    verify a.n a.r (Speed.oracle a.n a.r a.guide) a.fuel 20 (a.chart.packed a.r)
theorem sound (a : Hint) (h : replay a = true) : a.chart.avoids := by
  simp only [replay,Bool.and_eq_true,decide_eq_true_eq] at h
  intro f c ri ci m
  obtain ⟨e,me⟩ := a.chart.model h.1.2 h.1.1 f c ri ci m
  exact verify_sound (@Speed.ok a.n a.r a.guide) a.fuel me h.2
end J.Probe.Adaptive
namespace J.Probe.Canonical
theorem group_adaptive (A : List Hint) (good : A.all Adaptive.replay = true) :
    ∀ a ∈ A, a.chart.avoids :=
  fun a ha => Adaptive.sound a (List.all_eq_true.mp good a ha)
end J.Probe.Canonical
end

section
namespace J.Probe.Turbo
open J.Pack J.Projection J.Probe.Canonical J.Probe.Speed Finset
def every (f : H → Prop) : Prop := f 0 ∧ f 1 ∧ f 2 ∧ f 3 ∧ f 4 ∧ f 5

instance (f : H → Prop) [DecidablePred f] : Decidable (every f) := by
  unfold every
  infer_instance

theorem all (f : H → Prop) : every f ↔ ∀ h, f h := by
  simp only [every,H,Fin.forall_fin_succ,Fin.forall_fin_zero,and_true]
  rfl

theorem shared_eq (v : Tab ℕ) (x : ℕ) : 2 ≤ indicator 1 (count v x) ↔ shared v x := by
  rw [indicator_eq]
  change 1 < _ ↔ _
  simp only [one_lt_card_iff,shared,mem_filter,mem_univ,true_and,count_hit]
  exact exists_congr fun i => exists_congr fun j => by tauto

def req (v : Tab ℕ) (x : ℕ) (a : H) := every (fun h => 1 ≤ count v x h ↔ a ≠ h)

instance (v : Tab ℕ) (x : ℕ) (a : H) : Decidable (req v x a) := by
  unfold req
  infer_instance

theorem req_eq (v : Tab ℕ) (x : ℕ) (a : H) : req v x a ↔ exactMask v x a := by
  simp only [req,all,count_hit,exactMask]

def probe (u : Vec 56) (a : Plan) : Pairs :=
  let v := table u
  match a with
  | .full x =>
    if every (fun h => 1 ≤ count v x h) then [] else fallback u
  | .repeatAt x h k =>
    if h ≠ k ∧ 2 ≤ count v x h ∧ 2 ≤ count v x k then [] else fallback u
  | .force x y h =>
    if req v x h ∧ req v y h then [(x,y)] else fallback u
  | .growAt x p q =>
    if p ≠ q ∧ 2 ≤ indicator 1 (count v x) ∧ ¬1 ≤ count v x p ∧ ¬1 ≤ count v x q then
      ((row v p ++ row v q).filter (can v x)).map fun y => (x,y)
    else fallback u
  | _ => quick u a

theorem probe_eq (u : Vec 56) (a : Plan) : probe u a = quick u a := by
  cases a <;> try rfl
  all_goals simp only [probe,quick,select,all,count_hit,count_twice,shared_eq,req_eq]

def choose (n r : ℕ) (g : ℕ → Plan) : Oracle :=
  fun w => (probe (src n r w) (g w)).eraseDups

theorem correct (n r : ℕ) (g : ℕ → Plan) : Sound n r (choose n r g) := by
  intro b u e c m lt
  obtain ⟨x,y,mem,hx,hy,hxy⟩ := Speed.ok n r g m lt
  refine ⟨x,y,?_,hx,hy,hxy⟩
  rw [choose,List.mem_eraseDups,probe_eq]
  exact mem

def replay (a : Hint) : Bool :=
  (decide (20 < 2^a.r) && decide a.chart.valid) &&
    Adaptive.verify a.n a.r (choose a.n a.r a.guide) a.fuel 20 (a.chart.packed a.r)
theorem sound (a : Hint) (h : replay a = true) : a.chart.avoids := by
  simp only [replay,Bool.and_eq_true,decide_eq_true_eq] at h
  intro f c ri ci m
  obtain ⟨e,me⟩ := a.chart.model h.1.2 h.1.1 f c ri ci m
  exact Adaptive.verify_sound (@correct a.n a.r a.guide) a.fuel me h.2
end J.Probe.Turbo
namespace J.Probe.Canonical
theorem group_turbo (A : List Hint) (good : A.all Turbo.replay = true) :
    ∀ a ∈ A, a.chart.avoids :=
  fun a ha => Turbo.sound a (List.all_eq_true.mp good a ha)
end J.Probe.Canonical


namespace J.Probe.Canonical
open J.Probe
def groupProbe0 : List Hint := [
  ⟨3,5,33,6,0x23fd023f33941ea00d1f21e750c3ee,0x4bab8da3794ba8d7ef94d488f71559c,41,139,0xbdf257702a0d76eed9b1a751fffb969f94bd9f1d1a4075fe362e4bd4c31f9ab23cc51767,45,0x377edc4770adc27701dbff6fcdbeb6f9dbe36f7daeb6b9dadb6b3dacb6b1c2b3088c103039c01aff1bf36fabbeaac15afdaabeaabea5da8c2a19a7929e1a77a9dca6b69a9a68e9a0a67699ca66c000,0x59da6bd53d2286cc76f7ac16bfa020f75b7ef0de4f373c2f5eb580f06bdecfa808628d13ab8f45328c0dfa3e617790641fb1bdd24d050dafb0537aaf345a3811d30fbe541a211b3d0e29c0f9b2d66b7f072b76aa98d3d1968069f24ad12582b⟩]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem validatedProbe0 : ∀ a ∈ groupProbe0, a.chart.avoids := by
  apply group_turbo
  decide +kernel
def groupBroad3 : List Hint := [
  ⟨3,5,38,6,0xca131e77de32156c20b46cdd9215c,0x45a3706c399e3bdd86f0b4a20e65dd3,97,321,0x20dad9e3008f438830f2929d8723b1edb44cef7daac6a39ddf7e3c1dec55b087a8d72476b230f42ec1e5a08e9b17d09fc24e80920da0b9acfdca74348539ffd6053308c117ee995432cc4cce76467a695763127c42e67a97b381762c93d7d7c79fad288a64,76,0xdc7f711dc2b709dc23703dc076ffdbf36fadbe76f8dbdf6d9db476b6dad36b3dacb6b1c2b308fc22305dc10b041c103039c05b015bfd2ff3bfcaff1bf3efcebf36e38b596cccb076c18b056bc0aea6b97ae5ab8dae2ab87ae16ae6ab4eab8aac2a7ba9eaa67a976a3ca8e6a2da8269e1a7769c4a70e9bfa6e6997a65a9941814506101c000,0x286bf0379682a64ca4e220f7db92b826dd897dbb3dc71fcd75c28de9c0ca59b34678bbfb5b6d70ddaa2aaf7191b6aa6e9be684863da3a9fc6a9d0a12363b4f963daa1019998a4e001a5c153af44511ad54a4abda9c17d279832e2baab5dcd069c23fb6b82f5458f7675d56e0d8fd469865a99038976a32be6272ccfd85a128b2eb6cf3e7bdacd6ffe8bda6ec98ed02cbfae64c36aaea5441c989c90e6a30cc055646613d14e4d1be76de7cd3ce671fbbfce10134645c2f8d7d9485a88065c79e854d8e2825f846fa77a6d811ba9da51bf11668da8b97cfcc9e23d2c1ac0d9a889af0f4dedc9c4e376027873010bf5ecf4f56c64a4ce2fbe16a0ec8⟩]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem validatedBroad3 : ∀ a ∈ groupBroad3, a.chart.avoids := by
  apply group_turbo
  decide +kernel


-- 3#54
def groupBroad4 : List Hint := [
  ⟨3,7,43,7,0x98cd7ec57e295062dd13dcc243600,0xa14340bb517a643bc2b103541c4793989f4cc37a733e1d,73,235,0x147e8789a77c7b4c56f7e19b685934bb5b072e11c8baf9e0d209b5f7007ba314edb148cbb15bb382f97ef0a4b85cdfb28f1a6676be1dc17f326c11f31217932557c5b429b3e528f4,57,0x371fdc47710dc27708dc1f701dc036fcdbef6fadbe76f7db476c1dadb6b5dad36b3dacb241c74f126c2cf096c23f08ac223017bfc6fe2bf6efcfbf3afabb06ac15aa6aa97aa2ea8aa946a30a83aa0ca7aa9e8a79e9cda7269bba6ea9a9a69a9a517e4000,0x1095e9b9ee45cfcd79b7d4a43f24c87bfc7bfa1bc6c8c73b809623bfaf49f6516eafef8e46294eb736b24c7b9bef7f9b3e9df7a3766dc25a24404347d90ae624cb3d0e47c4a4be9fafd59baea1d93d586181556e3309c6fc7c4c8faa5d614cfe6fcebfb7ede2a4c62c6b54e2858fad54d019f5f08013c76b2f04a0d5f4236c72b5f8bf105d1272672475e853bdaf79dc53918464fce965a4863bbdf7d0b8b9577f986245c97880da06de499⟩]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem validatedBroad4 : ∀ a ∈ groupBroad4, a.chart.avoids := by
  apply group_turbo
  decide +kernel


-- 3#55
def groupBroad5 : List Hint := [
  ⟨3,7,36,7,0x6b2836b4213da7aaa557f0b3e6a92,0xa07463764b7f55323ca0f89977644b26361bb4762f4c68,85,291,0x1ce10d3ccabca09f9caa3f5cf2717612e455ed3ad222679024a33808be00d8539194de35db921a9fd961ad514ab0082b306a2ce1ed697f4f0e23fd58ec7b3b95f5b468cbca76edc36571916ad27b9075ad860d5fb191bf,73,0x377ddc7f711dc4370adc1f702dc07700dbf36fbdbeb6f9dbe36f7db4b6d1dadb6b5dad36b3dacb3b5c8ff1e1c227088c1e7067c19705dc0e7017bffeff1bf42fcfbf36fa9b2c2caaafc6bcfaf36aa0aa52a8caa2aa7ca976a30a8aea12a822a07a7c69eea7469cfa70e9bba6e69aca676999a65e995a65297818105ec13ec000,0x1ca18b0f619d5148595a32f758eeff43eb6c6ff42a4f0c63a36934ca6a70a89a3b0b65337be5662db730a316810381331738afe8aeac9bb8b33222baf12e12bae5d229fbadc72fff928dd571a158471647ac06e58d81687755a3b672d2b73c7775c00196726339a6ae52eb0918abd7ea95f66789a3b98f7a96ae6138746f27c38790c55f1fdfa8f27259d7d755b7b37cbfd28896de19d3739fbd5541ec21aa4de4a73ed38ddfba21c878890d6cb39253f2466075263bb4636cf26ae47480d9331a49b9ddac1341d94a6daae7e16ff55df193d6fb296c2f3424dad931d773f53a82c⟩]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem validatedBroad5 : ∀ a ∈ groupBroad5, a.chart.avoids := by
  apply group_turbo
  decide +kernel


-- 3#53
def groupBroad6 : List Hint := [
  ⟨3,7,25,7,0x1fec0d6087138a1c8a560120f67612,0xa07463764b7f55323ca0f89a5291dbfd2709df02b792ec,57,189,0x7e73f4ca1dd180223fe3ab79cef89d3b39957a490892b069286e5fe74987e05b917f316888e90923c8a2546ee2154987bef194fc86,52,0xdc4370fdc2b707dc0f700dbf36fbdbeb6f9dbe36f7db4b6c2daf76b6dad76b4dacf6b2c93708fc223079c08f018c056ff1bf3efcdafdabf1aa82a98aa32a8aa9f2a5da8c2a2ba84a9d1a73e9c7a70e9bba6e699fa66c5f913ec000,0x2519aba94c224de797de297e1535758684606e7b2b22614b0011bc98c83c2226f1aa1f5aa95b3aef20e8a21da0e1db67dd7520e4b32b6065951f2a9ab0c38bfa091c5615f3a8834b8cfc92c2aad1da5f22896718fda8f967b8c0fa36011c770a9f386316cb2cde7ebdec7de52fa575d5b500f5addff9ac09c3cde43e06f82064393a9ac220b544⟩]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem validatedBroad6 : ∀ a ∈ groupBroad6, a.chart.avoids := by
  apply group_turbo
  decide +kernel


-- 3#56
def groupBroad7 : List Hint := [
  ⟨3,7,37,8,0x1fec0d608711d5ea02a60368480142,0xa07463764b7f55323ca0f89a528bc94530dc19daafd2db,103,347,0x398109bb156b8f7920e54147e41d326523f6e8f2190ee0629b04a87bb49d10cf4413a00e2a45595a83face718dc9e331e821d6578b2bb53c00dca785ebbb86b98fe87c426b1a5c0649a1f945156d6d856bc656f8ae8593d4d918ecbc1f132b218ce125ec6c14cd867a71353f8,89,0x377edde7710dc27707dc0f702dc07700dbff6fcdbef6fadbe76f8dbdf6d2db476c2daf76b6dad76b4dacf6b2dac7445ced7090c23f089c223079c19305dc08f018c05f015bfd2ff2bf3efcdbefefadbeaefaabea6caab296c62b06ac15af3ebcdae16ad3ab4aaa0aa62a8caa2aa7ca9daa69a976a30a8aea12a8329eea7469cfa71e9c3a6ee9b9a6b29a3a66e999a65e995a652978a5de975141c000,0x3b7a1af9d662a5c862ecf73ecfab456cfdbcd25e61b9d6b410041463a96f03c0e20b680b80725758a4b9fee1acfd34e91217aa3c4b026ee8452b21f0f6c2bbc84e69c780e19a9ead32ce3853047415f524ba509a130a2054beee2281c1c8dac1b1ad36f49df3bb4afaea3edb1d3816ea3a51c9023bb826088261da878d9de13973164017f8d6eed8b89709205862d14702b4ef093f5ff77837ac222c0e43934e49a2aac5ddae771a3cae7c0014fd91382e24ed37714053fddfc37abf4a8a74231ddc371510179f4489ea570ffccf6c8d9e48f264f57b4c270afd082469fa47598344311e904d087f8b8fb999e1e48c923665fe245c06ea04ca51a3bf572dd99e83ae11963d88830ed623d4c0a87820d9229d07930f54aed7fd⟩]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem validatedBroad7 : ∀ a ∈ groupBroad7, a.chart.avoids := by
  apply group_turbo
  decide +kernel
def groupLong0 : List Hint := [
  ⟨3,7,45,7,0xecc94fa56fea65a146ab77f4db820,0xa14351e37467c84dd8aa2afa62417ab478db05b4f63f29,255,839,0x27d93cf8accbb86fe6ca5514f4ad8bae69e66d7904825e20601ef688c73778e5569a663c89cfa316efb9424d728f8c44a89bd9215dace1316d9024da2a7b0ec123cb0374510733b2cf3bb7bba392ccad49639cd969427dafd73fd87eab4893050ae859a9f570e5815bcac2fb5654dbc880acfdd6e23a9cd837a064f2c4bbe1134bb23c747222947b0febaf307aceda902a6a8e0049241a86d6ef1ef2f42f7ad5b2513875ddcc645a9d0e6b9ca8490911e9b0a98a9efdb5df34ee4655c0a5d8a7c7d7f5355c48ac538c1f69fd0f3e2d7931a11172b96e48a2f7f05fbb97ce7a9eaee9189d431d76ee09a626bd86b9b5a302dbeadc11fc712a5fc4c997bd7917eb2241a6993be2f9498f9b2d566ae5ba930fde332aaec2474e528ccd5f19c0bf2ea3aa1171c257124948a1eb4451ef16555a1b6bbe37,92,0xddfb77dddef77adc4770fdc2b707dc0f702dc07700dbff6fcdbef6fadbe76f8dbdf6c3db0b6bcdadb6b5dad36b3dacb6b1ced7151c24308fc22306cc1af05ec177016c056ff2bfc6fcdbecafacbeaafa9b242c88b206baeaea6b61ac92b1cac6aaf8abdaad4aafaab8aac6aafaabaa62a976a25a86aa15a8069e8a78e9e1a6ea9b9a6ba9aca69e9a2a67699ca66e988a61697ea5e6978a5dc60517c85ed13bc000,0x379b1d80bae6316e74e81e71fdb84bd22ce645a39d0b2129884eb4f29f6d69dd0afc9285f0d26ef33da7e5ebbf521b6df534834c7be773f5d9450b9920530a635325da0ca8e8a1426fbc3d673899ebaeca86c1f9cb168050ebf71fa7b386e46843c597cba69366b038dfe3aa241cc82c65df22cb77fc3037f97a33ae6a5f5b7b08197e15e58434667df97a4e9fedd9008f0243aef5552c2e4f1148a375a7a34584aee32d64f150b659d6004d6ef47a3a2bbc544b7656476ea468451c0d41c3cea756b118ae336fe825eb8c0e32f501347251a004518faa61c61a602368f2351ff3c84c8b6e597f14dd7539d511ebff211e1c39dc3c6b508fb6b946c91654f840369e2383c5d1ecd6f8e4db2f3d4a9d7348104090e3c25f6941fe9851fd02187591f40a42888edd00ff8fe4a8b228cb63e4c986bac710688d6d823479a205c99c80ea579192e848314fb0cface67b0296f13d2fc5c1375a66c854eef4ace428e26483770f48ea92bd080a3730521744bd5dfc789c7c729597d8c0498c22c12ed0032c13effcc1512c7240c28898c467bbf6ff69faa31b3ae1ccd0db9942099b4aa161beeda81eaad8ea94c3466d7ff32c69cc4cfafb04f445449d7fc768ecd5a9c15ab7e2f6caf17b79e7736e56719f49b06e43ae02beae31370fea09df1c38c9e53267a3114daa293ea14586b4e6c8565495423b522b26359856a624aab90502cb7f9cde87a4828bc07e712b7700106c092f4868a6723f23bf19bccfa198867796859a591287386284c18f9279562699f5058855ec0d1ab08176a820e65678c59aeb428c2b9d027b2d69d863c580044374ff140b6ea55f5a8734e30da8a99c39f30e155c7149e58177cfe04420b32822e1363f4ad80bcb3d9192c7cf383fa917df10a35f81f834ba1bf1c942514a6fdeed0809b71d510de9a8db06319d6211e345ac1b1d2692d6883f868dff⟩]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem validatedLong0 : ∀ a ∈ groupLong0, a.chart.avoids := by
  apply group_turbo
  decide +kernel


-- 3#7
def groupLong1 : List Hint := [
  ⟨3,7,73,8,0x66411a895541679746a8c22bb09a0,0xa14351e37467c84dd8aa2afa6cb15d07d9a96941bfc89d,305,1013,0x39a0501d76b5835442116cade8e915eaf3aaf1c061ac4a590de16c280125a73c780be8e7be4b4e5fc04c2f6e717866e280048eb032716d01700b704ec9c207ee3767dd8841e86a3acb7f62aa20bd3686d6e0f93461a2e0f4f541f154ea51eee917bacdb11eb97b9a38ccc870ff4f55550b1e6612225d7afba03297aee0894bb36265c05f3fddf9c2001fde9157bd1eae11659074c5f7f51731005542b517f3f74271c181b4d3bde39a7a2cbc50aaf75e969db1d5c1c148e504f0b4febaf9e583a02a2b0199687e51d0354d9d3ac37a24def94331f2e499a4cf6bf8b13dfbed0bdb03854459063ac660d8fb359a4f97f882d542edb09c0c89b9aabe51b2880ccc9aa6ae5eee598425e95fe112174607084c74a0d65c0af8782f53dbb1a03286b508c995344075a43c4aeb6ada78b08914d1c2a7c453fcea7d2efc5deb5ae555aa8d09775de8d58486ce8b9b0c24254de1bad6c87ac350f9ab1abd9eb2a28c4785784c40e6efdf41c311d65780566b1da908f2a20fa07c5298deb56034,106,0xddf777bddeb71fdc4770fdc2b709dc23707dc0f702dc036ffdbf36fbdbeb6f9dbe36f7db136c3db0b6bcdae76b6dad36b3dacb6b1ced7205c7e3143c4b7119c24308fc22b088c1e706cc1af05ec17703ac05b015bfcaff1bf42fcebf36fb2beb2faabea6e32b232c82af36bb3aebab8dad86b28ac72af8ab82adcab52abeaae2ab1aabeaaea98aa5da896a1aa856a03a8069e4a7869dca72a9bda6e69b8a6ba9aca6a69a6a67699ca66e988a5e6978a5dc60517c85ed13bc000,0x93b14b65df742e4240d9ad76f4181d6937f871a4d61b8a1456e077cd599ee887dd74a4eb0bed5206a587d3b88b0e7778349fba06bd84d935d86f655cad8a886db592b2a6c8859db9c4009e4945e281fc4ed8a0a2e6337421aedd9259262d36c99ae5a7cab41e50435f0a1f40d835530fe746f0bf4591887fc4dcc201e46c9cb7611302966360609ddd27913bfcbb52867af5869ef675204eba5e4b0884b73156988e6deae624db37c64ea624028baa95637cc40f25d9c64caa860c4b04d4db64a2f59a576a0b916380b5f11fc32ff49163373fd1942372a85caf2f3d13c77e5b679a0a1f8b52091cca9fc3a1a5e173a475e5c5c7aac31de184c68170a023211cb9b1287bcb97e34bd4594057ba6a5edb65988d1d974aee2006bf024368cc165f56d736b9e0ff30f63349c905827860b6204e23f9da87b808e26d97bf01fb839d532abf04b72d1eddff45b66d732f6b43da65db4a11d8ff45cf63464c57e14221de5fc9f26663b758314eeeddfda880f0bfb3b860310989cd7bae08bf8bcbfbd367dc0a1419298d2037357621a0d3dd0c8fd6bd4b5d7a9588d61fb7cf9ca64a420c60c594adee055038717a17e792858592eba343b21910acf6637545d5cf54523d7a0f8a8695792e3cbddb8e1edc641b75ac11d0048e034a9aec58226995bde695ad0b82a59de1dc6b762c1e462c43c33c5c71d53d18f48592e00fe5fd8f5497b2db3ecbf41523998b5c64ad12ddb3497f06bc61f7d48afdb2e6c632419830dbbc6c519e7b4b9d6090d105f3bc84a875ee7a806c234613ebcb557fb4fd562b155ef34df785960895e5074c937e30a5218e3821b4b04fc39f1ac31be7b123e2ce6a350ccc75b905ee75b57a72319570f253360c936f6d7f44f65cc688c284440ddd342285689f2b912b59931472dbb2ae4b6a10da007c019df5548d925f322e199aaf59b2b94ec3a32d92645834e6e1b66660e284ff986e9f4ae54d096a56f95cbc054db3d14d2b5a2809cbf0cf5aea8ecf51b8c0bff60bf0656cb1907bba66af6ad401a4ef93e36e599fc1f2494a08994f6e31744985529980d6bdab664b568b048e1b56b15acda0bd2e771d7ba5bd01b3926fd008a3c6ae790bccb10aef20426a624dd6d08d8722310efe055eb31824f2483677ba6c9a89e5e081e122ee92ef59844fd49a9cac09217e34c7da185e956072b471⟩]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem validatedLong1 : ∀ a ∈ groupLong1, a.chart.avoids := by
  apply group_turbo
  decide +kernel
def groupThin6 : List Hint := [
  ⟨3,3,93,4,0xe061e35f8eb254986a2cca5152098,0x1496b12566ec06ce,15,59,0x47b91ace6000966301dd69,19,0x3710dc2b709dc0f702dbf36f7c223072b0e6bd7aac2a9aa9daa3ca8b69b9a5c4000,0x60f8847d1c7f2315284ca8b491993daffcffaeb2bac00839d6062e8cb3f2758⟩,
  ⟨3,3,93,4,0xd52b46c8056d7c513ced5304fea70,0x1f4873507ecf34f5,17,53,0x46cad7bb95ffeb93907091,19,0x370adc27703dc0b6fcdbef6f7c176c39afc6a9aa9daa67a976a2da7ae9b9182c000,0x1335cf8932779adcfd436af62f20934f317919e2aa80b188027e6726⟩,
  ⟨3,3,93,4,0x1fea7d518f1d69ee90724c08ae7f3c,0x18924d6b969c0e83,19,71,0x3f407f0b9d1a1b13fe7d54dc83,23,0x370adc27703dc076fcdbeb6f7c2d306dbfcaff1b206bd2af36ba9aabaa9aa9469c0a6fe9bda6e4000,0x22ad0802add8ba7e4aaf7441de45e1b161ad03b43bd36d16fa7a4821c80138d49dd1c1175bbb383e⟩]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem validatedThin6 : ∀ a ∈ groupThin6, a.chart.avoids := by
  apply group_sound
  decide +kernel


-- 3#12, 3#13, 3#14
def groupThin9 : List Hint := [
  ⟨3,3,93,4,0x6b0f573944a468cb572c654bbd2c2,0x18924d6b7dc79385,19,53,0x8ec5c9a87ac87a6f680697d58a,20,0xdc47703dc0b701dbf36fadbdf039c056fddbea6c42b0fabd2aac6a51a70e995a5c4000,0x20e11e2e0d4033f645fd708a05ee32d88e8c47ee6b8fb995923f3a1aef⟩,
  ⟨3,3,93,4,0xed2db854e178ca5c62143799a1f82,0x142e657b871e3896,11,31,0x3483af0547bd1a,16,0xddf7708dc0f6fcdbef6fadbdf126bfd6ff2af1aa5da946a50a6b4000,0xd4eccbf102999e98d5367c4390c0a09⟩,
  ⟨3,3,93,4,0x66a58338c6cfcc4106f8444076270,0x142e657b7844cbe5,9,33,7847077148493,17,0x3711dc2b703dbf36fbdbeb6f7c903072bfc6bc6a9daa5da946a50a7c4000,0x37392df275d3167f078921800e04ea712⟩]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem validatedThin9 : ∀ a ∈ groupThin9, a.chart.avoids := by
  apply group_sound
  decide +kernel


-- 3#29, 3#30, 3#31
def groupThin12 : List Hint := [
  ⟨3,3,93,4,0xec7172ef60b5cb85b67f001956ab2,0x1496dc7d5db91914,11,41,0xda57ec2851487,15,0x377adc276fbdbdf6b1c3df039ae16aaea8de9e1a6ee9b9141c000,0xe5b53304fd6e72b356d812698f74af1db4eee35⟩,
  ⟨3,3,93,4,0xc2d36104a2d4fd09ab005cac10366,0x1f489ea8759c473b,23,59,0x317017bba277b71be7ffd7f3a0583893ef,21,0x3779dc2b701dbef6f7dac70f6c22f088b1b6a68a95ea3da8ce9e4a7869dca7369baa688000,0x39f87d212ec498b2bff779858d9f261dabe63a642ed6cb03850231da5ceb94f⟩,
  ⟨3,3,93,4,0x17901975729dc76cc5676c816100e4,0x1b334b3633b36e24,17,59,0x1d093a7427229931e561,20,0xdc23703dc0b6fcdbeb6f7c0e6ff2bfc6fbfbea6ab8aa62a69a95e9eaa7869dca5c0000,0x6a6f3b7fa430f0c29033c69ee4307e3ee65e616185e432edb394691ded9f92ac⟩]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem validatedThin12 : ∀ a ∈ groupThin12, a.chart.avoids := by
  apply group_sound
  decide +kernel


-- 3#32, 3#33, 3#34
def groupThin15 : List Hint := [
  ⟨3,3,93,4,0xf2796b992772de2de0571a59f6b3e,0x1b334b364c87e922,16,59,0x8a62b7294586974e8bb285,23,0x3711dc2b709dc0f6fcdbef6f7c3db08fc22306bc0e7015bfcab8aaa2aa57a83a9e1a70e9bba5c0000,0x6abd8d50b320e8ec613f7f893651d17c65d4abd3e30dfdbdbb916f293fe158be88d⟩,
  ⟨3,3,93,4,0xec717429ff5580ce20a0559fab9dc,0x142e5708df845530,10,45,0x89a97d7febbe,18,0xdc0f6fcdbef6fadbdf0acc05eff2bfc6fcdb5aab8aa986a5da95a9f1a744000,0x80aa62f79d57fafc5439dd357c09ffbbbc00f9885ef410⟩,
  ⟨3,3,93,4,0x65e93f0de3d26995fa7ef6301ba58,0x142e5708d0aae87f,9,41,47503868171,15,0x377ddc0f702dc076fcdbeb6f7c05f015b5aaa61a95a9f6a67c000,0x5f1f721fd782b7dd6f43692d406e329cb1c8b0bc⟩]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem validatedThin15 : ∀ a ∈ groupThin15, a.chart.avoids := by
  apply group_sound
  decide +kernel


-- 3#50, 3#78, 3#16
end J.Probe.Canonical
end

section
namespace J.Cut
open Finset Function Projection
open scoped Classical

variable {T : Finset I} {P S : Fam} {A B X Y Z W : Seq} {c : H → ℚ}

def splitPair (T : Finset I) (P : Fam) : Prop :=
  ∃ i j r s, T = {i,j} ∧ [i,j,r,s].Nodup ∧
    (∀ h, (P h i = i ∧ P h j = j) ∨ (P h i = r ∧ P h j = s)) ∧
    2 ≤ (univ.filter fun h => P h i = i).card ∧
    (univ.filter fun h => P h i = i).card ≤ 4

theorem Scene.pair (a : Scene T P S A B X Y Z W c) (two : T.card = 2) :
    splitPair T P := by
  obtain ⟨i,j,ij,rfl⟩ := card_eq_two.mp two
  have closed (h) : S h i ∈ ({i,j} : Finset I) ∧ S h j ∈ ({i,j} : Finset I) :=
    ⟨(a.cut h i).mpr (by simp),(a.cut h j).mpr (by simp)⟩
  have form (h k) : Z k + Y (P h k) = Z k - X k + (X (S h k)+Y (S h k)) := by
    rw [← a.left _ _ _ _ (a.law h k)]
    ring
  obtain ⟨lo,hi,_⟩ := two_cut _ c a.fit.cover a.fit.apart S (fun _ => Equiv.refl _)
    (fun k => Z k - X k) (fun k => X k + Y k) form i j ij closed
  have stay (h k) : S h k = k → P h k = k := by
    intro e
    have l := a.law h k
    rw [e] at l
    exact a.bi (add_left_cancel l)
  have go (h) (e : P h i ≠ i) : S h i = j ∧ S h j = i := by
    obtain ⟨x,y⟩ := closed h
    simp only [mem_insert,mem_singleton] at x y
    have p := x.resolve_left (mt (stay h i) e)
    exact ⟨p,y.resolve_right (fun q => ij ((S h).injective (p.trans q.symm)))⟩
  obtain ⟨g,ne⟩ := a.move i
  obtain ⟨p,q⟩ := go g ne
  have alt : P g j ≠ j := by
    intro eq
    have l := a.law g i
    have m := a.law g j
    rw [p] at l
    rw [q,eq] at m
    exact ne (a.bi (add_left_cancel (l.trans m)))
  have left : P g i ≠ j := by
    intro eq
    have l := a.law g i
    rw [eq,p] at l
    exact ij (a.ai (add_right_cancel l))
  have right : P g j ≠ i := by
    intro eq
    have l := a.law g j
    rw [eq,q] at l
    exact ij.symm (a.ai (add_right_cancel l))
  have stay' (h) (e : P h i = i) : S h i = i := by
    obtain ⟨x,y⟩ := closed h
    simp only [mem_insert,mem_singleton] at x y
    apply x.resolve_right
    intro r
    have l := a.law h i
    rw [r,e] at l
    have m := a.law g i
    rw [p] at m
    exact ne (a.bi (add_left_cancel (m.trans l.symm)))
  have eq : (univ.filter fun h => P h i = i) = (univ.filter fun h => S h i = i) := by
    ext h
    simp only [mem_filter,mem_univ,true_and]
    exact ⟨stay' h,stay h i⟩
  refine ⟨i,j,P g i,P g j,rfl,?_,?_,by rw [eq]; exact lo,by rw [eq]; exact hi⟩
  · simp [ij,Ne.symm ne,Ne.symm alt,Ne.symm left,Ne.symm right]
  intro h
  by_cases e : P h i = i
  · have r := stay' h e
    have y := (closed h).2
    simp only [mem_insert,mem_singleton] at y
    exact .inl ⟨e,stay h j (y.resolve_left (fun t => ij ((S h).injective (r.trans t.symm))))⟩
  obtain ⟨r,s⟩ := go h e
  have same (k) (u : S h k = S g k) : P h k = P g k := by
    have l := a.law h k
    rw [u, ← a.law g k] at l
    exact a.bi (add_left_cancel l)
  exact .inr ⟨same i (r.trans p.symm),same j (s.trans q.symm)⟩

/- Conditions on one ordered rational table, before any projection. -/
structure Source (q : ℕ) (T : Finset I) (P S : Fam) (A B : Seq) : Prop where
  size : T.card = q
  cut : stable S T
  p0 : P 0 = Equiv.refl _
  s0 : S 0 = Equiv.refl _
  move : ∀ i, ∃ h, P h i ≠ i
  ai : Injective A
  bi : Injective B
  count : 6 ≤ (univ.image fun i => A i+B i).card
  law : obeys P S A B
  distinct : Injective P
  ind : Independent P
  support : 18 ≤ (used P).card
  two : q = 2 → splitPair T P
  three : q = 3 → 5 ≤ (univ.image (block (univ \ T) P)).card ∧
    2 ≤ (colFam T P B).card ∧ (colFam T P B).card ≤ 5

theorem Scene.source (a : Scene T P S A B X Y Z W c) {q : ℕ} (n : T.card = q) :
    Source q T P S A B :=
  ⟨n,a.cut,a.p0,a.s0,a.move,a.ai,a.bi,a.count,a.law,a.distinct,a.ind,a.support,
    fun h => a.pair (n.trans h),fun h => ⟨a.big (n.trans h),a.columns_bound (n.trans h)⟩⟩


open J.Pack J.Probe J.Probe.Canonical

abbrev Code := ℕ × ℕ × ℕ × ℕ
def key (a : Hint) : Code := (a.q,a.n,a.assignments,a.labels)
def chart (p : Code) : J.Probe.Chart p.2.1 :=
  Hint.chart ⟨p.1,p.2.1,0,0,p.2.2.1,p.2.2.2,0,0,0,0,0,0⟩

structure Bank where
  rows : List Hint
  valid : ∀ a ∈ rows, a.chart.avoids

def Bank.join (L R : Bank) : Bank :=
  ⟨L.rows ++ R.rows,fun a ha => (List.mem_append.mp ha).elim (L.valid a) (R.valid a)⟩

def Bank.keys (L : Bank) (q : ℕ) : List Code :=
  (L.rows.filter fun a => a.q == q).map key

theorem Bank.safe (L : Bank) {q : ℕ} {p : Code} (h : p ∈ L.keys q) : (chart p).avoids := by
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
  exact L.valid a (List.mem_filter.mp ha).1

/- All linear solutions preserving the source ties are affine images of
    this single chart. Only the first side of one solution and second side
    of another are needed. The two linear functionals may be independent. -/
def Captures (p : Code) (P : Fam) (A B : Seq) : Prop :=
  ∃ (f : Equiv.Perm H) (ρ τ : Equiv.Perm I),
    (∀ h i, P (f h) (ρ i) = τ ((chart p).P h i)) ∧
    ∀ X Y Z W : Seq, same A B X Y → same A B Z W →
      ∃ (g : Form p.2.1) (a b : ℚ),
        (∀ i, Z (ρ i) = vals g (chart p).Z i + a) ∧
        (∀ j, Y (τ j) = vals g (chart p).Y j + b)

def Coverage (q : ℕ) (U : List Code) : Prop :=
  ∀ T P S A B, Source q T P S A B → ∃ p ∈ U, Captures p P A B

theorem Scene.obstruct (a : Scene T P S A B X Y Z W c)
    {p : Code} (m : Captures p P A B) (ok : (chart p).avoids) : False := by
  obtain ⟨f,ρ,τ,perm,matchall⟩ := m
  obtain ⟨g,u,v,rows,cols⟩ := matchall X Y Z W a.left a.right
  apply ok g (fun h => c (f h) - (u+v))
  · intro i j e
    apply ρ.injective
    apply a.zi
    rw [rows,rows,e]
  · intro i j e
    apply τ.injective
    apply a.yi
    rw [cols,cols,e]
  · apply J.Chart.reorder a.fit f (fun _ => ρ) (fun z => z - (u+v))
      (fun _ _ eq => sub_left_inj.mp eq)
    intro h i
    simp only [J.Probe.Chart.cells,rows,perm,cols]
    ring

theorem disprove (q : ℕ) (U : List Code) (ok : ∀ p ∈ U, (chart p).avoids)
    (cover : Coverage q U) (T : Finset I) (n : T.card = q) : ¬Realised T := by
  rintro ⟨P,S,A,B,X,Y,Z,W,c,a⟩
  obtain ⟨p,hp,m⟩ := cover T P S A B (a.source n)
  exact a.obstruct m (ok p hp)


end J.Cut



namespace J.Cut.Atlas3
open J.Probe.Canonical

def catalog : List Code := [
  (3,5,0x178cf3dd8e40cc6fa06ef93eaf7804,0x4bb2b4e1c2803af208a7d324ba3d8d5),
  (3,5,0xf24708bcc963c8f006ecde21cc984,0x4bb2b4e1c2803af1e99f58f44949192),
  (3,5,0x178cf3dd8e4280a2281ef6f75decd4,0x4bb2b4e1c2803af20894dca8c072ae1),
  (3,5,0x1b59e5029df3c86ae9cd1657d76a5c,0x4b187e7fb389c9a336ec25f659ab33e),
  (3,3,0xcf90de12a13c46eb920a64c9c0aa8,0x1496b12565761db0),
  (3,3,0xec71704234c1210bf0c366a060152,0x1496dc7d5c432ff6),
  (3,5,0x23fd023f33941ea00d1f21e750c3ee,0x4bab8da3794ba8d7ef94d488f71559c),
  (3,5,0xca131e77de32156c20b46cdd9215c,0x45a3706c399e3bdd86f0b4a20e65dd3),
  (3,7,0x98cd7ec57e295062dd13dcc243600,0xa14340bb517a643bc2b103541c4793989f4cc37a733e1d),
  (3,7,0x6b2836b4213da7aaa557f0b3e6a92,0xa07463764b7f55323ca0f89977644b26361bb4762f4c68),
  (3,7,0x1fec0d6087138a1c8a560120f67612,0xa07463764b7f55323ca0f89a5291dbfd2709df02b792ec),
  (3,7,0x1fec0d608711d5ea02a60368480142,0xa07463764b7f55323ca0f89a528bc94530dc19daafd2db),
  (3,7,0xecc94fa56fea65a146ab77f4db820,0xa14351e37467c84dd8aa2afa62417ab478db05b4f63f29),
  (3,7,0x66411a895541679746a8c22bb09a0,0xa14351e37467c84dd8aa2afa6cb15d07d9a96941bfc89d),
  (3,3,0xe061e35f8eb254986a2cca5152098,0x1496b12566ec06ce),
  (3,3,0xd52b46c8056d7c513ced5304fea70,0x1f4873507ecf34f5),
  (3,3,0x1fea7d518f1d69ee90724c08ae7f3c,0x18924d6b969c0e83),
  (3,3,0x6b0f573944a468cb572c654bbd2c2,0x18924d6b7dc79385),
  (3,3,0xed2db854e178ca5c62143799a1f82,0x142e657b871e3896),
  (3,3,0x66a58338c6cfcc4106f8444076270,0x142e657b7844cbe5),
  (3,3,0xec7172ef60b5cb85b67f001956ab2,0x1496dc7d5db91914),
  (3,3,0xc2d36104a2d4fd09ab005cac10366,0x1f489ea8759c473b),
  (3,3,0x17901975729dc76cc5676c816100e4,0x1b334b3633b36e24),
  (3,3,0xf2796b992772de2de0571a59f6b3e,0x1b334b364c87e922),
  (3,3,0xec717429ff5580ce20a0559fab9dc,0x142e5708df845530),
  (3,3,0x65e93f0de3d26995fa7ef6301ba58,0x142e5708d0aae87f)]
def proofs : Bank := (Bank.join (Bank.join (Bank.join (Bank.join ⟨groupRest1942d351884b1e0,validatedRest1942d351884b1e0⟩ ⟨groupRest1942d351884b1e1,validatedRest1942d351884b1e1⟩) (Bank.join ⟨groupRest1942d351884b1e2,validatedRest1942d351884b1e2⟩ ⟨groupRest1942d351884b1e3,validatedRest1942d351884b1e3⟩)) (Bank.join (Bank.join ⟨groupShallow112,validatedShallow112⟩ ⟨groupThird8,validatedThird8⟩) (Bank.join ⟨groupProbe0,validatedProbe0⟩ (Bank.join ⟨groupBroad3,validatedBroad3⟩ ⟨groupBroad4,validatedBroad4⟩)))) (Bank.join (Bank.join (Bank.join ⟨groupBroad5,validatedBroad5⟩ ⟨groupBroad6,validatedBroad6⟩) (Bank.join ⟨groupBroad7,validatedBroad7⟩ ⟨groupLong0,validatedLong0⟩)) (Bank.join (Bank.join ⟨groupLong1,validatedLong1⟩ ⟨groupThin6,validatedThin6⟩) (Bank.join ⟨groupThin9,validatedThin9⟩ (Bank.join ⟨groupThin12,validatedThin12⟩ ⟨groupThin15,validatedThin15⟩)))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem decode : proofs.keys 3 = catalog := by rfl

theorem excludes : ∀ p ∈ catalog, (chart p).avoids := by
  rw [← decode]
  exact fun _ h => proofs.safe h


end J.Cut.Atlas3
end

section
namespace J.Cut.Orbit
open J.Probe J.Projection J.Pack
abbrev Edge := I × I × I × I
structure Template where
  key : Code
  ties : List Edge
def rel (X Y : Seq) (e : Edge) : Prop := X e.1 + Y e.2.1 = X e.2.2.1 + Y e.2.2.2
def Template.good (s : Template) : Prop :=
  ∀ X Y Z W : Seq, (∀ e ∈ s.ties, rel X Y e) → (∀ e ∈ s.ties, rel Z W e) →
  ∃ (g : Form s.key.2.1) (u v : ℚ),
    (∀ i, Z i = vals g (chart s.key).Z i + u) ∧
    (∀ j, Y j = vals g (chart s.key).Y j + v)


/- The two occupied cells determine a common tagged symbol. -/
def linked (P S : Fam) (tag : I → I) (ρ τ : Equiv.Perm I) (e : Edge) : Prop :=
  ∃ h k, P h (ρ e.1) = τ e.2.1 ∧ P k (ρ e.2.2.1) = τ e.2.2.2 ∧
    tag (S h (ρ e.1)) = tag (S k (ρ e.2.2.1))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
def t3_20 : Template := ⟨(3,5,0x178cf3dd8e40cc6fa06ef93eaf7804,0x4bb2b4e1c2803af208a7d324ba3d8d5),[(0,0,1,4),(0,0,2,3),(0,2,1,0),(0,2,3,3),(0,5,1,1),(0,5,2,0),(0,6,1,5),(4,1,5,5),(4,1,6,6)]⟩
set_option maxHeartbeats 5000000 in
theorem t3_20_ok : t3_20.good := by
  intro X Y Z W left right
  let pr := fun i : Fin 5 => (LinearMap.proj i : Form 5)
  let g := ((Z 1 - Z 0) / 1) • pr 0 + ((Z 2 - Z 0) / 1) • pr 1 + ((Y 1 - Y 0) / 1) • pr 2 + ((Y 2 - Y 0) / 1) • pr 3 + (Z 4 - Z 0) • pr 4
  have h0_1 : Z 0+W 0=Z 2+W 3 := right (0,0,2,3) (by decide)
  have h0_2 : Z 0+W 2=Z 1+W 0 := right (0,2,1,0) (by decide)
  have h0_3 : Z 0+W 2=Z 3+W 3 := right (0,2,3,3) (by decide)
  have h0_4 : Z 0+W 5=Z 1+W 1 := right (0,5,1,1) (by decide)
  have h0_6 : Z 0+W 6=Z 1+W 5 := right (0,6,1,5) (by decide)
  have h0_7 : Z 4+W 1=Z 5+W 5 := right (4,1,5,5) (by decide)
  have h0_8 : Z 4+W 1=Z 6+W 6 := right (4,1,6,6) (by decide)
  have h1_0 : X 0+Y 0=X 1+Y 4 := left (0,0,1,4) (by decide)
  have h1_1 : X 0+Y 0=X 2+Y 3 := left (0,0,2,3) (by decide)
  have h1_2 : X 0+Y 2=X 1+Y 0 := left (0,2,1,0) (by decide)
  have h1_4 : X 0+Y 5=X 1+Y 1 := left (0,5,1,1) (by decide)
  have h1_5 : X 0+Y 5=X 2+Y 0 := left (0,5,2,0) (by decide)
  have h1_6 : X 0+Y 6=X 1+Y 5 := left (0,6,1,5) (by decide)
  refine ⟨g,Z 0,Y 0,?_,?_⟩
  · intro i
    change Z i = g (centre ((chart t3_20.key).Z i : Vec 5)) + Z 0
    fin_cases i
    · change Z 0 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Z 0
      ring
    · change Z 1 = ((Z 1 - Z 0) / 1) * (↑(11:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Z 0
      ring
    · change Z 2 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(11:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Z 0
      ring
    · change Z 3 = ((Z 1 - Z 0) / 1) * (↑(11:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(11:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Z 0
      linear_combination (1) * h0_1 + (1) * h0_2 + (-1) * h0_3
    · change Z 4 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(11:ℕ) - 10) + Z 0
      ring
    · change Z 5 = ((Z 1 - Z 0) / 1) * (↑(9:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(11:ℕ) - 10) + Z 0
      linear_combination (-1) * h0_4 + (-1) * h0_7
    · change Z 6 = ((Z 1 - Z 0) / 1) * (↑(8:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(11:ℕ) - 10) + Z 0
      linear_combination (-1) * h0_4 + (-1) * h0_6 + (-1) * h0_8
  · intro i
    change Y i = g (centre ((chart t3_20.key).Y i : Vec 5)) + Y 0
    fin_cases i
    · change Y 0 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      ring
    · change Y 1 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(11:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      ring
    · change Y 2 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(11:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      ring
    · change Y 3 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(9:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(9:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      linear_combination (-1) * h1_1 + (1) * h1_2 + (-1) * h1_4 + (1) * h1_5
    · change Y 4 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(9:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      linear_combination (-1) * h1_0 + (1) * h1_2
    · change Y 5 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(11:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(11:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      linear_combination (-1) * h1_2 + (1) * h1_4
    · change Y 6 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(11:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(12:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      linear_combination (-2) * h1_2 + (1) * h1_4 + (1) * h1_6
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
def t3_21 : Template := ⟨(3,5,0xf24708bcc963c8f006ecde21cc984,0x4bb2b4e1c2803af1e99f58f44949192),[(0,0,1,4),(0,0,2,3),(0,2,1,0),(0,2,3,3),(0,5,1,1),(0,5,2,0),(0,6,1,5),(4,1,5,5),(4,2,6,6)]⟩
set_option maxHeartbeats 5000000 in
theorem t3_21_ok : t3_21.good := by
  intro X Y Z W left right
  let pr := fun i : Fin 5 => (LinearMap.proj i : Form 5)
  let g := ((Z 1 - Z 0) / 1) • pr 0 + ((Z 2 - Z 0) / 1) • pr 1 + ((Y 1 - Y 0) / 1) • pr 2 + ((Y 2 - Y 0) / 1) • pr 3 + (Z 4 - Z 0) • pr 4
  have h0_1 : Z 0+W 0=Z 2+W 3 := right (0,0,2,3) (by decide)
  have h0_2 : Z 0+W 2=Z 1+W 0 := right (0,2,1,0) (by decide)
  have h0_3 : Z 0+W 2=Z 3+W 3 := right (0,2,3,3) (by decide)
  have h0_4 : Z 0+W 5=Z 1+W 1 := right (0,5,1,1) (by decide)
  have h0_5 : Z 0+W 5=Z 2+W 0 := right (0,5,2,0) (by decide)
  have h0_6 : Z 0+W 6=Z 1+W 5 := right (0,6,1,5) (by decide)
  have h0_7 : Z 4+W 1=Z 5+W 5 := right (4,1,5,5) (by decide)
  have h0_8 : Z 4+W 2=Z 6+W 6 := right (4,2,6,6) (by decide)
  have h1_0 : X 0+Y 0=X 1+Y 4 := left (0,0,1,4) (by decide)
  have h1_1 : X 0+Y 0=X 2+Y 3 := left (0,0,2,3) (by decide)
  have h1_2 : X 0+Y 2=X 1+Y 0 := left (0,2,1,0) (by decide)
  have h1_4 : X 0+Y 5=X 1+Y 1 := left (0,5,1,1) (by decide)
  have h1_5 : X 0+Y 5=X 2+Y 0 := left (0,5,2,0) (by decide)
  have h1_6 : X 0+Y 6=X 1+Y 5 := left (0,6,1,5) (by decide)
  refine ⟨g,Z 0,Y 0,?_,?_⟩
  · intro i
    change Z i = g (centre ((chart t3_21.key).Z i : Vec 5)) + Z 0
    fin_cases i
    · change Z 0 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Z 0
      ring
    · change Z 1 = ((Z 1 - Z 0) / 1) * (↑(11:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Z 0
      ring
    · change Z 2 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(11:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Z 0
      ring
    · change Z 3 = ((Z 1 - Z 0) / 1) * (↑(11:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(11:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Z 0
      linear_combination (1) * h0_1 + (1) * h0_2 + (-1) * h0_3
    · change Z 4 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(11:ℕ) - 10) + Z 0
      ring
    · change Z 5 = ((Z 1 - Z 0) / 1) * (↑(9:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(11:ℕ) - 10) + Z 0
      linear_combination (-1) * h0_4 + (-1) * h0_7
    · change Z 6 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(9:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(11:ℕ) - 10) + Z 0
      linear_combination (1) * h0_2 + (-1) * h0_5 + (-1) * h0_6 + (-1) * h0_8
  · intro i
    change Y i = g (centre ((chart t3_21.key).Y i : Vec 5)) + Y 0
    fin_cases i
    · change Y 0 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      ring
    · change Y 1 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(11:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      ring
    · change Y 2 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(11:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      ring
    · change Y 3 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(9:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(9:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      linear_combination (-1) * h1_1 + (1) * h1_2 + (-1) * h1_4 + (1) * h1_5
    · change Y 4 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(9:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      linear_combination (-1) * h1_0 + (1) * h1_2
    · change Y 5 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(11:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(11:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      linear_combination (-1) * h1_2 + (1) * h1_4
    · change Y 6 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(11:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(12:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      linear_combination (-2) * h1_2 + (1) * h1_4 + (1) * h1_6
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
def t3_22 : Template := ⟨(3,5,0x178cf3dd8e4280a2281ef6f75decd4,0x4bb2b4e1c2803af20894dca8c072ae1),[(0,0,1,4),(0,0,2,3),(0,2,1,0),(0,2,3,3),(0,5,1,1),(0,5,2,0),(0,6,1,5),(4,0,5,5),(4,1,6,6)]⟩
set_option maxHeartbeats 5000000 in
theorem t3_22_ok : t3_22.good := by
  intro X Y Z W left right
  let pr := fun i : Fin 5 => (LinearMap.proj i : Form 5)
  let g := ((Z 1 - Z 0) / 1) • pr 0 + ((Z 2 - Z 0) / 1) • pr 1 + ((Y 1 - Y 0) / 1) • pr 2 + ((Y 2 - Y 0) / 1) • pr 3 + (Z 4 - Z 0) • pr 4
  have h0_1 : Z 0+W 0=Z 2+W 3 := right (0,0,2,3) (by decide)
  have h0_2 : Z 0+W 2=Z 1+W 0 := right (0,2,1,0) (by decide)
  have h0_3 : Z 0+W 2=Z 3+W 3 := right (0,2,3,3) (by decide)
  have h0_4 : Z 0+W 5=Z 1+W 1 := right (0,5,1,1) (by decide)
  have h0_5 : Z 0+W 5=Z 2+W 0 := right (0,5,2,0) (by decide)
  have h0_6 : Z 0+W 6=Z 1+W 5 := right (0,6,1,5) (by decide)
  have h0_7 : Z 4+W 0=Z 5+W 5 := right (4,0,5,5) (by decide)
  have h0_8 : Z 4+W 1=Z 6+W 6 := right (4,1,6,6) (by decide)
  have h1_0 : X 0+Y 0=X 1+Y 4 := left (0,0,1,4) (by decide)
  have h1_1 : X 0+Y 0=X 2+Y 3 := left (0,0,2,3) (by decide)
  have h1_2 : X 0+Y 2=X 1+Y 0 := left (0,2,1,0) (by decide)
  have h1_4 : X 0+Y 5=X 1+Y 1 := left (0,5,1,1) (by decide)
  have h1_5 : X 0+Y 5=X 2+Y 0 := left (0,5,2,0) (by decide)
  have h1_6 : X 0+Y 6=X 1+Y 5 := left (0,6,1,5) (by decide)
  refine ⟨g,Z 0,Y 0,?_,?_⟩
  · intro i
    change Z i = g (centre ((chart t3_22.key).Z i : Vec 5)) + Z 0
    fin_cases i
    · change Z 0 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Z 0
      ring
    · change Z 1 = ((Z 1 - Z 0) / 1) * (↑(11:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Z 0
      ring
    · change Z 2 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(11:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Z 0
      ring
    · change Z 3 = ((Z 1 - Z 0) / 1) * (↑(11:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(11:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Z 0
      linear_combination (1) * h0_1 + (1) * h0_2 + (-1) * h0_3
    · change Z 4 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(11:ℕ) - 10) + Z 0
      ring
    · change Z 5 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(9:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(11:ℕ) - 10) + Z 0
      linear_combination (-1) * h0_5 + (-1) * h0_7
    · change Z 6 = ((Z 1 - Z 0) / 1) * (↑(8:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(11:ℕ) - 10) + Z 0
      linear_combination (-1) * h0_4 + (-1) * h0_6 + (-1) * h0_8
  · intro i
    change Y i = g (centre ((chart t3_22.key).Y i : Vec 5)) + Y 0
    fin_cases i
    · change Y 0 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      ring
    · change Y 1 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(11:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      ring
    · change Y 2 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(11:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      ring
    · change Y 3 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(9:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(9:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      linear_combination (-1) * h1_1 + (1) * h1_2 + (-1) * h1_4 + (1) * h1_5
    · change Y 4 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(9:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      linear_combination (-1) * h1_0 + (1) * h1_2
    · change Y 5 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(11:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(11:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      linear_combination (-1) * h1_2 + (1) * h1_4
    · change Y 6 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(11:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(12:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      linear_combination (-2) * h1_2 + (1) * h1_4 + (1) * h1_6
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
def t3_26 : Template := ⟨(3,5,0x1b59e5029df3c86ae9cd1657d76a5c,0x4b187e7fb389c9a336ec25f659ab33e),[(0,0,1,5),(0,0,2,3),(0,1,2,2),(0,1,3,0),(0,2,1,0),(0,2,2,6),(0,4,1,1),(4,0,5,5),(4,0,6,3)]⟩
set_option maxHeartbeats 5000000 in
theorem t3_26_ok : t3_26.good := by
  intro X Y Z W left right
  let pr := fun i : Fin 5 => (LinearMap.proj i : Form 5)
  let g := ((Z 1 - Z 0) / 1) • pr 0 + ((Z 2 - Z 0) / 1) • pr 1 + ((Y 1 - Y 0) / 1) • pr 2 + ((Y 2 - Y 0) / 1) • pr 3 + (Z 4 - Z 0) • pr 4
  have h0_0 : Z 0+W 0=Z 1+W 5 := right (0,0,1,5) (by decide)
  have h0_1 : Z 0+W 0=Z 2+W 3 := right (0,0,2,3) (by decide)
  have h0_2 : Z 0+W 1=Z 2+W 2 := right (0,1,2,2) (by decide)
  have h0_3 : Z 0+W 1=Z 3+W 0 := right (0,1,3,0) (by decide)
  have h0_4 : Z 0+W 2=Z 1+W 0 := right (0,2,1,0) (by decide)
  have h0_7 : Z 4+W 0=Z 5+W 5 := right (4,0,5,5) (by decide)
  have h0_8 : Z 4+W 0=Z 6+W 3 := right (4,0,6,3) (by decide)
  have h1_0 : X 0+Y 0=X 1+Y 5 := left (0,0,1,5) (by decide)
  have h1_1 : X 0+Y 0=X 2+Y 3 := left (0,0,2,3) (by decide)
  have h1_2 : X 0+Y 1=X 2+Y 2 := left (0,1,2,2) (by decide)
  have h1_4 : X 0+Y 2=X 1+Y 0 := left (0,2,1,0) (by decide)
  have h1_5 : X 0+Y 2=X 2+Y 6 := left (0,2,2,6) (by decide)
  have h1_6 : X 0+Y 4=X 1+Y 1 := left (0,4,1,1) (by decide)
  refine ⟨g,Z 0,Y 0,?_,?_⟩
  · intro i
    change Z i = g (centre ((chart t3_26.key).Z i : Vec 5)) + Z 0
    fin_cases i
    · change Z 0 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Z 0
      ring
    · change Z 1 = ((Z 1 - Z 0) / 1) * (↑(11:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Z 0
      ring
    · change Z 2 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(11:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Z 0
      ring
    · change Z 3 = ((Z 1 - Z 0) / 1) * (↑(11:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(11:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Z 0
      linear_combination (1) * h0_2 + (-1) * h0_3 + (1) * h0_4
    · change Z 4 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(11:ℕ) - 10) + Z 0
      ring
    · change Z 5 = ((Z 1 - Z 0) / 1) * (↑(11:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(11:ℕ) - 10) + Z 0
      linear_combination (1) * h0_0 + (-1) * h0_7
    · change Z 6 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(11:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(11:ℕ) - 10) + Z 0
      linear_combination (1) * h0_1 + (-1) * h0_8
  · intro i
    change Y i = g (centre ((chart t3_26.key).Y i : Vec 5)) + Y 0
    fin_cases i
    · change Y 0 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      ring
    · change Y 1 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(11:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      ring
    · change Y 2 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(11:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      ring
    · change Y 3 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(9:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(11:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      linear_combination (-1) * h1_1 + (1) * h1_2
    · change Y 4 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(11:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(11:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      linear_combination (-1) * h1_4 + (1) * h1_6
    · change Y 5 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(9:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      linear_combination (-1) * h1_0 + (1) * h1_4
    · change Y 6 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(9:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(12:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      linear_combination (1) * h1_2 + (-1) * h1_5
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
def t3_8 : Template := ⟨(3,3,0xcf90de12a13c46eb920a64c9c0aa8,0x1496b12565761db0),[(0,0,1,5),(0,0,2,1),(0,0,3,6),(0,2,1,1),(0,2,2,4),(0,2,3,0),(0,3,1,0),(0,6,1,2),(4,0,5,3),(4,0,6,6)]⟩
set_option maxHeartbeats 5000000 in
theorem t3_8_ok : t3_8.good := by
  intro X Y Z W left right
  let pr := fun i : Fin 3 => (LinearMap.proj i : Form 3)
  let g := ((Z 1 - Z 0) / 2) • pr 0 + ((Y 1 - Y 0) / 3) • pr 1 + (Z 4 - Z 0) • pr 2
  have h0_1 : Z 0+W 0=Z 2+W 1 := right (0,0,2,1) (by decide)
  have h0_2 : Z 0+W 0=Z 3+W 6 := right (0,0,3,6) (by decide)
  have h0_3 : Z 0+W 2=Z 1+W 1 := right (0,2,1,1) (by decide)
  have h0_5 : Z 0+W 2=Z 3+W 0 := right (0,2,3,0) (by decide)
  have h0_6 : Z 0+W 3=Z 1+W 0 := right (0,3,1,0) (by decide)
  have h0_7 : Z 0+W 6=Z 1+W 2 := right (0,6,1,2) (by decide)
  have h0_8 : Z 4+W 0=Z 5+W 3 := right (4,0,5,3) (by decide)
  have h0_9 : Z 4+W 0=Z 6+W 6 := right (4,0,6,6) (by decide)
  have h1_0 : X 0+Y 0=X 1+Y 5 := left (0,0,1,5) (by decide)
  have h1_1 : X 0+Y 0=X 2+Y 1 := left (0,0,2,1) (by decide)
  have h1_2 : X 0+Y 0=X 3+Y 6 := left (0,0,3,6) (by decide)
  have h1_3 : X 0+Y 2=X 1+Y 1 := left (0,2,1,1) (by decide)
  have h1_4 : X 0+Y 2=X 2+Y 4 := left (0,2,2,4) (by decide)
  have h1_5 : X 0+Y 2=X 3+Y 0 := left (0,2,3,0) (by decide)
  have h1_6 : X 0+Y 3=X 1+Y 0 := left (0,3,1,0) (by decide)
  have h1_7 : X 0+Y 6=X 1+Y 2 := left (0,6,1,2) (by decide)
  refine ⟨g,Z 0,Y 0,?_,?_⟩
  · intro i
    change Z i = g (centre ((chart t3_8.key).Z i : Vec 3)) + Z 0
    fin_cases i
    · change Z 0 = ((Z 1 - Z 0) / 2) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Z 0
      ring
    · change Z 1 = ((Z 1 - Z 0) / 2) * (↑(12:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Z 0
      ring
    · change Z 2 = ((Z 1 - Z 0) / 2) * (↑(13:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Z 0
      linear_combination (-1) * h0_1 + (1/2) * h0_2 + (1) * h0_3 + (-1/2) * h0_5 + (1/2) * h0_7
    · change Z 3 = ((Z 1 - Z 0) / 2) * (↑(9:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Z 0
      linear_combination (-1/2) * h0_2 + (-1/2) * h0_5 + (-1/2) * h0_7
    · change Z 4 = ((Z 1 - Z 0) / 2) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(11:ℕ) - 10) + Z 0
      ring
    · change Z 5 = ((Z 1 - Z 0) / 2) * (↑(8:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(11:ℕ) - 10) + Z 0
      linear_combination (-1) * h0_6 + (-1) * h0_8
    · change Z 6 = ((Z 1 - Z 0) / 2) * (↑(9:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(11:ℕ) - 10) + Z 0
      linear_combination (1/2) * h0_2 + (-1/2) * h0_5 + (-1/2) * h0_7 + (-1) * h0_9
  · intro i
    change Y i = g (centre ((chart t3_8.key).Y i : Vec 3)) + Y 0
    fin_cases i
    · change Y 0 = ((Z 1 - Z 0) / 2) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      ring
    · change Y 1 = ((Z 1 - Z 0) / 2) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(13:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      ring
    · change Y 2 = ((Z 1 - Z 0) / 2) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(11:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      linear_combination (-1/3) * h1_2 + (1/3) * h1_3 + (1/3) * h1_5 + (-1/3) * h1_7
    · change Y 3 = ((Z 1 - Z 0) / 2) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(8:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      linear_combination (-1/3) * h1_2 + (-2/3) * h1_3 + (1/3) * h1_5 + (1) * h1_6 + (-1/3) * h1_7
    · change Y 4 = ((Z 1 - Z 0) / 2) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(14:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      linear_combination (1) * h1_1 + (-1/3) * h1_2 + (1/3) * h1_3 + (-1) * h1_4 + (1/3) * h1_5 + (-1/3) * h1_7
    · change Y 5 = ((Z 1 - Z 0) / 2) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(12:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      linear_combination (-1) * h1_0 + (1/3) * h1_2 + (2/3) * h1_3 + (-1/3) * h1_5 + (1/3) * h1_7
    · change Y 6 = ((Z 1 - Z 0) / 2) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(9:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      linear_combination (-2/3) * h1_2 + (-1/3) * h1_3 + (2/3) * h1_5 + (1/3) * h1_7
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
def t3_28 : Template := ⟨(3,3,0xec71704234c1210bf0c366a060152,0x1496dc7d5c432ff6),[(0,0,1,3),(0,0,2,6),(0,0,3,2),(0,1,1,4),(0,1,2,5),(0,1,3,3),(0,5,1,1),(0,5,2,3),(4,0,5,2),(4,0,6,6)]⟩
set_option maxHeartbeats 5000000 in
theorem t3_28_ok : t3_28.good := by
  intro X Y Z W left right
  let pr := fun i : Fin 3 => (LinearMap.proj i : Form 3)
  let g := ((Z 1 - Z 0) / 1) • pr 0 + ((Y 1 - Y 0) / 3) • pr 1 + (Z 4 - Z 0) • pr 2
  have h0_1 : Z 0+W 0=Z 2+W 6 := right (0,0,2,6) (by decide)
  have h0_2 : Z 0+W 0=Z 3+W 2 := right (0,0,3,2) (by decide)
  have h0_4 : Z 0+W 1=Z 2+W 5 := right (0,1,2,5) (by decide)
  have h0_5 : Z 0+W 1=Z 3+W 3 := right (0,1,3,3) (by decide)
  have h0_6 : Z 0+W 5=Z 1+W 1 := right (0,5,1,1) (by decide)
  have h0_7 : Z 0+W 5=Z 2+W 3 := right (0,5,2,3) (by decide)
  have h0_8 : Z 4+W 0=Z 5+W 2 := right (4,0,5,2) (by decide)
  have h0_9 : Z 4+W 0=Z 6+W 6 := right (4,0,6,6) (by decide)
  have h1_0 : X 0+Y 0=X 1+Y 3 := left (0,0,1,3) (by decide)
  have h1_1 : X 0+Y 0=X 2+Y 6 := left (0,0,2,6) (by decide)
  have h1_2 : X 0+Y 0=X 3+Y 2 := left (0,0,3,2) (by decide)
  have h1_3 : X 0+Y 1=X 1+Y 4 := left (0,1,1,4) (by decide)
  have h1_4 : X 0+Y 1=X 2+Y 5 := left (0,1,2,5) (by decide)
  have h1_5 : X 0+Y 1=X 3+Y 3 := left (0,1,3,3) (by decide)
  have h1_6 : X 0+Y 5=X 1+Y 1 := left (0,5,1,1) (by decide)
  have h1_7 : X 0+Y 5=X 2+Y 3 := left (0,5,2,3) (by decide)
  refine ⟨g,Z 0,Y 0,?_,?_⟩
  · intro i
    change Z i = g (centre ((chart t3_28.key).Z i : Vec 3)) + Z 0
    fin_cases i
    · change Z 0 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Z 0
      ring
    · change Z 1 = ((Z 1 - Z 0) / 1) * (↑(11:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Z 0
      ring
    · change Z 2 = ((Z 1 - Z 0) / 1) * (↑(9:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Z 0
      linear_combination (-1) * h0_4 + (-1) * h0_6
    · change Z 3 = ((Z 1 - Z 0) / 1) * (↑(8:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Z 0
      linear_combination (-1) * h0_4 + (-1) * h0_5 + (-2) * h0_6 + (1) * h0_7
    · change Z 4 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(11:ℕ) - 10) + Z 0
      ring
    · change Z 5 = ((Z 1 - Z 0) / 1) * (↑(8:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(11:ℕ) - 10) + Z 0
      linear_combination (1) * h0_2 + (-1) * h0_4 + (-1) * h0_5 + (-2) * h0_6 + (1) * h0_7 + (-1) * h0_8
    · change Z 6 = ((Z 1 - Z 0) / 1) * (↑(9:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(11:ℕ) - 10) + Z 0
      linear_combination (1) * h0_1 + (-1) * h0_4 + (-1) * h0_6 + (-1) * h0_9
  · intro i
    change Y i = g (centre ((chart t3_28.key).Y i : Vec 3)) + Y 0
    fin_cases i
    · change Y 0 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      ring
    · change Y 1 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(13:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      ring
    · change Y 2 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(8:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      linear_combination (-2/3) * h1_0 + (-1) * h1_2 + (1/3) * h1_4 + (1) * h1_5 + (2/3) * h1_6 + (-1/3) * h1_7
    · change Y 3 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(11:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      linear_combination (-2/3) * h1_0 + (1/3) * h1_4 + (2/3) * h1_6 + (-1/3) * h1_7
    · change Y 4 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(14:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      linear_combination (1/3) * h1_0 + (-1) * h1_3 + (1/3) * h1_4 + (2/3) * h1_6 + (-1/3) * h1_7
    · change Y 5 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(12:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      linear_combination (-1/3) * h1_0 + (-1/3) * h1_4 + (1/3) * h1_6 + (1/3) * h1_7
    · change Y 6 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(9:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      linear_combination (-1/3) * h1_0 + (-1) * h1_1 + (2/3) * h1_4 + (1/3) * h1_6 + (1/3) * h1_7
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
def t3_23 : Template := ⟨(3,5,0x23fd023f33941ea00d1f21e750c3ee,0x4bab8da3794ba8d7ef94d488f71559c),[(0,0,1,5),(0,0,2,3),(0,2,1,0),(0,2,3,3),(0,4,1,1),(0,4,2,0),(0,6,1,4),(4,0,5,5),(4,0,6,4)]⟩
set_option maxHeartbeats 5000000 in
theorem t3_23_ok : t3_23.good := by
  intro X Y Z W left right
  let pr := fun i : Fin 5 => (LinearMap.proj i : Form 5)
  let g := ((Z 1 - Z 0) / 1) • pr 0 + ((Z 2 - Z 0) / 1) • pr 1 + ((Y 1 - Y 0) / 1) • pr 2 + ((Y 2 - Y 0) / 1) • pr 3 + (Z 4 - Z 0) • pr 4
  have h0_0 : Z 0+W 0=Z 1+W 5 := right (0,0,1,5) (by decide)
  have h0_1 : Z 0+W 0=Z 2+W 3 := right (0,0,2,3) (by decide)
  have h0_2 : Z 0+W 2=Z 1+W 0 := right (0,2,1,0) (by decide)
  have h0_3 : Z 0+W 2=Z 3+W 3 := right (0,2,3,3) (by decide)
  have h0_5 : Z 0+W 4=Z 2+W 0 := right (0,4,2,0) (by decide)
  have h0_7 : Z 4+W 0=Z 5+W 5 := right (4,0,5,5) (by decide)
  have h0_8 : Z 4+W 0=Z 6+W 4 := right (4,0,6,4) (by decide)
  have h1_0 : X 0+Y 0=X 1+Y 5 := left (0,0,1,5) (by decide)
  have h1_1 : X 0+Y 0=X 2+Y 3 := left (0,0,2,3) (by decide)
  have h1_2 : X 0+Y 2=X 1+Y 0 := left (0,2,1,0) (by decide)
  have h1_4 : X 0+Y 4=X 1+Y 1 := left (0,4,1,1) (by decide)
  have h1_5 : X 0+Y 4=X 2+Y 0 := left (0,4,2,0) (by decide)
  have h1_6 : X 0+Y 6=X 1+Y 4 := left (0,6,1,4) (by decide)
  refine ⟨g,Z 0,Y 0,?_,?_⟩
  · intro i
    change Z i = g (centre ((chart t3_23.key).Z i : Vec 5)) + Z 0
    fin_cases i
    · change Z 0 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Z 0
      ring
    · change Z 1 = ((Z 1 - Z 0) / 1) * (↑(11:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Z 0
      ring
    · change Z 2 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(11:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Z 0
      ring
    · change Z 3 = ((Z 1 - Z 0) / 1) * (↑(11:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(11:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Z 0
      linear_combination (1) * h0_1 + (1) * h0_2 + (-1) * h0_3
    · change Z 4 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(11:ℕ) - 10) + Z 0
      ring
    · change Z 5 = ((Z 1 - Z 0) / 1) * (↑(11:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(11:ℕ) - 10) + Z 0
      linear_combination (1) * h0_0 + (-1) * h0_7
    · change Z 6 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(9:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(11:ℕ) - 10) + Z 0
      linear_combination (-1) * h0_5 + (-1) * h0_8
  · intro i
    change Y i = g (centre ((chart t3_23.key).Y i : Vec 5)) + Y 0
    fin_cases i
    · change Y 0 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      ring
    · change Y 1 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(11:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      ring
    · change Y 2 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(11:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      ring
    · change Y 3 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(9:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(9:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      linear_combination (-1) * h1_1 + (1) * h1_2 + (-1) * h1_4 + (1) * h1_5
    · change Y 4 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(11:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(11:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      linear_combination (-1) * h1_2 + (1) * h1_4
    · change Y 5 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(9:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      linear_combination (-1) * h1_0 + (1) * h1_2
    · change Y 6 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(11:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(12:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      linear_combination (-2) * h1_2 + (1) * h1_4 + (1) * h1_6
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
def t3_27 : Template := ⟨(3,5,0xca131e77de32156c20b46cdd9215c,0x45a3706c399e3bdd86f0b4a20e65dd3),[(0,0,1,5),(0,0,2,3),(0,1,2,2),(0,1,3,0),(0,2,1,0),(0,2,2,4),(0,6,1,1),(4,0,5,5),(4,0,6,1)]⟩
set_option maxHeartbeats 5000000 in
theorem t3_27_ok : t3_27.good := by
  intro X Y Z W left right
  let pr := fun i : Fin 5 => (LinearMap.proj i : Form 5)
  let g := ((Z 1 - Z 0) / 1) • pr 0 + ((Z 2 - Z 0) / 1) • pr 1 + ((Y 1 - Y 0) / 1) • pr 2 + ((Y 2 - Y 0) / 1) • pr 3 + (Z 4 - Z 0) • pr 4
  have h0_0 : Z 0+W 0=Z 1+W 5 := right (0,0,1,5) (by decide)
  have h0_2 : Z 0+W 1=Z 2+W 2 := right (0,1,2,2) (by decide)
  have h0_3 : Z 0+W 1=Z 3+W 0 := right (0,1,3,0) (by decide)
  have h0_4 : Z 0+W 2=Z 1+W 0 := right (0,2,1,0) (by decide)
  have h0_7 : Z 4+W 0=Z 5+W 5 := right (4,0,5,5) (by decide)
  have h0_8 : Z 4+W 0=Z 6+W 1 := right (4,0,6,1) (by decide)
  have h1_0 : X 0+Y 0=X 1+Y 5 := left (0,0,1,5) (by decide)
  have h1_1 : X 0+Y 0=X 2+Y 3 := left (0,0,2,3) (by decide)
  have h1_2 : X 0+Y 1=X 2+Y 2 := left (0,1,2,2) (by decide)
  have h1_4 : X 0+Y 2=X 1+Y 0 := left (0,2,1,0) (by decide)
  have h1_5 : X 0+Y 2=X 2+Y 4 := left (0,2,2,4) (by decide)
  have h1_6 : X 0+Y 6=X 1+Y 1 := left (0,6,1,1) (by decide)
  refine ⟨g,Z 0,Y 0,?_,?_⟩
  · intro i
    change Z i = g (centre ((chart t3_27.key).Z i : Vec 5)) + Z 0
    fin_cases i
    · change Z 0 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Z 0
      ring
    · change Z 1 = ((Z 1 - Z 0) / 1) * (↑(11:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Z 0
      ring
    · change Z 2 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(11:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Z 0
      ring
    · change Z 3 = ((Z 1 - Z 0) / 1) * (↑(11:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(11:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Z 0
      linear_combination (1) * h0_2 + (-1) * h0_3 + (1) * h0_4
    · change Z 4 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(11:ℕ) - 10) + Z 0
      ring
    · change Z 5 = ((Z 1 - Z 0) / 1) * (↑(11:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(11:ℕ) - 10) + Z 0
      linear_combination (1) * h0_0 + (-1) * h0_7
    · change Z 6 = ((Z 1 - Z 0) / 1) * (↑(9:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(9:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(11:ℕ) - 10) + Z 0
      linear_combination (-1) * h0_2 + (-1) * h0_4 + (-1) * h0_8
  · intro i
    change Y i = g (centre ((chart t3_27.key).Y i : Vec 5)) + Y 0
    fin_cases i
    · change Y 0 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      ring
    · change Y 1 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(11:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      ring
    · change Y 2 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(11:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      ring
    · change Y 3 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(9:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(11:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      linear_combination (-1) * h1_1 + (1) * h1_2
    · change Y 4 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(9:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(12:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      linear_combination (1) * h1_2 + (-1) * h1_5
    · change Y 5 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(9:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      linear_combination (-1) * h1_0 + (1) * h1_4
    · change Y 6 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(11:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(11:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      linear_combination (-1) * h1_4 + (1) * h1_6
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
def t3_54 : Template := ⟨(3,7,0x98cd7ec57e295062dd13dcc243600,0xa14340bb517a643bc2b103541c4793989f4cc37a733e1d),[(0,0,1,2),(0,0,3,4),(0,3,1,1),(0,3,2,4),(0,5,1,6),(0,5,2,0),(4,3,5,5),(4,3,6,1)]⟩
set_option maxHeartbeats 5000000 in
theorem t3_54_ok : t3_54.good := by
  intro X Y Z W left right
  let pr := fun i : Fin 7 => (LinearMap.proj i : Form 7)
  let g := ((Z 1 - Z 0) / 1) • pr 0 + ((Z 2 - Z 0) / 1) • pr 1 + ((Z 3 - Z 0) / 1) • pr 2 + ((Y 1 - Y 0) / 1) • pr 3 + ((Y 2 - Y 0) / 1) • pr 4 + ((Y 4 - Y 0) / 1) • pr 5 + (Z 4 - Z 0) • pr 6
  have h0_1 : Z 0+W 0=Z 3+W 4 := right (0,0,3,4) (by decide)
  have h0_2 : Z 0+W 3=Z 1+W 1 := right (0,3,1,1) (by decide)
  have h0_3 : Z 0+W 3=Z 2+W 4 := right (0,3,2,4) (by decide)
  have h0_5 : Z 0+W 5=Z 2+W 0 := right (0,5,2,0) (by decide)
  have h0_6 : Z 4+W 3=Z 5+W 5 := right (4,3,5,5) (by decide)
  have h0_7 : Z 4+W 3=Z 6+W 1 := right (4,3,6,1) (by decide)
  have h1_0 : X 0+Y 0=X 1+Y 2 := left (0,0,1,2) (by decide)
  have h1_2 : X 0+Y 3=X 1+Y 1 := left (0,3,1,1) (by decide)
  have h1_3 : X 0+Y 3=X 2+Y 4 := left (0,3,2,4) (by decide)
  have h1_4 : X 0+Y 5=X 1+Y 6 := left (0,5,1,6) (by decide)
  have h1_5 : X 0+Y 5=X 2+Y 0 := left (0,5,2,0) (by decide)
  refine ⟨g,Z 0,Y 0,?_,?_⟩
  · intro i
    change Z i = g (centre ((chart t3_54.key).Z i : Vec 7)) + Z 0
    fin_cases i
    · change Z 0 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 3 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 4 - Y 0) / 1) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Z 0
      ring
    · change Z 1 = ((Z 1 - Z 0) / 1) * (↑(11:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 3 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 4 - Y 0) / 1) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Z 0
      ring
    · change Z 2 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(11:ℕ) - 10) + ((Z 3 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 4 - Y 0) / 1) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Z 0
      ring
    · change Z 3 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 3 - Z 0) / 1) * (↑(11:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 4 - Y 0) / 1) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Z 0
      ring
    · change Z 4 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 3 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 4 - Y 0) / 1) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(11:ℕ) - 10) + Z 0
      ring
    · change Z 5 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 3 - Z 0) / 1) * (↑(9:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 4 - Y 0) / 1) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(11:ℕ) - 10) + Z 0
      linear_combination (-1) * h0_1 + (1) * h0_3 + (-1) * h0_5 + (-1) * h0_6
    · change Z 6 = ((Z 1 - Z 0) / 1) * (↑(11:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 3 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 4 - Y 0) / 1) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(11:ℕ) - 10) + Z 0
      linear_combination (1) * h0_2 + (-1) * h0_7
  · intro i
    change Y i = g (centre ((chart t3_54.key).Y i : Vec 7)) + Y 0
    fin_cases i
    · change Y 0 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 3 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 4 - Y 0) / 1) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      ring
    · change Y 1 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 3 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(11:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 4 - Y 0) / 1) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      ring
    · change Y 2 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 3 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(11:ℕ) - 10) + ((Y 4 - Y 0) / 1) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      ring
    · change Y 3 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 3 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(11:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(9:ℕ) - 10) + ((Y 4 - Y 0) / 1) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      linear_combination (-1) * h1_0 + (1) * h1_2
    · change Y 4 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 3 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 4 - Y 0) / 1) * (↑(11:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      ring
    · change Y 5 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 3 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(11:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(9:ℕ) - 10) + ((Y 4 - Y 0) / 1) * (↑(9:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      linear_combination (-1) * h1_0 + (1) * h1_2 + (-1) * h1_3 + (1) * h1_5
    · change Y 6 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 3 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(11:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 4 - Y 0) / 1) * (↑(9:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      linear_combination (1) * h1_2 + (-1) * h1_3 + (-1) * h1_4 + (1) * h1_5
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
def t3_55 : Template := ⟨(3,7,0x6b2836b4213da7aaa557f0b3e6a92,0xa07463764b7f55323ca0f89977644b26361bb4762f4c68),[(0,0,1,2),(0,0,3,4),(0,3,1,1),(0,3,2,4),(0,5,2,2),(0,6,1,5),(4,0,5,5),(4,3,6,6)]⟩
set_option maxHeartbeats 5000000 in
theorem t3_55_ok : t3_55.good := by
  intro X Y Z W left right
  let pr := fun i : Fin 7 => (LinearMap.proj i : Form 7)
  let g := ((Z 1 - Z 0) / 1) • pr 0 + ((Z 2 - Z 0) / 1) • pr 1 + ((Z 3 - Z 0) / 1) • pr 2 + ((Y 1 - Y 0) / 1) • pr 3 + ((Y 2 - Y 0) / 1) • pr 4 + ((Y 4 - Y 0) / 1) • pr 5 + (Z 4 - Z 0) • pr 6
  have h0_0 : Z 0+W 0=Z 1+W 2 := right (0,0,1,2) (by decide)
  have h0_1 : Z 0+W 0=Z 3+W 4 := right (0,0,3,4) (by decide)
  have h0_3 : Z 0+W 3=Z 2+W 4 := right (0,3,2,4) (by decide)
  have h0_4 : Z 0+W 5=Z 2+W 2 := right (0,5,2,2) (by decide)
  have h0_5 : Z 0+W 6=Z 1+W 5 := right (0,6,1,5) (by decide)
  have h0_6 : Z 4+W 0=Z 5+W 5 := right (4,0,5,5) (by decide)
  have h0_7 : Z 4+W 3=Z 6+W 6 := right (4,3,6,6) (by decide)
  have h1_0 : X 0+Y 0=X 1+Y 2 := left (0,0,1,2) (by decide)
  have h1_2 : X 0+Y 3=X 1+Y 1 := left (0,3,1,1) (by decide)
  have h1_3 : X 0+Y 3=X 2+Y 4 := left (0,3,2,4) (by decide)
  have h1_4 : X 0+Y 5=X 2+Y 2 := left (0,5,2,2) (by decide)
  have h1_5 : X 0+Y 6=X 1+Y 5 := left (0,6,1,5) (by decide)
  refine ⟨g,Z 0,Y 0,?_,?_⟩
  · intro i
    change Z i = g (centre ((chart t3_55.key).Z i : Vec 7)) + Z 0
    fin_cases i
    · change Z 0 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 3 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 4 - Y 0) / 1) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Z 0
      ring
    · change Z 1 = ((Z 1 - Z 0) / 1) * (↑(11:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 3 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 4 - Y 0) / 1) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Z 0
      ring
    · change Z 2 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(11:ℕ) - 10) + ((Z 3 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 4 - Y 0) / 1) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Z 0
      ring
    · change Z 3 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 3 - Z 0) / 1) * (↑(11:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 4 - Y 0) / 1) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Z 0
      ring
    · change Z 4 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 3 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 4 - Y 0) / 1) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(11:ℕ) - 10) + Z 0
      ring
    · change Z 5 = ((Z 1 - Z 0) / 1) * (↑(11:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(9:ℕ) - 10) + ((Z 3 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 4 - Y 0) / 1) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(11:ℕ) - 10) + Z 0
      linear_combination (1) * h0_0 + (-1) * h0_4 + (-1) * h0_6
    · change Z 6 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 3 - Z 0) / 1) * (↑(9:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 4 - Y 0) / 1) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(11:ℕ) - 10) + Z 0
      linear_combination (1) * h0_0 + (-1) * h0_1 + (1) * h0_3 + (-1) * h0_4 + (-1) * h0_5 + (-1) * h0_7
  · intro i
    change Y i = g (centre ((chart t3_55.key).Y i : Vec 7)) + Y 0
    fin_cases i
    · change Y 0 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 3 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 4 - Y 0) / 1) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      ring
    · change Y 1 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 3 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(11:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 4 - Y 0) / 1) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      ring
    · change Y 2 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 3 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(11:ℕ) - 10) + ((Y 4 - Y 0) / 1) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      ring
    · change Y 3 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 3 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(11:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(9:ℕ) - 10) + ((Y 4 - Y 0) / 1) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      linear_combination (-1) * h1_0 + (1) * h1_2
    · change Y 4 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 3 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 4 - Y 0) / 1) * (↑(11:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      ring
    · change Y 5 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 3 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(11:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 4 - Y 0) / 1) * (↑(9:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      linear_combination (-1) * h1_0 + (1) * h1_2 + (-1) * h1_3 + (1) * h1_4
    · change Y 6 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 3 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(11:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(9:ℕ) - 10) + ((Y 4 - Y 0) / 1) * (↑(9:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      linear_combination (-2) * h1_0 + (1) * h1_2 + (-1) * h1_3 + (1) * h1_4 + (1) * h1_5
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
def t3_53 : Template := ⟨(3,7,0x1fec0d6087138a1c8a560120f67612,0xa07463764b7f55323ca0f89a5291dbfd2709df02b792ec),[(0,0,1,2),(0,0,3,4),(0,3,1,1),(0,3,2,4),(0,5,2,2),(0,6,1,5),(4,0,5,5),(4,0,6,6)]⟩
set_option maxHeartbeats 5000000 in
theorem t3_53_ok : t3_53.good := by
  intro X Y Z W left right
  let pr := fun i : Fin 7 => (LinearMap.proj i : Form 7)
  let g := ((Z 1 - Z 0) / 1) • pr 0 + ((Z 2 - Z 0) / 1) • pr 1 + ((Z 3 - Z 0) / 1) • pr 2 + ((Y 1 - Y 0) / 1) • pr 3 + ((Y 2 - Y 0) / 1) • pr 4 + ((Y 4 - Y 0) / 1) • pr 5 + (Z 4 - Z 0) • pr 6
  have h0_0 : Z 0+W 0=Z 1+W 2 := right (0,0,1,2) (by decide)
  have h0_4 : Z 0+W 5=Z 2+W 2 := right (0,5,2,2) (by decide)
  have h0_5 : Z 0+W 6=Z 1+W 5 := right (0,6,1,5) (by decide)
  have h0_6 : Z 4+W 0=Z 5+W 5 := right (4,0,5,5) (by decide)
  have h0_7 : Z 4+W 0=Z 6+W 6 := right (4,0,6,6) (by decide)
  have h1_0 : X 0+Y 0=X 1+Y 2 := left (0,0,1,2) (by decide)
  have h1_2 : X 0+Y 3=X 1+Y 1 := left (0,3,1,1) (by decide)
  have h1_3 : X 0+Y 3=X 2+Y 4 := left (0,3,2,4) (by decide)
  have h1_4 : X 0+Y 5=X 2+Y 2 := left (0,5,2,2) (by decide)
  have h1_5 : X 0+Y 6=X 1+Y 5 := left (0,6,1,5) (by decide)
  refine ⟨g,Z 0,Y 0,?_,?_⟩
  · intro i
    change Z i = g (centre ((chart t3_53.key).Z i : Vec 7)) + Z 0
    fin_cases i
    · change Z 0 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 3 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 4 - Y 0) / 1) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Z 0
      ring
    · change Z 1 = ((Z 1 - Z 0) / 1) * (↑(11:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 3 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 4 - Y 0) / 1) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Z 0
      ring
    · change Z 2 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(11:ℕ) - 10) + ((Z 3 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 4 - Y 0) / 1) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Z 0
      ring
    · change Z 3 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 3 - Z 0) / 1) * (↑(11:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 4 - Y 0) / 1) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Z 0
      ring
    · change Z 4 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 3 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 4 - Y 0) / 1) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(11:ℕ) - 10) + Z 0
      ring
    · change Z 5 = ((Z 1 - Z 0) / 1) * (↑(11:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(9:ℕ) - 10) + ((Z 3 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 4 - Y 0) / 1) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(11:ℕ) - 10) + Z 0
      linear_combination (1) * h0_0 + (-1) * h0_4 + (-1) * h0_6
    · change Z 6 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(9:ℕ) - 10) + ((Z 3 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 4 - Y 0) / 1) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(11:ℕ) - 10) + Z 0
      linear_combination (1) * h0_0 + (-1) * h0_4 + (-1) * h0_5 + (-1) * h0_7
  · intro i
    change Y i = g (centre ((chart t3_53.key).Y i : Vec 7)) + Y 0
    fin_cases i
    · change Y 0 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 3 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 4 - Y 0) / 1) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      ring
    · change Y 1 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 3 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(11:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 4 - Y 0) / 1) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      ring
    · change Y 2 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 3 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(11:ℕ) - 10) + ((Y 4 - Y 0) / 1) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      ring
    · change Y 3 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 3 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(11:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(9:ℕ) - 10) + ((Y 4 - Y 0) / 1) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      linear_combination (-1) * h1_0 + (1) * h1_2
    · change Y 4 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 3 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 4 - Y 0) / 1) * (↑(11:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      ring
    · change Y 5 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 3 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(11:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 4 - Y 0) / 1) * (↑(9:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      linear_combination (-1) * h1_0 + (1) * h1_2 + (-1) * h1_3 + (1) * h1_4
    · change Y 6 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 3 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(11:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(9:ℕ) - 10) + ((Y 4 - Y 0) / 1) * (↑(9:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      linear_combination (-2) * h1_0 + (1) * h1_2 + (-1) * h1_3 + (1) * h1_4 + (1) * h1_5
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
def t3_56 : Template := ⟨(3,7,0x1fec0d608711d5ea02a60368480142,0xa07463764b7f55323ca0f89a528bc94530dc19daafd2db),[(0,0,1,2),(0,0,3,4),(0,3,1,1),(0,3,2,4),(0,5,2,2),(0,6,1,5),(4,0,6,6),(4,1,5,5)]⟩
set_option maxHeartbeats 5000000 in
theorem t3_56_ok : t3_56.good := by
  intro X Y Z W left right
  let pr := fun i : Fin 7 => (LinearMap.proj i : Form 7)
  let g := ((Z 1 - Z 0) / 1) • pr 0 + ((Z 2 - Z 0) / 1) • pr 1 + ((Z 3 - Z 0) / 1) • pr 2 + ((Y 1 - Y 0) / 1) • pr 3 + ((Y 2 - Y 0) / 1) • pr 4 + ((Y 4 - Y 0) / 1) • pr 5 + (Z 4 - Z 0) • pr 6
  have h0_0 : Z 0+W 0=Z 1+W 2 := right (0,0,1,2) (by decide)
  have h0_1 : Z 0+W 0=Z 3+W 4 := right (0,0,3,4) (by decide)
  have h0_2 : Z 0+W 3=Z 1+W 1 := right (0,3,1,1) (by decide)
  have h0_3 : Z 0+W 3=Z 2+W 4 := right (0,3,2,4) (by decide)
  have h0_4 : Z 0+W 5=Z 2+W 2 := right (0,5,2,2) (by decide)
  have h0_5 : Z 0+W 6=Z 1+W 5 := right (0,6,1,5) (by decide)
  have h0_6 : Z 4+W 0=Z 6+W 6 := right (4,0,6,6) (by decide)
  have h0_7 : Z 4+W 1=Z 5+W 5 := right (4,1,5,5) (by decide)
  have h1_0 : X 0+Y 0=X 1+Y 2 := left (0,0,1,2) (by decide)
  have h1_2 : X 0+Y 3=X 1+Y 1 := left (0,3,1,1) (by decide)
  have h1_3 : X 0+Y 3=X 2+Y 4 := left (0,3,2,4) (by decide)
  have h1_4 : X 0+Y 5=X 2+Y 2 := left (0,5,2,2) (by decide)
  have h1_5 : X 0+Y 6=X 1+Y 5 := left (0,6,1,5) (by decide)
  refine ⟨g,Z 0,Y 0,?_,?_⟩
  · intro i
    change Z i = g (centre ((chart t3_56.key).Z i : Vec 7)) + Z 0
    fin_cases i
    · change Z 0 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 3 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 4 - Y 0) / 1) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Z 0
      ring
    · change Z 1 = ((Z 1 - Z 0) / 1) * (↑(11:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 3 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 4 - Y 0) / 1) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Z 0
      ring
    · change Z 2 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(11:ℕ) - 10) + ((Z 3 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 4 - Y 0) / 1) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Z 0
      ring
    · change Z 3 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 3 - Z 0) / 1) * (↑(11:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 4 - Y 0) / 1) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Z 0
      ring
    · change Z 4 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 3 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 4 - Y 0) / 1) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(11:ℕ) - 10) + Z 0
      ring
    · change Z 5 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 3 - Z 0) / 1) * (↑(9:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 4 - Y 0) / 1) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(11:ℕ) - 10) + Z 0
      linear_combination (1) * h0_0 + (-1) * h0_1 + (-1) * h0_2 + (1) * h0_3 + (-1) * h0_4 + (-1) * h0_7
    · change Z 6 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(9:ℕ) - 10) + ((Z 3 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 4 - Y 0) / 1) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(11:ℕ) - 10) + Z 0
      linear_combination (1) * h0_0 + (-1) * h0_4 + (-1) * h0_5 + (-1) * h0_6
  · intro i
    change Y i = g (centre ((chart t3_56.key).Y i : Vec 7)) + Y 0
    fin_cases i
    · change Y 0 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 3 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 4 - Y 0) / 1) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      ring
    · change Y 1 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 3 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(11:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 4 - Y 0) / 1) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      ring
    · change Y 2 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 3 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(11:ℕ) - 10) + ((Y 4 - Y 0) / 1) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      ring
    · change Y 3 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 3 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(11:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(9:ℕ) - 10) + ((Y 4 - Y 0) / 1) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      linear_combination (-1) * h1_0 + (1) * h1_2
    · change Y 4 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 3 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 4 - Y 0) / 1) * (↑(11:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      ring
    · change Y 5 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 3 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(11:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 4 - Y 0) / 1) * (↑(9:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      linear_combination (-1) * h1_0 + (1) * h1_2 + (-1) * h1_3 + (1) * h1_4
    · change Y 6 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 3 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(11:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(9:ℕ) - 10) + ((Y 4 - Y 0) / 1) * (↑(9:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      linear_combination (-2) * h1_0 + (1) * h1_2 + (-1) * h1_3 + (1) * h1_4 + (1) * h1_5
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
def t3_0 : Template := ⟨(3,7,0xecc94fa56fea65a146ab77f4db820,0xa14351e37467c84dd8aa2afa62417ab478db05b4f63f29),[(0,0,1,4),(0,0,3,2),(0,1,2,4),(0,1,3,3),(0,6,1,1),(1,3,3,5),(4,0,6,6),(4,2,5,5)]⟩
set_option maxHeartbeats 5000000 in
theorem t3_0_ok : t3_0.good := by
  intro X Y Z W left right
  let pr := fun i : Fin 7 => (LinearMap.proj i : Form 7)
  let g := ((Z 1 - Z 0) / 1) • pr 0 + ((Z 2 - Z 0) / 1) • pr 1 + ((Z 3 - Z 0) / 1) • pr 2 + ((Y 1 - Y 0) / 1) • pr 3 + ((Y 2 - Y 0) / 1) • pr 4 + ((Y 4 - Y 0) / 1) • pr 5 + (Z 4 - Z 0) • pr 6
  have h0_0 : Z 0+W 0=Z 1+W 4 := right (0,0,1,4) (by decide)
  have h0_1 : Z 0+W 0=Z 3+W 2 := right (0,0,3,2) (by decide)
  have h0_2 : Z 0+W 1=Z 2+W 4 := right (0,1,2,4) (by decide)
  have h0_3 : Z 0+W 1=Z 3+W 3 := right (0,1,3,3) (by decide)
  have h0_4 : Z 0+W 6=Z 1+W 1 := right (0,6,1,1) (by decide)
  have h0_5 : Z 1+W 3=Z 3+W 5 := right (1,3,3,5) (by decide)
  have h0_6 : Z 4+W 0=Z 6+W 6 := right (4,0,6,6) (by decide)
  have h0_7 : Z 4+W 2=Z 5+W 5 := right (4,2,5,5) (by decide)
  have h1_0 : X 0+Y 0=X 1+Y 4 := left (0,0,1,4) (by decide)
  have h1_1 : X 0+Y 0=X 3+Y 2 := left (0,0,3,2) (by decide)
  have h1_3 : X 0+Y 1=X 3+Y 3 := left (0,1,3,3) (by decide)
  have h1_4 : X 0+Y 6=X 1+Y 1 := left (0,6,1,1) (by decide)
  have h1_5 : X 1+Y 3=X 3+Y 5 := left (1,3,3,5) (by decide)
  refine ⟨g,Z 0,Y 0,?_,?_⟩
  · intro i
    change Z i = g (centre ((chart t3_0.key).Z i : Vec 7)) + Z 0
    fin_cases i
    · change Z 0 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 3 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 4 - Y 0) / 1) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Z 0
      ring
    · change Z 1 = ((Z 1 - Z 0) / 1) * (↑(11:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 3 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 4 - Y 0) / 1) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Z 0
      ring
    · change Z 2 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(11:ℕ) - 10) + ((Z 3 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 4 - Y 0) / 1) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Z 0
      ring
    · change Z 3 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 3 - Z 0) / 1) * (↑(11:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 4 - Y 0) / 1) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Z 0
      ring
    · change Z 4 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 3 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 4 - Y 0) / 1) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(11:ℕ) - 10) + Z 0
      ring
    · change Z 5 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(9:ℕ) - 10) + ((Z 3 - Z 0) / 1) * (↑(11:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 4 - Y 0) / 1) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(11:ℕ) - 10) + Z 0
      linear_combination (1) * h0_0 + (-1) * h0_1 + (-1) * h0_2 + (1) * h0_3 + (1) * h0_5 + (-1) * h0_7
    · change Z 6 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(9:ℕ) - 10) + ((Z 3 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 4 - Y 0) / 1) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(11:ℕ) - 10) + Z 0
      linear_combination (1) * h0_0 + (-1) * h0_2 + (-1) * h0_4 + (-1) * h0_6
  · intro i
    change Y i = g (centre ((chart t3_0.key).Y i : Vec 7)) + Y 0
    fin_cases i
    · change Y 0 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 3 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 4 - Y 0) / 1) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      ring
    · change Y 1 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 3 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(11:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 4 - Y 0) / 1) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      ring
    · change Y 2 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 3 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(11:ℕ) - 10) + ((Y 4 - Y 0) / 1) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      ring
    · change Y 3 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 3 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(11:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(11:ℕ) - 10) + ((Y 4 - Y 0) / 1) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      linear_combination (1) * h1_1 + (-1) * h1_3
    · change Y 4 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 3 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 4 - Y 0) / 1) * (↑(11:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      ring
    · change Y 5 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 3 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(11:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(12:ℕ) - 10) + ((Y 4 - Y 0) / 1) * (↑(9:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      linear_combination (-1) * h1_0 + (2) * h1_1 + (-1) * h1_3 + (-1) * h1_5
    · change Y 6 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 3 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(11:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 4 - Y 0) / 1) * (↑(9:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      linear_combination (-1) * h1_0 + (1) * h1_4
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
def t3_7 : Template := ⟨(3,7,0x66411a895541679746a8c22bb09a0,0xa14351e37467c84dd8aa2afa6cb15d07d9a96941bfc89d),[(0,0,1,4),(0,0,3,2),(0,1,2,4),(0,1,3,3),(0,6,1,1),(1,3,3,5),(4,1,6,6),(4,2,5,5)]⟩
set_option maxHeartbeats 5000000 in
theorem t3_7_ok : t3_7.good := by
  intro X Y Z W left right
  let pr := fun i : Fin 7 => (LinearMap.proj i : Form 7)
  let g := ((Z 1 - Z 0) / 1) • pr 0 + ((Z 2 - Z 0) / 1) • pr 1 + ((Z 3 - Z 0) / 1) • pr 2 + ((Y 1 - Y 0) / 1) • pr 3 + ((Y 2 - Y 0) / 1) • pr 4 + ((Y 4 - Y 0) / 1) • pr 5 + (Z 4 - Z 0) • pr 6
  have h0_0 : Z 0+W 0=Z 1+W 4 := right (0,0,1,4) (by decide)
  have h0_1 : Z 0+W 0=Z 3+W 2 := right (0,0,3,2) (by decide)
  have h0_2 : Z 0+W 1=Z 2+W 4 := right (0,1,2,4) (by decide)
  have h0_3 : Z 0+W 1=Z 3+W 3 := right (0,1,3,3) (by decide)
  have h0_4 : Z 0+W 6=Z 1+W 1 := right (0,6,1,1) (by decide)
  have h0_5 : Z 1+W 3=Z 3+W 5 := right (1,3,3,5) (by decide)
  have h0_6 : Z 4+W 1=Z 6+W 6 := right (4,1,6,6) (by decide)
  have h0_7 : Z 4+W 2=Z 5+W 5 := right (4,2,5,5) (by decide)
  have h1_0 : X 0+Y 0=X 1+Y 4 := left (0,0,1,4) (by decide)
  have h1_1 : X 0+Y 0=X 3+Y 2 := left (0,0,3,2) (by decide)
  have h1_3 : X 0+Y 1=X 3+Y 3 := left (0,1,3,3) (by decide)
  have h1_4 : X 0+Y 6=X 1+Y 1 := left (0,6,1,1) (by decide)
  have h1_5 : X 1+Y 3=X 3+Y 5 := left (1,3,3,5) (by decide)
  refine ⟨g,Z 0,Y 0,?_,?_⟩
  · intro i
    change Z i = g (centre ((chart t3_7.key).Z i : Vec 7)) + Z 0
    fin_cases i
    · change Z 0 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 3 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 4 - Y 0) / 1) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Z 0
      ring
    · change Z 1 = ((Z 1 - Z 0) / 1) * (↑(11:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 3 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 4 - Y 0) / 1) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Z 0
      ring
    · change Z 2 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(11:ℕ) - 10) + ((Z 3 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 4 - Y 0) / 1) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Z 0
      ring
    · change Z 3 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 3 - Z 0) / 1) * (↑(11:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 4 - Y 0) / 1) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Z 0
      ring
    · change Z 4 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 3 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 4 - Y 0) / 1) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(11:ℕ) - 10) + Z 0
      ring
    · change Z 5 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(9:ℕ) - 10) + ((Z 3 - Z 0) / 1) * (↑(11:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 4 - Y 0) / 1) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(11:ℕ) - 10) + Z 0
      linear_combination (1) * h0_0 + (-1) * h0_1 + (-1) * h0_2 + (1) * h0_3 + (1) * h0_5 + (-1) * h0_7
    · change Z 6 = ((Z 1 - Z 0) / 1) * (↑(9:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 3 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 4 - Y 0) / 1) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(11:ℕ) - 10) + Z 0
      linear_combination (-1) * h0_4 + (-1) * h0_6
  · intro i
    change Y i = g (centre ((chart t3_7.key).Y i : Vec 7)) + Y 0
    fin_cases i
    · change Y 0 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 3 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 4 - Y 0) / 1) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      ring
    · change Y 1 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 3 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(11:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 4 - Y 0) / 1) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      ring
    · change Y 2 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 3 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(11:ℕ) - 10) + ((Y 4 - Y 0) / 1) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      ring
    · change Y 3 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 3 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(11:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(11:ℕ) - 10) + ((Y 4 - Y 0) / 1) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      linear_combination (1) * h1_1 + (-1) * h1_3
    · change Y 4 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 3 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 4 - Y 0) / 1) * (↑(11:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      ring
    · change Y 5 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 3 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(11:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(12:ℕ) - 10) + ((Y 4 - Y 0) / 1) * (↑(9:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      linear_combination (-1) * h1_0 + (2) * h1_1 + (-1) * h1_3 + (-1) * h1_5
    · change Y 6 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 2 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Z 3 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 1) * (↑(11:ℕ) - 10) + ((Y 2 - Y 0) / 1) * (↑(10:ℕ) - 10) + ((Y 4 - Y 0) / 1) * (↑(9:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      linear_combination (-1) * h1_0 + (1) * h1_4
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
def t3_9 : Template := ⟨(3,3,0xe061e35f8eb254986a2cca5152098,0x1496b12566ec06ce),[(0,0,1,5),(0,0,2,1),(0,0,3,6),(0,2,1,1),(0,2,2,4),(0,2,3,0),(0,3,1,0),(0,6,1,2),(4,0,5,4),(4,0,6,6)]⟩
set_option maxHeartbeats 5000000 in
theorem t3_9_ok : t3_9.good := by
  intro X Y Z W left right
  let pr := fun i : Fin 3 => (LinearMap.proj i : Form 3)
  let g := ((Z 1 - Z 0) / 2) • pr 0 + ((Y 1 - Y 0) / 3) • pr 1 + (Z 4 - Z 0) • pr 2
  have h0_1 : Z 0+W 0=Z 2+W 1 := right (0,0,2,1) (by decide)
  have h0_2 : Z 0+W 0=Z 3+W 6 := right (0,0,3,6) (by decide)
  have h0_3 : Z 0+W 2=Z 1+W 1 := right (0,2,1,1) (by decide)
  have h0_4 : Z 0+W 2=Z 2+W 4 := right (0,2,2,4) (by decide)
  have h0_5 : Z 0+W 2=Z 3+W 0 := right (0,2,3,0) (by decide)
  have h0_7 : Z 0+W 6=Z 1+W 2 := right (0,6,1,2) (by decide)
  have h0_8 : Z 4+W 0=Z 5+W 4 := right (4,0,5,4) (by decide)
  have h0_9 : Z 4+W 0=Z 6+W 6 := right (4,0,6,6) (by decide)
  have h1_0 : X 0+Y 0=X 1+Y 5 := left (0,0,1,5) (by decide)
  have h1_1 : X 0+Y 0=X 2+Y 1 := left (0,0,2,1) (by decide)
  have h1_2 : X 0+Y 0=X 3+Y 6 := left (0,0,3,6) (by decide)
  have h1_3 : X 0+Y 2=X 1+Y 1 := left (0,2,1,1) (by decide)
  have h1_4 : X 0+Y 2=X 2+Y 4 := left (0,2,2,4) (by decide)
  have h1_5 : X 0+Y 2=X 3+Y 0 := left (0,2,3,0) (by decide)
  have h1_6 : X 0+Y 3=X 1+Y 0 := left (0,3,1,0) (by decide)
  have h1_7 : X 0+Y 6=X 1+Y 2 := left (0,6,1,2) (by decide)
  refine ⟨g,Z 0,Y 0,?_,?_⟩
  · intro i
    change Z i = g (centre ((chart t3_9.key).Z i : Vec 3)) + Z 0
    fin_cases i
    · change Z 0 = ((Z 1 - Z 0) / 2) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Z 0
      ring
    · change Z 1 = ((Z 1 - Z 0) / 2) * (↑(12:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Z 0
      ring
    · change Z 2 = ((Z 1 - Z 0) / 2) * (↑(13:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Z 0
      linear_combination (-1) * h0_1 + (1/2) * h0_2 + (1) * h0_3 + (-1/2) * h0_5 + (1/2) * h0_7
    · change Z 3 = ((Z 1 - Z 0) / 2) * (↑(9:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Z 0
      linear_combination (-1/2) * h0_2 + (-1/2) * h0_5 + (-1/2) * h0_7
    · change Z 4 = ((Z 1 - Z 0) / 2) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(11:ℕ) - 10) + Z 0
      ring
    · change Z 5 = ((Z 1 - Z 0) / 2) * (↑(14:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(11:ℕ) - 10) + Z 0
      linear_combination (-1) * h0_1 + (1) * h0_2 + (1) * h0_3 + (1) * h0_4 + (-1) * h0_5 + (1) * h0_7 + (-1) * h0_8
    · change Z 6 = ((Z 1 - Z 0) / 2) * (↑(9:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(11:ℕ) - 10) + Z 0
      linear_combination (1/2) * h0_2 + (-1/2) * h0_5 + (-1/2) * h0_7 + (-1) * h0_9
  · intro i
    change Y i = g (centre ((chart t3_9.key).Y i : Vec 3)) + Y 0
    fin_cases i
    · change Y 0 = ((Z 1 - Z 0) / 2) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      ring
    · change Y 1 = ((Z 1 - Z 0) / 2) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(13:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      ring
    · change Y 2 = ((Z 1 - Z 0) / 2) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(11:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      linear_combination (-1/3) * h1_2 + (1/3) * h1_3 + (1/3) * h1_5 + (-1/3) * h1_7
    · change Y 3 = ((Z 1 - Z 0) / 2) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(8:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      linear_combination (-1/3) * h1_2 + (-2/3) * h1_3 + (1/3) * h1_5 + (1) * h1_6 + (-1/3) * h1_7
    · change Y 4 = ((Z 1 - Z 0) / 2) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(14:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      linear_combination (1) * h1_1 + (-1/3) * h1_2 + (1/3) * h1_3 + (-1) * h1_4 + (1/3) * h1_5 + (-1/3) * h1_7
    · change Y 5 = ((Z 1 - Z 0) / 2) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(12:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      linear_combination (-1) * h1_0 + (1/3) * h1_2 + (2/3) * h1_3 + (-1/3) * h1_5 + (1/3) * h1_7
    · change Y 6 = ((Z 1 - Z 0) / 2) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(9:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      linear_combination (-2/3) * h1_2 + (-1/3) * h1_3 + (2/3) * h1_5 + (1/3) * h1_7
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
def t3_10 : Template := ⟨(3,3,0xd52b46c8056d7c513ced5304fea70,0x1f4873507ecf34f5),[(0,0,1,5),(0,0,2,1),(0,0,3,4),(0,2,1,1),(0,2,2,6),(0,2,3,0),(0,3,1,0),(0,4,1,2),(4,0,5,3),(4,0,6,6)]⟩
set_option maxHeartbeats 5000000 in
theorem t3_10_ok : t3_10.good := by
  intro X Y Z W left right
  let pr := fun i : Fin 3 => (LinearMap.proj i : Form 3)
  let g := ((Z 1 - Z 0) / 2) • pr 0 + ((Y 1 - Y 0) / 3) • pr 1 + (Z 4 - Z 0) • pr 2
  have h0_1 : Z 0+W 0=Z 2+W 1 := right (0,0,2,1) (by decide)
  have h0_2 : Z 0+W 0=Z 3+W 4 := right (0,0,3,4) (by decide)
  have h0_3 : Z 0+W 2=Z 1+W 1 := right (0,2,1,1) (by decide)
  have h0_4 : Z 0+W 2=Z 2+W 6 := right (0,2,2,6) (by decide)
  have h0_5 : Z 0+W 2=Z 3+W 0 := right (0,2,3,0) (by decide)
  have h0_6 : Z 0+W 3=Z 1+W 0 := right (0,3,1,0) (by decide)
  have h0_7 : Z 0+W 4=Z 1+W 2 := right (0,4,1,2) (by decide)
  have h0_8 : Z 4+W 0=Z 5+W 3 := right (4,0,5,3) (by decide)
  have h0_9 : Z 4+W 0=Z 6+W 6 := right (4,0,6,6) (by decide)
  have h1_0 : X 0+Y 0=X 1+Y 5 := left (0,0,1,5) (by decide)
  have h1_1 : X 0+Y 0=X 2+Y 1 := left (0,0,2,1) (by decide)
  have h1_2 : X 0+Y 0=X 3+Y 4 := left (0,0,3,4) (by decide)
  have h1_3 : X 0+Y 2=X 1+Y 1 := left (0,2,1,1) (by decide)
  have h1_4 : X 0+Y 2=X 2+Y 6 := left (0,2,2,6) (by decide)
  have h1_5 : X 0+Y 2=X 3+Y 0 := left (0,2,3,0) (by decide)
  have h1_6 : X 0+Y 3=X 1+Y 0 := left (0,3,1,0) (by decide)
  have h1_7 : X 0+Y 4=X 1+Y 2 := left (0,4,1,2) (by decide)
  refine ⟨g,Z 0,Y 0,?_,?_⟩
  · intro i
    change Z i = g (centre ((chart t3_10.key).Z i : Vec 3)) + Z 0
    fin_cases i
    · change Z 0 = ((Z 1 - Z 0) / 2) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Z 0
      ring
    · change Z 1 = ((Z 1 - Z 0) / 2) * (↑(12:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Z 0
      ring
    · change Z 2 = ((Z 1 - Z 0) / 2) * (↑(13:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Z 0
      linear_combination (-1) * h0_1 + (1/2) * h0_2 + (1) * h0_3 + (-1/2) * h0_5 + (1/2) * h0_7
    · change Z 3 = ((Z 1 - Z 0) / 2) * (↑(9:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Z 0
      linear_combination (-1/2) * h0_2 + (-1/2) * h0_5 + (-1/2) * h0_7
    · change Z 4 = ((Z 1 - Z 0) / 2) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(11:ℕ) - 10) + Z 0
      ring
    · change Z 5 = ((Z 1 - Z 0) / 2) * (↑(8:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(11:ℕ) - 10) + Z 0
      linear_combination (-1) * h0_6 + (-1) * h0_8
    · change Z 6 = ((Z 1 - Z 0) / 2) * (↑(14:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(11:ℕ) - 10) + Z 0
      linear_combination (-1) * h0_1 + (1) * h0_2 + (1) * h0_3 + (1) * h0_4 + (-1) * h0_5 + (1) * h0_7 + (-1) * h0_9
  · intro i
    change Y i = g (centre ((chart t3_10.key).Y i : Vec 3)) + Y 0
    fin_cases i
    · change Y 0 = ((Z 1 - Z 0) / 2) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      ring
    · change Y 1 = ((Z 1 - Z 0) / 2) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(13:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      ring
    · change Y 2 = ((Z 1 - Z 0) / 2) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(11:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      linear_combination (-1/3) * h1_2 + (1/3) * h1_3 + (1/3) * h1_5 + (-1/3) * h1_7
    · change Y 3 = ((Z 1 - Z 0) / 2) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(8:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      linear_combination (-1/3) * h1_2 + (-2/3) * h1_3 + (1/3) * h1_5 + (1) * h1_6 + (-1/3) * h1_7
    · change Y 4 = ((Z 1 - Z 0) / 2) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(9:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      linear_combination (-2/3) * h1_2 + (-1/3) * h1_3 + (2/3) * h1_5 + (1/3) * h1_7
    · change Y 5 = ((Z 1 - Z 0) / 2) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(12:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      linear_combination (-1) * h1_0 + (1/3) * h1_2 + (2/3) * h1_3 + (-1/3) * h1_5 + (1/3) * h1_7
    · change Y 6 = ((Z 1 - Z 0) / 2) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(14:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      linear_combination (1) * h1_1 + (-1/3) * h1_2 + (1/3) * h1_3 + (-1) * h1_4 + (1/3) * h1_5 + (-1/3) * h1_7
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
def t3_11 : Template := ⟨(3,3,0x1fea7d518f1d69ee90724c08ae7f3c,0x18924d6b969c0e83),[(0,0,1,2),(0,0,2,5),(0,0,3,1),(0,1,1,3),(0,1,2,2),(0,2,1,4),(0,2,2,6),(0,6,1,1),(4,0,6,6),(4,1,5,5)]⟩
set_option maxHeartbeats 5000000 in
theorem t3_11_ok : t3_11.good := by
  intro X Y Z W left right
  let pr := fun i : Fin 3 => (LinearMap.proj i : Form 3)
  let g := ((Z 1 - Z 0) / 2) • pr 0 + ((Y 1 - Y 0) / 3) • pr 1 + (Z 4 - Z 0) • pr 2
  have h0_0 : Z 0+W 0=Z 1+W 2 := right (0,0,1,2) (by decide)
  have h0_1 : Z 0+W 0=Z 2+W 5 := right (0,0,2,5) (by decide)
  have h0_2 : Z 0+W 0=Z 3+W 1 := right (0,0,3,1) (by decide)
  have h0_4 : Z 0+W 1=Z 2+W 2 := right (0,1,2,2) (by decide)
  have h0_6 : Z 0+W 2=Z 2+W 6 := right (0,2,2,6) (by decide)
  have h0_7 : Z 0+W 6=Z 1+W 1 := right (0,6,1,1) (by decide)
  have h0_8 : Z 4+W 0=Z 6+W 6 := right (4,0,6,6) (by decide)
  have h0_9 : Z 4+W 1=Z 5+W 5 := right (4,1,5,5) (by decide)
  have h1_0 : X 0+Y 0=X 1+Y 2 := left (0,0,1,2) (by decide)
  have h1_1 : X 0+Y 0=X 2+Y 5 := left (0,0,2,5) (by decide)
  have h1_3 : X 0+Y 1=X 1+Y 3 := left (0,1,1,3) (by decide)
  have h1_4 : X 0+Y 1=X 2+Y 2 := left (0,1,2,2) (by decide)
  have h1_5 : X 0+Y 2=X 1+Y 4 := left (0,2,1,4) (by decide)
  have h1_6 : X 0+Y 2=X 2+Y 6 := left (0,2,2,6) (by decide)
  have h1_7 : X 0+Y 6=X 1+Y 1 := left (0,6,1,1) (by decide)
  refine ⟨g,Z 0,Y 0,?_,?_⟩
  · intro i
    change Z i = g (centre ((chart t3_11.key).Z i : Vec 3)) + Z 0
    fin_cases i
    · change Z 0 = ((Z 1 - Z 0) / 2) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Z 0
      ring
    · change Z 1 = ((Z 1 - Z 0) / 2) * (↑(12:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Z 0
      ring
    · change Z 2 = ((Z 1 - Z 0) / 2) * (↑(9:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Z 0
      linear_combination (-1/2) * h0_4 + (-1/2) * h0_6 + (-1/2) * h0_7
    · change Z 3 = ((Z 1 - Z 0) / 2) * (↑(13:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Z 0
      linear_combination (1) * h0_0 + (-1) * h0_2 + (-1/2) * h0_4 + (1/2) * h0_6 + (1/2) * h0_7
    · change Z 4 = ((Z 1 - Z 0) / 2) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(11:ℕ) - 10) + Z 0
      ring
    · change Z 5 = ((Z 1 - Z 0) / 2) * (↑(6:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(11:ℕ) - 10) + Z 0
      linear_combination (-1) * h0_0 + (1) * h0_1 + (-1) * h0_6 + (-1) * h0_7 + (-1) * h0_9
    · change Z 6 = ((Z 1 - Z 0) / 2) * (↑(11:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(11:ℕ) - 10) + Z 0
      linear_combination (1) * h0_0 + (-1/2) * h0_4 + (1/2) * h0_6 + (-1/2) * h0_7 + (-1) * h0_8
  · intro i
    change Y i = g (centre ((chart t3_11.key).Y i : Vec 3)) + Y 0
    fin_cases i
    · change Y 0 = ((Z 1 - Z 0) / 2) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      ring
    · change Y 1 = ((Z 1 - Z 0) / 2) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(13:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      ring
    · change Y 2 = ((Z 1 - Z 0) / 2) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(12:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      linear_combination (-1/3) * h1_0 + (-1/3) * h1_4 + (1/3) * h1_6 + (1/3) * h1_7
    · change Y 3 = ((Z 1 - Z 0) / 2) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(15:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      linear_combination (2/3) * h1_0 + (-1) * h1_3 + (-1/3) * h1_4 + (1/3) * h1_6 + (1/3) * h1_7
    · change Y 4 = ((Z 1 - Z 0) / 2) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(14:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      linear_combination (1/3) * h1_0 + (-2/3) * h1_4 + (-1) * h1_5 + (2/3) * h1_6 + (2/3) * h1_7
    · change Y 5 = ((Z 1 - Z 0) / 2) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(9:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      linear_combination (-1/3) * h1_0 + (-1) * h1_1 + (2/3) * h1_4 + (1/3) * h1_6 + (1/3) * h1_7
    · change Y 6 = ((Z 1 - Z 0) / 2) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(11:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      linear_combination (-2/3) * h1_0 + (1/3) * h1_4 + (-1/3) * h1_6 + (2/3) * h1_7
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
def t3_12 : Template := ⟨(3,3,0x6b0f573944a468cb572c654bbd2c2,0x18924d6b7dc79385),[(0,0,1,2),(0,0,2,5),(0,0,3,1),(0,1,1,3),(0,1,2,2),(0,2,1,4),(0,2,2,6),(0,6,1,1),(4,0,5,5),(4,3,6,6)]⟩
set_option maxHeartbeats 5000000 in
theorem t3_12_ok : t3_12.good := by
  intro X Y Z W left right
  let pr := fun i : Fin 3 => (LinearMap.proj i : Form 3)
  let g := ((Z 1 - Z 0) / 2) • pr 0 + ((Y 1 - Y 0) / 3) • pr 1 + (Z 4 - Z 0) • pr 2
  have h0_0 : Z 0+W 0=Z 1+W 2 := right (0,0,1,2) (by decide)
  have h0_1 : Z 0+W 0=Z 2+W 5 := right (0,0,2,5) (by decide)
  have h0_2 : Z 0+W 0=Z 3+W 1 := right (0,0,3,1) (by decide)
  have h0_3 : Z 0+W 1=Z 1+W 3 := right (0,1,1,3) (by decide)
  have h0_4 : Z 0+W 1=Z 2+W 2 := right (0,1,2,2) (by decide)
  have h0_6 : Z 0+W 2=Z 2+W 6 := right (0,2,2,6) (by decide)
  have h0_7 : Z 0+W 6=Z 1+W 1 := right (0,6,1,1) (by decide)
  have h0_8 : Z 4+W 0=Z 5+W 5 := right (4,0,5,5) (by decide)
  have h0_9 : Z 4+W 3=Z 6+W 6 := right (4,3,6,6) (by decide)
  have h1_0 : X 0+Y 0=X 1+Y 2 := left (0,0,1,2) (by decide)
  have h1_1 : X 0+Y 0=X 2+Y 5 := left (0,0,2,5) (by decide)
  have h1_3 : X 0+Y 1=X 1+Y 3 := left (0,1,1,3) (by decide)
  have h1_4 : X 0+Y 1=X 2+Y 2 := left (0,1,2,2) (by decide)
  have h1_5 : X 0+Y 2=X 1+Y 4 := left (0,2,1,4) (by decide)
  have h1_6 : X 0+Y 2=X 2+Y 6 := left (0,2,2,6) (by decide)
  have h1_7 : X 0+Y 6=X 1+Y 1 := left (0,6,1,1) (by decide)
  refine ⟨g,Z 0,Y 0,?_,?_⟩
  · intro i
    change Z i = g (centre ((chart t3_12.key).Z i : Vec 3)) + Z 0
    fin_cases i
    · change Z 0 = ((Z 1 - Z 0) / 2) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Z 0
      ring
    · change Z 1 = ((Z 1 - Z 0) / 2) * (↑(12:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Z 0
      ring
    · change Z 2 = ((Z 1 - Z 0) / 2) * (↑(9:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Z 0
      linear_combination (-1/2) * h0_4 + (-1/2) * h0_6 + (-1/2) * h0_7
    · change Z 3 = ((Z 1 - Z 0) / 2) * (↑(13:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Z 0
      linear_combination (1) * h0_0 + (-1) * h0_2 + (-1/2) * h0_4 + (1/2) * h0_6 + (1/2) * h0_7
    · change Z 4 = ((Z 1 - Z 0) / 2) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(11:ℕ) - 10) + Z 0
      ring
    · change Z 5 = ((Z 1 - Z 0) / 2) * (↑(9:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(11:ℕ) - 10) + Z 0
      linear_combination (1) * h0_1 + (-1/2) * h0_4 + (-1/2) * h0_6 + (-1/2) * h0_7 + (-1) * h0_8
    · change Z 6 = ((Z 1 - Z 0) / 2) * (↑(6:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(11:ℕ) - 10) + Z 0
      linear_combination (-1) * h0_3 + (-1) * h0_7 + (-1) * h0_9
  · intro i
    change Y i = g (centre ((chart t3_12.key).Y i : Vec 3)) + Y 0
    fin_cases i
    · change Y 0 = ((Z 1 - Z 0) / 2) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      ring
    · change Y 1 = ((Z 1 - Z 0) / 2) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(13:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      ring
    · change Y 2 = ((Z 1 - Z 0) / 2) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(12:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      linear_combination (-1/3) * h1_0 + (-1/3) * h1_4 + (1/3) * h1_6 + (1/3) * h1_7
    · change Y 3 = ((Z 1 - Z 0) / 2) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(15:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      linear_combination (2/3) * h1_0 + (-1) * h1_3 + (-1/3) * h1_4 + (1/3) * h1_6 + (1/3) * h1_7
    · change Y 4 = ((Z 1 - Z 0) / 2) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(14:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      linear_combination (1/3) * h1_0 + (-2/3) * h1_4 + (-1) * h1_5 + (2/3) * h1_6 + (2/3) * h1_7
    · change Y 5 = ((Z 1 - Z 0) / 2) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(9:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      linear_combination (-1/3) * h1_0 + (-1) * h1_1 + (2/3) * h1_4 + (1/3) * h1_6 + (1/3) * h1_7
    · change Y 6 = ((Z 1 - Z 0) / 2) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(11:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      linear_combination (-2/3) * h1_0 + (1/3) * h1_4 + (-1/3) * h1_6 + (2/3) * h1_7
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
def t3_13 : Template := ⟨(3,3,0xed2db854e178ca5c62143799a1f82,0x142e657b871e3896),[(0,0,1,3),(0,0,2,6),(0,0,3,1),(0,2,1,1),(0,2,2,0),(0,2,3,4),(0,3,1,4),(0,6,2,5),(4,0,6,6),(4,3,5,5)]⟩
set_option maxHeartbeats 5000000 in
theorem t3_13_ok : t3_13.good := by
  intro X Y Z W left right
  let pr := fun i : Fin 3 => (LinearMap.proj i : Form 3)
  let g := ((Z 1 - Z 0) / 2) • pr 0 + ((Y 1 - Y 0) / 3) • pr 1 + (Z 4 - Z 0) • pr 2
  have h0_0 : Z 0+W 0=Z 1+W 3 := right (0,0,1,3) (by decide)
  have h0_1 : Z 0+W 0=Z 2+W 6 := right (0,0,2,6) (by decide)
  have h0_2 : Z 0+W 0=Z 3+W 1 := right (0,0,3,1) (by decide)
  have h0_3 : Z 0+W 2=Z 1+W 1 := right (0,2,1,1) (by decide)
  have h0_4 : Z 0+W 2=Z 2+W 0 := right (0,2,2,0) (by decide)
  have h0_5 : Z 0+W 2=Z 3+W 4 := right (0,2,3,4) (by decide)
  have h0_6 : Z 0+W 3=Z 1+W 4 := right (0,3,1,4) (by decide)
  have h0_7 : Z 0+W 6=Z 2+W 5 := right (0,6,2,5) (by decide)
  have h0_8 : Z 4+W 0=Z 6+W 6 := right (4,0,6,6) (by decide)
  have h0_9 : Z 4+W 3=Z 5+W 5 := right (4,3,5,5) (by decide)
  have h1_0 : X 0+Y 0=X 1+Y 3 := left (0,0,1,3) (by decide)
  have h1_1 : X 0+Y 0=X 2+Y 6 := left (0,0,2,6) (by decide)
  have h1_2 : X 0+Y 0=X 3+Y 1 := left (0,0,3,1) (by decide)
  have h1_3 : X 0+Y 2=X 1+Y 1 := left (0,2,1,1) (by decide)
  have h1_4 : X 0+Y 2=X 2+Y 0 := left (0,2,2,0) (by decide)
  have h1_5 : X 0+Y 2=X 3+Y 4 := left (0,2,3,4) (by decide)
  have h1_6 : X 0+Y 3=X 1+Y 4 := left (0,3,1,4) (by decide)
  have h1_7 : X 0+Y 6=X 2+Y 5 := left (0,6,2,5) (by decide)
  refine ⟨g,Z 0,Y 0,?_,?_⟩
  · intro i
    change Z i = g (centre ((chart t3_13.key).Z i : Vec 3)) + Z 0
    fin_cases i
    · change Z 0 = ((Z 1 - Z 0) / 2) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Z 0
      ring
    · change Z 1 = ((Z 1 - Z 0) / 2) * (↑(12:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Z 0
      ring
    · change Z 2 = ((Z 1 - Z 0) / 2) * (↑(9:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Z 0
      linear_combination (-1/2) * h0_0 + (-1/2) * h0_2 + (1/2) * h0_3 + (-1) * h0_4 + (1/2) * h0_5 + (-1/2) * h0_6
    · change Z 3 = ((Z 1 - Z 0) / 2) * (↑(13:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Z 0
      linear_combination (1/2) * h0_0 + (-1/2) * h0_2 + (1/2) * h0_3 + (-1/2) * h0_5 + (1/2) * h0_6
    · change Z 4 = ((Z 1 - Z 0) / 2) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(11:ℕ) - 10) + Z 0
      ring
    · change Z 5 = ((Z 1 - Z 0) / 2) * (↑(6:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(11:ℕ) - 10) + Z 0
      linear_combination (-2) * h0_0 + (1) * h0_1 + (-1) * h0_2 + (1) * h0_3 + (-2) * h0_4 + (1) * h0_5 + (-1) * h0_6 + (1) * h0_7 + (-1) * h0_9
    · change Z 6 = ((Z 1 - Z 0) / 2) * (↑(9:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(11:ℕ) - 10) + Z 0
      linear_combination (-1/2) * h0_0 + (1) * h0_1 + (-1/2) * h0_2 + (1/2) * h0_3 + (-1) * h0_4 + (1/2) * h0_5 + (-1/2) * h0_6 + (-1) * h0_8
  · intro i
    change Y i = g (centre ((chart t3_13.key).Y i : Vec 3)) + Y 0
    fin_cases i
    · change Y 0 = ((Z 1 - Z 0) / 2) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      ring
    · change Y 1 = ((Z 1 - Z 0) / 2) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(13:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      ring
    · change Y 2 = ((Z 1 - Z 0) / 2) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(11:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      linear_combination (-1/3) * h1_0 + (-1/3) * h1_2 + (2/3) * h1_3 + (1/3) * h1_5 + (-1/3) * h1_6
    · change Y 3 = ((Z 1 - Z 0) / 2) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(12:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      linear_combination (-2/3) * h1_0 + (1/3) * h1_2 + (1/3) * h1_3 + (-1/3) * h1_5 + (1/3) * h1_6
    · change Y 4 = ((Z 1 - Z 0) / 2) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(14:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      linear_combination (-1/3) * h1_0 + (2/3) * h1_2 + (2/3) * h1_3 + (-2/3) * h1_5 + (-1/3) * h1_6
    · change Y 5 = ((Z 1 - Z 0) / 2) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(8:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      linear_combination (2/3) * h1_0 + (-1) * h1_1 + (2/3) * h1_2 + (-4/3) * h1_3 + (2) * h1_4 + (-2/3) * h1_5 + (2/3) * h1_6 + (-1) * h1_7
    · change Y 6 = ((Z 1 - Z 0) / 2) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(9:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      linear_combination (1/3) * h1_0 + (-1) * h1_1 + (1/3) * h1_2 + (-2/3) * h1_3 + (1) * h1_4 + (-1/3) * h1_5 + (1/3) * h1_6
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
def t3_14 : Template := ⟨(3,3,0x66a58338c6cfcc4106f8444076270,0x142e657b7844cbe5),[(0,0,1,3),(0,0,2,6),(0,0,3,1),(0,2,1,1),(0,2,2,0),(0,2,3,4),(0,3,1,4),(0,6,2,5),(4,0,5,5),(4,1,6,6)]⟩
set_option maxHeartbeats 5000000 in
theorem t3_14_ok : t3_14.good := by
  intro X Y Z W left right
  let pr := fun i : Fin 3 => (LinearMap.proj i : Form 3)
  let g := ((Z 1 - Z 0) / 2) • pr 0 + ((Y 1 - Y 0) / 3) • pr 1 + (Z 4 - Z 0) • pr 2
  have h0_0 : Z 0+W 0=Z 1+W 3 := right (0,0,1,3) (by decide)
  have h0_1 : Z 0+W 0=Z 2+W 6 := right (0,0,2,6) (by decide)
  have h0_2 : Z 0+W 0=Z 3+W 1 := right (0,0,3,1) (by decide)
  have h0_3 : Z 0+W 2=Z 1+W 1 := right (0,2,1,1) (by decide)
  have h0_4 : Z 0+W 2=Z 2+W 0 := right (0,2,2,0) (by decide)
  have h0_5 : Z 0+W 2=Z 3+W 4 := right (0,2,3,4) (by decide)
  have h0_6 : Z 0+W 3=Z 1+W 4 := right (0,3,1,4) (by decide)
  have h0_7 : Z 0+W 6=Z 2+W 5 := right (0,6,2,5) (by decide)
  have h0_8 : Z 4+W 0=Z 5+W 5 := right (4,0,5,5) (by decide)
  have h0_9 : Z 4+W 1=Z 6+W 6 := right (4,1,6,6) (by decide)
  have h1_0 : X 0+Y 0=X 1+Y 3 := left (0,0,1,3) (by decide)
  have h1_1 : X 0+Y 0=X 2+Y 6 := left (0,0,2,6) (by decide)
  have h1_2 : X 0+Y 0=X 3+Y 1 := left (0,0,3,1) (by decide)
  have h1_3 : X 0+Y 2=X 1+Y 1 := left (0,2,1,1) (by decide)
  have h1_4 : X 0+Y 2=X 2+Y 0 := left (0,2,2,0) (by decide)
  have h1_5 : X 0+Y 2=X 3+Y 4 := left (0,2,3,4) (by decide)
  have h1_6 : X 0+Y 3=X 1+Y 4 := left (0,3,1,4) (by decide)
  have h1_7 : X 0+Y 6=X 2+Y 5 := left (0,6,2,5) (by decide)
  refine ⟨g,Z 0,Y 0,?_,?_⟩
  · intro i
    change Z i = g (centre ((chart t3_14.key).Z i : Vec 3)) + Z 0
    fin_cases i
    · change Z 0 = ((Z 1 - Z 0) / 2) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Z 0
      ring
    · change Z 1 = ((Z 1 - Z 0) / 2) * (↑(12:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Z 0
      ring
    · change Z 2 = ((Z 1 - Z 0) / 2) * (↑(9:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Z 0
      linear_combination (-1/2) * h0_0 + (-1/2) * h0_2 + (1/2) * h0_3 + (-1) * h0_4 + (1/2) * h0_5 + (-1/2) * h0_6
    · change Z 3 = ((Z 1 - Z 0) / 2) * (↑(13:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Z 0
      linear_combination (1/2) * h0_0 + (-1/2) * h0_2 + (1/2) * h0_3 + (-1/2) * h0_5 + (1/2) * h0_6
    · change Z 4 = ((Z 1 - Z 0) / 2) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(11:ℕ) - 10) + Z 0
      ring
    · change Z 5 = ((Z 1 - Z 0) / 2) * (↑(8:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(11:ℕ) - 10) + Z 0
      linear_combination (-1) * h0_0 + (1) * h0_1 + (-1) * h0_2 + (1) * h0_3 + (-2) * h0_4 + (1) * h0_5 + (-1) * h0_6 + (1) * h0_7 + (-1) * h0_8
    · change Z 6 = ((Z 1 - Z 0) / 2) * (↑(6:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(11:ℕ) - 10) + Z 0
      linear_combination (-1) * h0_0 + (1) * h0_1 + (-1) * h0_2 + (-1) * h0_4 + (1) * h0_5 + (-1) * h0_6 + (-1) * h0_9
  · intro i
    change Y i = g (centre ((chart t3_14.key).Y i : Vec 3)) + Y 0
    fin_cases i
    · change Y 0 = ((Z 1 - Z 0) / 2) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      ring
    · change Y 1 = ((Z 1 - Z 0) / 2) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(13:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      ring
    · change Y 2 = ((Z 1 - Z 0) / 2) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(11:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      linear_combination (-1/3) * h1_0 + (-1/3) * h1_2 + (2/3) * h1_3 + (1/3) * h1_5 + (-1/3) * h1_6
    · change Y 3 = ((Z 1 - Z 0) / 2) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(12:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      linear_combination (-2/3) * h1_0 + (1/3) * h1_2 + (1/3) * h1_3 + (-1/3) * h1_5 + (1/3) * h1_6
    · change Y 4 = ((Z 1 - Z 0) / 2) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(14:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      linear_combination (-1/3) * h1_0 + (2/3) * h1_2 + (2/3) * h1_3 + (-2/3) * h1_5 + (-1/3) * h1_6
    · change Y 5 = ((Z 1 - Z 0) / 2) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(8:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      linear_combination (2/3) * h1_0 + (-1) * h1_1 + (2/3) * h1_2 + (-4/3) * h1_3 + (2) * h1_4 + (-2/3) * h1_5 + (2/3) * h1_6 + (-1) * h1_7
    · change Y 6 = ((Z 1 - Z 0) / 2) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(9:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      linear_combination (1/3) * h1_0 + (-1) * h1_1 + (1/3) * h1_2 + (-2/3) * h1_3 + (1) * h1_4 + (-1/3) * h1_5 + (1/3) * h1_6
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
def t3_29 : Template := ⟨(3,3,0xec7172ef60b5cb85b67f001956ab2,0x1496dc7d5db91914),[(0,0,1,3),(0,0,2,6),(0,0,3,2),(0,1,1,4),(0,1,2,5),(0,1,3,3),(0,5,1,1),(0,5,2,3),(4,0,5,4),(4,0,6,6)]⟩
set_option maxHeartbeats 5000000 in
theorem t3_29_ok : t3_29.good := by
  intro X Y Z W left right
  let pr := fun i : Fin 3 => (LinearMap.proj i : Form 3)
  let g := ((Z 1 - Z 0) / 1) • pr 0 + ((Y 1 - Y 0) / 3) • pr 1 + (Z 4 - Z 0) • pr 2
  have h0_0 : Z 0+W 0=Z 1+W 3 := right (0,0,1,3) (by decide)
  have h0_1 : Z 0+W 0=Z 2+W 6 := right (0,0,2,6) (by decide)
  have h0_3 : Z 0+W 1=Z 1+W 4 := right (0,1,1,4) (by decide)
  have h0_4 : Z 0+W 1=Z 2+W 5 := right (0,1,2,5) (by decide)
  have h0_5 : Z 0+W 1=Z 3+W 3 := right (0,1,3,3) (by decide)
  have h0_6 : Z 0+W 5=Z 1+W 1 := right (0,5,1,1) (by decide)
  have h0_7 : Z 0+W 5=Z 2+W 3 := right (0,5,2,3) (by decide)
  have h0_8 : Z 4+W 0=Z 5+W 4 := right (4,0,5,4) (by decide)
  have h0_9 : Z 4+W 0=Z 6+W 6 := right (4,0,6,6) (by decide)
  have h1_0 : X 0+Y 0=X 1+Y 3 := left (0,0,1,3) (by decide)
  have h1_1 : X 0+Y 0=X 2+Y 6 := left (0,0,2,6) (by decide)
  have h1_2 : X 0+Y 0=X 3+Y 2 := left (0,0,3,2) (by decide)
  have h1_3 : X 0+Y 1=X 1+Y 4 := left (0,1,1,4) (by decide)
  have h1_4 : X 0+Y 1=X 2+Y 5 := left (0,1,2,5) (by decide)
  have h1_5 : X 0+Y 1=X 3+Y 3 := left (0,1,3,3) (by decide)
  have h1_6 : X 0+Y 5=X 1+Y 1 := left (0,5,1,1) (by decide)
  have h1_7 : X 0+Y 5=X 2+Y 3 := left (0,5,2,3) (by decide)
  refine ⟨g,Z 0,Y 0,?_,?_⟩
  · intro i
    change Z i = g (centre ((chart t3_29.key).Z i : Vec 3)) + Z 0
    fin_cases i
    · change Z 0 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Z 0
      ring
    · change Z 1 = ((Z 1 - Z 0) / 1) * (↑(11:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Z 0
      ring
    · change Z 2 = ((Z 1 - Z 0) / 1) * (↑(9:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Z 0
      linear_combination (-1) * h0_4 + (-1) * h0_6
    · change Z 3 = ((Z 1 - Z 0) / 1) * (↑(8:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Z 0
      linear_combination (-1) * h0_4 + (-1) * h0_5 + (-2) * h0_6 + (1) * h0_7
    · change Z 4 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(11:ℕ) - 10) + Z 0
      ring
    · change Z 5 = ((Z 1 - Z 0) / 1) * (↑(14:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(11:ℕ) - 10) + Z 0
      linear_combination (1) * h0_0 + (1) * h0_3 + (1) * h0_4 + (2) * h0_6 + (-1) * h0_7 + (-1) * h0_8
    · change Z 6 = ((Z 1 - Z 0) / 1) * (↑(9:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(11:ℕ) - 10) + Z 0
      linear_combination (1) * h0_1 + (-1) * h0_4 + (-1) * h0_6 + (-1) * h0_9
  · intro i
    change Y i = g (centre ((chart t3_29.key).Y i : Vec 3)) + Y 0
    fin_cases i
    · change Y 0 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      ring
    · change Y 1 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(13:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      ring
    · change Y 2 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(8:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      linear_combination (-2/3) * h1_0 + (-1) * h1_2 + (1/3) * h1_4 + (1) * h1_5 + (2/3) * h1_6 + (-1/3) * h1_7
    · change Y 3 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(11:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      linear_combination (-2/3) * h1_0 + (1/3) * h1_4 + (2/3) * h1_6 + (-1/3) * h1_7
    · change Y 4 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(14:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      linear_combination (1/3) * h1_0 + (-1) * h1_3 + (1/3) * h1_4 + (2/3) * h1_6 + (-1/3) * h1_7
    · change Y 5 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(12:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      linear_combination (-1/3) * h1_0 + (-1/3) * h1_4 + (1/3) * h1_6 + (1/3) * h1_7
    · change Y 6 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(9:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      linear_combination (-1/3) * h1_0 + (-1) * h1_1 + (2/3) * h1_4 + (1/3) * h1_6 + (1/3) * h1_7
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
def t3_30 : Template := ⟨(3,3,0xc2d36104a2d4fd09ab005cac10366,0x1f489ea8759c473b),[(0,0,1,3),(0,0,2,4),(0,0,3,2),(0,1,1,6),(0,1,2,5),(0,1,3,3),(0,4,1,0),(0,4,2,2),(4,0,5,2),(4,0,6,6)]⟩
set_option maxHeartbeats 5000000 in
theorem t3_30_ok : t3_30.good := by
  intro X Y Z W left right
  let pr := fun i : Fin 3 => (LinearMap.proj i : Form 3)
  let g := ((Z 1 - Z 0) / 1) • pr 0 + ((Y 1 - Y 0) / 3) • pr 1 + (Z 4 - Z 0) • pr 2
  have h0_0 : Z 0+W 0=Z 1+W 3 := right (0,0,1,3) (by decide)
  have h0_1 : Z 0+W 0=Z 2+W 4 := right (0,0,2,4) (by decide)
  have h0_2 : Z 0+W 0=Z 3+W 2 := right (0,0,3,2) (by decide)
  have h0_3 : Z 0+W 1=Z 1+W 6 := right (0,1,1,6) (by decide)
  have h0_5 : Z 0+W 1=Z 3+W 3 := right (0,1,3,3) (by decide)
  have h0_6 : Z 0+W 4=Z 1+W 0 := right (0,4,1,0) (by decide)
  have h0_7 : Z 0+W 4=Z 2+W 2 := right (0,4,2,2) (by decide)
  have h0_8 : Z 4+W 0=Z 5+W 2 := right (4,0,5,2) (by decide)
  have h0_9 : Z 4+W 0=Z 6+W 6 := right (4,0,6,6) (by decide)
  have h1_0 : X 0+Y 0=X 1+Y 3 := left (0,0,1,3) (by decide)
  have h1_1 : X 0+Y 0=X 2+Y 4 := left (0,0,2,4) (by decide)
  have h1_2 : X 0+Y 0=X 3+Y 2 := left (0,0,3,2) (by decide)
  have h1_3 : X 0+Y 1=X 1+Y 6 := left (0,1,1,6) (by decide)
  have h1_4 : X 0+Y 1=X 2+Y 5 := left (0,1,2,5) (by decide)
  have h1_5 : X 0+Y 1=X 3+Y 3 := left (0,1,3,3) (by decide)
  have h1_6 : X 0+Y 4=X 1+Y 0 := left (0,4,1,0) (by decide)
  have h1_7 : X 0+Y 4=X 2+Y 2 := left (0,4,2,2) (by decide)
  refine ⟨g,Z 0,Y 0,?_,?_⟩
  · intro i
    change Z i = g (centre ((chart t3_30.key).Z i : Vec 3)) + Z 0
    fin_cases i
    · change Z 0 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Z 0
      ring
    · change Z 1 = ((Z 1 - Z 0) / 1) * (↑(11:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Z 0
      ring
    · change Z 2 = ((Z 1 - Z 0) / 1) * (↑(9:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Z 0
      linear_combination (-1) * h0_1 + (-1) * h0_6
    · change Z 3 = ((Z 1 - Z 0) / 1) * (↑(8:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Z 0
      linear_combination (-1) * h0_1 + (-1) * h0_2 + (-2) * h0_6 + (1) * h0_7
    · change Z 4 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(11:ℕ) - 10) + Z 0
      ring
    · change Z 5 = ((Z 1 - Z 0) / 1) * (↑(8:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(11:ℕ) - 10) + Z 0
      linear_combination (-1) * h0_1 + (-2) * h0_6 + (1) * h0_7 + (-1) * h0_8
    · change Z 6 = ((Z 1 - Z 0) / 1) * (↑(14:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(11:ℕ) - 10) + Z 0
      linear_combination (1) * h0_0 + (1) * h0_1 + (1) * h0_2 + (1) * h0_3 + (-1) * h0_5 + (2) * h0_6 + (-1) * h0_7 + (-1) * h0_9
  · intro i
    change Y i = g (centre ((chart t3_30.key).Y i : Vec 3)) + Y 0
    fin_cases i
    · change Y 0 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      ring
    · change Y 1 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(13:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      ring
    · change Y 2 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(8:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      linear_combination (-2/3) * h1_0 + (1/3) * h1_1 + (-2/3) * h1_2 + (2/3) * h1_5 + (2/3) * h1_6 + (-1/3) * h1_7
    · change Y 3 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(11:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      linear_combination (-2/3) * h1_0 + (1/3) * h1_1 + (1/3) * h1_2 + (-1/3) * h1_5 + (2/3) * h1_6 + (-1/3) * h1_7
    · change Y 4 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(9:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      linear_combination (-1/3) * h1_0 + (-1/3) * h1_1 + (-1/3) * h1_2 + (1/3) * h1_5 + (1/3) * h1_6 + (1/3) * h1_7
    · change Y 5 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(12:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      linear_combination (-1/3) * h1_0 + (2/3) * h1_1 + (-1/3) * h1_2 + (-1) * h1_4 + (1/3) * h1_5 + (1/3) * h1_6 + (1/3) * h1_7
    · change Y 6 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(14:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      linear_combination (1/3) * h1_0 + (1/3) * h1_1 + (1/3) * h1_2 + (-1) * h1_3 + (-1/3) * h1_5 + (2/3) * h1_6 + (-1/3) * h1_7
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
def t3_31 : Template := ⟨(3,3,0x17901975729dc76cc5676c816100e4,0x1b334b3633b36e24),[(0,0,1,3),(0,0,2,4),(0,0,3,2),(0,1,1,5),(0,1,2,6),(0,1,3,3),(0,4,1,0),(0,4,2,2),(4,0,5,5),(4,1,6,6)]⟩
set_option maxHeartbeats 5000000 in
theorem t3_31_ok : t3_31.good := by
  intro X Y Z W left right
  let pr := fun i : Fin 3 => (LinearMap.proj i : Form 3)
  let g := ((Z 1 - Z 0) / 1) • pr 0 + ((Y 1 - Y 0) / 3) • pr 1 + (Z 4 - Z 0) • pr 2
  have h0_0 : Z 0+W 0=Z 1+W 3 := right (0,0,1,3) (by decide)
  have h0_1 : Z 0+W 0=Z 2+W 4 := right (0,0,2,4) (by decide)
  have h0_2 : Z 0+W 0=Z 3+W 2 := right (0,0,3,2) (by decide)
  have h0_3 : Z 0+W 1=Z 1+W 5 := right (0,1,1,5) (by decide)
  have h0_4 : Z 0+W 1=Z 2+W 6 := right (0,1,2,6) (by decide)
  have h0_5 : Z 0+W 1=Z 3+W 3 := right (0,1,3,3) (by decide)
  have h0_6 : Z 0+W 4=Z 1+W 0 := right (0,4,1,0) (by decide)
  have h0_7 : Z 0+W 4=Z 2+W 2 := right (0,4,2,2) (by decide)
  have h0_8 : Z 4+W 0=Z 5+W 5 := right (4,0,5,5) (by decide)
  have h0_9 : Z 4+W 1=Z 6+W 6 := right (4,1,6,6) (by decide)
  have h1_0 : X 0+Y 0=X 1+Y 3 := left (0,0,1,3) (by decide)
  have h1_1 : X 0+Y 0=X 2+Y 4 := left (0,0,2,4) (by decide)
  have h1_2 : X 0+Y 0=X 3+Y 2 := left (0,0,3,2) (by decide)
  have h1_3 : X 0+Y 1=X 1+Y 5 := left (0,1,1,5) (by decide)
  have h1_4 : X 0+Y 1=X 2+Y 6 := left (0,1,2,6) (by decide)
  have h1_5 : X 0+Y 1=X 3+Y 3 := left (0,1,3,3) (by decide)
  have h1_6 : X 0+Y 4=X 1+Y 0 := left (0,4,1,0) (by decide)
  have h1_7 : X 0+Y 4=X 2+Y 2 := left (0,4,2,2) (by decide)
  refine ⟨g,Z 0,Y 0,?_,?_⟩
  · intro i
    change Z i = g (centre ((chart t3_31.key).Z i : Vec 3)) + Z 0
    fin_cases i
    · change Z 0 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Z 0
      ring
    · change Z 1 = ((Z 1 - Z 0) / 1) * (↑(11:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Z 0
      ring
    · change Z 2 = ((Z 1 - Z 0) / 1) * (↑(9:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Z 0
      linear_combination (-1) * h0_1 + (-1) * h0_6
    · change Z 3 = ((Z 1 - Z 0) / 1) * (↑(8:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Z 0
      linear_combination (-1) * h0_1 + (-1) * h0_2 + (-2) * h0_6 + (1) * h0_7
    · change Z 4 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(11:ℕ) - 10) + Z 0
      ring
    · change Z 5 = ((Z 1 - Z 0) / 1) * (↑(14:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(11:ℕ) - 10) + Z 0
      linear_combination (1) * h0_0 + (1) * h0_1 + (1) * h0_2 + (1) * h0_3 + (-1) * h0_5 + (2) * h0_6 + (-1) * h0_7 + (-1) * h0_8
    · change Z 6 = ((Z 1 - Z 0) / 1) * (↑(9:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(11:ℕ) - 10) + Z 0
      linear_combination (-1) * h0_1 + (1) * h0_4 + (-1) * h0_6 + (-1) * h0_9
  · intro i
    change Y i = g (centre ((chart t3_31.key).Y i : Vec 3)) + Y 0
    fin_cases i
    · change Y 0 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      ring
    · change Y 1 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(13:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      ring
    · change Y 2 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(8:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      linear_combination (-2/3) * h1_0 + (1/3) * h1_1 + (-2/3) * h1_2 + (2/3) * h1_5 + (2/3) * h1_6 + (-1/3) * h1_7
    · change Y 3 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(11:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      linear_combination (-2/3) * h1_0 + (1/3) * h1_1 + (1/3) * h1_2 + (-1/3) * h1_5 + (2/3) * h1_6 + (-1/3) * h1_7
    · change Y 4 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(9:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      linear_combination (-1/3) * h1_0 + (-1/3) * h1_1 + (-1/3) * h1_2 + (1/3) * h1_5 + (1/3) * h1_6 + (1/3) * h1_7
    · change Y 5 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(14:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      linear_combination (1/3) * h1_0 + (1/3) * h1_1 + (1/3) * h1_2 + (-1) * h1_3 + (-1/3) * h1_5 + (2/3) * h1_6 + (-1/3) * h1_7
    · change Y 6 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(12:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      linear_combination (-1/3) * h1_0 + (2/3) * h1_1 + (-1/3) * h1_2 + (-1) * h1_4 + (1/3) * h1_5 + (1/3) * h1_6 + (1/3) * h1_7
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
def t3_32 : Template := ⟨(3,3,0xf2796b992772de2de0571a59f6b3e,0x1b334b364c87e922),[(0,0,1,3),(0,0,2,4),(0,0,3,2),(0,1,1,5),(0,1,2,6),(0,1,3,3),(0,4,1,0),(0,4,2,2),(4,1,5,5),(4,2,6,6)]⟩
set_option maxHeartbeats 5000000 in
theorem t3_32_ok : t3_32.good := by
  intro X Y Z W left right
  let pr := fun i : Fin 3 => (LinearMap.proj i : Form 3)
  let g := ((Z 1 - Z 0) / 1) • pr 0 + ((Y 1 - Y 0) / 3) • pr 1 + (Z 4 - Z 0) • pr 2
  have h0_0 : Z 0+W 0=Z 1+W 3 := right (0,0,1,3) (by decide)
  have h0_1 : Z 0+W 0=Z 2+W 4 := right (0,0,2,4) (by decide)
  have h0_2 : Z 0+W 0=Z 3+W 2 := right (0,0,3,2) (by decide)
  have h0_3 : Z 0+W 1=Z 1+W 5 := right (0,1,1,5) (by decide)
  have h0_4 : Z 0+W 1=Z 2+W 6 := right (0,1,2,6) (by decide)
  have h0_5 : Z 0+W 1=Z 3+W 3 := right (0,1,3,3) (by decide)
  have h0_6 : Z 0+W 4=Z 1+W 0 := right (0,4,1,0) (by decide)
  have h0_7 : Z 0+W 4=Z 2+W 2 := right (0,4,2,2) (by decide)
  have h0_8 : Z 4+W 1=Z 5+W 5 := right (4,1,5,5) (by decide)
  have h0_9 : Z 4+W 2=Z 6+W 6 := right (4,2,6,6) (by decide)
  have h1_0 : X 0+Y 0=X 1+Y 3 := left (0,0,1,3) (by decide)
  have h1_1 : X 0+Y 0=X 2+Y 4 := left (0,0,2,4) (by decide)
  have h1_2 : X 0+Y 0=X 3+Y 2 := left (0,0,3,2) (by decide)
  have h1_3 : X 0+Y 1=X 1+Y 5 := left (0,1,1,5) (by decide)
  have h1_4 : X 0+Y 1=X 2+Y 6 := left (0,1,2,6) (by decide)
  have h1_5 : X 0+Y 1=X 3+Y 3 := left (0,1,3,3) (by decide)
  have h1_6 : X 0+Y 4=X 1+Y 0 := left (0,4,1,0) (by decide)
  have h1_7 : X 0+Y 4=X 2+Y 2 := left (0,4,2,2) (by decide)
  refine ⟨g,Z 0,Y 0,?_,?_⟩
  · intro i
    change Z i = g (centre ((chart t3_32.key).Z i : Vec 3)) + Z 0
    fin_cases i
    · change Z 0 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Z 0
      ring
    · change Z 1 = ((Z 1 - Z 0) / 1) * (↑(11:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Z 0
      ring
    · change Z 2 = ((Z 1 - Z 0) / 1) * (↑(9:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Z 0
      linear_combination (-1) * h0_1 + (-1) * h0_6
    · change Z 3 = ((Z 1 - Z 0) / 1) * (↑(8:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Z 0
      linear_combination (-1) * h0_1 + (-1) * h0_2 + (-2) * h0_6 + (1) * h0_7
    · change Z 4 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(11:ℕ) - 10) + Z 0
      ring
    · change Z 5 = ((Z 1 - Z 0) / 1) * (↑(11:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(11:ℕ) - 10) + Z 0
      linear_combination (1) * h0_3 + (-1) * h0_8
    · change Z 6 = ((Z 1 - Z 0) / 1) * (↑(14:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(11:ℕ) - 10) + Z 0
      linear_combination (1) * h0_0 + (1) * h0_1 + (1) * h0_2 + (1) * h0_4 + (-1) * h0_5 + (3) * h0_6 + (-2) * h0_7 + (-1) * h0_9
  · intro i
    change Y i = g (centre ((chart t3_32.key).Y i : Vec 3)) + Y 0
    fin_cases i
    · change Y 0 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      ring
    · change Y 1 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(13:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      ring
    · change Y 2 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(8:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      linear_combination (-2/3) * h1_0 + (1/3) * h1_1 + (-2/3) * h1_2 + (2/3) * h1_5 + (2/3) * h1_6 + (-1/3) * h1_7
    · change Y 3 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(11:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      linear_combination (-2/3) * h1_0 + (1/3) * h1_1 + (1/3) * h1_2 + (-1/3) * h1_5 + (2/3) * h1_6 + (-1/3) * h1_7
    · change Y 4 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(9:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      linear_combination (-1/3) * h1_0 + (-1/3) * h1_1 + (-1/3) * h1_2 + (1/3) * h1_5 + (1/3) * h1_6 + (1/3) * h1_7
    · change Y 5 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(14:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      linear_combination (1/3) * h1_0 + (1/3) * h1_1 + (1/3) * h1_2 + (-1) * h1_3 + (-1/3) * h1_5 + (2/3) * h1_6 + (-1/3) * h1_7
    · change Y 6 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(12:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      linear_combination (-1/3) * h1_0 + (2/3) * h1_1 + (-1/3) * h1_2 + (-1) * h1_4 + (1/3) * h1_5 + (1/3) * h1_6 + (1/3) * h1_7
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
def t3_33 : Template := ⟨(3,3,0xec717429ff5580ce20a0559fab9dc,0x142e5708df845530),[(0,0,1,3),(0,0,2,6),(0,0,3,2),(0,1,1,4),(0,1,2,2),(0,2,1,1),(0,2,2,3),(0,6,2,5),(4,0,6,6),(4,2,5,5)]⟩
set_option maxHeartbeats 5000000 in
theorem t3_33_ok : t3_33.good := by
  intro X Y Z W left right
  let pr := fun i : Fin 3 => (LinearMap.proj i : Form 3)
  let g := ((Z 1 - Z 0) / 1) • pr 0 + ((Y 1 - Y 0) / 3) • pr 1 + (Z 4 - Z 0) • pr 2
  have h0_0 : Z 0+W 0=Z 1+W 3 := right (0,0,1,3) (by decide)
  have h0_1 : Z 0+W 0=Z 2+W 6 := right (0,0,2,6) (by decide)
  have h0_2 : Z 0+W 0=Z 3+W 2 := right (0,0,3,2) (by decide)
  have h0_4 : Z 0+W 1=Z 2+W 2 := right (0,1,2,2) (by decide)
  have h0_5 : Z 0+W 2=Z 1+W 1 := right (0,2,1,1) (by decide)
  have h0_6 : Z 0+W 2=Z 2+W 3 := right (0,2,2,3) (by decide)
  have h0_7 : Z 0+W 6=Z 2+W 5 := right (0,6,2,5) (by decide)
  have h0_8 : Z 4+W 0=Z 6+W 6 := right (4,0,6,6) (by decide)
  have h0_9 : Z 4+W 2=Z 5+W 5 := right (4,2,5,5) (by decide)
  have h1_0 : X 0+Y 0=X 1+Y 3 := left (0,0,1,3) (by decide)
  have h1_1 : X 0+Y 0=X 2+Y 6 := left (0,0,2,6) (by decide)
  have h1_3 : X 0+Y 1=X 1+Y 4 := left (0,1,1,4) (by decide)
  have h1_4 : X 0+Y 1=X 2+Y 2 := left (0,1,2,2) (by decide)
  have h1_5 : X 0+Y 2=X 1+Y 1 := left (0,2,1,1) (by decide)
  have h1_6 : X 0+Y 2=X 2+Y 3 := left (0,2,2,3) (by decide)
  have h1_7 : X 0+Y 6=X 2+Y 5 := left (0,6,2,5) (by decide)
  refine ⟨g,Z 0,Y 0,?_,?_⟩
  · intro i
    change Z i = g (centre ((chart t3_33.key).Z i : Vec 3)) + Z 0
    fin_cases i
    · change Z 0 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Z 0
      ring
    · change Z 1 = ((Z 1 - Z 0) / 1) * (↑(11:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Z 0
      ring
    · change Z 2 = ((Z 1 - Z 0) / 1) * (↑(9:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Z 0
      linear_combination (-1) * h0_4 + (-1) * h0_5
    · change Z 3 = ((Z 1 - Z 0) / 1) * (↑(12:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Z 0
      linear_combination (1) * h0_0 + (-1) * h0_2 + (1) * h0_4 + (1) * h0_5 + (-1) * h0_6
    · change Z 4 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(11:ℕ) - 10) + Z 0
      ring
    · change Z 5 = ((Z 1 - Z 0) / 1) * (↑(6:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(11:ℕ) - 10) + Z 0
      linear_combination (-1) * h0_0 + (1) * h0_1 + (-3) * h0_4 + (-3) * h0_5 + (1) * h0_6 + (1) * h0_7 + (-1) * h0_9
    · change Z 6 = ((Z 1 - Z 0) / 1) * (↑(9:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(11:ℕ) - 10) + Z 0
      linear_combination (1) * h0_1 + (-1) * h0_4 + (-1) * h0_5 + (-1) * h0_8
  · intro i
    change Y i = g (centre ((chart t3_33.key).Y i : Vec 3)) + Y 0
    fin_cases i
    · change Y 0 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      ring
    · change Y 1 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(13:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      ring
    · change Y 2 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(12:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      linear_combination (-1/3) * h1_0 + (-1/3) * h1_4 + (1/3) * h1_5 + (1/3) * h1_6
    · change Y 3 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(11:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      linear_combination (-2/3) * h1_0 + (1/3) * h1_4 + (2/3) * h1_5 + (-1/3) * h1_6
    · change Y 4 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(14:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      linear_combination (1/3) * h1_0 + (-1) * h1_3 + (1/3) * h1_4 + (2/3) * h1_5 + (-1/3) * h1_6
    · change Y 5 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(8:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      linear_combination (-2/3) * h1_0 + (-1) * h1_1 + (4/3) * h1_4 + (2/3) * h1_5 + (2/3) * h1_6 + (-1) * h1_7
    · change Y 6 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(9:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      linear_combination (-1/3) * h1_0 + (-1) * h1_1 + (2/3) * h1_4 + (1/3) * h1_5 + (1/3) * h1_6
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
def t3_34 : Template := ⟨(3,3,0x65e93f0de3d26995fa7ef6301ba58,0x142e5708d0aae87f),[(0,0,1,3),(0,0,2,6),(0,0,3,2),(0,1,1,4),(0,1,2,2),(0,2,1,1),(0,2,2,3),(0,6,2,5),(4,0,5,5),(4,1,6,6)]⟩
set_option maxHeartbeats 5000000 in
theorem t3_34_ok : t3_34.good := by
  intro X Y Z W left right
  let pr := fun i : Fin 3 => (LinearMap.proj i : Form 3)
  let g := ((Z 1 - Z 0) / 1) • pr 0 + ((Y 1 - Y 0) / 3) • pr 1 + (Z 4 - Z 0) • pr 2
  have h0_0 : Z 0+W 0=Z 1+W 3 := right (0,0,1,3) (by decide)
  have h0_1 : Z 0+W 0=Z 2+W 6 := right (0,0,2,6) (by decide)
  have h0_2 : Z 0+W 0=Z 3+W 2 := right (0,0,3,2) (by decide)
  have h0_4 : Z 0+W 1=Z 2+W 2 := right (0,1,2,2) (by decide)
  have h0_5 : Z 0+W 2=Z 1+W 1 := right (0,2,1,1) (by decide)
  have h0_6 : Z 0+W 2=Z 2+W 3 := right (0,2,2,3) (by decide)
  have h0_7 : Z 0+W 6=Z 2+W 5 := right (0,6,2,5) (by decide)
  have h0_8 : Z 4+W 0=Z 5+W 5 := right (4,0,5,5) (by decide)
  have h0_9 : Z 4+W 1=Z 6+W 6 := right (4,1,6,6) (by decide)
  have h1_0 : X 0+Y 0=X 1+Y 3 := left (0,0,1,3) (by decide)
  have h1_1 : X 0+Y 0=X 2+Y 6 := left (0,0,2,6) (by decide)
  have h1_3 : X 0+Y 1=X 1+Y 4 := left (0,1,1,4) (by decide)
  have h1_4 : X 0+Y 1=X 2+Y 2 := left (0,1,2,2) (by decide)
  have h1_5 : X 0+Y 2=X 1+Y 1 := left (0,2,1,1) (by decide)
  have h1_6 : X 0+Y 2=X 2+Y 3 := left (0,2,2,3) (by decide)
  have h1_7 : X 0+Y 6=X 2+Y 5 := left (0,6,2,5) (by decide)
  refine ⟨g,Z 0,Y 0,?_,?_⟩
  · intro i
    change Z i = g (centre ((chart t3_34.key).Z i : Vec 3)) + Z 0
    fin_cases i
    · change Z 0 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Z 0
      ring
    · change Z 1 = ((Z 1 - Z 0) / 1) * (↑(11:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Z 0
      ring
    · change Z 2 = ((Z 1 - Z 0) / 1) * (↑(9:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Z 0
      linear_combination (-1) * h0_4 + (-1) * h0_5
    · change Z 3 = ((Z 1 - Z 0) / 1) * (↑(12:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Z 0
      linear_combination (1) * h0_0 + (-1) * h0_2 + (1) * h0_4 + (1) * h0_5 + (-1) * h0_6
    · change Z 4 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(11:ℕ) - 10) + Z 0
      ring
    · change Z 5 = ((Z 1 - Z 0) / 1) * (↑(8:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(11:ℕ) - 10) + Z 0
      linear_combination (1) * h0_1 + (-2) * h0_4 + (-2) * h0_5 + (1) * h0_7 + (-1) * h0_8
    · change Z 6 = ((Z 1 - Z 0) / 1) * (↑(6:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(11:ℕ) - 10) + Z 0
      linear_combination (-1) * h0_0 + (1) * h0_1 + (-2) * h0_4 + (-3) * h0_5 + (1) * h0_6 + (-1) * h0_9
  · intro i
    change Y i = g (centre ((chart t3_34.key).Y i : Vec 3)) + Y 0
    fin_cases i
    · change Y 0 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(10:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      ring
    · change Y 1 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(13:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      ring
    · change Y 2 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(12:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      linear_combination (-1/3) * h1_0 + (-1/3) * h1_4 + (1/3) * h1_5 + (1/3) * h1_6
    · change Y 3 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(11:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      linear_combination (-2/3) * h1_0 + (1/3) * h1_4 + (2/3) * h1_5 + (-1/3) * h1_6
    · change Y 4 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(14:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      linear_combination (1/3) * h1_0 + (-1) * h1_3 + (1/3) * h1_4 + (2/3) * h1_5 + (-1/3) * h1_6
    · change Y 5 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(8:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      linear_combination (-2/3) * h1_0 + (-1) * h1_1 + (4/3) * h1_4 + (2/3) * h1_5 + (2/3) * h1_6 + (-1) * h1_7
    · change Y 6 = ((Z 1 - Z 0) / 1) * (↑(10:ℕ) - 10) + ((Y 1 - Y 0) / 3) * (↑(9:ℕ) - 10) + (Z 4 - Z 0) * (↑(10:ℕ) - 10) + Y 0
      linear_combination (-1/3) * h1_0 + (-1) * h1_1 + (2/3) * h1_4 + (1/3) * h1_5 + (1/3) * h1_6
def rules : List {s : Template // s.good} := [
  ⟨t3_20,t3_20_ok⟩,
  ⟨t3_21,t3_21_ok⟩,
  ⟨t3_22,t3_22_ok⟩,
  ⟨t3_26,t3_26_ok⟩,
  ⟨t3_8,t3_8_ok⟩,
  ⟨t3_28,t3_28_ok⟩,
  ⟨t3_23,t3_23_ok⟩,
  ⟨t3_27,t3_27_ok⟩,
  ⟨t3_54,t3_54_ok⟩,
  ⟨t3_55,t3_55_ok⟩,
  ⟨t3_53,t3_53_ok⟩,
  ⟨t3_56,t3_56_ok⟩,
  ⟨t3_0,t3_0_ok⟩,
  ⟨t3_7,t3_7_ok⟩,
  ⟨t3_9,t3_9_ok⟩,
  ⟨t3_10,t3_10_ok⟩,
  ⟨t3_11,t3_11_ok⟩,
  ⟨t3_12,t3_12_ok⟩,
  ⟨t3_13,t3_13_ok⟩,
  ⟨t3_14,t3_14_ok⟩,
  ⟨t3_29,t3_29_ok⟩,
  ⟨t3_30,t3_30_ok⟩,
  ⟨t3_31,t3_31_ok⟩,
  ⟨t3_32,t3_32_ok⟩,
  ⟨t3_33,t3_33_ok⟩,
  ⟨t3_34,t3_34_ok⟩]
theorem decode : (rules.map fun s => s.val.key) = Atlas3.catalog := by rfl

end J.Cut.Orbit
end

section
/- Ordered addition decks. Rows and symbols are independently sorted within
each block, while the columns have one common increasing order. -/
namespace J.Cut.Ordered
open Finset Function Projection
open scoped Classical

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
structure Deck (n : ℕ) (P S : Fam) (R C U : Seq) : Prop where
  hn : n ≤ 7
  stable : ∀ h i, (S h i).val < n ↔ i.val < n
  law : ∀ h i, R i + C (P h i) = U (S h i)
  row : ∀ i j : I, (i.val < n ↔ j.val < n) → i < j → R i < R j
  col : StrictMono C
  sym : ∀ i j : I, (i.val < n ↔ j.val < n) → i ≤ j → U i ≤ U j
  ri : Injective R
  count : 6 ≤ (univ.image U).card
  distinct : Injective P
  move : ∀ i, ∃ h k, P h i ≠ P k i
  rectangle : ∀ a b c d, a ≠ b →
    (∀ i, (P a i = P b i ∧ P c i = P d i) ∨ (P a i = P c i ∧ P b i = P d i)) → a = c

variable {n : ℕ} {P S : Fam} {R C U : Seq}

namespace Deck

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
def pos (a : Deck n P S R C U) (i : Fin n) : I := ⟨i.val,lt_of_lt_of_le i.isLt a.hn⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem pos_inj (a : Deck n P S R C U) : Injective a.pos :=
  fun i j e => Fin.ext (show (a.pos i).val = (a.pos j).val from congrArg Fin.val e)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
def p (a : Deck n P S R C U) (h : H) (i : Fin n) : I := P h (a.pos i)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem p_inj (a : Deck n P S R C U) (h : H) : Injective (a.p h) :=
  (P h).injective.comp a.pos_inj

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
noncomputable def s (a : Deck n P S R C U) (h : H) : Equiv.Perm (Fin n) :=
  let f := fun i : Fin n => (⟨(S h (a.pos i)).val,(a.stable h _).mpr i.isLt⟩ : Fin n)
  Equiv.ofBijective f (Finite.injective_iff_bijective.mp fun i j e =>
    a.pos_inj ((S h).injective (Fin.ext (show (f i).val = (f j).val from congrArg Fin.val e))))

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem pos_s (a : Deck n P S R C U) (h : H) (i : Fin n) :
    a.pos (a.s h i) = S h (a.pos i) := rfl

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem sum (a : Deck n P S R C U) (h : H) :
    (∑ i, C (a.p h i)) = (∑ i : Fin n, (U (a.pos i) - R (a.pos i))) := by
  have law (i : Fin n) : C (a.p h i) = U (a.pos (a.s h i)) - R (a.pos i) := by
    rw [a.pos_s,← a.law]
    simp [p]
  simp_rw [law]
  rw [sum_sub_distrib,sum_sub_distrib]
  exact congrArg (fun b => b - ∑ i, R (a.pos i)) (Equiv.sum_comp (a.s h) (fun i => U (a.pos i)))

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem incomparable (a : Deck n P S R C U) (h k : H) (f : Equiv.Perm (Fin n))
    (le : ∀ i, a.p h i ≤ a.p k (f i)) : ∀ i, a.p h i = a.p k (f i) := by
  intro i
  by_contra ne
  have bad : (∑ j, C (a.p h j)) < ∑ j, C (a.p k (f j)) :=
    sum_lt_sum (fun j _ => a.col.monotone (le j))
      ⟨i,mem_univ _,a.col (lt_of_le_of_ne (le i) ne)⟩
  have e := Equiv.sum_comp f (fun j => C (a.p k j))
  change (∑ j, C (a.p k (f j))) = ∑ j, C (a.p k j) at e
  rw [e,a.sum,a.sum] at bad
  exact lt_irrefl _ bad

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem compat (a : Deck n P S R C U) (h k : H) (i j : Fin n)
    (r : i ≤ j) (c : a.p h i ≤ a.p k j) (ne : i ≠ j ∨ a.p h i ≠ a.p k j) :
    a.s h i < a.s k j := by
  have ord : (a.pos i).val < n ↔ (a.pos j).val < n := iff_of_true i.isLt j.isLt
  have lt : R (a.pos i) + C (a.p h i) < R (a.pos j) + C (a.p k j) := by
    rcases ne with e | e
    · exact add_lt_add_of_lt_of_le (a.row _ _ ord (show a.pos i < a.pos j from
        lt_of_le_of_ne (show a.pos i ≤ a.pos j from r) (a.pos_inj.ne e))) (a.col.monotone c)
    · have le : R (a.pos i) ≤ R (a.pos j) := by
        rcases r.eq_or_lt with e' | l
        · rw [e']
        exact (a.row _ _ ord l).le
      exact add_lt_add_of_le_of_lt le (a.col (lt_of_le_of_ne c e))
  simp only [p,a.law] at lt
  exact lt_of_not_ge fun e => not_le_of_gt lt
    (a.sym _ _ (iff_of_true ((a.stable k _).mpr j.isLt) ((a.stable h _).mpr i.isLt)) e)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem equal_cell (a : Deck n P S R C U) (h k : H) (i : Fin n)
    (same : a.p h i = a.p k i) : U (a.pos (a.s h i)) = U (a.pos (a.s k i)) := by
  rw [a.pos_s,a.pos_s,← a.law,← a.law]
  exact congrArg (fun z => R (a.pos i) + C z) same

end Deck

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
def tail (n : ℕ) : Finset I := univ.filter (fun i => n ≤ i.val)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem sorted_block (n : ℕ) (T : Finset I) (X : Seq) (card : T.card = (tail n).card) :
    ∃ e : Equiv.Perm I, (∀ i, e i ∈ T ↔ n ≤ i.val) ∧
      ∀ i j : I, (i.val < n ↔ j.val < n) → i ≤ j → X (e i) ≤ X (e j) := by
  let flag := fun i : I => if i ∈ T then (1 : ℕ) else 0
  let f := fun i : I => toLex (flag i,X i)
  let e := Tuple.sort f
  have ord (i j : I) (le : i ≤ j) :
      flag (e i) < flag (e j) ∨ flag (e i) = flag (e j) ∧ X (e i) ≤ X (e j) :=
    Prod.Lex.toLex_le_toLex.mp (Tuple.monotone_sort f le)
  have same : (tail n).image e = T := by
    have eq : ((tail n).image e).card = T.card := by rw [card_image_of_injective _ e.injective,card]
    by_contra ne
    have a : ¬(tail n).image e ⊆ T := fun h => ne (eq_of_subset_of_card_le h eq.ge)
    have b : ¬T ⊆ (tail n).image e := fun h => ne (eq_of_subset_of_card_le h eq.le).symm
    obtain ⟨x,hx,nx⟩ := not_subset.mp a
    obtain ⟨y,hy,ny⟩ := not_subset.mp b
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,rfl⟩ := e.surjective y
    have nj : j ∉ tail n := fun h => ny (mem_image_of_mem e h)
    simp only [tail,mem_filter,mem_univ,true_and,not_le] at hi nj
    have z := ord j i (Fin.le_def.mpr (nj.le.trans hi))
    simp [flag,hy,nx] at z
  have mem (i : I) : e i ∈ T ↔ n ≤ i.val := by
    rw [← same]
    constructor
    · intro h
      obtain ⟨j,hj,eq⟩ := mem_image.mp h
      rw [← e.injective eq]
      exact (mem_filter.mp hj).2
    exact fun h => mem_image_of_mem e (mem_filter.mpr ⟨mem_univ _,h⟩)
  refine ⟨e,mem,fun i j h le => ?_⟩
  have z : flag (e i) = flag (e j) := by
    have eq : n ≤ i.val ↔ n ≤ j.val := by omega
    simp only [flag,mem,eq]
  exact ((ord i j le).resolve_left (not_lt_of_ge z.ge)).2

end J.Cut.Ordered

namespace J.Cut.Ordered
open Finset Function Projection Orbit
open scoped Classical

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
def rename (P : Fam) (r c : Equiv.Perm I) : Fam :=
  fun h => (r.trans (P h)).trans c.symm

variable {q n : ℕ} {T : Finset I} {P S : Fam} {A B : Seq}

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem normalize (hn : n ≤ 7) (size : (tail n).card = q)
    (a : Source q T P S A B) :
    ∃ r c t : Equiv.Perm I,
      (∀ i, r i ∈ T ↔ n ≤ i.val) ∧
      Deck n (rename P r c) (rename S r t) (A ∘ r) (B ∘ c) (fun i => A (t i) + B (t i)) := by
  obtain ⟨r,hr,ir⟩ := sorted_block n T A (a.size.trans size.symm)
  obtain ⟨t,ht,it⟩ := sorted_block n T (fun i => A i + B i) (a.size.trans size.symm)
  let c := Tuple.sort B
  have ic : StrictMono (B ∘ c) := fun i j l =>
    lt_of_le_of_ne (Tuple.monotone_sort B l.le) ((a.bi.comp c.injective).ne l.ne)
  refine ⟨r,c,t,hr,hn,?_,?_,?_,ic,it,a.ai.comp r.injective,?_,?_,?_,?_⟩
  · intro h i
    have z := ht (t.symm (S h (r i)))
    rw [Equiv.apply_symm_apply,a.cut,hr] at z
    change (t.symm (S h (r i))).val < n ↔ i.val < n
    omega
  · intro h i
    change A (r i) + B (c (c.symm (P h (r i)))) =
      A (t (t.symm (S h (r i)))) + B (t (t.symm (S h (r i))))
    rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply,a.law]
  · intro i j b l
    exact lt_of_le_of_ne (ir i j b l.le) ((a.ai.comp r.injective).ne l.ne)
  · have eq : (univ.image fun i => A (t i) + B (t i)) = univ.image fun i => A i + B i := by
      ext x
      simp only [mem_image,mem_univ,true_and]
      constructor
      · rintro ⟨i,rfl⟩
        exact ⟨t i,rfl⟩
      · rintro ⟨i,rfl⟩
        exact ⟨t.symm i,by rw [Equiv.apply_symm_apply]⟩
    rw [eq]
    exact a.count
  · intro h k e
    apply a.distinct
    apply Equiv.ext
    intro i
    obtain ⟨j,rfl⟩ := r.surjective i
    exact c.symm.injective (congrArg (fun g : Equiv.Perm I => g j) e)
  · intro i
    obtain ⟨h,ne⟩ := a.move (r i)
    refine ⟨h,0,c.symm.injective.ne ?_⟩
    rw [a.p0]
    exact ne
  intro h k u v hk z
  apply no_rectangle P a.ind h k u v hk
  intro i
  obtain ⟨j,rfl⟩ := r.surjective i
  rcases z j with ⟨x,y⟩ | ⟨x,y⟩
  · exact .inl ⟨c.symm.injective x,c.symm.injective y⟩
  · exact .inr ⟨c.symm.injective x,c.symm.injective y⟩

/- Only explicitly required template ties need to be witnessed. -/
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
def Realises (L : List {s : Template // s.good}) (P : Fam) (R C : Seq) : Prop :=
  ∃ s ∈ L, ∃ (m : Equiv.Perm H) (r c : Equiv.Perm I),
    (∀ h i, P (m h) (r i) = c ((chart s.val.key).P h i)) ∧
    ∀ e ∈ s.val.ties, rel (R ∘ r) (C ∘ c) e

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem lift {L : List {s : Template // s.good}} {r c : Equiv.Perm I}
    (a : Realises L (rename P r c) (A ∘ r) (B ∘ c)) :
    ∃ p ∈ L.map (fun s => s.val.key), Captures p P A B := by
  obtain ⟨s,hs,m,x,y,matchers,ties⟩ := a
  refine ⟨s.val.key,List.mem_map.mpr ⟨s,hs,rfl⟩,m,x.trans r,y.trans c,?_,?_⟩
  · intro h i
    apply c.symm.injective
    rw [Equiv.trans_apply,Equiv.trans_apply,Equiv.symm_apply_apply]
    exact matchers h i
  intro X Y Z W left right
  apply s.property (X ∘ x.trans r) (Y ∘ y.trans c) (Z ∘ x.trans r) (W ∘ y.trans c)
  · exact fun e he => left _ _ _ _ (ties e he)
  · exact fun e he => right _ _ _ _ (ties e he)

end J.Cut.Ordered
namespace J.Cut.Ordered
open Finset Function Projection Orbit
open scoped Classical

variable {n : ℕ} {P S : Fam} {R C U : Seq}

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem Deck.noTwo (a : Deck n P S R C U) {i j k l : I} (ne : i ≠ j)
    (ki : k ≠ i) (kj : k ≠ j) (li : l ≠ i) (lj : l ≠ j)
    (x : U i = U k) (y : U j = U l) : False := by
  let T := (univ.erase i).erase j
  have sub : univ.image U ⊆ T.image U := by
    intro z hz
    obtain ⟨q,_,rfl⟩ := mem_image.mp hz
    by_cases b : q = i
    · subst q
      exact mem_image.mpr ⟨k,by simp [T,ki,kj],x.symm⟩
    by_cases c : q = j
    · subst q
      exact mem_image.mpr ⟨l,by simp [T,li,lj],y.symm⟩
    exact mem_image.mpr ⟨q,by simp [T,b,c],rfl⟩
  have d := a.count.trans ((card_le_card sub).trans card_image_le)
  have sz : T.card = 5 := by
    unfold T
    rw [card_erase_of_mem (by simp [ne.symm]),card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
  omega

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem Deck.uniqueTie (a : Deck n P S R C U) {i j k l : I} (ij : i < j) (kl : k < l)
    (x : U i = U j) (y : U k = U l) : i = k ∧ j = l := by
  by_cases e : i = k
  · subst k
    exact ⟨rfl,by
      by_contra h
      exact a.noTwo h ij.ne kl.ne ij.ne kl.ne x.symm y.symm⟩
  by_cases h : j = k
  · subst k
    exact (a.noTwo ij.ne (ij.trans kl).ne' kl.ne' (ij.trans kl).ne' kl.ne' (x.trans y) y).elim
  by_cases f : l = i
  · subst l
    exact (a.noTwo kl.ne (kl.trans ij).ne' ij.ne' (kl.trans ij).ne' ij.ne' (y.trans x) x).elim
  exact (a.noTwo e ij.ne' h f kl.ne' x y).elim

/- A balanced collection of occupied cells cannot change just one column.
The row and symbol permutations may be different and repeated cells are allowed. -/
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
def NoCancel (P S : Fam) (mark : I → I) (k : ℕ) : Prop :=
  ∀ (X Y : Fin k → H × I) (f g : Equiv.Perm (Fin k)) (j : Fin k),
    (∀ i, (X i).2 = (Y (f i)).2) →
    (∀ i, mark (S (X i).1 (X i).2) = mark (S (Y (g i)).1 (Y (g i)).2)) →
    (∀ i, i ≠ j → P (X i).1 (X i).2 = P (Y i).1 (Y i).2) →
    P (X j).1 (X j).2 = P (Y j).1 (Y j).2

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem Deck.noCancel {n : ℕ} (a : Deck n P S R C U) {mark : I → I}
    (eq : ∀ i, U (mark i) = U i) (k : ℕ) : NoCancel P S mark k := by
  intro X Y f g j rows syms cols
  have val (V : Fin k → H × I) :
      (∑ i, R (V i).2) + (∑ i, C (P (V i).1 (V i).2)) =
        ∑ i, U (mark (S (V i).1 (V i).2)) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => (a.law _ _).trans (eq _).symm
  have roweq : (∑ i, R (X i).2) = ∑ i, R (Y i).2 := by
    simp_rw [rows]
    exact Equiv.sum_comp f (fun i => R (Y i).2)
  have symeq : (∑ i, U (mark (S (X i).1 (X i).2))) =
      ∑ i, U (mark (S (Y i).1 (Y i).2)) := by
    simp_rw [syms]
    exact Equiv.sum_comp g (fun i => U (mark (S (Y i).1 (Y i).2)))
  have e := val X
  rw [roweq,symeq,← val Y] at e
  have d : (∑ i, (C (P (X i).1 (X i).2) - C (P (Y i).1 (Y i).2))) = 0 := by
    rw [sum_sub_distrib]
    exact sub_eq_zero.mpr (add_left_cancel e)
  rw [sum_eq_single j] at d
  · exact a.col.injective (sub_eq_zero.mp d)
  · intro i _ ne
    rw [cols i ne,sub_self]
  · exact fun h => (h (mem_univ _)).elim


end J.Cut.Ordered
end

section
namespace J.Cut.Ordered
open Projection

def Encodes (m : ℕ) (P S : Fam) (mark : I → I) : Prop :=
  ∀ (h : H) (i : I), (m >>> (6 * (7*h.val + i.val))) % 64 =
    (P h i).val + 8 * (mark (S h i)).val

theorem Encodes.cell {m : ℕ} {P S : Fam} {mark : I → I} (a : Encodes m P S mark)
    (h : H) (i : I) :
    (m >>> (6 * (7*h.val + i.val))) % 64 =
      (P h i).val + 8 * (mark (S h i)).val := a h i

end J.Cut.Ordered
end

section
/- Finite part of the relabelling checker. A certificate gives three permutations
and two matching indices for each required edge. No table order, deck encoder or
proposed relabelling is trusted. The bridge to the chart uses definitional equality
on both the assignment code and the full ordered list of ties. -/
namespace J.Cut.Ordered.Tpl

abbrev Link := Fin 7 × Fin 7 × Fin 7 × Fin 7

structure Pattern where
  assignments : Nat
  ties : List Link

def col (s : Pattern) (h : Fin 6) (i : Fin 7) : Fin 7 :=
  ⟨(s.assignments / 7^(7*h.val+i.val)) % 7, Nat.mod_lt _ (by decide)⟩

/- Three-bit slots. For each permutation, the inverse starts at bit 21. -/
def raw (x i : Nat) : Nat := (x >>> (3*i)) % 8

def act (n x : Nat) (i : Fin (n+1)) : Fin (n+1) :=
  ⟨raw x i.val % (n+1), Nat.mod_lt _ (Nat.succ_pos _)⟩

def bij (n x : Nat) : Bool :=
  (List.finRange (n+1)).all fun i =>
    decide (raw x i.val ≤ n) && (raw (x >>> 21) (act n x i).val == i.val)

theorem bij_sound {n x : Nat} (ok : bij n x = true) :
    ∀ ⦃i j⦄, act n x i = act n x j → i = j := by
  unfold bij at ok
  have left (i : Fin (n+1)) : raw (x >>> 21) (act n x i).val = i.val :=
    by
      have e := List.all_eq_true.mp ok i (List.mem_finRange i)
      simp only [Bool.and_eq_true,beq_iff_eq] at e
      exact e.2
  intro i j h
  exact Fin.ext ((left i).symm.trans ((congrArg (fun u : Fin (n+1) => raw (x >>> 21) u.val) h).trans (left j)))

def cell (M : Nat) (h : Fin 6) (i : Fin 7) : Nat := (M >>> (6 * (7*h.val + i.val))) % 64

def permTest (M : Nat) (s : Pattern) (m r c : Nat) : Bool :=
  (List.finRange 6).all fun h => (List.finRange 7).all fun i =>
    cell M (act 5 m h) (act 6 r i) % 8 == (act 6 c (col s h i)).val

def tie (M r c w : Nat) (e : Link) : Bool :=
  let u := cell M (⟨raw w 0 % 6, Nat.mod_lt _ (by decide)⟩ : Fin 6) (act 6 r e.1)
  let v := cell M (⟨raw w 1 % 6, Nat.mod_lt _ (by decide)⟩ : Fin 6) (act 6 r e.2.2.1)
  decide (raw w 0 < 6) && decide (raw w 1 < 6) &&
    (u % 8 == (act 6 c e.2.1).val) && (v % 8 == (act 6 c e.2.2.2).val) && (u / 8 == v / 8)

def ties (M r c : Nat) : Nat → List Link → Bool
  | w, [] => w == 0
  | w, e :: es => tie M r c w e && ties M r c (w >>> 6) es

def check (M : Nat) (s : Pattern) (m r c w : Nat) : Bool :=
  bij 5 m && bij 6 r && bij 6 c && permTest M s m r c && ties M r c w s.ties

abbrev Grid := Fin 6 → Fin 7 → Fin 7

def Fits (M : Nat) (p g : Grid) : Prop :=
  ∀ h i, cell M h i = (p h i).val + 8 * (g h i).val

def Tied (p g : Grid) (r c : Nat) (e : Link) : Prop :=
  ∃ h k, p h (act 6 r e.1) = act 6 c e.2.1 ∧
    p k (act 6 r e.2.2.1) = act 6 c e.2.2.2 ∧
    g h (act 6 r e.1) = g k (act 6 r e.2.2.1)

def Maps (s : Pattern) (p g : Grid) : Prop :=
  ∃ m r c, bij 5 m = true ∧ bij 6 r = true ∧ bij 6 c = true ∧
    (∀ h i, p (act 5 m h) (act 6 r i) = act 6 c (col s h i)) ∧
    ∀ e ∈ s.ties, Tied p g r c e

variable {M m r c w : Nat} {p g : Grid} {s : Pattern}

theorem cell_spec (fit : Fits M p g) (h : Fin 6) (i : Fin 7) :
    cell M h i % 8 = (p h i).val ∧ cell M h i / 8 = (g h i).val := by
  rw [fit h i]
  have lt := (p h i).isLt
  omega

theorem tied (fit : Fits M p g) {e : Link} (ok : tie M r c w e = true) :
    Tied p g r c e := by
  let h : Fin 6 := ⟨raw w 0 % 6, Nat.mod_lt _ (by decide)⟩
  let k : Fin 6 := ⟨raw w 1 % 6, Nat.mod_lt _ (by decide)⟩
  have a := cell_spec fit h (act 6 r e.1)
  have b := cell_spec fit k (act 6 r e.2.2.1)
  simp only [tie,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨_,x⟩,y⟩,z⟩ := ok
  exact ⟨h,k,Fin.ext (a.1.symm.trans x),Fin.ext (b.1.symm.trans y),
    Fin.ext (a.2.symm.trans (z.trans b.2))⟩

theorem maps (fit : Fits M p g) (ok : check M s m r c w = true) :
    Maps s p g := by
  simp only [check,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨a,b⟩,d⟩,mat⟩,all⟩ := ok
  unfold permTest at mat
  refine ⟨m,r,c,a,b,d,fun h i => ?_,?_⟩
  · have row := List.all_eq_true.mp mat h (List.mem_finRange h)
    have hit := List.all_eq_true.mp row i (List.mem_finRange i)
    exact Fin.ext ((cell_spec fit (act 5 m h) (act 6 r i)).1.symm.trans (eq_of_beq hit))
  suffices ∀ (es : List Link) (v : Nat), ties M r c v es = true →
      ∀ e ∈ es, Tied p g r c e from this s.ties w all
  intro es
  induction es with
  | nil => simp
  | cons x xs ih =>
    intro v pass e he
    rw [ties,Bool.and_eq_true] at pass
    rcases List.mem_cons.mp he with rfl | tail
    · exact tied fit pass.1
    exact ih _ pass.2 e tail

/- Packed record. The first 252 bits are the unmodified encoded deck. The
next 11 bits select a template in a two-level table. Three 42-bit permutation
words follow. The remaining bits encode one pair of matches per required tie. -/
def deck (z : Nat) : Nat := z % (2^252)

abbrev Table := List (List Pattern)

def test (T : Table) (z : Nat) : Bool :=
  let ix := (z >>> 252) % 2048
  match T[ix / 32]? with
  | none => false
  | some row =>
    match row[ix % 32]? with
    | none => false
    | some a => check (deck z) a (z >>> 263) (z >>> 305) (z >>> 347) (z >>> 389)

theorem test_sound {T : Table} {z : Nat}
    (fit : Fits (deck z) p g) (ok : test T z = true) :
    ∃ a ∈ T.flatten, Maps a p g := by
  unfold test at ok
  dsimp only at ok
  split at ok
  · contradiction
  next row e =>
    split at ok
    · contradiction
    next a d =>
      exact ⟨a,List.mem_flatten.mpr ⟨row,List.mem_of_getElem? e,List.mem_of_getElem? d⟩,
        maps fit ok⟩

theorem join {T : Table} {xs ys : List Nat}
    (x : xs.all (test T) = true) (y : ys.all (test T) = true) :
    (xs ++ ys).all (test T) = true := by simp only [List.all_append,x,y,Bool.true_and]

theorem checked {T : Table} {xs : List Nat} {D : List Nat}
    (decks : xs.map deck = D) (ok : xs.all (test T) = true) :
    ∀ t ∈ D, ∀ q f, Fits t q f → ∃ a ∈ T.flatten, Maps a q f := by
  rw [← decks]
  intro t ht q f fit
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ht
  exact test_sound fit (List.all_eq_true.mp ok z hz)

end J.Cut.Ordered.Tpl
end

section
namespace J.Cut.Ordered
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
def templates3 : List Nat := [
  0xcab84051e372ae101d316ca0b1305e37282c25d0d6a3585329e128d6170a0d6,
  0xc6b88051e371ae201d316a3489305e368d2225d0d6c60b5329e13182d70a0d6,
  0xcab84051e372ae101d316ca0b1305e37282c25d0d6a60d5329e12983570a0d6,
  0xa7388051e369ce201d316ca0b1305e37282c25d0d6a60d5329e12983570a0d6,
  0xc6b88051e371ae201d316a3489305e368d2225d0d6a21d5329e12887570a0d6,
  0xca1ac051e37286b01d316a3489305e368d2225d0d6a21d5329e12887570a0d6,
  0xae188051e36b86201d31682c89305e360b2225d0d6821b5329e12086d70a0d6,
  0xcea84051e373aa101d316ce0b1205e37382c25d096a358522de128d6170b096,
  0xc6a8c051e371aa301d316a348d205e368d2325d096c60b522de13182d70b096,
  0xcea84051e373aa101d316ce0b1205e37382c25d096a60d522de12983570b096,
  0xc6a8c051e371aa301d316a348d205e368d2325d096a21d522de12887570b096,
  0xce988051e373a6201d316834ad205e360d2b25d096829d522de120a7570b096,
  0xca98c051e372a6301d316833b1205e360cec25d096829d522de120a7570b096,
  0xaa18c051e36a86301d31682c8d205e360b2325d096821b522de12086d70b096,
  0xcac8404de37282d253784ca0b497035b282d6c1316a3685b295128da149c0cd,
  0xc6c8804de368d62253784a358897035a8d626c1316c60b9b29513182e49c0cd,
  0xcac8404de37282d253784ca0b497035b282d6c1316a60d9b29512983649c0cd,
  0xa748804de37282d253784ca0b497035b282d6c1316a60d9b29512983649c0cd,
  0xc6c8804de368d62253784a358897035a8d626c1316a21d9b29512887649c0cd,
  0xca1b004de368d62253784a358897035a8d626c1316a21d9b29512887649c0cd,
  0xb218804de360b6225378482d8897035a0b626c1316821b9b29512086e49c0cd,
  0xcac84074b5b282d254783ca0b5305e33282d7012d6a3685c2950e8da14dd08c,
  0xc6c88074b5a8d62254783a3589305e328d627012d6c60b9c2950f182e4dd08c,
  0xcac84074b5b282d254783ca0b5305e33282d7012d6a60d9c2950e98364dd08c,
  0xa7488074b5b282d254783ca0b5305e33282d7012d6a60d9c2950e98364dd08c,
  0xc6c88074b5a8d62254783a3589305e328d627012d6a21d9c2950e88764dd08c,
  0xca1b0074b5a8d62254783a3589305e328d627012d6a21d9c2950e88764dd08c,
  0xb2188074b5a0b6225478382d89305e320b627012d6821b9c2950e086e4dd08c,
  0xd2a8c80557a9d6321409ed20b5204b7a983649d2c4a60d9b2951298366d408d,
  0xcea9080557b386d21409ea3591204b7a887649d2c4a21d9b2951288766d408d,
  0xcab84051e372ae101d316ca0b4951e0f282d6c1316a3685274c0e8da16d408d,
  0xc6b88051e371ae201d316a3588951e0e8d626c1316c60b9274c0f182e6d408d,
  0xcab84051e372ae101d316ca0b4951e0f282d6c1316a60d9274c0e98366d408d,
  0xa7388051e369ce201d316ca0b4951e0f282d6c1316a60d9274c0e98366d408d,
  0xc6b88051e371ae201d316a3588951e0e8d626c1316a21d9274c0e88766d408d,
  0xca1ac051e37286b01d316a3588951e0e8d626c1316a21d9274c0e88766d408d,
  0xae188051e36b86201d31682d88951e0e0b626c1316821b9274c0e086e6d408d,
  0xcea84051e373aa101d316ce0b1205e37382c25d096a3685274c0e8da16d408d,
  0xc6a8c051e371aa301d316a348d205e368d2325d096c60b9274c0f182e6d408d,
  0xcea84051e373aa101d316ce0b1205e37382c25d096a60d9274c0e98366d408d,
  0xc6a8c051e371aa301d316a348d205e368d2325d096a21d9274c0e88766d408d,
  0xce988051e373a6201d316834ad205e360d2b25d096829d9274c0e0a766d408d,
  0xca98c051e372a6301d316833b1205e360cec25d096829d9274c0e0a766d408d,
  0xaa18c051e36a86301d31682c8d205e360b2325d096821b9274c0e086e6d408d,
  0xce988051e373a6201d316835b1225e0e0d6c6c9096829d9274c0e0a766d408d,
  0xca98c051e372a6301d316835b1225e0e0d6c6c9096829d9274c0e0a766d408d,
  0xce988051e373a6201d316834b5225e0e0d2d6c9096829d9274c0e0a766d408d,
  0xca98c051e372a6301d316834b5225e0e0d2d6c9096829d9274c0e0a766d408d,
  0xd6a84851e0f5aa16c0316d60b1225e0f582c6c9096a3685274c0e8da16d408d,
  0xc6a94851e0f1aa56c0316a3495225e0e8d256c9096c60b9274c0f182e6d408d,
  0xd6a84851e0f5aa16c0316d60b1225e0f582c6c9096a60d9274c0e98366d408d,
  0xa7588851e0e9d626c0316d20b5225e0f482d6c9096a60d9274c0e98366d408d,
  0xca1b4851e0f286d6c0316a3591225e0e8d646c9096a21d9274c0e88766d408d,
  0xc6a94851e0f1aa56c0316a3495225e0e8d256c9096a21d9274c0e88766d408d,
  0xaa194851e0ea8656c031682c95225e0e0b256c9096821b9274c0e086e6d408d,
  0xd2b85201e374ae121d096d20b5225e0f482d6c9096a3685274c0e8da16d408d,
  0xc6b91201e371ae421d096a3591225e0e8d646c9096c60b9274c0f182e6d408d,
  0xd2b85201e374ae121d096d20b5225e0f482d6c9096a60d9274c0e98366d408d,
  0xc6b91201e371ae421d096a3591225e0e8d646c9096a21d9274c0e88766d408d,
  0xd298d201e374a6321d096835b1225e0e0d6c6c9096829d9274c0e0a766d408d,
  0xce991201e373a6421d096834b5225e0e0d2d6c9096829d9274c0e0a766d408d,
  0xae191201e36b86421d09682d91225e0e0b646c9096821b9274c0e086e6d408d,
  0xd2a8c90157a9d6348031ed20b494c27a983649d303a60d9c2950e983671308d,
  0xcea9090157b386d48031ea359094c27a887649d303a21d9c2950e887671308d,
  0xcac8404de372b2101d2d6ca0b494de13282d7012d6a3685274b128da171308d,
  0xc6c8804de371b2201d2d6a358894de128d627012d6c60b9274b13182e71308d,
  0xcac8404de372b2101d2d6ca0b494de13282d7012d6a60d9274b12983671308d,
  0xa748804de369d2201d2d6ca0b494de13282d7012d6a60d9274b12983671308d,
  0xc6c8804de371b2201d2d6a358894de128d627012d6a21d9274b12887671308d,
  0xca1b004de37286c01d2d6a358894de128d627012d6a21d9274b12887671308d,
  0xb218804de36c86201d2d682d8894de120b627012d6821b9274b12086e71308d,
  0xd2a8404de374aa101d2d6d20ad205e37482b25d096a3685274b128da171308d,
  0xc6a9004de371aa401d2d6a3391205e368ce425d096c60b9274b13182e71308d,
  0xd2a8404de374aa101d2d6d20ad205e37482b25d096a60d9274b12983671308d,
  0xa748804de369d2201d2d6ce0b1205e37382c25d096a60d9274b12983671308d,
  0xca1b004de37286c01d2d6a348d205e368d2325d096a21d9274b12887671308d,
  0xc6a9004de371aa401d2d6a3391205e368ce425d096a21d9274b12887671308d,
  0xaa19004de36a86401d2d682b91205e360ae425d096821b9274b12086e71308d,
  0xa748804de369d2201d2d6ce0b5225e13382d709096a60d9274b12983671308d,
  0xca1b004de37286c01d2d6a358d225e128d63709096a21d9274b12887671308d,
  0xd298804de374a6201d2d6835ad225e120d6b709096829d9274b120a7671308d,
  0xca99004de372a6401d2d6833b5225e120ced709096829d9274b120a7671308d,
  0xd6a8484de135aa17002d6d60ad225e13582b709096a3685274b128da171308d,
  0xc6a9484de131aa57002d6a3395225e128ce5709096c60b9274b13182e71308d,
  0xd6a8484de135aa17002d6d60ad225e13582b709096a60d9274b12983671308d,
  0xa758884de129d627002d6ce0b5225e13382d709096a60d9274b12983671308d,
  0xca1b484de13286d7002d6a358d225e128d63709096a21d9274b12887671308d,
  0xc6a9484de131aa57002d6a3395225e128ce5709096a21d9274b12887671308d,
  0xaa19484de12a8657002d682b95225e120ae5709096821b9274b12086e71308d,
  0xcec85201e373b2121d096ce0b5225e13382d709096a3685274b128da171308d,
  0xc6c8d201e371b2321d096a358d225e128d63709096c60b9274b13182e71308d,
  0xcec85201e373b2121d096ce0b5225e13382d709096a60d9274b12983671308d,
  0xa748d201e369d2321d096ce0b5225e13382d709096a60d9274b12983671308d,
  0xc6c8d201e371b2321d096a358d225e128d63709096a21d9274b12887671308d,
  0xce1b1201e37386c21d096a358d225e128d63709096a21d9274b12887671308d,
  0xb218d201e36c86321d09682d8d225e120b63709096821b9274b12086e71308d,
  0xce988051e373a6201d316ce0b1205e37382c25d096a3588951e0e8d626c1316,
  0xca98c051e372a6301d316a348d205e368d2325d096ca0b4951e0f282d6c1316,
  0xcea84051e373aa101d316834ad205e360d2b25d09682ad4951e0e0ab56c1316,
  0xca1ac051e37286b01d316834ad205e360d2b25d09682ad4951e0e0ab56c1316,
  0xc6a8c051e371aa301d316833b1205e360cec25d09682ad4951e0e0ab56c1316,
  0xa7388051e369ce201d316833b1205e360cec25d09682ad4951e0e0ab56c1316,
  0xa628c051e3698a301d31682c8d205e360b2325d096822b4951e0e08ad6c1316,
  0xd298804de374a6201d2d6d20ad205e37482b25d096a358894de128d627012d6,
  0xca99004de372a6401d2d6a3391205e368ce425d096ca0b494de13282d7012d6,
  0xab48404de36ad2101d2d6ce0b1205e37382c25d096aa0d494de12a8357012d6,
  0xc62b004de3718ac01d2d6a348d205e368d2325d096a22d494de1288b57012d6,
  0xa748804de369d2201d2d6834ad205e360d2b25d09682ad494de120ab57012d6,
  0xca1b004de37286c01d2d6833b1205e360cec25d09682ad494de120ab57012d6,
  0xa629004de3698a401d2d682b91205e360ae425d096822b494de1208ad7012d6,
  0xd298804de374a6201d2d6d20ad205e37482b25d096a368897540e8da26c150d,
  0xca99004de372a6401d2d6a3391205e368ce425d096ca0b897540f282e6c150d,
  0xab48404de36ad2101d2d6ce0b1205e37382c25d096aa0d897540ea8366c150d,
  0xc62b004de3718ac01d2d6a348d205e368d2325d096a22d897540e88b66c150d,
  0xa748804de369d2201d2d6834ad205e360d2b25d09682ad897540e0ab66c150d,
  0xca1b004de37286c01d2d6833b1205e360cec25d09682ad897540e0ab66c150d,
  0xa629004de3698a401d2d682b91205e360ae425d096822b897540e08ae6c150d,
  0xd2b84049e374ae101d296d20b4949e0f482d6c1296aa0d897540ea8366c150d,
  0xc6b90049e371ae401d296a3590949e0e8d646c1296a22d897540e88b66c150d,
  0xce1b0049e37386c01d296835b0949e0e0d6c6c129682ad897540e0ab66c150d,
  0xa748c049e369d2301d296834b4949e0e0d2d6c129682ad897540e0ab66c150d,
  0xcec84049e373b2101d296ce0b4949e13382d701296aa0d8975312a8367014cd,
  0xc6c8c049e371b2301d296a358c949e128d63701296a22d897531288b67014cd,
  0xd21ac049e37486b01d296835ac949e120d6b70129682ad89753120ab67014cd,
  0xa7390049e369ce401d296833b4949e120ced70129682ad89753120ab67014cd,
  0xd698804de335a6201c2d6d60ad205e33582b25c096a368897150e8da26c154c,
  0xca99404de332a6501c2d6a3395205e328ce525c096ca0b897150f282e6c154c,
  0xab58404de32ad6101c2d6ce0b5205e33382d25c096aa0d897150ea8366c154c,
  0xc62b404de3318ad01c2d6a358d205e328d6325c096a22d897150e88b66c154c,
  0xa758804de329d6201c2d6835ad205e320d6b25c09682ad897150e0ab66c154c,
  0xca1b404de33286d01c2d6833b5205e320ced25c09682ad897150e0ab66c154c,
  0xa629404de3298a501c2d682b95205e320ae525c096822b897150e08ae6c154c,
  0xd6b84049e335ae101c296d60b0949e0f582c6c1296aa0d897150ea8366c154c,
  0xc6b94049e331ae501c296a3494949e0e8d256c1296a22d897150e88b66c154c,
  0xa758c049e329d6301c296835b0949e0e0d6c6c129682ad897150e0ab66c154c,
  0xce1b4049e33386d01c296834b4949e0e0d2d6c129682ad897150e0ab66c154c,
  0xcea84051e373aa101d316835b1129e0e0d6c6ca05682ad9174c0e0ab66d404d,
  0xc6a8c051e371aa301d316835b1129e0e0d6c6ca05682ad9174c0e0ab66d404d,
  0xcea84051e373aa101d316834b5129e0e0d2d6ca05682ad9174c0e0ab66d404d,
  0xc6a8c051e371aa301d316834b5129e0e0d2d6ca05682ad9174c0e0ab66d404d,
  0xd6988851e0f5a626c0316d60b1129e0f582c6ca056a3689174c0e8da26d404d,
  0xca994851e0f2a656c0316a3495129e0e8d256ca056ca0b9174c0f282e6d404d,
  0xab584851e0ead616c0316d20b5129e0f482d6ca056aa0d9174c0ea8366d404d,
  0xc62b4851e0f18ad6c0316a3591129e0e8d646ca056a22d9174c0e88b66d404d,
  0xa7588851e0e9d626c0316835b1129e0e0d6c6ca05682ad9174c0e0ab66d404d,
  0xca1b4851e0f286d6c0316834b5129e0e0d2d6ca05682ad9174c0e0ab66d404d,
  0xa6294851e0e98a56c031682c95129e0e0b256ca056822b9174c0e08ae6d404d,
  0xd2b89101e374ae221d056d20b5129e0f482d6ca056a3689174c0e8da26d404d,
  0xcab91101e372ae421d056a3591129e0e8d646ca056ca0b9174c0f282e6d404d,
  0xd2b89101e374ae221d056d20b5129e0f482d6ca056aa0d9174c0ea8366d404d,
  0xcab91101e372ae421d056a3591129e0e8d646ca056a22d9174c0e88b66d404d,
  0xd2a8d101e374aa321d056835b1129e0e0d6c6ca05682ad9174c0e0ab66d404d,
  0xcea91101e373aa421d056834b5129e0e0d2d6ca05682ad9174c0e0ab66d404d,
  0xae291101e36b8a421d05682d91129e0e0b646ca056822b9174c0e08ae6d404d,
  0xab48404de36ad2101d2d6ce0b5129e13382d70a056aa0d9174b12a83671304d,
  0xc62b004de3718ac01d2d6a358d129e128d6370a056a22d9174b1288b671304d,
  0xd2a8404de374aa101d2d6835ad129e120d6b70a05682ad9174b120ab671304d,
  0xc6a9004de371aa401d2d6833b5129e120ced70a05682ad9174b120ab671304d,
  0xd698884de135a627002d6d60ad129e13582b70a056a3689174b128da271304d,
  0xca99484de132a657002d6a3395129e128ce570a056ca0b9174b13282e71304d,
  0xab58484de12ad617002d6ce0b5129e13382d70a056aa0d9174b12a83671304d,
  0xc62b484de1318ad7002d6a358d129e128d6370a056a22d9174b1288b671304d,
  0xa758884de129d627002d6835ad129e120d6b70a05682ad9174b120ab671304d,
  0xca1b484de13286d7002d6833b5129e120ced70a05682ad9174b120ab671304d,
  0xa629484de1298a57002d682b95129e120ae570a056822b9174b1208ae71304d,
  0xcec89101e373b2221d056ce0b5129e13382d70a056a3689174b128da271304d,
  0xcac8d101e372b2321d056a358d129e128d6370a056ca0b9174b13282e71304d,
  0xcec89101e373b2221d056ce0b5129e13382d70a056aa0d9174b12a83671304d,
  0xab48d101e36ad2321d056ce0b5129e13382d70a056aa0d9174b12a83671304d,
  0xcac8d101e372b2321d056a358d129e128d6370a056a22d9174b1288b671304d,
  0xce2b1101e3738ac21d056a358d129e128d6370a056a22d9174b1288b671304d,
  0xb228d101e36c8a321d05682d8d129e120b6370a056822b9174b1208ae71304d,
  0xc6c8d201e371b2321d096c62b484de1318ad7002d6a358d225e128d63709096,
  0xcec85201e373b2121d096ab58484de12ad617002d6ce0b5225e13382d709096,
  0xd21ad201e37486b21d096a758884de129d627002d6835ad225e120d6b709096,
  0xa7391201e369ce421d096ca1b484de13286d7002d6833b5225e120ced709096,
  0xce1b1201e37386c21d096aa1d484de12a8757002d682bd5225e120af5709096,
  0xa748d201e369d2321d096a62d484de1298b57002d682bd5225e120af5709096,
  0xa6b91201e369ae421d096a62b484de1298ad7002d682bb5225e120aed709096,
  0xc6c8d201e371b2321d096c62b887531318ae7004cda358d225e128d63709096,
  0xcec85201e373b2121d096ab684875312ada17004cdce0b5225e13382d709096,
  0xd21ad201e37486b21d096aa1d8875312a8767004cd835ad225e120d6b709096,
  0xa7391201e369ce421d096a62d887531298b67004cd833b5225e120ced709096,
  0xcac8d101e372b2321d056ca1b484de13286d7002d6a358d129e128d6370a056,
  0xcec89101e373b2221d056a758884de129d627002d6ce0b5129e13382d70a056,
  0xd2b89101e374ae221d056aa1d484de12a8757002d682bd5129e120af570a056,
  0xab48d101e36ad2321d056aa1d484de12a8757002d682bd5129e120af570a056,
  0xcab91101e372ae421d056a62d484de1298b57002d682bd5129e120af570a056,
  0xce2b1101e3738ac21d056a62d484de1298b57002d682bd5129e120af570a056,
  0xaab91101e36aae421d056aa1b484de12a86d7002d682bb5129e120aed70a056,
  0xcac8d101e372b2321d056ca1b8875313286e7004cda358d129e128d6370a056,
  0xcec89101e373b2221d056a76888753129da27004cdce0b5129e13382d70a056,
  0xd22ad101e3748ab21d056a62d887531298b67004cd835ad129e120d6b70a056,
  0xab391101e36ace421d056aa1d8875312a8767004cd833b5129e120ced70a056]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
theorem templates3_count : templates3.length = 194 := by rfl
end J.Cut.Ordered
end

section
namespace J.Cut.Ordered.Tpl.RawThree
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
def data : Table := [
[
⟨0x1f08aebc17859844bccf913f6b5e42,[(0,0,1,4),(0,0,2,5),(0,0,3,1),(0,1,1,6),(0,1,3,3),(0,4,1,1),(0,4,2,0),(0,5,2,2),(4,0,5,4),(4,0,6,6)]⟩,
⟨0x16a00d0a5c9885f8755a250698f790,[(0,0,1,4),(0,0,2,6),(0,0,3,1),(0,1,1,5),(0,1,3,3),(0,4,1,1),(0,4,2,0),(0,6,2,2),(4,1,5,4),(4,1,6,6)]⟩,
⟨0x1f08ad0b6ff923fe1fc158f383a1ba,[(0,0,1,4),(0,0,2,5),(0,0,3,1),(0,1,1,6),(0,1,3,3),(0,4,1,1),(0,4,2,0),(0,5,2,2),(4,0,5,4),(4,0,6,6)]⟩,
⟨0x3527911408ccbba938a22464ef45ac,[(0,0,1,4),(0,0,2,5),(0,0,3,1),(0,1,1,6),(0,1,3,3),(0,4,1,1),(0,4,2,0),(0,5,2,2),(4,0,5,4),(4,0,6,6)]⟩,
⟨0xcf90de12a13c46eb920a64c9c0aa8,[(0,0,1,5),(0,0,2,1),(0,0,3,6),(0,2,1,1),(0,2,2,4),(0,2,3,0),(0,3,1,0),(0,6,1,2),(4,0,5,3),(4,0,6,6)]⟩,
⟨0x95ea92d117ea6bf6fba931dd2eb62,[(0,0,1,6),(0,0,3,2),(0,1,2,0),(0,1,3,3),(0,3,1,0),(0,3,3,4),(0,5,1,1),(4,2,5,5),(4,2,6,1),(4,3,5,0)]⟩,
⟨0x11e992b582ed70f17e8a62b9df0222,[(0,0,1,3),(0,0,2,6),(0,0,3,4),(0,3,1,1),(0,3,2,5),(0,5,2,2),(0,5,3,1),(4,0,5,5),(4,0,6,2),(4,3,5,0)]⟩,
⟨0x332b01413dce55a98a4f67486cebc,[(0,0,1,3),(0,0,2,6),(0,0,3,4),(0,3,1,1),(0,3,2,5),(0,5,2,2),(0,5,3,1),(4,0,5,2),(4,0,6,6),(4,1,5,5)]⟩,
⟨0x11ff8a7bf683a11c02ccb5aca7f626,[(0,0,1,3),(0,0,2,5),(0,0,3,6),(0,3,1,1),(0,3,3,5),(0,4,2,1),(0,6,2,2),(4,0,5,5),(4,0,6,2),(4,3,5,0)]⟩,
⟨0x150ab62d3a51f1e93fc04ea21e4e38,[(0,0,1,6),(0,0,2,3),(0,1,2,2),(0,1,3,0),(0,2,1,0),(0,2,2,5),(0,4,1,1),(4,1,5,5),(4,1,6,0),(4,4,5,1)]⟩,
⟨0x1b591b6d20adf32320690e8648c0fc,[(0,0,1,6),(0,0,2,3),(0,1,2,2),(0,1,3,0),(0,2,1,0),(0,2,2,5),(0,4,1,1),(4,1,5,5),(4,1,6,3),(4,2,5,0)]⟩,
⟨0x348a4ace3977123c6e74d518ac420,[(0,0,1,3),(0,0,2,5),(0,0,3,6),(0,3,1,1),(0,3,3,5),(0,4,2,1),(0,6,2,2),(4,0,5,2),(4,0,6,6),(4,1,5,5)]⟩,
⟨0x158d9b87621a356bf1eefcf136e4da,[(0,0,1,5),(0,0,2,1),(0,0,3,6),(0,2,1,6),(0,2,2,0),(0,2,3,3),(0,4,1,1),(0,5,1,3),(4,0,5,5),(4,0,6,2)]⟩,
⟨0x132fe7e6b23e8c0fdace59d9311b90,[(0,0,1,2),(0,0,2,5),(0,0,3,4),(0,3,1,0),(0,3,2,2),(0,5,1,6),(0,5,2,1),(0,5,3,3),(4,0,5,5),(4,0,6,2)]⟩,
⟨0x360b0dd31483d04273bcb1965f41bc,[(0,0,1,6),(0,0,2,4),(0,2,1,0),(0,2,3,3),(0,4,1,1),(0,4,2,5),(0,4,3,6),(0,5,1,3),(4,0,5,5),(4,0,6,3)]⟩,
⟨0x158d7ed6b2ddad6bd96762c2e91b2c,[(0,0,1,6),(0,0,2,1),(0,0,3,5),(0,2,1,5),(0,2,2,0),(0,2,3,3),(0,4,1,1),(0,6,1,3),(4,0,5,3),(4,0,6,6)]⟩,
⟨0x1ce8f1be3c4549bd1ae3038c98bc66,[(0,0,1,6),(0,0,2,1),(0,0,3,5),(0,2,1,5),(0,2,2,0),(0,2,3,3),(0,4,1,1),(0,6,1,3),(4,1,5,2),(4,1,6,6)]⟩,
⟨0x52a4aa64f82523d13793f4d3aaac8,[(0,0,1,5),(0,0,2,3),(0,1,2,2),(0,1,3,5),(0,6,1,1),(1,2,2,4),(4,1,5,5),(4,1,6,3),(4,2,5,4),(4,2,6,6)]⟩,
⟨0xec71704234c1210bf0c366a060152,[(0,0,1,3),(0,0,2,6),(0,0,3,2),(0,1,1,4),(0,1,2,5),(0,1,3,3),(0,5,1,1),(0,5,2,3),(4,0,5,2),(4,0,6,6)]⟩,
⟨0x1a9bf03436e3b1b14c0b50215d0030,[(0,0,1,2),(0,0,2,4),(0,0,3,6),(0,2,1,1),(0,2,3,0),(0,3,1,5),(0,3,2,2),(0,5,1,6),(4,0,5,5),(4,0,6,3)]⟩,
⟨0x4899893f44936b5dcf9627836bbf6,[(0,0,1,2),(0,0,2,4),(0,0,3,6),(0,2,1,1),(0,2,3,0),(0,3,1,5),(0,3,2,2),(0,5,1,6),(4,1,5,5),(4,1,6,0)]⟩,
⟨0x229a70b89a359d6682dc1c9acacbd8,[(0,0,1,2),(0,0,3,6),(0,1,1,5),(0,1,2,4),(0,1,3,3),(0,3,1,1),(0,3,2,5),(0,6,3,4),(4,1,5,4),(4,1,6,6)]⟩,
⟨0x203381c961c21b4c728608c1bed92,[(0,0,1,6),(0,0,3,2),(0,1,2,0),(0,1,3,3),(0,3,1,0),(0,3,3,4),(0,5,1,1),(4,2,5,5),(4,2,6,0),(4,4,5,2)]⟩,
⟨0x34218e7e1202ffe9b6d9f816cdf0bc,[(0,0,1,2),(0,0,2,6),(0,0,3,5),(0,2,1,1),(0,2,3,4),(0,4,1,0),(0,4,2,1),(0,4,3,3),(4,0,5,2),(4,0,6,6)]⟩,
⟨0x34225a87cec3bb613756b2490058d2,[(0,0,1,2),(0,0,2,6),(0,0,3,4),(0,2,1,1),(0,2,3,5),(0,4,2,2),(0,5,1,0),(0,5,3,3),(4,0,5,1),(4,0,6,6)]⟩,
⟨0x6c3c910516d240c95da24a97077fe,[(0,0,1,5),(0,0,3,4),(0,1,2,2),(0,1,3,6),(0,4,1,1),(0,4,2,6),(0,6,2,0),(0,6,3,3),(4,0,5,5),(4,0,6,2)]⟩,
⟨0x6c2fd791eb8ec2be2b49abd70779e,[(0,0,1,2),(0,0,2,5),(0,0,3,6),(0,2,1,1),(0,2,3,4),(0,4,1,0),(0,4,2,1),(0,4,3,3),(4,0,5,5),(4,0,6,2)]⟩,
⟨0x95e8c7ce20489a973dc1771071fd6,[(0,0,1,5),(0,0,3,6),(0,1,2,2),(0,1,3,4),(0,4,1,2),(0,4,2,0),(0,4,3,3),(0,6,1,1),(4,0,5,5),(4,0,6,1)]⟩,
⟨0xf6433b0df1c356e68bdc4457c14d2,[(0,0,1,2),(0,0,2,1),(0,0,3,4),(0,1,2,2),(0,1,3,6),(0,3,1,1),(0,4,1,5),(0,4,3,3),(4,3,5,0),(4,3,6,6)]⟩,
⟨0x203538d2f9be861548448b8d5090b2,[(0,0,1,2),(0,0,2,1),(0,0,3,4),(0,1,2,2),(0,1,3,6),(0,3,1,1),(0,4,1,5),(0,4,3,3),(4,1,5,2),(4,1,6,6)]⟩,
⟨0x1ac09162a8bd2cc3e1e92b4058390,[(0,0,1,4),(0,0,3,6),(0,4,1,1),(0,4,2,5),(0,4,3,0),(0,5,2,1),(0,5,3,3),(0,6,2,2),(4,2,5,3),(4,2,6,6)]⟩,
⟨0x2055f232c1254b648c17b242fdc854,[(0,0,1,6),(0,0,3,4),(0,4,1,0),(0,4,2,2),(0,5,2,1),(0,5,3,3),(0,6,1,1),(0,6,2,5),(4,2,5,3),(4,2,6,6)]⟩],
[
⟨0x1ff253a32db1d74889166338a6055c,[(0,0,1,4),(0,0,2,5),(0,0,3,2),(0,2,1,0),(0,2,2,4),(0,2,3,3),(0,5,1,1),(0,6,1,3),(4,0,5,2),(4,0,6,6)]⟩,
⟨0x1a7c91d8762ed2e5f89cdcf6603920,[(0,0,1,4),(0,0,3,1),(0,1,1,6),(0,1,2,0),(0,1,3,3),(0,4,2,2),(0,5,1,1),(0,5,2,3),(4,0,5,5),(4,0,6,3)]⟩,
⟨0x23fd01d2c52b52ca10390cb02f37c6,[(0,0,1,5),(0,0,3,2),(0,1,2,5),(0,1,3,3),(0,4,1,1),(0,4,3,6),(4,0,5,5),(4,0,6,4),(4,2,5,4)]⟩,
⟨0x1d1802960847f28ba7c97ed6d07aac,[(0,0,1,3),(0,0,2,4),(0,0,3,5),(0,2,1,1),(0,6,2,1),(0,6,3,3),(4,1,5,5),(4,1,6,3),(4,4,5,2)]⟩,
⟨0x95ea8fe0fc33f682b538f47d77bca,[(0,0,1,6),(0,0,3,2),(0,1,2,6),(0,1,3,3),(0,4,1,3),(0,5,1,1),(4,3,5,5),(4,3,6,1),(4,4,5,2)]⟩,
⟨0x6b670657d8ea1b58a7e602e8b3f7a,[(0,0,1,4),(0,0,2,5),(0,0,3,6),(0,4,2,1),(0,4,3,3),(0,5,3,2),(4,0,5,5),(4,0,6,2),(4,3,5,0)]⟩,
⟨0x178cf3dd8e40cc6fa06ef93eaf7804,[(0,0,1,4),(0,0,2,3),(0,2,1,0),(0,2,3,3),(0,5,1,1),(0,5,2,0),(0,6,1,5),(4,1,5,5),(4,1,6,6)]⟩,
⟨0xf24708bcc963c8f006ecde21cc984,[(0,0,1,4),(0,0,2,3),(0,2,1,0),(0,2,3,3),(0,5,1,1),(0,5,2,0),(0,6,1,5),(4,1,5,5),(4,2,6,6)]⟩,
⟨0x178cf3dd8e4280a2281ef6f75decd4,[(0,0,1,4),(0,0,2,3),(0,2,1,0),(0,2,3,3),(0,5,1,1),(0,5,2,0),(0,6,1,5),(4,0,5,5),(4,1,6,6)]⟩,
⟨0x1b59e5029df3c86ae9cd1657d76a5c,[(0,0,1,5),(0,0,2,3),(0,1,2,2),(0,1,3,0),(0,2,1,0),(0,2,2,6),(0,4,1,1),(4,0,5,5),(4,0,6,3)]⟩,
⟨0x1358b4607141f86ae4831152abcd18,[(0,0,1,4),(0,0,3,2),(0,1,2,4),(0,1,3,3),(0,5,1,1),(0,5,3,6),(4,0,5,5),(4,0,6,2),(4,4,6,5)]⟩,
⟨0x1feff72d1e84aba024651fb4e02b94,[(0,0,1,4),(0,0,2,5),(0,0,3,6),(0,4,2,1),(0,4,3,3),(0,5,3,2),(4,0,5,2),(4,0,6,6),(4,1,5,5)]⟩,
⟨0x66412956bb861a6b31de4ce7561e4,[(0,0,1,4),(0,0,2,6),(0,0,3,5),(0,4,2,1),(0,4,3,3),(0,5,2,2),(4,0,5,5),(4,0,6,2),(4,1,5,0)]⟩,
⟨0xecc94101f385de7d8acfc23e12d26,[(0,0,1,4),(0,0,2,6),(0,0,3,5),(0,4,2,1),(0,4,3,3),(0,5,2,2),(4,0,5,2),(4,0,6,6),(4,3,5,5)]⟩,
⟨0x214aeaff8196689d55ac55e9cdb1ac,[(0,0,1,5),(0,0,2,3),(0,1,2,2),(0,1,3,5),(0,4,1,2),(4,1,5,0),(4,1,6,6),(4,4,5,6),(4,4,6,2)]⟩,
⟨0xca131e77de32156c20b46cdd9215c,[(0,0,1,5),(0,0,2,3),(0,1,2,2),(0,1,3,0),(0,2,1,0),(0,2,2,4),(0,6,1,1),(4,0,5,5),(4,0,6,1)]⟩,
⟨0x98cd7ec57e295062dd13dcc243600,[(0,0,1,2),(0,0,3,4),(0,3,1,1),(0,3,2,4),(0,5,1,6),(0,5,2,0),(4,3,5,5),(4,3,6,1)]⟩,
⟨0x6b2836b4213da7aaa557f0b3e6a92,[(0,0,1,2),(0,0,3,4),(0,3,1,1),(0,3,2,4),(0,5,2,2),(0,6,1,5),(4,0,5,5),(4,3,6,6)]⟩,
⟨0x1fec0d6087138a1c8a560120f67612,[(0,0,1,2),(0,0,3,4),(0,3,1,1),(0,3,2,4),(0,5,2,2),(0,6,1,5),(4,0,5,5),(4,0,6,6)]⟩,
⟨0x1fec0d608711d5ea02a60368480142,[(0,0,1,2),(0,0,3,4),(0,3,1,1),(0,3,2,4),(0,5,2,2),(0,6,1,5),(4,0,6,6),(4,1,5,5)]⟩,
⟨0xecc94fa56fea65a146ab77f4db820,[(0,0,1,4),(0,0,3,2),(0,1,2,4),(0,1,3,3),(0,6,1,1),(1,3,3,5),(4,0,6,6),(4,2,5,5)]⟩,
⟨0x66411a895541679746a8c22bb09a0,[(0,0,1,4),(0,0,3,2),(0,1,2,4),(0,1,3,3),(0,6,1,1),(1,3,3,5),(4,1,6,6),(4,2,5,5)]⟩,
⟨0x1763605b27b615ae2bfd2303e37426,[(0,0,1,5),(0,0,2,4),(0,0,3,2),(0,2,1,0),(0,2,2,5),(0,2,3,3),(0,4,1,1),(0,6,1,3),(4,0,5,3),(4,0,6,6)]⟩,
⟨0x6641294be73b5b913c82689abf07c,[(0,0,1,4),(0,0,2,6),(0,0,3,2),(0,2,1,0),(0,2,2,4),(0,2,3,3),(0,5,1,3),(0,6,1,1),(4,0,5,5),(4,0,6,2)]⟩,
⟨0x68504392b77ea5639876512842dc0,[(0,0,1,6),(0,0,3,1),(0,1,1,4),(0,1,2,0),(0,1,3,3),(0,5,1,1),(0,5,2,3),(0,6,2,2),(4,0,5,5),(4,0,6,1)]⟩,
⟨0x3f6ca2c7ad5e435533470f5b2dc9c,[(0,0,1,2),(0,0,3,4),(0,1,2,2),(0,1,3,5),(0,6,1,1),(1,5,3,3),(4,1,5,5),(4,1,6,3),(4,2,5,3),(4,2,6,6)]⟩,
⟨0x16a00f4f2d0ec2e75634cfc2c2ce86,[(0,0,1,4),(0,0,2,6),(0,0,3,1),(0,1,1,5),(0,1,3,3),(0,4,1,1),(0,4,2,0),(0,6,2,2),(4,1,5,4),(4,1,6,6)]⟩,
⟨0x16a00d0a5c9885fc2597fb7a5d0336,[(0,0,1,4),(0,0,2,6),(0,0,3,1),(0,1,1,5),(0,1,3,3),(0,4,1,1),(0,4,2,0),(0,6,2,2),(4,1,5,4),(4,1,6,6)]⟩,
⟨0xe061e35f8eb254986a2cca5152098,[(0,0,1,5),(0,0,2,1),(0,0,3,6),(0,2,1,1),(0,2,2,4),(0,2,3,0),(0,3,1,0),(0,6,1,2),(4,0,5,4),(4,0,6,6)]⟩,
⟨0xd52b46c8056d7c513ced5304fea70,[(0,0,1,5),(0,0,2,1),(0,0,3,4),(0,2,1,1),(0,2,2,6),(0,2,3,0),(0,3,1,0),(0,4,1,2),(4,0,5,3),(4,0,6,6)]⟩,
⟨0x1fea7d518f1d69ee90724c08ae7f3c,[(0,0,1,2),(0,0,2,5),(0,0,3,1),(0,1,1,3),(0,1,2,2),(0,2,1,4),(0,2,2,6),(0,6,1,1),(4,0,6,6),(4,1,5,5)]⟩,
⟨0x6b0f573944a468cb572c654bbd2c2,[(0,0,1,2),(0,0,2,5),(0,0,3,1),(0,1,1,3),(0,1,2,2),(0,2,1,4),(0,2,2,6),(0,6,1,1),(4,0,5,5),(4,3,6,6)]⟩],
[
⟨0xed2db854e178ca5c62143799a1f82,[(0,0,1,3),(0,0,2,6),(0,0,3,1),(0,2,1,1),(0,2,2,0),(0,2,3,4),(0,3,1,4),(0,6,2,5),(4,0,6,6),(4,3,5,5)]⟩,
⟨0x66a58338c6cfcc4106f8444076270,[(0,0,1,3),(0,0,2,6),(0,0,3,1),(0,2,1,1),(0,2,2,0),(0,2,3,4),(0,3,1,4),(0,6,2,5),(4,0,5,5),(4,1,6,6)]⟩,
⟨0xec7172ef60b5cb85b67f001956ab2,[(0,0,1,3),(0,0,2,6),(0,0,3,2),(0,1,1,4),(0,1,2,5),(0,1,3,3),(0,5,1,1),(0,5,2,3),(4,0,5,4),(4,0,6,6)]⟩,
⟨0xc2d36104a2d4fd09ab005cac10366,[(0,0,1,3),(0,0,2,4),(0,0,3,2),(0,1,1,6),(0,1,2,5),(0,1,3,3),(0,4,1,0),(0,4,2,2),(4,0,5,2),(4,0,6,6)]⟩,
⟨0x17901975729dc76cc5676c816100e4,[(0,0,1,3),(0,0,2,4),(0,0,3,2),(0,1,1,5),(0,1,2,6),(0,1,3,3),(0,4,1,0),(0,4,2,2),(4,0,5,5),(4,1,6,6)]⟩,
⟨0xf2796b992772de2de0571a59f6b3e,[(0,0,1,3),(0,0,2,4),(0,0,3,2),(0,1,1,5),(0,1,2,6),(0,1,3,3),(0,4,1,0),(0,4,2,2),(4,1,5,5),(4,2,6,6)]⟩,
⟨0xec717429ff5580ce20a0559fab9dc,[(0,0,1,3),(0,0,2,6),(0,0,3,2),(0,1,1,4),(0,1,2,2),(0,2,1,1),(0,2,2,3),(0,6,2,5),(4,0,6,6),(4,2,5,5)]⟩,
⟨0x65e93f0de3d26995fa7ef6301ba58,[(0,0,1,3),(0,0,2,6),(0,0,3,2),(0,1,1,4),(0,1,2,2),(0,2,1,1),(0,2,2,3),(0,6,2,5),(4,0,5,5),(4,1,6,6)]⟩,
⟨0xf64370b94fdd786275df6b8fa09f0,[(0,0,1,2),(0,0,3,1),(0,1,1,4),(0,1,2,2),(0,1,3,6),(0,3,1,1),(0,4,1,0),(0,4,2,5),(4,2,5,5),(4,2,6,0)]⟩,
⟨0x11f2fc7c9e631b0aaa5bd494c10bd6,[(0,0,1,4),(0,0,2,1),(0,0,3,2),(0,3,1,5),(0,3,2,2),(0,4,1,2),(0,4,2,0),(0,6,1,1),(4,1,5,0),(4,1,6,6)]⟩,
⟨0xecc94e9bc2350b843d794de88dd14,[(0,0,1,4),(0,0,2,1),(0,0,3,5),(0,2,1,5),(0,2,2,0),(0,2,3,3),(0,4,1,3),(0,6,1,1),(4,0,5,4),(4,0,6,6)]⟩,
⟨0x352ab449837300a010197defa04924,[(0,0,1,2),(0,0,2,4),(0,0,3,6),(0,3,1,0),(0,3,2,2),(0,4,1,5),(0,4,2,1),(0,4,3,3),(4,0,5,4),(4,0,6,6)]⟩,
⟨0x20353c83553bb4d46959d0991a4d42,[(0,0,1,2),(0,0,3,1),(0,1,1,4),(0,1,2,2),(0,1,3,6),(0,3,1,1),(0,4,1,0),(0,4,2,5),(4,0,5,5),(4,0,6,1)]⟩,
⟨0x33c1884998d0c5301ceebea0319a4,[(0,0,1,4),(0,0,2,1),(0,0,3,2),(0,3,1,5),(0,3,2,2),(0,4,1,2),(0,4,2,0),(0,6,1,1),(4,0,5,2),(4,0,6,6)]⟩,
⟨0x23fd023f33941ea00d1f21e750c3ee,[(0,0,1,5),(0,0,2,3),(0,2,1,0),(0,2,3,3),(0,4,1,1),(0,4,2,0),(0,6,1,4),(4,0,5,5),(4,0,6,4)]⟩]]

def usedIx : List Nat := [4,18,38,39,40,41,47,48,49,50,51,52,53,60,61,62,63,64,65,66,67,68,69,70,71,78]
def rowOf (T : Table) (ix : Nat) : Option Pattern := (T[ix / 32]?).bind (·[ix % 32]?)
theorem test_and_ix {T : Table} {z : Nat} {p g} (h : (test T z && usedIx.contains ((z >>> 252) % 2048)) = true) (fit : Fits (deck z) p g) :
    ∃ ix ∈ usedIx, ∃ a, rowOf T ix = some a ∧ Maps a p g := by
  rw [Bool.and_eq_true, List.contains_iff_mem] at h
  refine ⟨(z >>> 252) % 2048, h.2, ?_⟩
  have ht := h.1; unfold test at ht; dsimp only at ht
  cases hrow : T[((z >>> 252) % 2048) / 32]? with
  | none => simp only [hrow] at ht; cases ht
  | some row =>
    simp only [hrow] at ht
    cases ha : row[((z >>> 252) % 2048) % 32]? with
    | none => simp only [ha] at ht; cases ht
    | some a =>
      simp only [ha] at ht
      exact ⟨a, by simp only [rowOf, hrow, ha, Option.bind_some], maps fit ht⟩
def part0 : List Nat := [
  0x201205c650429ad09a945ea269486b4a434016ac04352827cab84051e372ae101d316ca0b1305e37282c25d0d6a3585329e128d6170a0d6,
  0x201205c650429ad09a945ea259886a6a434016ac04352828c6b88051e371ae201d316a3489305e368d2225d0d6c60b5329e13182d70a0d6,
  0x51205c650429ad0ba14cea26b086b58434016ac0435284ecab84051e372ae101d316ca0b1305e37282c25d0d6a60d5329e12983570a0d6,
  0x81391040d2420e046e06e6a5d014ee80a6254c812a64028a7388051e369ce201d316ca0b1305e37282c25d0d6a60d5329e12983570a0d6,
  0x441391040d2420e846614e6a69414f4a0a6254c812a6404ec6b88051e371ae201d316a3489305e368d2225d0d6a21d5329e12887570a0d6,
  0x81391040d2420e046e06e6a6b014f580a6254c812a64027ca1ac051e37286b01d316a3489305e368d2225d0d6a21d5329e12887570a0d6,
  0x200205c650429ad09a945ea24b886a5c434016ac04352826ae188051e36b86201d31682c89305e360b2225d0d6821b5329e12086d70a0d6,
  0x201205c650429ad0d29656a269486b4a434016ac04352827cea84051e373aa101d316ce0b1205e37382c25d096a358522de128d6170b096,
  0x201205c650429ad0d29656a259886a6a434016ac04352828c6a8c051e371aa301d316a348d205e368d2325d096c60b522de13182d70b096,
  0x51205c650429ad0d6168ea26b086b58434016ac0435284ecea84051e373aa101d316ce0b1205e37382c25d096a60d522de12983570b096,
  0x441391040d2420e82a614e4e69414f4a0a6254c812a6404ec6a8c051e371aa301d316a348d205e368d2325d096a21d522de12887570b096,
  0x81391040d2420e02ae06e4e6b014f580a6254c812a64027ce988051e373a6201d316834ad205e360d2b25d096829d522de120a7570b096,
  0x81391040d2420e02ae06e4e6b014f580a6254c812a64028ca98c051e372a6301d316833b1205e360cec25d096829d522de120a7570b096,
  0x200205c650429ad0d29656a24b886a5c434016ac04352826aa18c051e36a86301d31682c8d205e360b2325d096821b522de12086d70b096,
  0xa8b088450804d14f054ca866659910e6a1a22322a06c0d03ccac8404de37282d253784ca0b497035b282d6c1316a3685b295128da149c0cd,
  0xa8b088450804d14e054e0ae6669510f4a1a22322a06c0d03dc6c8804de368d62253784a358897035a8d626c1316c60b9b29513182e49c0cd,
  0x80a888611015504e158542e70eb102f581942322a06c0d03fcac8404de37282d253784ca0b497035b282d6c1316a60d9b29512983649c0cd,
  0x10b540a08602ca30b435234756b102f581940a94309894841a748804de37282d253784ca0b497035b282d6c1316a60d9b29512983649c0cd,
  0x2a0888611015504e158542e70d9902e6a1942322a06c0d03ec6c8804de368d62253784a358897035a8d626c1316a21d9b29512887649c0cd,
  0x285540a08602ca30b435234755d102ee81940a94309894840ca1b004de368d62253784a358897035a8d626c1316a21d9b29512887649c0cd,
  0xa8b088450804d14f054ca86664d510ecc1a22322a06c0d004b218804de360b6225378482d8897035a0b626c1316821b9b29512086e49c0cd,
  0xa8a8c2505528608b074ca83c659884e6a0b42845c1416a042cac84074b5b282d254783ca0b5305e33282d7012d6a3685c2950e8da14dd08c,
  0xa8ac10505528608a074e0abc669484f4a0b42046b0686a043c6c88074b5a8d62254783a3589305e328d627012d6c60b9c2950f182e4dd08c,
  0x80ac10505528608a078d42bc66b084f580b42046b0686a045cac84074b5b282d254783ca0b5305e33282d7012d6a60d9c2950e98364dd08c,
  0x10b508610c030a30a635233956b102f5819413b010d4a0847a7488074b5b282d254783ca0b5305e33282d7012d6a60d9c2950e98364dd08c,
  0x80ac10505528608a078d42bc659884e6a0b42046b0686a044c6c88074b5a8d62254783a3589305e328d627012d6a21d9c2950e88764dd08c,
  0x285508610c030a30a635233955d102ee819413b010d4a0846ca1b0074b5a8d62254783a3589305e328d627012d6a21d9c2950e88764dd08c,
  0xa8a8c2505528608b074ca83c64d484ecc0b42845c1416a012b2188074b5a0b6225478382d89305e320b627012d6821b9c2950e086e4dd08c]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
theorem part0_ok : part0.all (fun z => test data z && usedIx.contains ((z >>> 252) % 2048)) = true := by decide +kernel
def part1 : List Nat := [
  0x38217082420135416b438352e950674a5842a8191598102fd2a8c80557a9d6321409ed20b5204b7a983649d2c4a60d9b2951298366d408d,
  0x46197082420135416a618b52e950674a5842a81915981029cea9080557b386d21409ea3591204b7a887649d2c4a21d9b2951288766d408d,
  0xa08228c108830a6352339559814e6a0a623a810ec40830cab84051e372ae101d316ca0b4951e0f282d6c1316a3685274c0e8da16d408d,
  0x228a084301966278542b98d9822e6a1161c06a06509830c6b88051e371ae201d316a3588951e0e8d626c1316c60b9274c0f182e6d408d,
  0x808202430196627460ab98dd022ee81162505a12909833cab84051e372ae101d316ca0b4951e0f282d6c1316a60d9274c0e98366d408d,
  0x108a16c108830a62e073955d014ee80a62c68116340833a7388051e369ce201d316ca0b4951e0f282d6c1316a60d9274c0e98366d408d,
  0x220202430196627460ab98e9422f4a1162505a12909831c6b88051e371ae201d316a3588951e0e8d626c1316a21d9274c0e88766d408d,
  0x204a16c108830a62e073956b014f580a62c68116340831ca1ac051e37286b01d316a3588951e0e8d626c1316a21d9274c0e88766d408d,
  0x104a16c108830a62e073956b014f580a62c68116340832ae188051e36b86201d31682d88951e0e0b626c1316821b9274c0e086e6d408d,
  0xa08638882c11110f5232b1d9816a6a4261c5480a564030cea84051e373aa101d316ce0b1205e37382c25d096a3685274c0e8da16d408d,
  0x228e180a250454cc5622b8d982666a5062321502c2d030c6a8c051e371aa301d316a348d205e368d2325d096c60b9274c0f182e6d408d,
  0x8086100a250454ac60e2b8dd0266e85062c2131602d033cea84051e373aa101d316ce0b1205e37382c25d096a60d9274c0e98366d408d,
  0x2206100a250454ac60e2b8e942674a5062c2131602d031c6a8c051e371aa301d316a348d205e368d2325d096a21d9274c0e88766d408d,
  0x204e04882c11110ee072b1eb016b58426254c812a64031ce988051e373a6201d316834ad205e360d2b25d096829d9274c0e0a766d408d,
  0x108e04882c11110ee072b1eb016b58426254c812a64033ca98c051e372a6301d316833b1205e360cec25d096829d9274c0e0a766d408d,
  0x104e04882c11110ee072b1eb016b58426254c812a64032aa18c051e36a86301d31682c8d205e360b2325d096821b9274c0e086e6d408d,
  0x1088184300a31a22e0758d6b034758886252c212a0c834ce988051e373a6201d316835b1225e0e0d6c6c9096829d9274c0e0a766d408d,
  0x2050144200b3014f523272dd182ae8c1419b020d510835ca98c051e372a6301d316835b1225e0e0d6c6c9096829d9274c0e0a766d408d,
  0x2050840b2421086b5233565d1846e8c840b95009c34035ce988051e373a6201d316834b5225e0e0d2d6c9096829d9274c0e0a766d408d,
  0x2050144200b3014f523272dd182ae8c1419b020d510834ca98c051e372a6301d316834b5225e0e0d2d6c9096829d9274c0e0a766d408d,
  0x8041024202186b530354785990666a58408b1a0d116033d6a84851e0f5aa16c0316d60b1225e0f582c6c9096a3685274c0e8da16d408d,
  0x1201024202186b530354786950674a58408b1a0d116031c6a94851e0f1aa56c0316a3495225e0e8d256c9096c60b9274c0f182e6d408d,
  0x1104154810c830346e0746add086ae843415701113a0830d6a84851e0f5aa16c0316d60b1225e0f582c6c9096a60d9274c0e98366d408d,
  0x205518810c83034752346aeb086b584341394109ca0833a7588851e0e9d626c0316d20b5225e0f482d6c9096a60d9274c0e98366d408d,
  0x109518810c83034752346add086ae84341394109ca0831ca1b4851e0f286d6c0316a3591225e0e8d646c9096a21d9274c0e88766d408d,
  0x14550442021873528a54785990666a584088ea05a16030c6a94851e0f1aa56c0316a3495225e0e8d256c9096a21d9274c0e88766d408d,
  0x105518810c83034752346add086ae84341394109ca0832aa194851e0ea8656c031682c95225e0e0b256c9096821b9274c0e086e6d408d,
  0x8045100b268a5d8b031d5859902e6a1940195309832833d2b85201e374ae121d096d20b5225e0f482d6c9096a3685274c0e8da16d408d]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
theorem part1_ok : part1.all (fun z => test data z && usedIx.contains ((z >>> 252) % 2048)) = true := by decide +kernel
def part2 : List Nat := [
  0x1205100b268a5d8b031d5869502f4a1940195309832831c6b91201e371ae421d096a3591225e0e8d646c9096c60b9274c0f182e6d408d,
  0x1104544c82811182ae0754e5d084ee80b42a8c815a84030d2b85201e374ae121d096d20b5225e0f482d6c9096a60d9274c0e98366d408d,
  0x1451140b268a5e8a885d5859902e6a1940171501332830c6b91201e371ae421d096a3591225e0e8d646c9096a21d9274c0e88766d408d,
  0x20510ac82811182b52354e5d084ee80b41ab080d584033d298d201e374a6321d096835b1225e0e0d6c6c9096829d9274c0e0a766d408d,
  0x10910ac82811182b52354e5d084ee80b41ab080d584031ce991201e373a6421d096834b5225e0e0d2d6c9096829d9274c0e0a766d408d,
  0x10510ac82811182b52354e5d084ee80b41ab080d584032ae191201e36b86421d09682d91225e0e0b646c9096821b9274c0e086e6d408d,
  0x38218c82420135432b43844ee950674a5842c41916161029d2a8c90157a9d6348031ed20b494c27a983649d303a60d9c2950e983671308d,
  0x46198c82420135432a618c4ee950674a5842c4191616102fcea9090157b386d48031ea359094c27a887649d303a21d9c2950e887671308d,
  0xa08228c108830b4352347559814e6a0a623a810ec40830cac8404de372b2101d2d6ca0b494de13282d7012d6a3685274b128da171308d,
  0x228a084301966358542c78d9822e6a1161c06a06509830c6c8804de371b2201d2d6a358894de128d627012d6c60b9274b13182e71308d,
  0x808202430196635460ac78dd022ee81162505a12909833cac8404de372b2101d2d6ca0b494de13282d7012d6a60d9274b12983671308d,
  0x108a16c108830b42e074755d014ee80a62c68116340833a748804de369d2201d2d6ca0b494de13282d7012d6a60d9274b12983671308d,
  0x220202430196635460ac78e9422f4a1162505a12909831c6c8804de371b2201d2d6a358894de128d627012d6a21d9274b12887671308d,
  0x204a16c108830b42e074756b014f580a62c68116340831ca1b004de37286c01d2d6a358894de128d627012d6a21d9274b12887671308d,
  0x104a16c108830b42e074756b014f580a62c68116340832b218804de36c86201d2d682d8894de120b627012d6821b9274b12086e71308d,
  0xa08638882c11102f5232ae59816a6a4261c5480a564030d2a8404de374aa101d2d6d20ad205e37482b25d096a3685274b128da171308d,
  0x228e180a2504568c581ab8d982666a5062321502c2d030c6a9004de371aa401d2d6a3391205e368ce425d096c60b9274b13182e71308d,
  0x8086100a2504558c611ab8dd0266e85062c2131602d033d2a8404de374aa101d2d6d20ad205e37482b25d096a60d9274b12983671308d,
  0x204e04882c11102ee072ae5d016ae8426254c812a64031a748804de369d2201d2d6ce0b1205e37382c25d096a60d9274b12983671308d,
  0x108e04882c11102ee072ae6b016b58426254c812a64033ca1b004de37286c01d2d6a348d205e368d2325d096a21d9274b12887671308d,
  0x2206100a2504558c611ab8e942674a5062c2131602d031c6a9004de371aa401d2d6a3391205e368ce425d096a21d9274b12887671308d,
  0x104e04882c11102ee072ae6b016b58426254c812a64032aa19004de36a86401d2d682b91205e360ae425d096821b9274b12086e71308d,
  0x2050840b24210b0b523455eb184758c840b95009c34035a748804de369d2201d2d6ce0b5225e13382d709096a60d9274b12983671308d,
  0x2050144200b3022f52328edd182ae8c1419b020d510835ca1b004de37286c01d2d6a358d225e128d63709096a21d9274b12887671308d,
  0x1088184300a31942e075716b034758886252c212a0c834d298804de374a6201d2d6835ad225e120d6b709096829d9274b120a7671308d,
  0x2050144200b3022f52328edd182ae8c1419b020d510834ca99004de372a6401d2d6833b5225e120ced709096829d9274b120a7671308d,
  0x8041024202186a730353985990666a58408b1a0d116033d6a8484de135aa17002d6d60ad225e13582b709096a3685274b128da171308d,
  0x1201024202186a730353986950674a58408b1a0d116031c6a9484de131aa57002d6a3395225e128ce5709096c60b9274b13182e71308d]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
theorem part2_ok : part2.all (fun z => test data z && usedIx.contains ((z >>> 252) % 2048)) = true := by decide +kernel
def part3 : List Nat := [
  0x1104154810c830266e0738add086ae843415701113a0830d6a8484de135aa17002d6d60ad225e13582b709096a60d9274b12983671308d,
  0x205518810c83026752338aeb086b584341394109ca0833a758884de129d627002d6ce0b5225e13382d709096a60d9274b12983671308d,
  0x109518810c83026752338add086ae84341394109ca0831ca1b484de13286d7002d6a358d225e128d63709096a21d9274b12887671308d,
  0x14550442021872728a53985990666a584088ea05a16030c6a9484de131aa57002d6a3395225e128ce5709096a21d9274b12887671308d,
  0x105518810c83026752338add086ae84341394109ca0832aa19484de12a8657002d682b95225e120ae5709096821b9274b12086e71308d,
  0x8045100b268a5cab02e55859902e6a1940195309832833cec85201e373b2121d096ce0b5225e13382d709096a3685274b128da171308d,
  0x1205100b268a5cab02e55869502f4a1940195309832831c6c8d201e371b2321d096a358d225e128d63709096c60b9274b13182e71308d,
  0x1104544c82811190ae07551dd084ee80b42a8c815a84030cec85201e373b2121d096ce0b5225e13382d709096a60d9274b12983671308d,
  0x10910ac82811190b523551eb084f580b41ab080d584031a748d201e369d2321d096ce0b5225e13382d709096a60d9274b12983671308d,
  0x1451140b268a5cca86655859902e6a1940171501332830c6c8d201e371b2321d096a358d225e128d63709096a21d9274b12887671308d,
  0x20510ac82811190b523551dd084ee80b41ab080d584033ce1b1201e37386c21d096a358d225e128d63709096a21d9274b12887671308d,
  0x10510ac82811190b523551dd084ee80b41ab080d584032b218d201e36c86321d09682d8d225e120b63709096821b9274b12086e71308d,
  0xa08628c82810a119d429d1d9832a6a81623a880ec44030ce988051e373a6201d316ce0b1205e37382c25d096a3588951e0e8d626c1316,
  0x228a180b25868cc1d621d55983466a8861c05502529830ca98c051e372a6301d316a348d205e368d2325d096ca0b4951e0f282d6c1316,
  0x204a06c82810a115e0a9d1eb032b588162c68816344031cea84051e373aa101d316834ad205e360d2b25d09682ad4951e0e0ab56c1316,
  0x2206100b25868ca1e0e1d56943474a8862505312829831ca1ac051e37286b01d316834ad205e360d2b25d09682ad4951e0e0ab56c1316,
  0x108a06c82810a115e0a9d1eb032b588162c68816344033c6a8c051e371aa301d316833b1205e360cec25d09682ad4951e0e0ab56c1316,
  0x8086100b25868ca1e0e1d56b0347588862505312829833a7388051e369ce201d316833b1205e360cec25d09682ad4951e0e0ab56c1316,
  0x206100b25868ca1e0e1d56943474a8862505312829832a628c051e3698a301d31682c8d205e360b2325d096822b4951e0e08ad6c1316,
  0xa08628c82810a039d429ce59832a6a81623a880ec44030d298804de374a6201d2d6d20ad205e37482b25d096a358894de128d627012d6,
  0x228a180b25868e81d819d55983466a8861c05502529830ca99004de372a6401d2d6a3391205e368ce425d096ca0b494de13282d7012d6,
  0x204a06c82810a035e0a9ce5d032ae88162c68816344031ab48404de36ad2101d2d6ce0b1205e37382c25d096aa0d494de12a8357012d6,
  0x108a06c82810a035e0a9ce6b032b588162c68816344033c62b004de3718ac01d2d6a348d205e368d2325d096a22d494de1288b57012d6,
  0x8086100b25868d81e119d56b0347588862505312829833a748804de369d2201d2d6834ad205e360d2b25d09682ad494de120ab57012d6,
  0x2206100b25868d81e119d56943474a8862505312829831ca1b004de37286c01d2d6833b1205e360cec25d09682ad494de120ab57012d6,
  0x206100b25868d81e119d56943474a8862505312829832a629004de3698a401d2d682b91205e360ae425d096822b494de1208ad7012d6,
  0x201305445862189e16188dc1e94b0b4a832084ec04276027d298804de374a6201d2d6d20ad205e37482b25d096a368897540e8da26c150d,
  0x201305445862189e16188dc1d98b0a6a832084ec04276028ca99004de372a6401d2d6a3391205e368ce425d096ca0b897540f282e6c150d]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
theorem part3_ok : part3.all (fun z => test data z && usedIx.contains ((z >>> 252) % 2048)) = true := by decide +kernel
def part4 : List Nat := [
  0x81295860c2431191560b531dd022ee81162c68816344027ab48404de36ad2101d2d6ce0b1205e37382c25d096aa0d897540ea8366c150d,
  0x81295860c2431191560b531eb022f581162c68816344028c62b004de3718ac01d2d6a348d205e368d2325d096a22d897540e88b66c150d,
  0x51305445862189e129855c1dd0b0ae8832084ec0427604ea748804de369d2201d2d6834ad205e360d2b25d09682ad897540e0ab66c150d,
  0x441295860c24315911619531e9422f4a1162c6881634404eca1b004de37286c01d2d6833b1205e360cec25d09682ad897540e0ab66c150d,
  0x41295860c2431191560b531eb022f581162c68816344026a629004de3698a401d2d682b91205e360ae425d096822b897540e08ae6c150d,
  0x2210a01965046661582b396b1a0758d021942500d71035d2b84049e374ae101d296d20b4949e0f482d6c1296aa0d897540ea8366c150d,
  0x2210305041962645d8296b59990a6ac220b0ac04455835c6b90049e371ae401d296a3590949e0e8d646c1296a22d897540e88b66c150d,
  0x808118c10882e528612e4ce942674a5062c08b16045834ce1b0049e37386c01d296835b0949e0e0d6c6c129682ad897540e0ab66c150d,
  0x2210305041962645d8296b5d190ae8c220b0ac04455834a748c049e369d2301d296834b4949e0e0d2d6c129682ad897540e0ab66c150d,
  0x2210a019650463c1562c396b1a0758d021942500d71035cec84049e373b2101d296ce0b4949e13382d701296aa0d8975312a8367014cd,
  0x22103050419622c5d6298b59990a6ac220b0ac04455835c6c8c049e371b2301d296a358c949e128d63701296a22d897531288b67014cd,
  0x808118c10882e1a860ee50e942674a5062c08b16045834d21ac049e37486b01d296835ac949e120d6b70129682ad89753120ab67014cd,
  0x22103050419622c5d6298b5d190ae8c220b0ac04455834a7390049e369ce401d296833b4949e120ced70129682ad89753120ab67014cd,
  0x20130544586218b3161a8cc1e94b0b4a832084ec04276027d698804de335a6201c2d6d60ad205e33582b25c096a368897150e8da26c154c,
  0x20130544586218b3161a8cc1d98b0a6a832084ec04276028ca99404de332a6501c2d6a3395205e328ce525c096ca0b897150f282e6c154c,
  0x81295860c24310b1560b435dd022ee81162c68816344027ab58404de32ad6101c2d6ce0b5205e33382d25c096aa0d897150ea8366c154c,
  0x81295860c24310b1560b435eb022f581162c68816344028c62b404de3318ad01c2d6a358d205e328d6325c096a22d897150e88b66c154c,
  0x5130544586218b3129a54c1dd0b0ae8832084ec0427604ea758804de329d6201c2d6835ad205e320d6b25c09682ad897150e0ab66c154c,
  0x441295860c24314b11619435e9422f4a1162c6881634404eca1b404de33286d01c2d6833b5205e320ced25c09682ad897150e0ab66c154c,
  0x41295860c24310b1560b435eb022f581162c68816344026a629404de3298a501c2d682b95205e320ae525c096822b897150e08ae6c154c,
  0x2210a019650474615a23396b1a0758d021942500d71035d6b84049e335ae101c296d60b0949e0f582c6c1296aa0d897150ea8366c154c,
  0x2210305041963445da216b59990a6ac220b0ac04455835c6b94049e331ae501c296a3494949e0e8d256c1296a22d897150e88b66c154c,
  0x2210305041963445da216b5d190ae8c220b0ac04455834a758c049e329d6301c296835b0949e0e0d6c6c129682ad897150e0ab66c154c,
  0x808118c10882ec2861664ce942674a5062c08b16045834ce1b4049e33386d01c296834b4949e0e0d2d6c129682ad897150e0ab66c154c,
  0x1088184300a31a3460b58ceb034758886252c212a0c834cea84051e373aa101d316835b1129e0e0d6c6ca05682ad9174c0e0ab66d404d,
  0x2050144200b30159d43172dd182ae8c1419b020d510835c6a8c051e371aa301d316835b1129e0e0d6c6ca05682ad9174c0e0ab66d404d,
  0x2050840b242108795433365d1846e8c840b95009c34035cea84051e373aa101d316834b5129e0e0d2d6ca05682ad9174c0e0ab66d404d,
  0x2050144200b30159d43172dd182ae8c1419b020d510834c6a8c051e371aa301d316834b5129e0e0d2d6ca05682ad9174c0e0ab66d404d]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
theorem part4_ok : part4.all (fun z => test data z && usedIx.contains ((z >>> 252) % 2048)) = true := by decide +kernel
def part5 : List Nat := [
  0x8041024202186b5a054c785990666a58408b1a0d116033d6988851e0f5a626c0316d60b1129e0f582c6ca056a3689174c0e8da26d404d,
  0x1201024202186b5a054c786950674a58408b1a0d116031ca994851e0f2a656c0316a3495129e0e8d256ca056ca0b9174c0f282e6d404d,
  0x205518810c830358d43466eb086b584341394109ca0833ab584851e0ead616c0316d20b5129e0f482d6ca056aa0d9174c0ea8366d404d,
  0x109518810c830358d43466dd086ae84341394109ca0831c62b4851e0f18ad6c0316a3591129e0e8d646ca056a22d9174c0e88b66d404d,
  0x1104154810c830354e0b466eb086b5843415701113a0830a7588851e0e9d626c0316835b1129e0e0d6c6ca05682ad9174c0e0ab66d404d,
  0x14550442021873560a8c785990666a584088ea05a16030ca1b4851e0f286d6c0316834b5129e0e0d2d6ca05682ad9174c0e0ab66d404d,
  0x105518810c830358d43466dd086ae84341394109ca0832a6294851e0e98a56c031682c95129e0e0b256ca056822b9174c0e08ae6d404d,
  0x8045100b268a5d99051d3859902e6a1940195309832833d2b89101e374ae221d056d20b5129e0f482d6ca056a3689174c0e8da26d404d,
  0x1205100b268a5d99051d3869502f4a1940195309832831cab91101e372ae421d056a3591129e0e8d646ca056ca0b9174c0f282e6d404d,
  0x1104544c82811183560b52e5d084ee80b42a8c815a84030d2b89101e374ae221d056d20b5129e0f482d6ca056aa0d9174c0ea8366d404d,
  0x1451140b268a5e95089d3859902e6a1940171501332830cab91101e372ae421d056a3591129e0e8d646ca056a22d9174c0e88b66d404d,
  0x20510ac82811183954352e5d084ee80b41ab080d584033d2a8d101e374aa321d056835b1129e0e0d6c6ca05682ad9174c0e0ab66d404d,
  0x10910ac82811183954352e5d084ee80b41ab080d584031cea91101e373aa421d056834b5129e0e0d2d6ca05682ad9174c0e0ab66d404d,
  0x10510ac82811183954352e5d084ee80b41ab080d584032ae291101e36b8a421d05682d91129e0e0b646ca056822b9174c0e08ae6d404d,
  0x2050840b24210b19543435eb184758c840b95009c34035ab48404de36ad2101d2d6ce0b5129e13382d70a056aa0d9174b12a83671304d,
  0x2050144200b30239d4318edd182ae8c1419b020d510835c62b004de3718ac01d2d6a358d129e128d6370a056a22d9174b1288b671304d,
  0x1088184300a3195460b570eb034758886252c212a0c834d2a8404de374aa101d2d6835ad129e120d6b70a05682ad9174b120ab671304d,
  0x2050144200b30239d4318edd182ae8c1419b020d510834c6a9004de371aa401d2d6833b5129e120ced70a05682ad9174b120ab671304d,
  0x8041024202186a7a054b985990666a58408b1a0d116033d698884de135a627002d6d60ad129e13582b70a056a3689174b128da271304d,
  0x1201024202186a7a054b986950674a58408b1a0d116031ca99484de132a657002d6a3395129e128ce570a056ca0b9174b13282e71304d,
  0x205518810c830278d43386eb086b584341394109ca0833ab58484de12ad617002d6ce0b5129e13382d70a056aa0d9174b12a83671304d,
  0x109518810c830278d43386dd086ae84341394109ca0831c62b484de1318ad7002d6a358d129e128d6370a056a22d9174b1288b671304d,
  0x1104154810c830274e0b386eb086b5843415701113a0830a758884de129d627002d6835ad129e120d6b70a05682ad9174b120ab671304d,
  0x14550442021872760a8b985990666a584088ea05a16030ca1b484de13286d7002d6833b5129e120ced70a05682ad9174b120ab671304d,
  0x105518810c830278d43386dd086ae84341394109ca0832a629484de1298a57002d682b95129e120ae570a056822b9174b1208ae71304d,
  0x8045100b268a5cb904e53859902e6a1940195309832833cec89101e373b2221d056ce0b5129e13382d70a056a3689174b128da271304d,
  0x1205100b268a5cb904e53869502f4a1940195309832831cac8d101e372b2321d056a358d129e128d6370a056ca0b9174b13282e71304d,
  0x1104544c82811191560b531dd084ee80b42a8c815a84030cec89101e373b2221d056ce0b5129e13382d70a056aa0d9174b12a83671304d]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
theorem part5_ok : part5.all (fun z => test data z && usedIx.contains ((z >>> 252) % 2048)) = true := by decide +kernel
def part6 : List Nat := [
  0x10910ac828111919543531eb084f580b41ab080d584031ab48d101e36ad2321d056ce0b5129e13382d70a056aa0d9174b12a83671304d,
  0x1451140b268a5cd506a53859902e6a1940171501332830cac8d101e372b2321d056a358d129e128d6370a056a22d9174b1288b671304d,
  0x20510ac828111919543531dd084ee80b41ab080d584033ce2b1101e3738ac21d056a358d129e128d6370a056a22d9174b1288b671304d,
  0x10510ac828111919543531dd084ee80b41ab080d584032b228d101e36c8a321d05682d8d129e120b6370a056822b9174b1208ae71304d,
  0x12080650421884a732e0cae9582b4ac14086ac04356033c6c8d201e371b2321d096c62b484de1318ad7002d6a358d225e128d63709096,
  0x80480650421884a732e0cad9982a6ac14086ac04356031cec85201e373b2121d096ab58484de12ad617002d6ce0b5225e13382d709096,
  0x84142050421884c6b660cacb982a5cc1408aa30c856030d21ad201e37486b21d096a758884de129d627002d6835ad225e120d6b709096,
  0x1020850114586b112ba50d1cb98465cc841505c101a9830a7391201e369ce421d096ca1b484de13286d7002d6833b5225e120ced709096,
  0x809418114586a9133350d1cd5846ccc841306500ca9831ce1b1201e37386c21d096aa1d484de12a8757002d682bd5225e120af5709096,
  0x221418114586a9133350d1e958474ac841306500ca9833a748d201e369d2321d096a62d484de1298b57002d682bd5225e120af5709096,
  0x801418114586a9133350d1e958474ac841306500ca9832a6b91201e369ae421d096a62b484de1298ad7002d682bb5225e120aed709096,
  0x804194810c8214c6b660ab598b0a6a8320294b09886835c6c8d201e371b2321d096c62b887531318ae7004cda358d225e128d63709096,
  0x804104c828105cc2a665196953074a98210b190d1a2035cec85201e373b2121d096ab684875312ada17004cdce0b5225e13382d709096,
  0x120820586114ccab02e6544d5066cc5840266c0438a834d21ad201e37486b21d096aa1d8875312a8767004cd835ad225e120d6b709096,
  0x804194810c8214c6b660ab5d0b0ae88320294b09886834a7391201e369ce421d096a62d887531298b67004cd833b5225e120ced709096,
  0x12080650421884b8b4e0c6e9582b4ac14086ac04356033cac8d101e372b2321d056ca1b484de13286d7002d6a358d129e128d6370a056,
  0x80480650421884b8b4e0c6d9982a6ac14086ac04356031cec89101e373b2221d056a758884de129d627002d6ce0b5129e13382d70a056,
  0x84142050421884d4b6a0c6cd582accc1408aa30c856030d2b89101e374ae221d056aa1d484de12a8757002d682bd5129e120af570a056,
  0x221418114586a91a3548d1e958474ac841306500ca9833ab48d101e36ad2321d056aa1d484de12a8757002d682bd5129e120af570a056,
  0x1020850114586b1163a88d1cb98465cc841505c101a9830cab91101e372ae421d056a62d484de1298b57002d682bd5129e120af570a056,
  0x809418114586a91a3548d1cd5846ccc841306500ca9831ce2b1101e3738ac21d056a62d484de1298b57002d682bd5129e120af570a056,
  0x801418114586a91a3548d1e958474ac841306500ca9832aab91101e36aae421d056aa1b484de12a86d7002d682bb5129e120aed70a056,
  0x804194810c8214d4b6a0a7598b0a6a8320294b09886835cac8d101e372b2321d056ca1b8875313286e7004cda358d129e128d6370a056,
  0x804104c828105cd426a518e953074a98210b190d1a2035cec89101e373b2221d056a76888753129da27004cdce0b5129e13382d70a056,
  0x120820586114ccb904e6344d5066cc5840266c0438a834d22ad101e3748ab21d056a62d887531298b67004cd835ad129e120d6b70a056,
  0x804194810c8214d4b6a0a75d0b0ae88320294b09886834ab391101e36ace421d056aa1d8875312a8767004cd833b5129e120ced70a056]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
theorem part6_ok : part6.all (fun z => test data z && usedIx.contains ((z >>> 252) % 2048)) = true := by decide +kernel
def records : List Nat := ((part0 ++ (part1 ++ part2)) ++ ((part3 ++ part4) ++ (part5 ++ part6)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
theorem pass : records.all (fun z => test data z && usedIx.contains ((z >>> 252) % 2048)) = true := by
  simp only [records, List.all_append, part0_ok, part1_ok, part2_ok, part3_ok, part4_ok, part5_ok, part6_ok, Bool.and_self]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
theorem decks : records.map deck = templates3 := rfl
theorem complete : ∀ t ∈ templates3, ∀ p g, Fits t p g → ∃ ix ∈ usedIx, ∃ a, rowOf data ix = some a ∧ Maps a p g := by
  intro t ht p g fit
  rw [← decks] at ht
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp ht
  exact test_and_ix (List.all_eq_true.mp pass z hz) fit
end J.Cut.Ordered.Tpl.RawThree
end

section
/- Relate the primitive assignments and edge tests to the actual charts. -/
namespace J.Cut.Ordered.Tpl
open Projection Orbit

def extract (s : Template) : Pattern := ⟨s.key.2.2.1,s.ties⟩

def Represents (s : Template) (P S : Fam) (mark : I → I) : Prop :=
  ∃ (a : Equiv.Perm H) (b d : Equiv.Perm I),
    (∀ h i, P (a h) (b i) = d ((chart s.key).P h i)) ∧
    ∀ e ∈ s.ties, linked P S mark b d e

variable {M m r c w : ℕ} {P S : Fam} {mark : I → I} {s : Template}

theorem represent (a : Maps (extract s) (fun h i => P h i) (fun h i => mark (S h i))) :
    Represents s P S mark := by
  obtain ⟨u,v,x,hu,hv,hx,perm,edges⟩ := a
  exact ⟨Equiv.ofBijective (act 5 u) (Finite.injective_iff_bijective.mp (bij_sound hu)),
    Equiv.ofBijective (act 6 v) (Finite.injective_iff_bijective.mp (bij_sound hv)),
    Equiv.ofBijective (act 6 x) (Finite.injective_iff_bijective.mp (bij_sound hx)),perm,edges⟩

theorem sound (fit : Encodes M P S mark) (ok : check M (extract s) m r c w = true) :
    Represents s P S mark :=
  represent (maps (p := fun h i => P h i) (g := fun h i => mark (S h i)) fit ok)

theorem batch_sound {T : Table} {L : List Template} {D : List ℕ}
    (keys : T.flatten = L.map extract)
    (ok : ∀ t ∈ D, ∀ q f, Fits t q f → ∃ a ∈ T.flatten, Maps a q f) :
    ∀ t ∈ D, ∀ P S mark, Encodes t P S mark → ∃ s ∈ L, Represents s P S mark := by
  rw [keys] at ok
  intro t ht A B f fit
  obtain ⟨a,ha,eq⟩ := ok t ht (fun h i => A h i) (fun h i => f (B h i)) fit
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ha
  exact ⟨v,hv,represent eq⟩

end J.Cut.Ordered.Tpl

namespace J.Cut.Ordered.Tpl
open Projection Orbit

/- The enumeration may permute the matchings and compress the symbol labels.
Only the forward implication for equality of labels is needed. -/
theorem realise {n : ℕ} {A B : Fam} {R C U : Seq} {L : List {t : Template // t.good}}
    (a : Deck n A B R C U) (e : Equiv.Perm H) (mark : I → I)
    (h : ∀ i j, mark i = mark j → U i = U j)
    (w : ∃ t ∈ L, Represents t.val (A ∘ e) (B ∘ e) mark) : Realises L A R C := by
  obtain ⟨t,ht,u,x,y,per,ed⟩ := w
  refine ⟨t,ht,u.trans e,x,y,per,fun f hf => ?_⟩
  obtain ⟨v,k,l,r,z⟩ := ed f hf
  change R (x f.1) + C (y f.2.1) = R (x f.2.2.1) + C (y f.2.2.2)
  change A (e v) (x f.1) = y f.2.1 at l
  change A (e k) (x f.2.2.1) = y f.2.2.2 at r
  rw [← l,← r,a.law,a.law]
  exact h _ _ z

end J.Cut.Ordered.Tpl

namespace J.Cut.Ordered
open Projection Orbit

set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
theorem usedIx_in_rules {ix : Nat} (hix : ix ∈ Tpl.RawThree.usedIx) {a : Tpl.Pattern}
    (hr : Tpl.RawThree.rowOf Tpl.RawThree.data ix = some a) :
    ∃ s ∈ Orbit.rules, a = Tpl.extract s.val := by
  simp only [Tpl.RawThree.usedIx, List.mem_cons, List.not_mem_nil, or_false] at hix
  rcases hix with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hrow : Tpl.RawThree.rowOf Tpl.RawThree.data 4 = some (Tpl.extract Orbit.t3_8) := rfl
    exact ⟨⟨Orbit.t3_8, Orbit.t3_8_ok⟩, by simp [Orbit.rules], Option.some.inj (hr.symm.trans hrow)⟩
  · have hrow : Tpl.RawThree.rowOf Tpl.RawThree.data 18 = some (Tpl.extract Orbit.t3_28) := rfl
    exact ⟨⟨Orbit.t3_28, Orbit.t3_28_ok⟩, by simp [Orbit.rules], Option.some.inj (hr.symm.trans hrow)⟩
  · have hrow : Tpl.RawThree.rowOf Tpl.RawThree.data 38 = some (Tpl.extract Orbit.t3_20) := rfl
    exact ⟨⟨Orbit.t3_20, Orbit.t3_20_ok⟩, by simp [Orbit.rules], Option.some.inj (hr.symm.trans hrow)⟩
  · have hrow : Tpl.RawThree.rowOf Tpl.RawThree.data 39 = some (Tpl.extract Orbit.t3_21) := rfl
    exact ⟨⟨Orbit.t3_21, Orbit.t3_21_ok⟩, by simp [Orbit.rules], Option.some.inj (hr.symm.trans hrow)⟩
  · have hrow : Tpl.RawThree.rowOf Tpl.RawThree.data 40 = some (Tpl.extract Orbit.t3_22) := rfl
    exact ⟨⟨Orbit.t3_22, Orbit.t3_22_ok⟩, by simp [Orbit.rules], Option.some.inj (hr.symm.trans hrow)⟩
  · have hrow : Tpl.RawThree.rowOf Tpl.RawThree.data 41 = some (Tpl.extract Orbit.t3_26) := rfl
    exact ⟨⟨Orbit.t3_26, Orbit.t3_26_ok⟩, by simp [Orbit.rules], Option.some.inj (hr.symm.trans hrow)⟩
  · have hrow : Tpl.RawThree.rowOf Tpl.RawThree.data 47 = some (Tpl.extract Orbit.t3_27) := rfl
    exact ⟨⟨Orbit.t3_27, Orbit.t3_27_ok⟩, by simp [Orbit.rules], Option.some.inj (hr.symm.trans hrow)⟩
  · have hrow : Tpl.RawThree.rowOf Tpl.RawThree.data 48 = some (Tpl.extract Orbit.t3_54) := rfl
    exact ⟨⟨Orbit.t3_54, Orbit.t3_54_ok⟩, by simp [Orbit.rules], Option.some.inj (hr.symm.trans hrow)⟩
  · have hrow : Tpl.RawThree.rowOf Tpl.RawThree.data 49 = some (Tpl.extract Orbit.t3_55) := rfl
    exact ⟨⟨Orbit.t3_55, Orbit.t3_55_ok⟩, by simp [Orbit.rules], Option.some.inj (hr.symm.trans hrow)⟩
  · have hrow : Tpl.RawThree.rowOf Tpl.RawThree.data 50 = some (Tpl.extract Orbit.t3_53) := rfl
    exact ⟨⟨Orbit.t3_53, Orbit.t3_53_ok⟩, by simp [Orbit.rules], Option.some.inj (hr.symm.trans hrow)⟩
  · have hrow : Tpl.RawThree.rowOf Tpl.RawThree.data 51 = some (Tpl.extract Orbit.t3_56) := rfl
    exact ⟨⟨Orbit.t3_56, Orbit.t3_56_ok⟩, by simp [Orbit.rules], Option.some.inj (hr.symm.trans hrow)⟩
  · have hrow : Tpl.RawThree.rowOf Tpl.RawThree.data 52 = some (Tpl.extract Orbit.t3_0) := rfl
    exact ⟨⟨Orbit.t3_0, Orbit.t3_0_ok⟩, by simp [Orbit.rules], Option.some.inj (hr.symm.trans hrow)⟩
  · have hrow : Tpl.RawThree.rowOf Tpl.RawThree.data 53 = some (Tpl.extract Orbit.t3_7) := rfl
    exact ⟨⟨Orbit.t3_7, Orbit.t3_7_ok⟩, by simp [Orbit.rules], Option.some.inj (hr.symm.trans hrow)⟩
  · have hrow : Tpl.RawThree.rowOf Tpl.RawThree.data 60 = some (Tpl.extract Orbit.t3_9) := rfl
    exact ⟨⟨Orbit.t3_9, Orbit.t3_9_ok⟩, by simp [Orbit.rules], Option.some.inj (hr.symm.trans hrow)⟩
  · have hrow : Tpl.RawThree.rowOf Tpl.RawThree.data 61 = some (Tpl.extract Orbit.t3_10) := rfl
    exact ⟨⟨Orbit.t3_10, Orbit.t3_10_ok⟩, by simp [Orbit.rules], Option.some.inj (hr.symm.trans hrow)⟩
  · have hrow : Tpl.RawThree.rowOf Tpl.RawThree.data 62 = some (Tpl.extract Orbit.t3_11) := rfl
    exact ⟨⟨Orbit.t3_11, Orbit.t3_11_ok⟩, by simp [Orbit.rules], Option.some.inj (hr.symm.trans hrow)⟩
  · have hrow : Tpl.RawThree.rowOf Tpl.RawThree.data 63 = some (Tpl.extract Orbit.t3_12) := rfl
    exact ⟨⟨Orbit.t3_12, Orbit.t3_12_ok⟩, by simp [Orbit.rules], Option.some.inj (hr.symm.trans hrow)⟩
  · have hrow : Tpl.RawThree.rowOf Tpl.RawThree.data 64 = some (Tpl.extract Orbit.t3_13) := rfl
    exact ⟨⟨Orbit.t3_13, Orbit.t3_13_ok⟩, by simp [Orbit.rules], Option.some.inj (hr.symm.trans hrow)⟩
  · have hrow : Tpl.RawThree.rowOf Tpl.RawThree.data 65 = some (Tpl.extract Orbit.t3_14) := rfl
    exact ⟨⟨Orbit.t3_14, Orbit.t3_14_ok⟩, by simp [Orbit.rules], Option.some.inj (hr.symm.trans hrow)⟩
  · have hrow : Tpl.RawThree.rowOf Tpl.RawThree.data 66 = some (Tpl.extract Orbit.t3_29) := rfl
    exact ⟨⟨Orbit.t3_29, Orbit.t3_29_ok⟩, by simp [Orbit.rules], Option.some.inj (hr.symm.trans hrow)⟩
  · have hrow : Tpl.RawThree.rowOf Tpl.RawThree.data 67 = some (Tpl.extract Orbit.t3_30) := rfl
    exact ⟨⟨Orbit.t3_30, Orbit.t3_30_ok⟩, by simp [Orbit.rules], Option.some.inj (hr.symm.trans hrow)⟩
  · have hrow : Tpl.RawThree.rowOf Tpl.RawThree.data 68 = some (Tpl.extract Orbit.t3_31) := rfl
    exact ⟨⟨Orbit.t3_31, Orbit.t3_31_ok⟩, by simp [Orbit.rules], Option.some.inj (hr.symm.trans hrow)⟩
  · have hrow : Tpl.RawThree.rowOf Tpl.RawThree.data 69 = some (Tpl.extract Orbit.t3_32) := rfl
    exact ⟨⟨Orbit.t3_32, Orbit.t3_32_ok⟩, by simp [Orbit.rules], Option.some.inj (hr.symm.trans hrow)⟩
  · have hrow : Tpl.RawThree.rowOf Tpl.RawThree.data 70 = some (Tpl.extract Orbit.t3_33) := rfl
    exact ⟨⟨Orbit.t3_33, Orbit.t3_33_ok⟩, by simp [Orbit.rules], Option.some.inj (hr.symm.trans hrow)⟩
  · have hrow : Tpl.RawThree.rowOf Tpl.RawThree.data 71 = some (Tpl.extract Orbit.t3_34) := rfl
    exact ⟨⟨Orbit.t3_34, Orbit.t3_34_ok⟩, by simp [Orbit.rules], Option.some.inj (hr.symm.trans hrow)⟩
  · have hrow : Tpl.RawThree.rowOf Tpl.RawThree.data 78 = some (Tpl.extract Orbit.t3_23) := rfl
    exact ⟨⟨Orbit.t3_23, Orbit.t3_23_ok⟩, by simp [Orbit.rules], Option.some.inj (hr.symm.trans hrow)⟩
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
theorem templates3_sound : ∀ M ∈ templates3, ∀ P S mark, Encodes M P S mark →
    ∃ s ∈ Orbit.rules, ∃ (m : Equiv.Perm H) (r c : Equiv.Perm I),
      (∀ h i, P (m h) (r i) = c ((chart s.val.key).P h i)) ∧
      ∀ e ∈ s.val.ties, linked P S mark r c e := by
  intro M hm P S mark fit
  obtain ⟨ix, hix, a, ha, eq⟩ := Tpl.RawThree.complete M hm (fun h i => P h i) (fun h i => mark (S h i)) fit
  obtain ⟨s, hs, rfl⟩ := usedIx_in_rules hix ha
  exact ⟨s, hs, Tpl.represent eq⟩

variable {P S : Fam} {R C U : Seq}

set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
theorem templates3_realises (a : Deck 4 P S R C U) (e : Equiv.Perm H)
    (mark : I → I) (h : ∀ i j, mark i = mark j → U i = U j)
    (m : ℕ) (fit : Encodes m (P ∘ e) (S ∘ e) mark)
    (hm : m ∈ templates3) : Realises Orbit.rules P R C :=
  Tpl.realise a e mark h (templates3_sound m hm _ _ _ fit)


end J.Cut.Ordered
end

section
namespace J.Cut.Ordered
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
def q3 : List Nat := [
  5842107564656932987986049823964487020732070784935675592702888389396224884877,
  5616006354335799275410203253607006891750934263776006869899017654660087234701,
  5842107564656932987986049823964487020732949905697536470594662741818116751501,
  5616006354335799275410203253607006891738994577149803318996779938046486069389,
  5840368324577061285159280982759450761628057570529069780230357118402270412941,
  5727317719416631454863690352284548358421699270975262617933083776790150594701,
  4808557245731868734844882579532869461668848823404849492627836240272009543821,
  5955185835476531290213231123434077157381070458832782950960456037408982253709,
  5616034019994942042610187508299387416004981889791652081818084297352047050893,
  5955185835476531290213231123434077157381949579594643828852230389830874120333,
  4729021579505694023005965982639633606310891811271197969420828672522013458573,
  5713431464440850874235876112478645525473241387570373256506011317410988900493,
  5616034019994942042610187508299387415993042203165448530915846580738445885581,
  4808584911391011502044866834225249985922896449420494704546902882963969360013,
  5842107564656936934560088747182523377633541763586300195472973460685351370893,
  5616006354336026655420513265726831983551204925861067684206676176002949660813,
  5842107564656936934560088747182523377633541763586300395361892243447502160013,
  5616006354336026655420513265726831983551204925861064969436244335698390106253,
  5840368324577545317028245750095666807362251053746042760606580606398932795533,
  5727317719417090177458458040523924618252917936212365392728367846970360676493,
  4808557245732121424129389670749534339383849988076057020694154006276699144333,
  5842107623436001280056850855782141190863188173425202046227319151386552250509,
  5616006413114867567481004285424661061882051652265533323423448416650414600333,
  5842107623436001280056850855782141190864067294187062924119093503808444117133,
  5616006413114867567481004285424661061870111965639329772521210700036813435021,
  5840368383356129577230082014577104931759174959018596233754787880392597778573,
  5727317778195699746934491384102202528552816659464789071457514538780477960333,
  4808557304510937026915683611350523631799966211894375946152267002262336909453,
  5955185770062788623023327329647587243178715834255302681656080193026392141965,
  5616033954581199375420283714512897501802627265214171812513708452969456939149,
  5955185770062788623023327329647587243179594955017163559547854545448284008589,
  4729021514091951355816062188853143692108537186693717700116452828139423346829,
  5713431399027108207045972318692155611270886762992892987201635473028398788749,
  5616033954581199375420283714512897501790687578587968261611470736355855773837,
  4808584845977268834854963040438760071720541824843014435242527038581379248269,
  5955185770062792575874444043009478334403893290417307137167532143676924965005,
  5616033954581427157165080846137465449579988718747484955681162492174343942285,
  5955185770062792575874444043009478334403893290417307337056450926439075754125,
  4729021514091702215925208111246636924301962885506732973207351395354395357325,
  5713431399027357738948282565165570250070559762385419242046297795251210891405,
  5616033954581427157165080846137465449579988718747482240910730651869784387725,
  4808584845977521925873957251160167805412633780962474292168640322448093425805,
  5955185770062792575874444043009478334403893290417307137156342391850815759684,
  5616033954581427157165080846137465449579988718747484955669972740348234736964,
  5955185770062792575874444043009478334403893290417307337045261174612966548804,
  4729021514091702215925208111246636924301962885506732973196161643528286152004,
  5713431399027357738948282565165570250070559762385419242035108043425101686084,
  5616033954581427157165080846137465449579988718747482240899540900043675182404,
  4808584845977521925873957251160167805412633780962474292157450570621984220484,
  5845676064077388310734609251196007447901144192037671098323760015861678384452,
  5732625458917182309332699089876580127794707308146758885672691821496901608772,
  5845676064077641805225728384878220055344916252625067592597806561930775405892,
  5732625458917186665655940726199276092756272256454100277459147590036181787972,
  5956987429158705327263673206521863707745002111439221613899595866693241185604,
  5730886218837795048124097838361094160687520914910129125684161740429029320004,
  5842107564656936934560088747182523377633541763586300195462936903042733221187,
  5616006354336026655420513265726831983551204925861067684196639618360331511107,
  5842107564656936934560088747182523377633541763586300395351855685804884010307,
  5616006354336026655420513265726831983551204925861064969426207778055771956547,
  5840368324577545317028245750095666807362251053746042760596544048756314645827,
  5727317719417090177458458040523924618252917936212365392718331289327742526787,
  4808557245732121424129389670749534339383849988076057020684117448634080994627,
  5845672374265434660513881892018148647702870553658258295320371943457504142659,
  5732621769105228659111971730698721327596433669767346082669303749092727366979,
  5845676064077641805225728384878220403708989393005184024113867198856583750979,
  5732625458917186665655940726199276441120345396834216708975208226961990133059,
  5956987429158705327263673206521864056109075251819338045391461314843234051395,
  5730886218837795048124097838361094509051594055290245557176027188579022185795,
  4730791812014844857038218990180310926403217200340819860334262359023197470925,
  5713462456870885329093179529851313810323206095798439498058302558007741235405,
  4730791812015068290474490079082099661327736277226901023676308056331684004045,
  5713462456871108762529450618753102545247725172684520661400348255316227768525,
  4730791812015068290474490028278804032875685749650008445625149171402740711629,
  5713462456871108762529450567949806916795674645107628083349189370387284476109,
  4730791812015068290474490028278804032887236987567480144964995609955152543949,
  5713462456871108762529450567949806916807225883025099782689035808939696308429,
  5713462456870885329080026806136983158207403290049564017409259602009158697165,
  5713462456870885329080026856939864780076045256319253099964038981553024778445,
  5713462456870885329080026806136983158218954527967035716749106040561570529485,
  5713462456870885329080026856939864780087596494236724799303885420105436610765,
  4730791818753186020305167498542384122277140099775130102411412454683416842316,
  5713462463609226492360128038213387006197128995232749740135452653667960606796,
  4730791818753409453741438587444172857201659176661211265753458151991903375436,
  5713462463609449925796399127115175741121648072118830903477498350976447139916,
  4730791818753409453741438536641090631221364061446195095941669077872599224396,
  5713462463609449925796399076312093515141352956903814733665709276857142988876,
  4730791818753409453741438536641090631232915299363666795281515516425011056716,
  5713462463609449925796399076312093515152904194821286433005555715409554821196,
  5713462463609226491311897670158264390699400972157067510412368732706493550668,
  5713462463609226491311897720961146012568042938426756592967148112250359631948,
  5713462463609226491311897670158264390710952210074539209752215171258905382988,
  5713462463609226491311897720961146012579594176344228292306994550802771464268,
  5845648888451173527621302641147106941303347817600979418915238658210301515076,
  5619547678130487077375407679649772252201146044394680502923297475421755184452,
  5939567852738273814909108384618665494470379856689382154294964617742660703556,
  4727317517402815462465189265649549992704769553454728714139510715232807589188,
  5845648888451401311103737576227736906867054268759034781522378722392817833284,
  5619547678130491031964162196467725361185599756583670487739998841061610657092,
  5939567852738548657823253513644981936947392095722559036260871828791920203076,
  4727317517402591238128760741235056906907900243761826962233450368754084779332,
  5956960253532464833141682397871380559267140127573188802823015387125653476676,
  5617808438051099414432319308629543429116848415039699335963860351424828052804,
  5826517247578093518253465804163156352478554895364434165425920069486546556228,
  4729056757481982855660603629073238838976651585305798118826479300369252652356,
  5845644767385385494658895753994924776474653833346150950662087359373044127043,
  5619543557064699044413000792497590087372452060139852034670146176584497796419,
  5939563731672485781946701497466483329641685872434553686041813318905403315523,
  4727313396337027429502782378497367827876075569199900245886359416395550201155,
  5845648888451401311103737576227737255231127409139151213037286719288996042051,
  5619547678130491031964162196467725709549672896963786919254906837957788865859,
  5939567852738548657823253513644982285311465236102675467775779825688098411843,
  4727317517402591238128760741235057255271973384141943393748358365650262988099,
  5956960253532464833141682397871380907631213267953305234316033475305276478787,
  5617808438051099414432319308629543777480921555419815767456878439604451054915,
  5826517247578093518253465804163156700842628035744550596918938157666169558339,
  4729056757481982855660603629073239187340724725685914550319497388548875654467]
def wit3 : List Nat := [
  132560044725262,
  132560044725262,
  132560044725262,
  132560044725262,
  132560044725262,
  132560044725262,
  132560044725262,
  132560044725262,
  132560044725262,
  132560044725262,
  132560044725262,
  132560044725262,
  132560044725262,
  132560044725262,
  169890035368711,
  4963008808327,
  102888545460935,
  4963008808327,
  169821550772935,
  102888528421575,
  4963008808327,
  132560044725262,
  132560044725262,
  132560044725262,
  132560044725262,
  132560044725262,
  132560044725262,
  132560044725262,
  132560044725262,
  132560044725262,
  132560044725262,
  132560044725262,
  132560044725262,
  132560044725262,
  132560044725262,
  169890035368711,
  4963008808327,
  102888545460935,
  169821533733575,
  102888528421575,
  4963008808327,
  4963008808327,
  68535919870535,
  68535919870535,
  68535919870535,
  68535919870535,
  68535919870535,
  68535919870535,
  68535919870535,
  94660543525194,
  68202027553474,
  128329547518208,
  127642186027520,
  35260668056960,
  35260668056960,
  68535919870535,
  68535919870535,
  68535919870535,
  68535919870535,
  68535919870535,
  68535919870535,
  68535919870535,
  66285408211650,
  20141391087074,
  35260668056960,
  35260668056960,
  128329547518208,
  127642186027520,
  72155907004935,
  73118214559815,
  72637060782599,
  73118214558919,
  72637060782599,
  73118214559367,
  72637060782599,
  73118214559367,
  73118214559815,
  73118214559815,
  73118214559815,
  73118214559815,
  6131529581255,
  7093835301575,
  6612683358919,
  7093831631559,
  6612683358919,
  7093833466567,
  6612683358919,
  7093833466567,
  7093835301575,
  7093835301575,
  7093835301575,
  7093835301575,
  94660543525194,
  68202027553474,
  134294033672769,
  19208421404812,
  128329547518208,
  127642186027520,
  127642186027520,
  128329530478848,
  35260668056960,
  35260668056960,
  35260668056960,
  165415751348480,
  66285408211650,
  20141391087074,
  33606157293726,
  103843217662208,
  35260668056960,
  35260668056960,
  35260668056960,
  165415751348480,
  128329547518208,
  127642186027520,
  127642186027520,
  128329530478848]
end J.Cut.Ordered
end

section
namespace J.Cut.Ordered.Cycle
def pos (w i : Nat) := (w >>> (6*i)) % 64 % 42
def row (w i : Nat) := pos w i % 7
def col (m w i : Nat) := (m >>> (6 * pos w i)) % 8
def sym (m w i : Nat) := (m >>> (6 * pos w i)) % 64 / 8

/- Compare a cell with the next row and previous symbol in the other matching.
At position zero the column must differ. The other three columns must agree. -/
def step (m w i : Nat) : Bool :=
  (row w i == row w (4+(i+1)%4)) &&
  (sym m w i == sym m w (4+(i+3)%4)) &&
  ((col m w i == col m w (4+i)) == (i != 0))

def check (m w : Nat) : Bool :=
  step m w 0 && step m w 1 && step m w 2 && step m w 3

def run : List Nat → List Nat → Bool
  | [], [] => true
  | x::xs, y::ys => check x y && run xs ys
  | _, _ => false

theorem sound {ms ws : List Nat} (h : run ms ws = true) (m : Nat) (hm : m ∈ ms) :
    ∃ w, check m w = true := by
  induction ms generalizing ws with
  | nil => contradiction
  | cons x xs ih =>
    cases ws with
    | nil => contradiction
    | cons y ys =>
      rw [run, Bool.and_eq_true] at h
      obtain ⟨h₁,h₂⟩ := h
      rcases List.mem_cons.mp hm with rfl | hn
      · exact ⟨y,h₁⟩
      · exact ih h₂ hn
end J.Cut.Ordered.Cycle
end

section
namespace J.Cut.Ordered.Cycle

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem pass3 : run q3 wit3 = true := by decide +kernel
end J.Cut.Ordered.Cycle
end

section
namespace J.Cut.Ordered.Cycle

abbrev Ix := Fin 6 × Fin 7
def plus (i : Fin 4) : Fin 4 := ⟨(i.val+1)%4, Nat.mod_lt _ (by decide)⟩
def minus (i : Fin 4) : Fin 4 := ⟨(i.val+3)%4, Nat.mod_lt _ (by decide)⟩
theorem plusminus : ∀ i, plus (minus i) = i := by decide
theorem minusplus : ∀ i, minus (plus i) = i := by decide

def atPos (w k : Nat) : Ix :=
  (⟨pos w k / 7, (Nat.div_lt_iff_lt_mul (by decide : 0 < 7)).mpr
    (Nat.mod_lt _ (by decide : 0 < 42))⟩,
   ⟨pos w k % 7,Nat.mod_lt _ (by decide)⟩)

def Compatible (p s : Ix → Fin 7) : Prop :=
  ∀ X Y : Fin 4 → Ix,
    (∀ i, (X i).2 = (Y (plus i)).2) →
    (∀ i, s (X i) = s (Y (minus i))) →
    (∀ i, i ≠ 0 → p (X i) = p (Y i)) →
    p (X 0) = p (Y 0)

def Fits (m : Nat) (p s : Ix → Fin 7) : Prop :=
  ∀ x : Ix, (m >>> (6*(7*x.1.val + x.2.val))) % 64 = (p x).val + 8*(s x).val

variable {p s : Ix → Fin 7} {m w : Nat}

theorem recover (fit : Fits m p s) (v k : Nat) :
    col m v k = (p (atPos v k)).val ∧ sym m v k = (s (atPos v k)).val := by
  have h := fit (atPos v k)
  have id : 7 * (atPos v k).1.val + (atPos v k).2.val = pos v k := by
    exact Nat.div_add_mod (pos v k) 7
  rw [id] at h
  unfold col sym
  have := (p (atPos v k)).isLt
  omega

theorem every (ok : check m w = true) (i : Fin 4) :
    row w i.val = row w (4+(plus i).val) ∧
    sym m w i.val = sym m w (4+(minus i).val) ∧
    ((col m w i.val == col m w (4+i.val)) = (i.val != 0)) := by
  have h : step m w i.val = true := by
    simp only [check, Bool.and_eq_true] at ok
    exact Fin.cases ok.1.1.1 (Fin.cases ok.1.1.2 (Fin.cases ok.1.2
      (Fin.cases ok.2 (fun j => Fin.elim0 j)))) i
  simp only [step, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1,h.1.2,h.2⟩

theorem collision (fit : Fits m p s) (ok : check m w = true) (nc : Compatible p s) : False := by
  have eq : p (atPos w 0) = p (atPos w 4) := by
    apply nc (fun i => atPos w i.val) (fun i => atPos w (4+i.val))
    · intro i
      exact Fin.ext (every ok i).1
    · intro i
      apply Fin.ext
      exact (recover fit w i.val).2.symm.trans
        ((every ok i).2.1.trans (recover fit w (4+(minus i).val)).2)
    · intro i hi
      have nz : i.val ≠ 0 := fun e => hi (Fin.ext e)
      have h := (every ok i).2.2
      rw [bne_iff_ne.mpr nz,beq_iff_eq] at h
      exact Fin.ext ((recover fit w i.val).1.symm.trans
        (h.trans (recover fit w (4+i.val)).1))
  have h : (col m w 0 == col m w 4) = false := (every ok 0).2.2
  rw [(recover fit w 0).1,(recover fit w 4).1,eq, beq_self_eq_true] at h
  contradiction

end J.Cut.Ordered.Cycle
end

section
namespace J.Cut.Ordered.Cycle
open Projection

def turn : Equiv.Perm (Fin 4) := ⟨plus,minus,minusplus,plusminus⟩

theorem exclude {m w : ℕ} {P S : Fam} {mark : I → I}
    (ok : check m w = true) (nc : NoCancel P S mark 4)
    (fit : Encodes m P S mark) : False := by
  let p : Ix → Fin 7 := fun x => P x.1 x.2
  let s : Ix → Fin 7 := fun x => mark (S x.1 x.2)
  have decoded : Fits m p s := fun x => fit x.1 x.2
  exact collision decoded ok (fun X Y => nc X Y turn turn.symm 0)

theorem exclude3 {m : ℕ} {P S : Fam} {mark : I → I}
    (mem : m ∈ q3) (nc : NoCancel P S mark 4)
    (fit : Encodes m P S mark) : False := by
  obtain ⟨_,ok⟩ := sound pass3 m mem
  exact exclude ok nc fit

end J.Cut.Ordered.Cycle
end

section
namespace J.Cut.Graph

def bits : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, m =>
    if m = 0 then [] else
    let i := m.log2
    i :: bits n (m &&& (2^i-1))

theorem mem_bits {n m i : Nat} (b : m < 2^n) :
    i ∈ bits n m ↔ m.testBit i = true := by
  induction n generalizing m with
  | zero =>
    have : m = 0 := by simp at b; exact b
    simp [bits,this]
  | succ n ih =>
    by_cases h : m = 0
    · simp [bits,h]
    have t : m.log2 < n+1 := (Nat.log2_lt h).mpr b
    have p : 2^m.log2 ≤ 2^n := Nat.pow_le_pow_right (by decide) (by omega)
    have a : m &&& (2^m.log2 - 1) < 2^n := by
      have q : 0 < 2^m.log2 := Nat.pow_pos (by decide)
      exact Nat.lt_of_le_of_lt Nat.and_le_right (by omega)
    simp only [bits, if_neg h, List.mem_cons, ih a, Nat.testBit_and,
      Nat.testBit_two_pow_sub_one, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro (rfl | ⟨e,_⟩)
      · exact Nat.testBit_log2 h
      · exact e
    intro e
    have l : i ≤ m.log2 := (Nat.le_log2 h).mpr (Nat.le_of_not_gt fun d => by
      rw [Nat.testBit_lt_two_pow d] at e
      contradiction)
    by_cases f : i = m.log2
    · exact Or.inl f
    · exact Or.inr ⟨e,by omega⟩

def walk (n : Nat) (G : Nat → Nat) : Nat → Nat → List (List Nat)
  | 0, _ => [[]]
  | k+1, m => (bits n m).flatMap fun i =>
    (walk n G k (m &&& G i &&& (2^i-1))).map (i :: ·)

theorem mem_walk {n m : Nat} {G : Nat → Nat} (b : m < 2^n) (xs : List Nat)
    (ord : xs.Pairwise (· > ·))
    (v : ∀ i ∈ xs, m.testBit i = true)
    (e : ∀ i ∈ xs, ∀ j ∈ xs, j < i → (G i).testBit j = true) :
    xs ∈ walk n G xs.length m := by
  induction xs generalizing m with
  | nil => simp [walk]
  | cons i xs ih =>
    obtain ⟨l,o⟩ := List.pairwise_cons.mp ord
    rw [List.length_cons, walk]
    refine List.mem_flatMap.mpr ⟨i,(mem_bits b).mpr (v i (by simp)),List.mem_map.mpr ⟨xs,?_,rfl⟩⟩
    refine ih (Nat.lt_of_le_of_lt (Nat.le_trans Nat.and_le_left Nat.and_le_left) b) o ?_ ?_
    · intro j hj
      have u := List.mem_cons_of_mem i hj
      simp only [Nat.testBit_and, Nat.testBit_two_pow_sub_one, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨v j u,e i (by simp) j u (l j hj)⟩,l j hj⟩
    · exact fun a ha c hc => e a (List.mem_cons_of_mem i ha) c (List.mem_cons_of_mem i hc)

end J.Cut.Graph
end

section
namespace J.Cut.Graph.Low
def look (table m : Nat) :=
  (table >>> (13*((m ^^^ (m-1))%5309))) &&& 8191

def scan (table n : Nat) : Nat → Nat → List Nat
  | 0, m => bits n m
  | k+1, m =>
    if m = 0 then [] else
    let i := look table m
    let r := m &&& (m-1)
    if (r ||| 2^i) = m then i :: scan table n k r
    else bits n m

theorem mem_scan {table n m j : Nat} (k : Nat) (b : m < 2^n) :
    j ∈ scan table n k m ↔ m.testBit j = true := by
  induction k generalizing m with
  | zero => exact mem_bits b
  | succ k ih =>
    by_cases h : m = 0
    · simp [scan,h]
    let r := m &&& (m-1)
    let i := look table m
    have b' : r < 2^n := Nat.lt_of_le_of_lt Nat.and_le_left b
    simp only [scan, if_neg h]
    by_cases e : r ||| 2^i = m
    · rw [if_pos e, List.mem_cons, ih b']
      have u := congrArg (fun a : Nat => a.testBit j) e
      change (r ||| 2^i).testBit j = m.testBit j at u
      rw [← u,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq]
      exact or_comm.trans (or_congr Iff.rfl eq_comm)
    · rw [if_neg e]; exact mem_bits b

def visit (table n : Nat) (G : Nat → Nat) : Nat → Nat → List (List Nat)
  | 0, _ => [[]]
  | k+1, m => (scan table n 180 m).flatMap fun i =>
    (visit table n G k (m &&& G i)).map (i :: ·)

theorem mem_visit {table n m : Nat} {G : Nat → Nat} (b : m < 2^n) (xs : List Nat)
    (ord : xs.Pairwise (· > ·)) (v : ∀ i ∈ xs, m.testBit i = true)
    (e : ∀ i ∈ xs, ∀ j ∈ xs, j < i → (G i).testBit j = true) :
    xs ∈ visit table n G xs.length m := by
  induction xs generalizing m with
  | nil => simp [visit]
  | cons i xs ih =>
    obtain ⟨l,o⟩ := List.pairwise_cons.mp ord
    rw [List.length_cons, visit]
    refine List.mem_flatMap.mpr ⟨i,(mem_scan _ b).mpr (v i (by simp)),List.mem_map.mpr ⟨xs,?_,rfl⟩⟩
    refine ih (Nat.lt_of_le_of_lt Nat.and_le_left b) o ?_ ?_
    · intro j hj
      have u := List.mem_cons_of_mem i hj
      rw [Nat.testBit_and, Bool.and_eq_true]
      exact ⟨v j u,e i (by simp) j u (l j hj)⟩
    · exact fun a ha c hc => e a (List.mem_cons_of_mem i ha) c (List.mem_cons_of_mem i hc)

end J.Cut.Graph.Low


namespace J.Cut.Graph.Census
set_option maxRecDepth 60000 in
set_option maxHeartbeats 4000000 in
def lut : Nat := 0x52ea97894ca5f31a929da0ca609d598d8e244a817f341c0fca614754eb111c6373a79c4e1704a91068bfdbe8d083cb01fda7ea620ada3ad1bd3ad9fc223e40663896a9d41ba87147c1c2e44f04aa7d788386663008cdb7d45d4d0916b9e5ca6c08043f3500330a639c90570eae8ec580a37c7593ae9544fe62248904ddc81061263941ecb5894075126137543be7151303e10b4f0ba3c409e48cc4ab5393ec20c020fa490cd13aa301193c670cd0df62880badc82d0a9218b6192079862614dd7260811e3a1fda3cd419508664a34a6440ece4c99015d59b9d613988ed0a2ac08ac88e08be8eb68df3af1b74aa53f13fa72b444e10c89191c26f122f2054840c297c863a9b0a0fa3c32d78f792851b275282d930e3b8dd6589878096c716a1d89864b8f856d296a058f0bb7e81e24b3e27a84e919deb04ac0dda9cdbb6fb114fc184d982100d0524d47e335756a758a943022a18ca0dbb19d95899a5358df77f414459e22ec0c5b90a710d0b5adc9116302d95a9b244808799837b1366185389072e521b60822f90f2050c8805c3b47c25ed429d2ca8827e19a6b6946e78ea65511a0783cb39487213252ee15e6b9ace22ca7593e927364ce8ee000051a6fcb0341515943a28e112745f95763ae9b5d1c01853b03bb8dbc9772aa4f6a7e421d3fb554b95d2b311483ec21ddb689222b48e4d329bd20f24625c920630da42645830b3d62f9489663b058cd88e3683f7b5478a82b2d8290c7c1ab04a2445236865e75324e41719184c44fa47764b0dd736cac505041e19bd12dcd2a71764450f28802622ee49764def8635fb69a5985a97400b209a90bc3b3bf4688878a4c996819d427b01bc2798b4468a0fbd65de24ad2c986f04cca749abb771e8afb29e68a8273b06287d9b34b002110d60684bc149420aa90215a3368dfbaba0949d73ef952c0f0303a3495124c23292bd1b7978d19e04d4ac964e66a75c26b62b0df86cd3fa64e6512774b3c9c582ed2208632576e4397a4e2513ed0c45f2d71f15245567ac642fe2da535ad51902c922409014dc879a1b041c0d86c4e5004c346a2539544c83c07cb95316c3727c208364c97cdb543c93250a1cfea8816152e2280ad2031184c1870d4332ace9a5a12a319105020ac19b83535b954851c35d4f2012aa66612a890b5a81f9f48798ab9395514c39631c4ca9dda5e179815f12bb5d1d08b395bb459848075a6529f4d8c89ce1fec9a0fdc8ef07400005981478e64dfcb8eb042d920ad4325660278748cea8e2a52093c9b117f70daaf15cc3af1c54db0ba74714d0830d0d13b14541de21803703a492f1ca12ab41227b881e9fa5b8043e3493fc1dd2aa8ed6e5808aa5693111156bec1fa14b088a2dbb700dc893244115dfab23a7381a691ec9be9f7107e06e919a27cb94a1320773c987289090a942c8b4d0630c0931eb41e4be642811319f463c1a202c8f1d3631fa9c701ac8400f5bdad4631e378ed0581412d939d148932f1f18d535661204a3387a22dbe28db6e88cc0a667548879274b4905d332b235a364c52b0a7d52291de8ecc964b38dd851e1b699dcb159848a0c2781e28b14ded5704b84ab1a5a4527186aab2244ff43d964d1058ae2639cd177608f25e59249c2570f8763f1b00076da7a014b355425aa8c5ba058c22c950b1354ba10bd2061da2144fd281a51141de78b5172651bdc5a1488b3ad56a27c82200e18bd09f6f5b16cf6c469881d080f72f5a7083bca5264ae8a816508d81bd045899c9dea758754d6220cddd030bd1965afb32704f3a8462a11e04e7806106308fc3f0f786ce392160420a2125d706b5eba1a279c97844374958c99059c26a4165842b9b72337602c701deaeaf524c12df389d86e39f8252c54c9a181e44e630471e51a896254586b4989dac32a26795ee2a66df619af1cce119f282026cb2f2b35582ca1b6866b218bae48de9ae7e3c564040df9375b66c380feaa3d49d00005139e03ba811ccf394638b486c2ee60811084d418d809caf1168e443e1cbd49e538a054a281c68d0d1d122fd4f0b5d8143e2d58d2464beab421dab1a4920601d7c2db0aaa9b26b6b553b8b20a8c6c93071120a2124065d41b9664679b9948d85bc10716969b102eec4f5e8a8040c930e5290d488e853a63aaa29e932105a480fc3eab9615c98b96610dd9a84f887dc084810b269f6c5f4927b6ad7b23ca0b2192c9c62884069fd93668825b430ae7a2b8972f501a24cd21999989284c131a17b0e5c0cd443d099585493a7104cb445a72a412e0c8c78614191a415df9819c7f241ae742d6f1252a94c2e51d36a9aec0673c98dd825887aa67542b09a0cca2565096b870c8206bccfa82441e738595762bd3968c3a8aa1ff0e608dc63db864cb216cef0f7e97906f2f3456a1609978960da2d75214ba1519eb3a744addce4f16718c890404a75b898b298b087d465c31963fa9cf4698ff82112695e01fbcb828f068a83a442a0000b88b3519214859f47357633809ec9721bfcb0590f96cc36082c4b0286a28e5677468141ec01d379599d87b88e31b3800034a250399936429d1805bdb871e78abd3452b9cde03b03518e2cbc936da451751cd1472395a68843c0c449d21a45eb3b238122a69307797dec304d5e3718b59d2a32c4bd623b945b412ac5c120948329ef4c71041dc89fb18eadc5c2c11094046966093fd6f30eed488aab8071db1688e59122845996695ba42a62438b11630535fa16307f0e54298473089014d171b78edd00581be63489474e922467445857b3f5941323b3afb9c581069b4b6a3ddfde9bf549cfbe38642088dc0e045091a89ad141df12e67be942961b20883bb9e9d6461d024d1263a690b6554a1949922e1899a128fe30d4a2849e09c7ae30783cc1f6be72c42145f3e44d5fe33ed82e63d2b80d153b60b32fd9e3d2033643ec0fd9b9471d5d0835e4f284171187b0fc6f6c6c1a8c80251e465e3c7a53341742402852652da6999ceca9e52343aa66176f1f2634c6ae68cd5a4a5c2440004a46821c400f888c85b37c9a7a8dc900b7484ec33117414d032c7551d5444060e49e0ee96948c905e4e99999c7ec8e5c8b470a304c64e5158a8da9f684224557c51df46bc76896925a1629675eacdd936528f4a906db4d533be70cb162014c2a1b228409684f678a1e34bac58e4cb37c0e7aae41804b9086255ddb269797148a8892719a09b55865ac8a92b0a00d2743e936cb289a54426743161dde2647a1ce6cafc5de855c1200ed25f5e22c962ad2717154ae513af880beb1fcdc46c11a780f27beda83f9d00d86d2ce82a2a881265ab2ad4631794e8211f3188fd82ca2e2a85cce64d657217450cd0be72710363447694c3428c0d8fd347a40d4a0f44634083c19f078c06a28bc13c99584737bca625a268ca448b34cec09d2ada44e27d62ac11656c03954fb17cb9d0a0076b7b1566c5c3da1ede52246a276c4116574210171ee8206f5b10cb845b6eef37cd4a504e24af76a4544cdc5956d911b403c1be000023086826845913c1c64a7656243add79359a30c41e642dde0ba81888e4f470f9acb87d8fb45eb93853633cf8925091c082a21688f05f9539f30a80c48770641c204822b90fd6e09ef45666cf4669c940465828fd8418b7e213463aebdbf81ae8a2bd787b41a30a63ce8ddc5e273308705e7496356c651b3c4177713852604a425a132c43870af11bb6ea630338503b019fdb1c11133bd9616eb08e8a92a8fb04c07cbe7582a9d947fb7224ee7e10084a5d26054d5dacd1000007a69d89d032830523138f4a2d46b5f012c9ea85469c2435e78726305f3b5c88e32b3489341dda57c03a45511366e09eeb0d0122bc83f519c50c91a003514159ec09c297966244b2b42e62ac651eb29080b6d44de66c00e10c9c60eba98f91c07d49af7013f2087315a1588084b7adfa1ec1bb05e2d9c980070662cfeb584d1ed82727549700003245147a94f0488aeeb44c823d0c4cf4911ca344dae2e1f410dcb762ef98a304432044343009acb7218e2dbc05202d2bd5f6a2d6030e456651f1257f2f675113cd7df38b0da02a916e8a16a738d6034d0e74b0e8dc8e8c01e8a9e5998b5e41840a4f8cf8c14bab1e58324757725fa5f0ad124743b9d48b1b4b224949ea1817b9bafd7e22dc52c055a71aa6d40c4d7036cb5650f1dc8158c832c75191172c94610038d14648319fc429aa04078a5aea5c6e6e61cecc9203879c5404ca9a2036237eb785d310722b5b4b874a6c5a0705e1c92c50767af49184a0222e81947a730f748a94d4f635386591d599c53b1ac31d96c0a8b0663d2906521102a2d2a05604042b87d8f90b977fb8ae9f1c62f57dacc45330de7b24d455933e33a18fbe586085868408a492c9b0b5bedd5e05f50ebc941300dac89faf6a5f43cb37b85955a664c7ed9390920289797a03a1e07f76c526d1d4c88323d2da563ac2c4034f492ccb8a33d397d24f4077d2c49c9eed22788ccd0306625507509deea1321f050c1d82c3a6b2381d7e6d456699e885bc65756c8a954b53a847388282b12d27d60b5271f2a541d09754de3249200f110341421b5c8d66bd058a1c3f3437019d2a03f956b106c2f7ce89440d70000092cee8aa6229986015c51e24c9b5990a6bc3b200d0b213ca0d4c6f28cc0976cb90f9176a681aeaa1992cc27329419d844a2612a32881ca5afa508e1d14a8211dbb5e890b3eb73b048c6821e839b9c3221855e51cc57daa539763dc620812a2b820c40229b0e726e84717571906013711c724cc28090b8dd13bd6069f0073e97a0a9037e64cbce6390ada03c1615b2ccc0f3c2597f09b49504d768c210aa658e868972341a24b3b90e3a286c8b783501ca0dff1685bf8c69bc62423038099d3475c54844ca0e8ca74a11614ada7d571032e5a60c66680c7f874e9d04e3a350d8e3ff4b9042682126a7a02f042f47f02ab9709c968f1068b4598a40ea2750859da200056085c97a82ce1c0a3291881493552cfd4091ce47e2ec88bf3813474f680ce5c900cb7fc7aab067a7c8826225b466386c5d2682d575a5854aaa1b60ec5214fa5687663a386aa0517fa3d8619a1d437a3cb08ee6777870f759a08e441b8da0a7a00024b06986b42511da1cd18f04da27f053d6c518190cadf151ae1d4e23cf419cabe3539a2de98ae87649bc50683b190b1a9242638c0ff97940ad36e1c7d22d6985d5321b9a605b4731011cb00849a354c087d0b20c52f424ec3f086a66e0bd8f953b302c9c0d7328aa147d265ff277a9b8bef85790c28009ac1f203721c945b0c6274b9fa465d5fa4bea473121666e528f5b6845372ad5a7ae0e1c08264f49069ecc9f02ec263e6a64112bb3b955969fc3230c7a7cab728e4385ce8a1117364a047e31a6330cc1658b3fe818379c10e3bc79aa9161a4aaca3b403e04876d694ad16496e5a102891993a117212b2d02da95c397d219f7298a80507195e5117022982cbeed7f438c2c83b30804d3072e4a50a71a588e930508a54d80a9b5d45d89036f6282ede11100317b8070295cc6e5f889542e3a7879a48a40a0cecdf24590642bdc2cefd740128295ab23c2f59d80c9ce7281eb025fba69c49f25b89cc8f8661bfc09249c00fdaa505173f04f2c711e62421436c4710210394f088a61e491b66fc4d8ff3451116bbe5b192e717cbdf936c50b8bc2c39d512093e6c1e110ae7b87b3acc8f861e9db01296d744a78c475163e90c02e32ad85d28748fa93501122f3830c527a868562152012d030e5ce2519718128671c13ccf87af4569841cc20f405c83f1252be8149162681285289d3e81f4e44ea4e2ff6252cfc1be30609f263e7fe15c5a483463fea771e260b43be97f266c7903c1240830b3659ba1f64c4e3f7a2ab72d42071e7e0ae8a8520d8792c9e9eee84215fb8902681ed1189f907c4f6d862b612864a33300804dd871e580232f5878f1f77eca69acd418359a125c120a28da24cd7eb2db7c9b4d1a8e73c6c815419aa5241baa1d8f4899999daee05c11f31cab1a8cb31ac975cd1d5b6d5b8b7a53054f09278180014b84a531a341675471117e81f51d288d3a742dc418df33cab4f82b48dd9fbc80a5a8dd37c109ddf5c3328cd0ba45ac53543e865e7227565800eae54f1114dd0c2107849f26087784be5a63c391954e305fa48a75064c667287b902484c8f625ae4878cd1d95014650384c759b272c2885638be51b86da9f772ac21646e916483af8e6c11e08f723620b51db58912d687525b6d20b19f9e59e84e3d5c374dda14f1b2c33ea3e7561524a846dc95826adfcecf00c54e1d6b4b175a9100e0dd30b906c368be22855c304ba74813e6b64f194441e4871a5d9ae51643e8c99800137d414874049aaba9b50304eec4ba4f6043555095883e3b688aa69820ecb8cc3522b3d5912816071a7b4d050a40d574448cb8936c8b4f9c95cdb02819bc9a5190f43f2edc9b8d7d2cb73f934cecd4434c933a406cc59a0f3bc0b242659ab3d1279939c87d15fc3565df20a42b237d0493ef01de8d12602bcaf14132b2675bc55db3327277438ac8812ba979a27917af8956705f94d4c802401b8c6be6c24ff8d4151003d3164f81930da93249fd185340431130dcca92cf190c1560d2aa335c82518485ac9f4156d45118d9dd2f2c4ace835ba88fd948c631fe1fb41ce2cb8e59718b62a1802719d29464d770d2b947125d24d0219d14f0bf3a4393d04640e5b7c68c77276a08a261daf90a4a2d01b490efd4737a3d67db036a271421cf14479421a0824a0f1427b3e468678d1fa03543d4a3078e027ce729968d4c23ce1cdf06e814ca21c5a33323468ac09138ec166d476ced98404ee2c2ab74aac8a1aa827e964315a733046591cadd8fa03aa00aa82314c6050a973c8170a181983b945aded4882ad2086c5d6f51ed62047b8707ca4a29e46b04513ba1d31050302cb09bf4221df80bc23c7bb391841175af5c79c086a324e12657b6e1808ef45243e6db8d2959a109c9c764b086abb5499d15261919bca06596557b6cc86046e7e3007cdd41bfa3c800277e08d94590d581e26980922ccf844f105438cc742a77813ab152f90ec491baf42a935a3b851881c31085d3cc8a650ddf69605d97a006352891cd8e8f485a407d0570b2f9a78fb6040fb59272f602c64e240626c96cf3d072ec496665425a173814f402a31040b484b63c2919bf2dfc73a01249858da80328dd10f15090656500e15af0121385457630d0fe08d37088587be06e8ad265c6d02142339d1072618c009226058365bc7f11a41075df9701a282140b8232167abb09ec37f643c1af4afc519d18f5f7950f6c6cc1a439905356f4f3b3449bbcd445e3a44b99ce5421d49c8bd0e034977de1aba2d5195623367d7024184c6bb8c638e1593fcc0dbcaa43806ad0c488cb2a420710c130b00e488e0050dbb0054c65d3833957aa820ebcc074b63fb95251c288d089e268ef77be2c320eceb10244749952a4b18951f928904d30703e8b0ef9e5fdb058ade9da2fd2400faedc95d049e1c447e26c10045977298423a4c5a6454e43a2ed98d13454a50001a0607b85ab4f240027517386547523060ee118d3a4e3e5c8145d39346c841af851ac4b31623d54d925474d4ce148030d80964f112e92640e702fc216ed8970912282432c92a9a4a4d84d1673bbb9e8457d85501d5787155714a2702f86e11a74f78fe4c358298248ab2bc911e9facb88672571a195c9b1a14c281ad1e650634033dc1a609d84694c1a3059909cc8998a92b554f17341d8ab23d9ca409d8b2a0168408430db67cc89c1da666d6d88074000433458b8c5586ebba304c802e84710f90fad7ac9b0891b80c5a0fc930a10e870715b6e00ac91980228fd16f918cdfb8a20f642966ed7328bc8d58d9d770cc056821c211b4c5d40cfec112ac2a3a147c07c30511fd276007a4bd76800069d064c8c25155efbd4e7073c205e9118d20eec039a26a7b80903f4a18c0d2cf52974890b9728e08009b8036e2f98f0fa5c0243815816f07ae2f097fcc55610c124968645ea244444c218644426c1f396ea62618f42f96e0b6d0155f6405d9932be750afb83668b66a6c065d2ae461e8332d05e7c514b4b015db2f7246ba8d2c64f47b92fc14af38c40b86d543a0ab2c6a2e183e8a219f353e294e361ce406d4fed0f37e3a5cad43a4a06b921d9c8c122e0f49d20a7a86533346aeb5f065a0c40a702a42b1f1dfecf8d57d0a61ec6ac83a14b0a19f2480b52bbc3ac97f89f4be4decad27ed123de5d0ef6c4ba948f2b1c402a594cf29267d213d9e20182506bdd07beec06b1afc99a42dd56c29651cc1577d5ce39072a6e91fa0646d535da1b86dca7eb572f7287c00077322902b4930c843b1963c3514656cb22e86b8c95328b0844a60e4a50229076c48473a8d00e6d10b51c35458f440882045309b8baa600b8e0a006e76060e782a3325638c0756c879d7f02a0630732b896b44643636334f9bf96fcde23033a6551f0734a095b1c3ed2f6800e9938c6c64b8d03de7e1792ab39281a0c51274bb41580bd31c0230cd52a0347d9178d1a06600c0f51e9d3106633a495d4a5460e29f1d963547f9c330de6476786b33d06c53c24a8d64766c7727ead86430a8c4e18334d4cf4b76420ce42b2120ff015471cb4b32140b040204154ba160bce1f766d9f240b0b981473fe26e02bb8003e3c7226309f9abf291ab328f50a6969d0df4f43d94baf3522baab28c8b3e48e39d11cd63f03304b1205e08679a43468eb0236944928408c9c21205b0e5cfb8804abc40885f6438076134b2511a52605534dad88fc500442bdb2954bed0b63cc4099be018e166400ab50bd464d81e3f7127a4e566112443f428a4f23cc10d880f4f043c59bc7f8116362c5f09b58bbba9cf9888487a91ee76ab6a78bac780b6c2d48f201ce0b3d3620a59d736b8b67119ed158e6005c24a052340889cbe9a9371281bd93e1ff6d233fe3c48ef93353c086126e6626a2a283df814287923dd857c1331180f861894313003b0a006c3b77e3594d64e088d9afd1f24d466c7b3506e87a399d0b7c7286589752b6a2dc2a6781296cc673a917e23a0e9a20b3ca05667ed2d37c0beb63322d543e4e415ff2a64dca0ec98025e3c329c292032528749058943c594fa06d66a1438bd8db1ca92364834d7e3db059588d0e5b46fce84d86e453a19e755950655efe60c4ad656a306d90617c170b3a36b5a8861c4d713e8000105024c9b49dd53d6aa783d91508386193d502bded051f44412693e46d79bc3218bb46bd73f1d95322035a0e96466ab3cb87c86a88271bd3eed19caf009875b3661dce43f97922f159aa6923f8d793fca87315b25cc90c28310994c64106835c308e7cea279dc89556e8ca31fd839a3945b0026d289c323884cfa298e8e8225b70ee0226d7ba2c9219cdd3eca26b9de5061244270d087e61e978d9ce235070d6e7c434cc655f8eba8ea60f1604aa354e58f39859131f280118950a102a064a2c487c109bd310170745381130e802f937877c11d3912eb1e6f191657300d48edc59a0b8ea1a84cd618940955c42f7e29ba68f13be945303a0227c10538e8204c97b491054cede0e05d34c9da56bcf52831cd68e2b79a7407e49a162405ad99cb9331a169e7c40e25a9193f884906d38dcaa0d93ed77384c61423242b06e4cb484ee8718bc4bd96c8d15df344c2deb3c9ebc8752bce8b7948d94e62b793441a8691072949c1c01f77169622ae0131831b93f3792018243a419820390027004ba6d5e875d4b5aa462331337bdc1d408eca8188a50cc1a5865fd15b8bf27d65cfb885b02cba42334c50e6c674a4b40a1691ff1730ea03b69d15c7a7221048d51619b21350400095a5cc39a10a97050464a926b6733d06152bc271405ec69a7f182915604785c357139313088f233f834a118d1709c314d53a0eb3d913ac0582177cc3b49b600004582b0a8be1730f8af562442cf3098e09b7e8cb8fca31628614a7321aaddc0b4011aa8144491cf07ba3f401cbb369c91817bd38205e1a3c0e53db3f401a0a5a5ca07f806a63ae001578f5a5fcb074963d4112f2211f34c490bc5b55f5b321d401b26a63a5079e82e14aabb09189627b8a95902ca1c2c6307867b1491cda9f8df6569a063b348b6e8f8648d5819405242abfd55f2f623a0c3382d21d589e9bd5fb2f2d6c411e10086787d1bc3d4183de6b133455ae8e57d520e247c369a1b14f8bda000228925cec41a76ca8d6cca0252a4f8ed5ce873551bb1e607e4db60013fd8161506382d8dfbf1828964868d3cb7d302aa39280e1e67fa7152e0f3e2aa833c9d0abf1bf9aa11f468c00bbd3598aae960dbb29fe46f278620d49283b227e485d3846a5763c8503fa38d320880152c5e666d015c51b36f7ff8e427e548c8f4ad353ce5d62ba191238ce6a32fc0b9e67474693880c84672d804010d0de9a41a4aa6623c220294a1690240c640017a607693c66087e53c686b4efb3744562f78bb1f2e1e93b478b016923a7046202e699c28ab05b8a4227149a1bd3fe8ff677b3c04dca8a6fbf7918af445f0c32ffc009df66b18d93e45b1c37399c8e4e5d316d78098c85f674c3c9cfd5f0119843dabf93704bf3c2d23ca1ac4994f2cd22f4e53482c7b1620da284d0a71d552ae0c42d42416b846b54384f9e8279b427aa0f441b3d4bd9d10e9f19bb9765cfa990a0e4d521f04123ee15ddd6aee6978ab308fc9fd315191cc4031f35bcf9a770b731fd4724098e184cf1d196da112a2c39b68992824268fc9e351a76e7198a3ad3064a9cb196433ff509c0c521cde870682200bc3bd390bcd995aa469a0434d860aad7e251de513010053409524276e5d2b4a949eb469a6c931014e5ba16081a4622478dc3278e1011806d909862ccb55de85ba7ac95d7941cc0d0f48749bbee988898b93ec02e9041c70042bcd2d51187bd011862060c5fc97e173cd80422a1c92910b3172876971d081161269c2541cc96fc94d9cb0a87138d320a223b570a60ccfd08b09baa70f6202b7cbb6bd15f45e0f84484c24dbe8fc4509cc6edf11a088c1ec00d69c2f741760713f394b01fd31c1574bf52568961f2a1757d4e9f6a58f3852848b7b82054b1633c1cd1bea81645a86403250a8af83a005a2278fd86c3a00df44a0b6b0ab59f5323da1a97b08a07616ca193e93ce7351b40f97fec0a637bf7a25669d30224fd9fc96f2aa139c6fc8f900b3311834ff1785924c9f69c176307f0c80a9566c8a31ffd3f18f42798ae71c532f3cc9a4c422803a1b869111d2942044fff03a66027893bc22a8bac3cde2a91c61fb38016d1371bc9fe8eff45279108b8bfcefa8d8b6366712e87800be8f24f7f43d26dcf0850c94ec5e5208b0f84cbaa430f20a6b49f3a6cf0793d4221a6ece7ca0dc3dcfb6eb497811f4c5261f35b4edc7f204b4ceadb28af44b4263c65b9b1d54a92c8142490d7060174e40cac99fb0bdf87288052a481748a4e9a620268572308db9c1c1b43155de4f55e4e68649b310e4f9481003a5a5ef230f5fc2e750889471722e3458212996f3391c4d05057019f426c7b07cb22b83de6118fbb9884660f569b82e8fcc0fd156a4a87c8be96a50a4dede58a1ccd02a18e85339fc4edb0cfa16b03ea286844f6c9d27546abfe63744a8c06cfd2a98df402ac1978513e9d8a63f66c3ff63ce57232eb49600c3472939ff997e9dd8ba3c5187c0b51bc1df9e425fd8d84cdddfe79143c9e0e53890384c0619ad13663d3cdd68347da97798a0d6a3f84ce5159096dcc4a8a845c1671f99f3f08148ba39a5d0aa36c0d95ddbc9926b27b0033de17ee8431718b025bae2556f84d5f2a1ee8fb08c9a6c7e51560f8da92f6e1cc4318e7cd856afd0cdb24a346369808aa4014784bb119af1e632e4014a4ccbe8b9b0f46eef208d7bbf90f129b84bb59cf4d4199771ad133684a4a8382a67a0a39a546d5774934002afd85c52dc56f3e523ead35155b52072e73d6af36458d85517843358cb65258b90dda35c87784b1e965da99a4a7ccf2692bb90020b855bb1f41550e59abac6b783996a2e31ad84acbb129d348001ab70552d5c78345c212894d0010aa1e0b093000bc10000000
set_option maxRecDepth 60000 in
set_option maxHeartbeats 4000000 in
def get (a w i : Nat) : Nat := (a >>> (w*i)) &&& (2^w-1)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 4000000 in
def vertex := get 0x646db6c2db8b2db64abb65a3b742bb932bbb323b6ca9b6da1b8d99b7469b9369b7561bb361b9559bb459b646fa647766c2fa8b2fa6c3768b37664eba65e3a66e367c2ba9b2babb23adb2366ce9a6de1a8dd9a6ee168ed967c69a9b69a7d61abb61a9d59abc59adb616dc59664af964b7565b71742f9932f97437593375b337164ed965e5964f5566e5565f5166ed17c2d99b2d9bb2597c3559b355db255bb351db2d174e9975e1995d9976e1596d95b6d917ca999ba997da19bba199d999bc9997ea15dba159e995dc995be991dd9916caf86cb746db708db6c746f8936f8747749377475770b37709576cb476c6ced86de586cf546ee546df506eed08df4c8eecc7c6d89b6d8bb6587c7549b754db6547d750bb750db6d09d74cbc74cdc6cc74eb875e3895db874f3476e3496db475f3076eb0b6db095f2c96eacb6e2c7cab89bab87da38bba389d9b8bc9b87cb349bb347ea34dba349e9b4dc9b47db30bbb307eab0dbab0be9b0dd9b09db2cbcb2c9eaacdcaacbea2cdda2c446db4c2db8a2db44abb45a3b542bb922bbb223b4ca9b4da1b8d91b5469b9269b5561bb261b9551bb451b446fa447764c2fa8a2fa4c3768a37644eba45e3a46e365c2ba9a2baba23ada2364ce9a4de1a8dd1a4ee168ed165c69a9a69a5d61aba61a9d51abc51ada616dc51644af944b7545b71542f9922f95437592375b237144ed945e5944f5546e5545f5146ed15c2d99a2d9ba2595c3559a355da255ba351da2d154e9955e1995d1956e1596d15b6d115ca999aa995da19baa199d919bc9195ea15daa159e915dc915be911dd9114caf84cb744db708db68546f8926f8547749277455770b277095768b47684ced84de584cf544ee544df504eed08df488eec85c6d89a6d8ba6585c7549a754da6545d750ba750da6d09d748bc748dc6c854eb855e3895d3854f3456e3496d3455f3056eb0b6d3095f2896ea8b6e285cab89aab85da38baa389d938bc9385cb349ab345ea34daa349e934dc9345db30bab305eab0daab0be930dd9309db28bcb289eaa8dcaa8bea28dda28436db4b2db6a2db43abb459bb532bb722bbb21bb4ba9b4d99b6d91b5369b7269b5559bb259b7551bb351b436fa437764b2fa6a2fa4b3766a37643eba45dba46db65b2ba7a2baba1bada1b64be9a4dd9a6dd1a4ed966ed165b69a7a69a5d59aba59a7d51abb51ada596db51643af943b7545b6d532f9722f95337572375b236d43ed945dd943f5546dd545f4d46ecd5b2d97a2d9ba1d95b3557a355da1d5ba34dda2cd53e9955d9975d1956d9576d15b6d0d5ba997aa995d999ba9997d919bb9195e995da9957e915db915be90ddd90d4baf84bb744db6c6db68536f8726f853774727745576cb276c75768b37684bed84ddd84bf544edd44df4c4eecc6df486eec85b6d87a6d8ba5d85b7547a754da5d45d74cba74cda6cc7d748bb748db6c853eb855db875d3853f3456db476d3455f2c56eacb6d2c75f2876ea8b6da85bab87aab85d9b8ba9b87d938bb9385bb347ab345e9b4da9b47e934db9345db2cbab2c5eaacdaaacbe92cdd92c7db28bbb287eaa8dbaa8be9a8dd9a84365b4b25b6a25b43a3b449bb5323b7223b921bb4ba1b4c99b6c91b5361b7261b5459b9259b7451b9351b4367a437724b27a6a27a4b3726a37243e3a44dba46db25b23a7a23a9a1bada1b24be1a4cd9a6cd1a4ed926ed125b61a7a61a5c59a9a59a7c51a9b51ada592db51243a7943b7144b6d532797227953371723719236d43e5944dd943f5146dd144f4d46e4d5b2597a2599a1d95b3517a351da1d19a34dda24d53e1954d9974d1956d9176d1196d0d5ba197aa195c9999a9997c9199b9195e991da9917e911db9119e90ddc90d4ba784bb704cb6c6cb68536787267853770727705476c9276c74768937684be584cdd84bf504edd04cf4c4ee4c6cf486ee485b6587a6589a5d85b7507a750da5d05c74c9a74cda64c7c7489b748db64853e3854db874d3853f3056db076d3054f2c56e2c96d2c74f2876e2896da85ba387aa385c9b89a9b87c9389b9385bb307ab305e9b0da9b07e930db9305cb2c9ab2c5ea2cdaa2c9e92cdc92c7cb289bb287ea28dba289e9a8dc9a8436574b2576a25743a37449b75323772237921b74ba174c9976c91753617726175459792597745179351743676436f24b2766a2764b2f26a2f243e3644db645db25b2367a2369a1b6ba1b24be164cd966cd164dd926dd125b6167a6165c5969a5967c5169b516ba592bb51243a7543af144aed5327572275532f1722f1922ed43e5544dd543ed145dd144ecd45e4d5b2557a2559a1d55b2d17a2d1ba1d19a2cdba24d53e1554d9574d1555d9175d1195d0d5ba157aa155c9959a9957c9159b9155d991ba9917d911bb9119d90dbc90d4ba744baf04caec6cae85367472674536f0726f0546ec926ec746e8936e84be544cdd44bed04ddd04cecc4de4c6cec86de485b6547a6549a5d45b6d07a6d0ba5d05c6cc9a6ccba64c7c6c89b6c8bb64853e3454db474d3453eb055db075d3054eac55e2c95d2c74ea875e2895da85ba347aa345c9b49a9b47c9349b9345bab07aab05d9b0ba9b07d930bb9305caac9aaac5da2cbaa2c9d92cbc92c7caa89baa87da28bba289d9a8bc9a8246db2c2db892db24abb25a3b342bb912bbb123b2ca9b2da1b8d89b3469b9169b3561bb161b9549bb449b246fa247762c2fa892fa2c3768937624eba25e3a26e363c2ba992bab923ad92362ce9a2de1a8dc9a2ee168ec963c69a9969a3d61ab961a9d49abc49ad9616dc49624af924b7525b71342f9912f93437591375b137124ed925e5924f5526e5525f5126ed13c2d9992d9b92593c35599355d9255b9351d92d134e9935e1995c9936e1596c95b6c913ca9999a993da19b9a199d899bc8993ea15d9a159e895dc895be891dd8912caf82cb742db708db64346f8916f8347749177435770b177095764b47642ced82de582cf542ee542df502eed08df448eec43c6d8996d8b96583c75499754d96543d750b9750d96d09d744bc744dc6c434eb835e3895cb834f3436e3496cb435f3036eb0b6cb095f2496ea4b6e243cab899ab83da38b9a389d8b8bc8b83cb3499b343ea34d9a349e8b4dc8b43db30b9b303eab0d9ab0be8b0dd8b09db24bcb249eaa4dcaa4bea24dda24236db2b2db692db23abb259bb332bb712bbb11bb2ba9b2d99b6d89b3369b7169b3559bb159b7549bb349b236fa237762b2fa692fa2b3766937623eba25dba26db63b2ba792bab91bad91b62be9a2dd9a6dc9a2ed966ec963b69a7969a3d59ab959a7d49abb49ad9596db49623af923b7525b6d332f9712f93337571375b136d23ed925dd923f5526dd525f4d26ecd3b2d9792d9b91d93b35579355d91d5b934dd92cd33e9935d9975c9936d9576c95b6c8d3ba9979a993d999b99997d899bb8993e995d99957e895db895be88ddd88d2baf82bb742db6c6db64336f8716f833774717743576cb176c75764b37642bed82ddd82bf542edd42df4c2eecc6df446eec43b6d8796d8b95d83b75479754d95d43d74cb974cd96cc7d744bb744db6c433eb835db875cb833f3436db476cb435f2c36eacb6cac75f2476ea4b6da43bab879ab83d9b8b99b87d8b8bb8b83bb3479b343e9b4d99b47e8b4db8b43db2cb9b2c3eaacd9aacbe8acdd8ac7db24bbb247eaa4dbaa4be9a4dd9a42365b2b25b6925b23a3b249bb3323b7123b911bb2ba1b2c99b6c89b3361b7161b3459b9159b7449b9349b2367a237722b27a6927a2b3726937223e3a24dba26db23b23a7923a991bad91b22be1a2cd9a6cc9a2ed926ec923b61a7961a3c59a9959a7c49a9b49ad9592db49223a7923b7124b6d332797127933371713719136d23e5924dd923f5126dd124f4d26e4d3b25979259991d93b35179351d91d19934dd924d33e1934d9974c9936d9176c9196c8d3ba1979a193c999999997c8999b8993e991d99917e891db8919e88ddc88d2ba782bb702cb6c6cb64336787167833770717703476c9176c74764937642be582cdd82bf502edd02cf4c2ee4c6cf446ee443b65879658995d83b75079750d95d03c74c9974cd964c7c7449b744db64433e3834db874cb833f3036db076cb034f2c36e2c96cac74f2476e2496da43ba3879a383c9b8999b87c8b89b8b83bb3079b303e9b0d99b07e8b0db8b03cb2c99b2c3ea2cd9a2c9e8acdc8ac7cb249bb247ea24dba249e9a4dc9a4236572b2576925723a37249b73323771237911b72ba172c9976c89733617716173459791597744979349723676236f22b276692762b2f2692f223e3624db625db23b23679236991b6b91b22be162cd966cc962dd926dc923b616796163c596995967c4969b496b9592bb49223a7523af124aed3327571275332f1712f1912ed23e5524dd523ed125dd124ecd25e4d3b25579255991d53b2d1792d1b91d1992cdb924d33e1534d9574c9535d9175c9195c8d3ba1579a153c995999957c8959b8953d991b99917d891bb8919d88dbc88d2ba742baf02caec6cae43367471674336f0716f0346ec916ec746e4936e42be542cdd42bed02ddd02cecc2de4c6cec46de443b65479654995d43b6d0796d0b95d03c6cc996ccb964c7c6c49b6c4bb64433e3434db474cb433eb035db075cb034eac35e2c95cac74ea475e2495da43ba3479a343c9b4999b47c8b49b8b43bab079ab03d9b0b99b07d8b0bb8b03caac99aac3da2cb9a2c9d8acbc8ac7caa49baa47da24bba249d9a4bc9a4226db2a2db492db22abb2593b322bb512bbb113b2aa9b2d91b4d89b3269b5169b3551bb151b5549bb249b226fa227762a2fa492fa2a3764937622eba25d3a26d363a2ba592bab913ad91362ae9a2dd1a4dc9a2ed164ec963a69a5969a3d51ab951a5d49aba49ad9516da49622af922b7525b69322f9512f93237551375b136922ed925d5922f5526d5525f4926ec93a2d9592d9b91593a35559355d9155b9349d92c932e9935d1955c9936d1556c95b6c893aa9959a993d919b99195d899ba8993e915d99155e895da895be889dd8892aaf82ab742db684db64326f8516f8327745177435768b176855764b27642aed82dd582af542ed542df482eec84df444eec43a6d8596d8b95583a75459754d95543d748b9748d96c85d744ba744da6c432eb835d3855cb832f3436d3456cb435f2836ea8b6ca855f2456ea4b6d243aab859ab83d938b99385d8b8ba8b83ab3459b343e934d99345e8b4da8b43db28b9b283eaa8d9aa8be8a8dd8a85db24bab245eaa4daaa4be924dd9242265b2a25b4925b22a3b2493b3223b5123b9113b2aa1b2c91b4c89b3261b5161b3451b9151b5449b9249b2267a227722a27a4927a2a3724937222e3a24d3a26d323a23a5923a9913ad91322ae1a2cd1a4cc9a2ed124ec923a61a5961a3c51a9951a5c49a9a49ad9512da49222a7922b7124b69322795127932371513719136922e5924d5922f5126d5124f4926e493a25959259991593a35159351d915199349d924932e1934d1954c9936d1156c9196c893aa1959a193c919999195c8999a8993e911d99115e891da8919e889dc8892aa782ab702cb684cb6432678516783277051770347689176854764927642ae582cd582af502ed502cf482ee484cf444ee443a65859658995583a75059750d95503c74899748d96485c7449a744da64432e3834d3854cb832f3036d3056cb034f2836e2896ca854f2456e2496d243aa3859a383c938999385c8b89a8b83ab3059b303e930d99305e8b0da8b03cb2899b283ea28d9a289e8a8dc8a85cb249ab245ea24daa249e924dc924226572a2574925722a37249373223751237911372aa172c9174c89732617516173451791517544979249722676226f22a276492762a2f2492f222e3624d3625d323a2365923699136b91322ae162cd164cc962dd124dc923a616596163c516995165c4969a496b9512ba49222a7522af124ae93227551275322f1512f1912e922e5524d5522ed125d5124ec925e493a25559255991553a2d1592d1b9151992c9b924932e1534d1554c9535d1155c9195c893aa1559a153c915999155c8959a8953d911b99115d891ba8919d889bc8892aa742aaf02cae84cae43267451674326f0516f0346e8916e8546e4926e42ae542cd542aed02dd502cec82de484cec44de443a65459654995543a6d0596d0b95503c6c8996c8b96485c6c49a6c4ba64432e3434d3454cb432eb035d3055cb034ea835e2895ca854ea455e2495d243aa3459a343c934999345c8b49a8b43aab059ab03d930b99305d8b0ba8b03caa899aa83da28b9a289d8a8bc8a85caa49aaa45da24baa249d924bc924225db2a1db491db229bb2393b321bb511bb7113b2a99b2b91b4b89b3259b5159b3351b7151b5349b7249b225fa2276e2a1fa491fa2a36e4936e22dba23d3a26d2e3a1ba591ba7913ad912e2ad9a2bd1a4bc9a2ed0e4ec8e3a59a5959a3b51a7951a5b49a7a49ad950eda48e229f922b6d23b69321f9511f93236d5136d7136922dd923d5922f4d26d4d23f4926dc93a1d9591d9791593a34d5934dd914d79349d91c932d9933d1953c9936d0d56c8d76c893a999599993b919799195b8997a8993e90dd990d5e88dda88d7e889db8892a9f82ab6c2bb684bb64325f8515f83276c5176c337687176853764727642add82bd582af4c2ed4c2bf482edc84bf444edc43a5d8595d8795583a74c5974cd954c3b74879748d95c85b7447a744da5c432db833d3853cb832f2c36d2c56cac33f2836da876ca853f2456da476d243a9b8599b83b938799385b8b87a8b83ab2c59b2c3e92cd992c5e8acda8ac3bb2879b283e9a8d99a87e8a8db8a85bb247ab245e9a4da9a47e924db924225d72a1d7491d7229b723937321b7511b7711372a9972b9174b897325975159733517715175349772497225f6226ee2a1f6491f62a2ee492ee22db623d3625d2e3a1b6591b679136b912e2ad962bd164bc962dd0e4dc8e3a596595963b516795165b4967a496b950eba48e229f522aed23ae9321f5511f5322ed512ed712e922dd523d5522ecd25d4d23ec925dc93a1d5591d5791553a2cd592cdb914d792c9b91c932d9533d1553c9535d0d55c8d75c893a995599953b915799155b8957a8953d90db990d5d88dba88d7d889bb8892a9f42aaec2bae84bae4325f4515f4326ec516ec336e8716e8536e4726e42add42bd542aecc2dd4c2bec82ddc84bec44ddc43a5d4595d4795543a6cc596ccb954c3b6c8796c8b95c85b6c47a6c4ba5c432db433d3453cb432eac35d2c55cac33ea835da875ca853ea455da475d243a9b4599b43b934799345b8b47a8b43aaac59aac3d92cb992c5d8acba8ac3baa879aa83d9a8b99a87d8a8bb8a85baa47aaa45d9a4ba9a47d924bb924225d32a1d3491d3229b323933321b3511b3711332a9932b9134b893325935159333513715135349372493225f22266e2a1f2491f22a26e4926e22db223d3224d2e3a1b2591b2791329912e2ad922bd124bc922cd0e4cc8e3a592595923b512795125b4927a4929950e9a48e229f122a6d23a69321f1511f13226d5126d7126922dd123d5122e4d24d4d23e4924dc93a1d1591d1791513a24d5924d9914d79249991c932d9133d1153c9134d0d54c8d74c893a991599913b911799115b8917a8913c90d9990d5c88d9a88d7c8899b8892a9f02aa6c2ba684ba64325f0515f03266c5166c336687166853664726642add02bd502ae4c2cd4c2be482cdc84be444cdc43a5d0595d0795503a64c5964c9954c3b64879648995c85b6447a6449a5c432db033d3053cb032e2c34d2c54cac33e2834da874ca853e2454da474d243a9b0599b03b930799305b8b07a8b03aa2c59a2c3c92c9992c5c8ac9a8ac3ba2879a283c9a8999a87c8a89b8a85ba247aa245c9a49a9a47c9249b924046db0c2db882db04abb05a3b142bb902bbb023b0ca9b0da1b8d81b1469b9069b1561bb061b9541bb441b046fa047760c2fa882fa0c3768837604eba05e3a06e361c2ba982bab823ad82360ce9a0de1a8dc1a0ee168ec161c69a9869a1d61ab861a9d41abc41ad8616dc41604af904b7505b71142f9902f91437590375b037104ed905e5904f5506e5505f5106ed11c2d9982d9b82591c35598355d8255b8351d82d114e9915e1995c1916e1596c15b6c111ca9998a991da19b8a199d819bc8191ea15d8a159e815dc815be811dd8110caf80cb740db708db60146f8906f8147749077415770b077095760b47600ced80de580cf540ee540df500eed08df408eec01c6d8986d8b86581c75498754d86541d750b8750d86d09d740bc740dc6c014eb815e3895c3814f3416e3496c3415f3016eb0b6c3095f2096ea0b6e201cab898ab81da38b8a389d838bc8381cb3498b341ea34d8a349e834dc8341db30b8b301eab0d8ab0be830dd8309db20bcb209eaa0dcaa0bea20dda20036db0b2db682db03abb059bb132bb702bbb01bb0ba9b0d99b6d81b1369b7069b1559bb059b7541bb341b036fa037760b2fa682fa0b3766837603eba05dba06db61b2ba782bab81bad81b60be9a0dd9a6dc1a0ed966ec161b69a7869a1d59ab859a7d41abb41ad8596db41603af903b7505b6d132f9702f91337570375b036d03ed905dd903f5506dd505f4d06ecd1b2d9782d9b81d91b35578355d81d5b834dd82cd13e9915d9975c1916d9576c15b6c0d1ba9978a991d999b89997d819bb8191e995d89957e815db815be80ddd80d0baf80bb740db6c6db60136f8706f813774707741576cb076c75760b37600bed80ddd80bf540edd40df4c0eecc6df406eec01b6d8786d8b85d81b75478754d85d41d74cb874cd86cc7d740bb740db6c013eb815db875c3813f3416db476c3415f2c16eacb6c2c75f2076ea0b6da01bab878ab81d9b8b89b87d838bb8381bb3478b341e9b4d89b47e834db8341db2cb8b2c1eaacd8aacbe82cdd82c7db20bbb207eaa0dbaa0be9a0dd9a00365b0b25b6825b03a3b049bb1323b7023b901bb0ba1b0c99b6c81b1361b7061b1459b9059b7441b9341b0367a037720b27a6827a0b3726837203e3a04dba06db21b23a7823a981bad81b20be1a0cd9a6cc1a0ed926ec121b61a7861a1c59a9859a7c41a9b41ad8592db41203a7903b7104b6d132797027913371703719036d03e5904dd903f5106dd104f4d06e4d1b25978259981d91b35178351d81d19834dd824d13e1914d9974c1916d9176c1196c0d1ba1978a191c999989997c8199b8191e991d89917e811db8119e80ddc80d0ba780bb700cb6c6cb60136787067813770707701476c9076c74760937600be580cdd80bf500edd00cf4c0ee4c6cf406ee401b65878658985d81b75078750d85d01c74c9874cd864c7c7409b740db64013e3814db874c3813f3016db076c3014f2c16e2c96c2c74f2076e2096da01ba3878a381c9b8989b87c8389b8381bb3078b301e9b0d89b07e830db8301cb2c98b2c1ea2cd8a2c9e82cdc82c7cb209bb207ea20dba209e9a0dc9a0036570b2576825703a37049b71323770237901b70ba170c9976c81713617706171459790597744179341703676036f20b276682760b2f2682f203e3604db605db21b23678236981b6b81b20be160cd966cc160dd926dc121b616786161c596985967c4169b416b8592bb41203a7503af104aed1327570275132f1702f1902ed03e5504dd503ed105dd104ecd05e4d1b25578255981d51b2d1782d1b81d1982cdb824d13e1514d9574c1515d9175c1195c0d1ba1578a151c995989957c8159b8151d991b89917d811bb8119d80dbc80d0ba740baf00caec6cae01367470674136f0706f0146ec906ec746e0936e00be540cdd40bed00ddd00cecc0de4c6cec06de401b65478654985d41b6d0786d0b85d01c6cc986ccb864c7c6c09b6c0bb64013e3414db474c3413eb015db075c3014eac15e2c95c2c74ea075e2095da01ba3478a341c9b4989b47c8349b8341bab078ab01d9b0b89b07d830bb8301caac98aac1da2cb8a2c9d82cbc82c7caa09baa07da20bba209d9a0bc9a0026db0a2db482db02abb0593b122bb502bbb013b0aa9b0d91b4d81b1269b5069b1551bb051b5541bb241b026fa027760a2fa482fa0a3764837602eba05d3a06d361a2ba582bab813ad81360ae9a0dd1a4dc1a0ed164ec161a69a5869a1d51ab851a5d41aba41ad8516da41602af902b7505b69122f9502f91237550375b036902ed905d5902f5506d5505f4906ec91a2d9582d9b81591a35558355d8155b8349d82c912e9915d1955c1916d1556c15b6c091aa9958a991d919b89195d819ba8191e915d89155e815da815be809dd8090aaf80ab740db684db60126f8506f8127745077415768b076855760b27600aed80dd580af540ed540df480eec84df404eec01a6d8586d8b85581a75458754d85541d748b8748d86c85d740ba740da6c012eb815d3855c3812f3416d3456c3415f2816ea8b6c2855f2056ea0b6d201aab858ab81d938b89385d838ba8381ab3458b341e934d89345e834da8341db28b8b281eaa8d8aa8be828dd8285db20bab205eaa0daaa0be920dd9200265b0a25b4825b02a3b0493b1223b5023b9013b0aa1b0c91b4c81b1261b5061b1451b9051b5441b9241b0267a027720a27a4827a0a3724837202e3a04d3a06d321a23a5823a9813ad81320ae1a0cd1a4cc1a0ed124ec121a61a5861a1c51a9851a5c41a9a41ad8512da41202a7902b7104b69122795027912371503719036902e5904d5902f5106d5104f4906e491a25958259981591a35158351d815198349d824912e1914d1954c1916d1156c1196c091aa1958a191c919989195c8199a8191e911d89115e811da8119e809dc8090aa780ab700cb684cb6012678506781277050770147689076854760927600ae580cd580af500ed500cf480ee484cf404ee401a65858658985581a75058750d85501c74898748d86485c7409a740da64012e3814d3854c3812f3016d3056c3014f2816e2896c2854f2056e2096d201aa3858a381c938989385c8389a8381ab3058b301e930d89305e830da8301cb2898b281ea28d8a289e828dc8285cb209ab205ea20daa209e920dc920026570a2574825702a37049371223750237901370aa170c9174c81712617506171451790517544179241702676026f20a276482760a2f2482f202e3604d3605d321a2365823698136b81320ae160cd164cc160dd124dc121a616586161c516985165c4169a416b8512ba41202a7502af104ae91227550275122f1502f1902e902e5504d5502ed105d5104ec905e491a25558255981551a2d1582d1b8151982c9b824912e1514d1554c1515d1155c1195c091aa1558a151c915989155c8159a8151d911b89115d811ba8119d809bc8090aa740aaf00cae84cae01267450674126f0506f0146e8906e8546e0926e00ae540cd540aed00dd500cec80de484cec04de401a65458654985541a6d0586d0b85501c6c8986c8b86485c6c09a6c0ba64012e3414d3454c3412eb015d3055c3014ea815e2895c2854ea055e2095d201aa3458a341c934989345c8349a8341aab058ab01d930b89305d830ba8301caa898aa81da28b8a289d828bc8285caa09aaa05da20baa209d920bc920025db0a1db481db029bb0393b121bb501bb7013b0a99b0b91b4b81b1259b5059b1351b7051b5341b7241b025fa0276e0a1fa481fa0a36e4836e02dba03d3a06d2e1a1ba581ba7813ad812e0ad9a0bd1a4bc1a0ed0e4ec0e1a59a5859a1b51a7851a5b41a7a41ad850eda40e029f902b6d03b69121f9501f91236d5036d7036902dd903d5902f4d06d4d03f4906dc91a1d9581d9781591a34d5834dd814d78349d81c912d9913d1953c1916d0d56c0d76c091a999589991b919789195b8197a8191e90dd890d5e80dda80d7e809db8090a9f80ab6c0bb684bb60125f8505f81276c5076c137687076853760727600add80bd580af4c0ed4c0bf480edc84bf404edc01a5d8585d8785581a74c5874cd854c1b74878748d85c85b7407a740da5c012db813d3853c3812f2c16d2c56c2c13f2816da876c2853f2056da076d201a9b8589b81b938789385b8387a8381ab2c58b2c1e92cd892c5e82cda82c1bb2878b281e9a8d89a87e828db8285bb207ab205e9a0da9a07e920db920025d70a1d7481d7029b703937121b7501b7701370a9970b9174b817125975059713517705175341772417025f6026ee0a1f6481f60a2ee482ee02db603d3605d2e1a1b6581b678136b812e0ad960bd164bc160dd0e4dc0e1a596585961b516785165b4167a416b850eba40e029f502aed03ae9121f5501f5122ed502ed702e902dd503d5502ecd05d4d03ec905dc91a1d5581d5781551a2cd582cdb814d782c9b81c912d9513d1553c1515d0d55c0d75c091a995589951b915789155b8157a8151d90db890d5d80dba80d7d809bb8090a9f40aaec0bae84bae0125f4505f4126ec506ec136e8706e8536e0726e00add40bd540aecc0dd4c0bec80ddc84bec04ddc01a5d4585d4785541a6cc586ccb854c1b6c8786c8b85c85b6c07a6c0ba5c012db413d3453c3412eac15d2c55c2c13ea815da875c2853ea055da075d201a9b4589b41b934789345b8347a8341aaac58aac1d92cb892c5d82cba82c1baa878aa81d9a8b89a87d828bb8285baa07aaa05d9a0ba9a07d920bb920025d30a1d3481d3029b303933121b3501b3701330a9930b9134b813125935059313513705135341372413025f20266e0a1f2481f20a26e4826e02db203d3204d2e1a1b2581b2781329812e0ad920bd124bc120cd0e4cc0e1a592585921b512785125b4127a4129850e9a40e029f102a6d03a69121f1501f11226d5026d7026902dd103d5102e4d04d4d03e4904dc91a1d1581d1781511a24d5824d9814d78249981c912d9113d1153c1114d0d54c0d74c091a991589911b911789115b8117a8111c90d9890d5c80d9a80d7c8099b8090a9f00aa6c0ba684ba60125f0505f01266c5066c136687066853660726600add00bd500ae4c0cd4c0be480cdc84be404cdc01a5d0585d0785501a64c5864c9854c1b64878648985c85b6407a6409a5c012db013d3053c3012e2c14d2c54c2c13e2814da874c2853e2054da074d201a9b0589b01b930789305b8307a8301aa2c58a2c1c92c9892c5c82c9a82c1ba2878a281c9a8989a87c8289b8285ba207aa205c9a09a9a07c9209b920016db092db282db01abb058bb112bb302bbb00bb09a9b0d89b2d81b1169b3069b1549bb049b3541bb141b016fa01776092fa282fa093762837601eba05cba06cb6192ba382bab80bad80b609e9a0dc9a2dc1a0ec962ec161969a3869a1d49ab849a3d41ab941ad8496d941601af901b7505b65112f9302f91137530375b036501ed905cd901f5506cd505f4506ec5192d9382d9b80d91935538355d80d5b8345d82c511e9915c9935c1916c9536c15b6c0519a9938a991d899b88993d819b98191e895d88953e815d9815be805dd80509af809b740db642db60116f8306f8117743077415764b076435760b176009ed80dcd809f540ecd40df440eec42df402eec0196d8386d8b84d81975438754d84d41d744b8744d86c43d740b9740d96c011eb815cb835c3811f3416cb436c3415f2416ea4b6c2435f2036ea0b6ca019ab838ab81d8b8b88b83d838b983819b3438b341e8b4d88b43e834d98341db24b8b241eaa4d8aa4be824dd8243db20b9b203eaa0d9aa0be8a0dd8a00165b0925b2825b01a3b048bb1123b3023b900bb09a1b0c89b2c81b1161b3061b1449b9049b3441b9141b0167a017720927a2827a093722837201e3a04cba06cb21923a3823a980bad80b209e1a0cc9a2cc1a0ec922ec121961a3861a1c49a9849a3c41a9941ad8492d941201a7901b7104b65112793027911371303719036501e5904cd901f5106cd104f4506e451925938259980d91935138351d80d198345d824511e1914c9934c1916c9136c1196c0519a1938a191c899988993c819998191e891d88913e811d98119e805dc80509a7809b700cb642cb60116783067811770307701476490764347609176009e580ccd809f500ecd00cf440ee442cf402ee401965838658984d81975038750d84d01c74498744d86443c74099740d964011e3814cb834c3811f3016cb036c3014f2416e2496c2434f2036e2096ca019a3838a381c8b8988b83c8389983819b3038b301e8b0d88b03e830d98301cb2498b241ea24d8a249e824dc8243cb2099b203ea20d9a209e8a0dc8a001657092572825701a37048b71123730237900b709a170c8972c81711617306171449790497344179141701676016f20927628276092f2282f201e3604cb605cb21923638236980b6b80b209e160cc962cc160dc922dc1219616386161c496984963c41699416b8492b941201a7501af104ae51127530275112f1302f1902e501e5504cd501ed105cd104ec505e451925538255980d5192d1382d1b80d1982c5b824511e1514c9534c1515c9135c1195c0519a1538a151c895988953c815998151d891b88913d811b98119d805bc80509a7409af00cae42cae01167430674116f0306f0146e4906e4346e0916e009e540ccd409ed00dcd00cec40de442cec02de401965438654984d4196d0386d0b84d01c6c4986c4b86443c6c0996c0b964011e3414cb434c3411eb015cb035c3014ea415e2495c2434ea035e2095ca019a3438a341c8b4988b43c8349983419ab038ab01d8b0b88b03d830b98301caa498aa41da24b8a249d824bc8243caa099aa03da20b9a209d8a0bc8a0015db091db281db019bb038bb111bb301bb700bb0999b0b89b2b81b1159b3059b1349b7049b3341b7141b015fa0176e091fa281fa0936e2836e01dba03cba06cae191ba381ba780bad80ae09d9a0bc9a2bc1a0ec8e2ec0e1959a3859a1b49a7849a3b41a7941ad848ed940e019f901b6d03b65111f9301f91136d3036d7036501dd903cd901f4d06ccd03f4506dc5191d9381d9780d91934d3834dd80cd78345d81c511d9913c9933c1916c8d36c0d76c0519999389991b899788993b819798191e88dd888d3e80dd980d7e805db805099f809b6c0bb642bb60115f8305f81176c3076c1376470764337607176009dd80bcd809f4c0eccc0bf440edc42bf402edc0195d8385d8784d81974c3874cd84cc1b74478744d85c43b74079740d95c011db813cb833c3811f2c16cac36c2c13f2416da476c2433f2036da076ca0199b8389b81b8b8788b83b8387983819b2c38b2c1e8acd88ac3e82cd982c1bb2478b241e9a4d89a47e824db8243bb2079b203e9a0d99a07e8a0db8a0015d7091d7281d7019b7038b7111b7301b7700b7099970b8972b817115973059713497704973341771417015f6016ee091f6281f6092ee282ee01db603cb605cae191b6381b6780b6b80ae09d960bc962bc160dc8e2dc0e19596385961b496784963b41679416b848eb940e019f501aed03ae5111f5301f5112ed302ed702e501dd503cd501ecd05ccd03ec505dc5191d5381d5780d5192cd382cdb80cd782c5b81c511d9513c9533c1515c8d35c0d75c0519995389951b895788953b815798151d88db888d3d80db980d7d805bb805099f409aec0bae42bae0115f4305f4116ec306ec136e4706e4336e0716e009dd40bcd409ecc0dccc0bec40ddc42bec02ddc0195d4385d4784d4196cc386ccb84cc1b6c4786c4b85c43b6c0796c0b95c011db413cb433c3411eac15cac35c2c13ea415da475c2433ea035da075ca0199b4389b41b8b4788b43b8347983419aac38aac1d8acb88ac3d82cb982c1baa478aa41d9a4b89a47d824bb8243baa079aa03d9a0b99a07d8a0bb8a0015d3091d3281d3019b3038b3111b3301b3700b3099930b8932b813115933059313493704933341371413015f20166e091f2281f20926e2826e01db203cb204cae191b2381b2780b2980ae09d920bc922bc120cc8e2cc0e19592385921b492784923b412794129848e9940e019f101a6d03a65111f1301f11126d3026d7026501dd103cd101e4d04ccd03e4504dc5191d1381d1780d11924d3824d980cd78245981c511d9113c9133c1114c8d34c0d74c0519991389911b891788913b811798111c88d9888d3c80d9980d7c8059b805099f009a6c0ba642ba60115f0305f01166c3066c1366470664336607166009dd00bcd009e4c0cccc0be440cdc42be402cdc0195d0385d0784d01964c3864c984cc1b64478644985c43b64079640995c011db013cb033c3011e2c14cac34c2c13e2414da474c2433e2034da074ca0199b0389b01b8b0788b03b8307983019a2c38a2c1c8ac988ac3c82c9982c1ba2478a241c9a4989a47c8249b8243ba2079a203c9a0999a07c8a09b8a00155b0915b2815b0193b028bb1113b3013b500bb0991b0a89b2a81b1151b3051b1249b5049b3241b5141b0157a0176a0917a2817a0936a2836a01d3a02cba06caa1913a3813a580bad80aa09d1a0ac9a2ac1a0ec8a2ec0a1951a3851a1a49a5849a3a41a5941ad848ad940a0197901b6902b65111793017911369303695036501d5902cd901f4906cc902f4506d451915938159580d91934938349d80c958345d814511d1912c9932c1916c8936c0956c0519919389191a899588993a819598191e889d88893e809d98095e805da8050997809b680ab642ab60115783057811768307681276450764327605176009d580acd809f480ecc80af440ed442af402ed401955838558584d81974838748d84c81a74458744d85443a74059740d954011d3812cb832c3811f2816ca836c2812f2416d2456c2432f2036d2056ca019938389381a8b8588b83a8385983819b2838b281e8a8d88a83e828d98281ab2458b241e924d89245e824da8243ab2059b203e920d99205e8a0da8a001557091572815701937028b71113730137500b7099170a8972a81711517305171249750497324175141701576016ea0917628176092ea282ea01d3602cb605caa1913638136580b6b80aa09d160ac962ac160dc8a2dc0a19516385161a496584963a41659416b848ab940a0197501ae902ae51117530175112e9302e9502e501d5502cd501ec905cc902ec505d451915538155580d5192c9382c9b80c9582c5b814511d1512c9532c1515c8935c0955c0519915389151a895588953a815598151d889b88893d809b98095d805ba8050997409ae80aae42aae01157430574116e8306e8126e4506e4326e0516e009d540acd409ec80dcc80aec40dd442aec02dd401955438554584d4196c8386c8b84c81a6c4586c4b85443a6c0596c0b954011d3412cb432c3411ea815ca835c2812ea415d2455c2432ea035d2055ca019934389341a8b4588b43a8345983419aa838aa81d8a8b88a83d828b98281aaa458aa41d924b89245d824ba8243aaa059aa03d920b99205d8a0ba8a001553091532815301933028b31113330133500b3099130a8932a813115133051312493504933241351413015720166a09172281720926a2826a01d3202cb204caa1913238132580b2980aa09d120ac922ac120cc8a2cc0a19512385121a492584923a412594129848a9940a0197101a6902a65111713017111269302695026501d5102cd101e4904cc902e4504d451915138151580d11924938249980c9582459814511d1112c9132c1114c8934c0954c0519911389111a891588913a811598111c889988893c809998095c8059a8050997009a680aa642aa60115703057011668306681266450664326605166009d500acd009e480ccc80ae440cd442ae402cd401955038550584d01964838648984c81a64458644985443a640596409954011d3012cb032c3011e2814ca834c2812e2414d2454c2432e2034d2054ca019930389301a8b0588b03a8305983019a2838a281c8a8988a83c828998281aa2458a241c924989245c8249a8243aa2059a203c920999205c8a09a8a00154f0914f2814f0192f028af1112f3012f500af0990f0a88f2a80f1150f3050f1248f5048f3240f5140f0156e015ea0916e2816e091ea281ea01d2e02cae03caa1912e3812e580ae780aa09d0e0ac8e2ac0e0bc8a2bc0a1950e3850e1a48e5848e3a40e5940e7848a7940a0196d019e9029e51116d3016d111e9301e9501e501d4d02ccd01dc903cc902dc503d451914d3814d580cd191c9381c9780c9581c57814511d0d12c8d32c0d13c8933c0953c051990d3890d1a88d5888d3a80d5980d1b889788893b809798095b8057a8050996c099e80a9e42a9e01156c3056c115e8305e8125e4505e4325e0515e009d4c0accc09dc80bcc80adc40bd442adc02bd401954c3854c584cc195c8385c8784c81a5c4585c4785443a5c0595c07954011d2c12cac32c2c11da813ca833c2812da413d2453c2432da033d2053ca01992c3892c1a8ac588ac3a82c5982c199a8389a81b8a8788a83b828798281a9a4589a41b924789245b8247a8243a9a0599a03b920799205b8a07a8a0 20
set_option maxRecDepth 60000 in
set_option maxHeartbeats 4000000 in
def cell := get 0x4006000028002a0000009200000a28a0000000800c000050005400000124000014514000000100180000a000a800000248000028a280000002003000014001500000049000005145000000000000000000000000000000000000000000000800c000050005400000124000014514000000100180000a000a800000248000028a280000002003000014001500000049000005145000000000000000000000000000000000000000000000800c000050005400000124000014514000000100180000a000a800000248000028a28000000000000000000000000000000000000000000004006000028002a0000009200000a28a0000000000000000000000000000000000000000000000000000000000000000000000000000000000200300001400150000004900000514500000004006000028002a0000009200000a28a0000000800c00005000540000012400001451400000000000000000000000000000000000000000000200300001400150000004900000514500000004006000028002a0000009200000a28a00000000000000000000000000000000000000000000100180000a000a800000248000028a280000000000000000000000000000000000000000000000000000000000000000000000000000000000800c000050005400000124000014514000000100180000a000a800000248000028a28000000000000000000000000000000000000000000004006000028002a0000009200000a28a00000000000000000000000000000000000000000000000000000000000000000000000000000000002003000014001500000049000005145000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fefd2648628cc2910c284e742a4241a4280925fdfa4c90c519852218509ce85484834850124bfbf499218a330a4430a139d0a9090690a02497fffd320300671400700073f150000db00000000000004006000028002a0000009200000a28bfdfa4c90c519852218509ce85484834850124bfbf499218a330a4430a139d0a9090690a02497fffd320300671400700073f150000db00000000000004006000028002a0000009200000a28bfdfa4c90c519852218509ce85484834850124bfffe990180338a00380039f8a80006d80000000000002003000014001500000049000005145ffffa640600ce2800e000e7e2a0001b60000000000000800c00005000540000012400001451400000000000000000000000000000000000007f7e9324314661488614273a152120d2140492fefd2648628cc2910c284e742a4241a4280925ffff4c80c019c5001c001cfc5400036c000000000000100180000a000a800000248000028a2ff7e9324314661488614273a152120d2140492ffffa640600ce2800e000e7e2a0001b60000000000000800c000050005400000124000014517fffe990180338a00380039f8a80006d8000000000000200300001400150000004900000514500000000000000000000000000000000000001fdfa4c90c519852218509ce85484834850124bfffe990180338a00380039f8a80006d80000000000002003000014001500000049000005145ffffa640600ce2800e000e7e2a0001b60000000000000800c00005000540000012400001451400000000000000000000000000000000000007fffd320300671400700073f150000db00000000000004006000028002a0000009200000a28a0000000000000000000000000000000000000000000000000000000000000000000000000000081400000001000010000050000000900000001028000000020000200000a000000120000000205000000004000040000140000002400000000000000000000000000000000000000000000000000000000000000000000000000000000001028000000020000200000a000000120000000205000000004000040000140000002400000000000000000000000000000000000000000000000000000000000000000000000000000000001028000000020000200000a00000012000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040a000000008000080000280000004800000008140000000100001000005000000090000000000000000000000000000000000000000000000000000000000000000000000000000000000040a00000000800008000028000000480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001028000000020000200000a00000012000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dcd474d1491e8ba428911d50b8908960924051b9a8e9a2923d174851223aa1712112c12480a3fbf5fb07807f2e00f0007fd2f80037b0000007f7e9324314661488614273a152120d2140492fefd2648628cc2910c284e742a4241a4280925b9a8e9a2923d174851223aa1712112c12480a3fbf5fb07807f2e00f0007fd2f80037b0000007f7e9324314661488614273a152120d2140492fefd2648628cc2910c284e742a4241a4280925fdfafd83c03f970078003fe97c001bd8000003fbf499218a330a4430a139d0a9090690a02497f7e9324314661488614273a152120d2140492ffffa640600ce2800e000e7e2a0001b6000001ffff4c80c019c5001c001cfc5400036c000000000000100180000a000a800000248000028a2ee6a3a68a48f45d214488ea85c4844b0492028fefd7ec1e01fcb803c001ff4be000dec000001fdfa4c90c519852218509ce85484834850124bfbf499218a330a4430a139d0a9090690a02497f7ebf60f00fe5c01e000ffa5f0006f6000000fefd2648628cc2910c284e742a4241a4280925fdfa4c90c519852218509ce85484834850124bfffe990180338a00380039f8a80006d8000007fffd320300671400700073f150000db00000000000004006000028002a0000009200000a28bfdfafd83c03f970078003fe97c001bd8000003fbf499218a330a4430a139d0a9090690a02497f7e9324314661488614273a152120d2140492ffffa640600ce2800e000e7e2a0001b6000001ffff4c80c019c5001c001cfc5400036c000000000000100180000a000a800000248000028a2ffffd320300671400700073f150000db000000ffffa640600ce2800e000e7e2a0001b60000000000000800c00005000540000012400001451400000000000000000000000000000000000006524ba66a172a0c0ca0032520c01b2460000c3ca4974cd42e54181940064a41803648c000187d0c0fd9bc5c803030000cc003c06c00000030c040a00000000800008000028000000480000000814000000010000100000500000009000000ca4974cd42e54181940064a41803648c000187d0c0fd9bc5c803030000cc003c06c00000030c040a00000000800008000028000000480000000814000000010000100000500000009000000e8607ecde2e40181800066001e03600000018602050000000040000400001400000024000000040a0000000080000800002800000048000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032925d3350b95060650019290600d923000061f4303f66f17200c0c00033000f01b0000000c301028000000020000200000a0000001200000002050000000040000400001400000024000003a181fb378b90060600019800780d8000000618081400000001000010000050000000900000001028000000020000200000a0000001200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e8607ecde2e40181800066001e03600000018602050000000040000400001400000024000000040a0000000080000800002800000048000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000808028028000000000000800180000000000010100500500000000000010003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001010050050000000000001000300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004040140140000000000004000c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020140000480144000001240001451401b9a8eb86803d3f00d0003aa3f00036c00000037351d345247a2e90a2447542e2422582490146e6a3a68a48f45d214488ea85c4844b0492028dcd474d1491e8ba428911d50b8908960924051b9a8eb86803d3f00d0003aa3f00036c00000037351d345247a2e90a2447542e2422582490146e6a3a68a48f45d214488ea85c4844b0492028dcd474d1491e8ba428911d50b8908960924051fdfafd83c03f970078003fe97c001bd8000003fbf5fb07807f2e00f0007fd2f80037b0000007f7ebf60f00fe5c01e000ffa5f0006f6000000fefd2648628cc2910c284e742a4241a4280925fdfa4c90c519852218509ce85484834850124bfbf499218a330a4430a139d0a9090690a02496e6a3ae1a00f4fc034000ea8fc000db0000000dcd474d1491e8ba428911d50b8908960924051b9a8e9a2923d174851223aa1712112c12480a37351d345247a2e90a2447542e2422582490147f7ebf60f00fe5c01e000ffa5f0006f6000000fefd7ec1e01fcb803c001ff4be000dec000001fdfafd83c03f970078003fe97c001bd8000003fbf499218a330a4430a139d0a9090690a02497f7e9324314661488614273a152120d2140492fefd2648628cc2910c284e742a4241a4280925fdfafd83c03f970078003fe97c001bd8000003fbf5fb07807f2e00f0007fd2f80037b0000007f7ebf60f00fe5c01e000ffa5f0006f6000000fefd2648628cc2910c284e742a4241a4280925fdfa4c90c519852218509ce85484834850124bfbf499218a330a4430a139d0a9090690a02497fffd320300671400700073f150000db000000ffffa640600ce2800e000e7e2a0001b6000001ffff4c80c019c5001c001cfc5400036c000000000000100180000a000a800000248000028a2820a000e05f1401bf40cf0a8006dfdb00c30ffd8c075df4bfc1fb78019fc01f8dbe0001861ff9492e99a85ca83032800c9483006c91800030f2925d3350b95060650019290600d923000061e524ba66a172a0c0ca0032520c01b2460000c3d8c075df4bfc1fb78019fc01f8dbe0001861ff9492e99a85ca83032800c9483006c91800030f2925d3350b95060650019290600d923000061e524ba66a172a0c0ca0032520c01b2460000c3e8607ecde2e40181800066001e036000000187d0c0fd9bc5c803030000cc003c06c00000030fa181fb378b90060600019800780d8000000618081400000001000010000050000000900000001028000000020000200000a00000012000000020500000000400004000014000000240000036301d77d2ff07ede0067f007e36f80006187fe524ba66a172a0c0ca0032520c01b2460000c3ca4974cd42e54181940064a41803648c0001879492e99a85ca83032800c9483006c91800030fa181fb378b90060600019800780d800000061f4303f66f17200c0c00033000f01b0000000c3e8607ecde2e40181800066001e03600000018602050000000040000400001400000024000000040a00000000800008000028000000480000000814000000010000100000500000009000000e8607ecde2e40181800066001e036000000187d0c0fd9bc5c803030000cc003c06c00000030fa181fb378b90060600019800780d8000000618081400000001000010000050000000900000001028000000020000200000a000000120000000205000000004000040000140000002400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010f06507d068580de5867f01fe00380380001fcd80f0ee00debfdbcb0cf0030000700700003f20200a00a000000000000200060000000000004040140140000000000004000c00000000000080802802800000000000080018000000000004d80f0ee00debfdbcb0cf0030000700700003f20200a00a000000000000200060000000000004040140140000000000004000c0000000000008080280280000000000008001800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013603c3b8037aff6f2c33c00c0001c01c0000fc80802802800000000000080018000000000001010050050000000000001000300000000000020200a00a0000000000002000600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013000c38000383f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000402800009002880000024800028a28000000008050000120051000000490000514500000000100a00002400a2000000920000a28a0000000020140000480144000001240001451401b9a8eb86803d3f00d0003aa3f00036c00000037351d70d007a7e01a0007547e0006d80000006e6a3ae1a00f4fc034000ea8fc000db0000000dcd475c3401e9f8068001d51f8001b60000001b9a8e9a2923d174851223aa1712112c12480a37351d345247a2e90a2447542e2422582490146e6a3a68a48f45d214488ea85c4844b0492028dcd474d1491e8ba428911d50b8908960924051b9a8e9a2923d174851223aa1712112c12480a37351d345247a2e90a2447542e2422582490146e6a3ae1a00f4fc034000ea8fc000db0000000dcd475c3401e9f8068001d51f8001b60000001b9a8eb86803d3f00d0003aa3f00036c00000037351d70d007a7e01a0007547e0006d80000006e6a3a68a48f45d214488ea85c4844b0492028dcd474d1491e8ba428911d50b8908960924051b9a8e9a2923d174851223aa1712112c12480a37351d345247a2e90a2447542e2422582490146e6a3a68a48f45d214488ea85c4844b0492028dcd474d1491e8ba428911d50b8908960924051fdfafd83c03f970078003fe97c001bd8000003fbf5fb07807f2e00f0007fd2f80037b0000007f7ebf60f00fe5c01e000ffa5f0006f6000000fefd7ec1e01fcb803c001ff4be000dec000001fdfafd83c03f970078003fe97c001bd8000003fbf5fb07807f2e00f0007fd2f80037b0000007f7e9324314661488614273a152120d2140492fefd2648628cc2910c284e742a4241a4280925fdfa4c90c519852218509ce85484834850124bfbf499218a330a4430a139d0a9090690a02490000001e0ff0003fc0fff00000fff000ffffff0414001c0be28037e819e15000dbfb601861fe0828003817c5006fd033c2a001b7f6c030c3fc105000702f8a00dfa0678540036fed806187f820a000e05f1401bf40cf0a8006dfdb00c30ffd8c075df4bfc1fb78019fc01f8dbe0001861ffb180ebbe97f83f6f0033f803f1b7c00030c3ff6301d77d2ff07ede0067f007e36f80006187fec603aefa5fe0fdbc00cfe00fc6df0000c30ffca4974cd42e54181940064a41803648c0001879492e99a85ca83032800c9483006c91800030f2925d3350b95060650019290600d923000061e524ba66a172a0c0ca0032520c01b2460000c3ca4974cd42e54181940064a41803648c0001879492e99a85ca83032800c9483006c91800030f6301d77d2ff07ede0067f007e36f80006187fec603aefa5fe0fdbc00cfe00fc6df0000c30ffd8c075df4bfc1fb78019fc01f8dbe0001861ffb180ebbe97f83f6f0033f803f1b7c00030c3ff2925d3350b95060650019290600d923000061e524ba66a172a0c0ca0032520c01b2460000c3ca4974cd42e54181940064a41803648c0001879492e99a85ca83032800c9483006c91800030f2925d3350b95060650019290600d923000061e524ba66a172a0c0ca0032520c01b2460000c3e8607ecde2e40181800066001e036000000187d0c0fd9bc5c803030000cc003c06c00000030fa181fb378b90060600019800780d800000061f4303f66f17200c0c00033000f01b0000000c3e8607ecde2e40181800066001e036000000187d0c0fd9bc5c803030000cc003c06c00000030c040a0000000080000800002800000048000000081400000001000010000050000000900000001028000000020000200000a00000012000000020500000000400004000014000000240000001c7e00f07f8f81ffffff87f807fffffffffffa1e0ca0fa0d0b01bcb0cfe03fc00700700003f43c1941f41a160379619fc07f800e00e00007e8783283e8342c06f2c33f80ff001c01c0000fd0f06507d068580de5867f01fe00380380001fcd80f0ee00debfdbcb0cf0030000700700003f9b01e1dc01bd7fb79619e0060000e00e00007f3603c3b8037aff6f2c33c00c0001c01c0000fe6c07877006f5fede58678018000380380001f9010050050000000000001000300000000000020200a00a000000000000200060000000000004040140140000000000004000c00000000000080802802800000000000080018000000000001010050050000000000001000300000000000020200a00a000000000000200060000000000013603c3b8037aff6f2c33c00c0001c01c0000fe6c07877006f5fede58678018000380380001fcd80f0ee00debfdbcb0cf0030000700700003f9b01e1dc01bd7fb79619e0060000e00e00007e4040140140000000000004000c00000000000080802802800000000000080018000000000001010050050000000000001000300000000000020200a00a000000000000200060000000000004040140140000000000004000c0000000000008080280280000000000008001800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cfff3c7fffc7c0fffffffffffffffffffffffe6001870000707e000000000000000000000004c0030e0000e0fc00000000000000000000000980061c0001c1f8000000000000000000000013000c38000383f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000402800009002880000024800028a28000000008050000120051000000490000514500000000100a00002400a2000000920000a28a0000000020140000480144000001240001451400000000402800009002880000024800028a28000000008050000120051000000490000514500000000100a00002400a2000000920000a28a0000000020140000480144000001240001451400000000402800009002880000024800028a280000000080500001200510000004900005145006e6a3ae1a00f4fc034000ea8fc000db0000000dcd475c3401e9f8068001d51f8001b60000001b9a8eb86803d3f00d0003aa3f00036c00000037351d70d007a7e01a0007547e0006d80000006e6a3ae1a00f4fc034000ea8fc000db0000000dcd475c3401e9f8068001d51f8001b60000001b9a8eb86803d3f00d0003aa3f00036c00000037351d70d007a7e01a0007547e0006d80000006e6a3ae1a00f4fc034000ea8fc000db0000000dcd475c3401e9f8068001d51f8001b60000001b9a8e9a2923d174851223aa1712112c12480a37351d345247a2e90a2447542e2422582490146e6a3a68a48f45d214488ea85c4844b0492028dcd474d1491e8ba428911d50b8908960924051b9a8e9a2923d174851223aa1712112c12480a37351d345247a2e90a2447542e2422582490146e6a3a68a48f45d214488ea85c4844b0492028dcd474d1491e8ba428911d50b8908960924051b9a8e9a2923d174851223aa1712112c12480a37351d345247a2e90a2447542e2422582490140000001e0ff0003fc0fff00000fff000ffffff0000003c1fe0007f81ffe00001ffe001fffffe000000783fc000ff03ffc00003ffc003fffffc000000f07f8001fe07ff800007ff8007fffff8000001e0ff0003fc0fff00000fff000ffffff0414001c0be28037e819e15000dbfb601861fe0828003817c5006fd033c2a001b7f6c030c3fc105000702f8a00dfa0678540036fed806187f820a000e05f1401bf40cf0a8006dfdb00c30ff0414001c0be28037e819e15000dbfb601861fe0828003817c5006fd033c2a001b7f6c030c3fc105000702f8a00dfa0678540036fed806187f820a000e05f1401bf40cf0a8006dfdb00c30ff0414001c0be28037e819e15000dbfb601861fe0828003817c5006fd033c2a001b7f6c030c3ff6301d77d2ff07ede0067f007e36f80006187fec603aefa5fe0fdbc00cfe00fc6df0000c30ffd8c075df4bfc1fb78019fc01f8dbe0001861ffb180ebbe97f83f6f0033f803f1b7c00030c3ff6301d77d2ff07ede0067f007e36f80006187fec603aefa5fe0fdbc00cfe00fc6df0000c30ffd8c075df4bfc1fb78019fc01f8dbe0001861ffb180ebbe97f83f6f0033f803f1b7c00030c3ff6301d77d2ff07ede0067f007e36f80006187fec603aefa5fe0fdbc00cfe00fc6df0000c30ffca4974cd42e54181940064a41803648c0001879492e99a85ca83032800c9483006c91800030f2925d3350b95060650019290600d923000061e524ba66a172a0c0ca0032520c01b2460000c3ca4974cd42e54181940064a41803648c0001879492e99a85ca83032800c9483006c91800030f2925d3350b95060650019290600d923000061e524ba66a172a0c0ca0032520c01b2460000c3ca4974cd42e54181940064a41803648c0001879492e99a85ca83032800c9483006c91800030c1c7e00f07f8f81ffffff87f807fffffffffff838fc01e0ff1f03ffffff0ff00ffffffffffff071f803c1fe3e07fffffe1fe01fffffffffffe0e3f00783fc7c0ffffffc3fc03fffffffffffc1c7e00f07f8f81ffffff87f807fffffffffffa1e0ca0fa0d0b01bcb0cfe03fc00700700003f43c1941f41a160379619fc07f800e00e00007e8783283e8342c06f2c33f80ff001c01c0000fd0f06507d068580de5867f01fe00380380001fa1e0ca0fa0d0b01bcb0cfe03fc00700700003f43c1941f41a160379619fc07f800e00e00007e8783283e8342c06f2c33f80ff001c01c0000fd0f06507d068580de5867f01fe00380380001fa1e0ca0fa0d0b01bcb0cfe03fc00700700003f43c1941f41a160379619fc07f800e00e00007f3603c3b8037aff6f2c33c00c0001c01c0000fe6c07877006f5fede58678018000380380001fcd80f0ee00debfdbcb0cf0030000700700003f9b01e1dc01bd7fb79619e0060000e00e00007f3603c3b8037aff6f2c33c00c0001c01c0000fe6c07877006f5fede58678018000380380001fcd80f0ee00debfdbcb0cf0030000700700003f9b01e1dc01bd7fb79619e0060000e00e00007f3603c3b8037aff6f2c33c00c0001c01c0000fe6c07877006f5fede58678018000380380001f9010050050000000000001000300000000000020200a00a000000000000200060000000000004040140140000000000004000c00000000000080802802800000000000080018000000000001010050050000000000001000300000000000020200a00a000000000000200060000000000004040140140000000000004000c00000000000080802802800000000000080018000000000001010050050000000000001000300000000000020200a00a00000000000020006000000000000cfff3c7fffc7c0fffffffffffffffffffffffd9ffe78ffff8f81fffffffffffffffffffffffb3ffcf1ffff1f03fffffffffffffffffffffff67ff9e3fffe3e07ffffffffffffffffffffffecfff3c7fffc7c0fffffffffffffffffffffffe6001870000707e000000000000000000000004c0030e0000e0fc00000000000000000000000980061c0001c1f8000000000000000000000013000c38000383f0000000000000000000000026001870000707e000000000000000000000004c0030e0000e0fc00000000000000000000000980061c0001c1f8000000000000000000000013000c38000383f0000000000000000000000026001870000707e000000000000000000000004c0030e0000e0fc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100a00002400a2000000920000a28a0000000020140000480144000001240001451400000000402800009002880000024800028a28000000008050000120051000000490000514500000000100a00002400a2000000920000a28a0000000020140000480144000001240001451400000000402800009002880000024800028a28000000008050000120051000000490000514500000000100a00002400a2000000920000a28a0000000020140000480144000001240001451400000000402800009002880000024800028a28000000008050000120051000000490000514500000000100a00002400a2000000920000a28a0000000020140000480144000001240001451400000000402800009002880000024800028a28000000008050000120051000000490000514500000000100a00002400a2000000920000a28a0000000020140000480144000001240001451400000000402800009002880000024800028a280000000080500001200510000004900005145000000001e0ff0003fc0fff00000fff000ffffff0000003c1fe0007f81ffe00001ffe001fffffe000000783fc000ff03ffc00003ffc003fffffc000000f07f8001fe07ff800007ff8007fffff8000001e0ff0003fc0fff00000fff000ffffff0000003c1fe0007f81ffe00001ffe001fffffe000000783fc000ff03ffc00003ffc003fffffc000000f07f8001fe07ff800007ff8007fffff8000001e0ff0003fc0fff00000fff000ffffff0000003c1fe0007f81ffe00001ffe001fffffe000000783fc000ff03ffc00003ffc003fffffc000000f07f8001fe07ff800007ff8007fffff8000001e0ff0003fc0fff00000fff000ffffff0000003c1fe0007f81ffe00001ffe001fffffe000000783fc000ff03ffc00003ffc003fffffc105000702f8a00dfa0678540036fed806187f820a000e05f1401bf40cf0a8006dfdb00c30ff0414001c0be28037e819e15000dbfb601861fe0828003817c5006fd033c2a001b7f6c030c3fc105000702f8a00dfa0678540036fed806187f820a000e05f1401bf40cf0a8006dfdb00c30ff0414001c0be28037e819e15000dbfb601861fe0828003817c5006fd033c2a001b7f6c030c3fc105000702f8a00dfa0678540036fed806187f820a000e05f1401bf40cf0a8006dfdb00c30ff0414001c0be28037e819e15000dbfb601861fe0828003817c5006fd033c2a001b7f6c030c3fc105000702f8a00dfa0678540036fed806187f820a000e05f1401bf40cf0a8006dfdb00c30ff0414001c0be28037e819e15000dbfb601861fe0828003817c5006fd033c2a001b7f6c030c3fc105000702f8a00dfa0678540036fed806187f820a000e05f1401bf40cf0a8006dfdb00c30ff0414001c0be28037e819e15000dbfb601861fe0828003817c5006fd033c2a001b7f6c030c3fc1c7e00f07f8f81ffffff87f807fffffffffff838fc01e0ff1f03ffffff0ff00ffffffffffff071f803c1fe3e07fffffe1fe01fffffffffffe0e3f00783fc7c0ffffffc3fc03fffffffffffc1c7e00f07f8f81ffffff87f807fffffffffff838fc01e0ff1f03ffffff0ff00ffffffffffff071f803c1fe3e07fffffe1fe01fffffffffffe0e3f00783fc7c0ffffffc3fc03fffffffffffc1c7e00f07f8f81ffffff87f807fffffffffff838fc01e0ff1f03ffffff0ff00ffffffffffff071f803c1fe3e07fffffe1fe01fffffffffffe0e3f00783fc7c0ffffffc3fc03fffffffffffc1c7e00f07f8f81ffffff87f807fffffffffff838fc01e0ff1f03ffffff0ff00ffffffffffff071f803c1fe3e07fffffe1fe01fffffffffffe8783283e8342c06f2c33f80ff001c01c0000fd0f06507d068580de5867f01fe00380380001fa1e0ca0fa0d0b01bcb0cfe03fc00700700003f43c1941f41a160379619fc07f800e00e00007e8783283e8342c06f2c33f80ff001c01c0000fd0f06507d068580de5867f01fe00380380001fa1e0ca0fa0d0b01bcb0cfe03fc00700700003f43c1941f41a160379619fc07f800e00e00007e8783283e8342c06f2c33f80ff001c01c0000fd0f06507d068580de5867f01fe00380380001fa1e0ca0fa0d0b01bcb0cfe03fc00700700003f43c1941f41a160379619fc07f800e00e00007e8783283e8342c06f2c33f80ff001c01c0000fd0f06507d068580de5867f01fe00380380001fa1e0ca0fa0d0b01bcb0cfe03fc00700700003f43c1941f41a160379619fc07f800e00e00007e8783283e8342c06f2c33f80ff001c01c0000fd0f06507d068580de5867f01fe00380380001fa1e0ca0fa0d0b01bcb0cfe03fc00700700003f43c1941f41a160379619fc07f800e00e00007ecfff3c7fffc7c0fffffffffffffffffffffffd9ffe78ffff8f81fffffffffffffffffffffffb3ffcf1ffff1f03fffffffffffffffffffffff67ff9e3fffe3e07ffffffffffffffffffffffecfff3c7fffc7c0fffffffffffffffffffffffd9ffe78ffff8f81fffffffffffffffffffffffb3ffcf1ffff1f03fffffffffffffffffffffff67ff9e3fffe3e07ffffffffffffffffffffffecfff3c7fffc7c0fffffffffffffffffffffffd9ffe78ffff8f81fffffffffffffffffffffffb3ffcf1ffff1f03fffffffffffffffffffffff67ff9e3fffe3e07ffffffffffffffffffffffecfff3c7fffc7c0fffffffffffffffffffffffd9ffe78ffff8f81fffffffffffffffffffffffb3ffcf1ffff1f03fffffffffffffffffffffff980061c0001c1f8000000000000000000000013000c38000383f0000000000000000000000026001870000707e000000000000000000000004c0030e0000e0fc00000000000000000000000980061c0001c1f8000000000000000000000013000c38000383f0000000000000000000000026001870000707e000000000000000000000004c0030e0000e0fc00000000000000000000000980061c0001c1f8000000000000000000000013000c38000383f0000000000000000000000026001870000707e000000000000000000000004c0030e0000e0fc00000000000000000000000980061c0001c1f8000000000000000000000013000c38000383f0000000000000000000000026001870000707e000000000000000000000004c0030e0000e0fc00000000000000000000000980061c0001c1f8000000000000000000000013000c38000383f0000000000000000000000026001870000707e000000000000000000000004c0030e0000e0fc00000000000000000000000000000787f8002fd0ff800002bf6c1b7fe1860000000f0ff0005fa1ff0000057ed836ffc30c0000001e1fe000bf43fe00000afdb06dff86180000003c3fc0017e87fc000015fb60dbff0c300000003c1fe0007f81ffe00001ffe001fffffe000000f0ff0005fa1ff0000057ed836ffc30c0000001e1fe000bf43fe00000afdb06dff86180000003c3fc0017e87fc000015fb60dbff0c300000003c1fe0007f81ffe00001ffe001fffffe000000f0ff0005fa1ff0000057ed836ffc30c0000001e1fe000bf43fe00000afdb06dff86180000001e0ff0003fc0fff00000fff000ffffff000000787f8002fd0ff800002bf6c1b7fe1860000000783fc000ff03ffc00003ffc003fffffc000000f07f8001fe07ff800007ff8007fffff8000003c3fc0017e87fc000015fb60dbff0c30000000787f8002fd0ff800002bf6c1b7fe1860000000f0ff0005fa1ff0000057ed836ffc30c0000000f07f8001fe07ff800007ff8007fffff8000003c3fc0017e87fc000015fb60dbff0c30000000787f8002fd0ff800002bf6c1b7fe1860000000783fc000ff03ffc00003ffc003fffffc000001e1fe000bf43fe00000afdb06dff86180000001e0ff0003fc0fff00000fff000ffffff0000003c1fe0007f81ffe00001ffe001fffffe000000f0ff0005fa1ff0000057ed836ffc30c0000001e1fe000bf43fe00000afdb06dff86180000001e0ff0003fc0fff00000fff000ffffff000000787f8002fd0ff800002bf6c1b7fe1860000000783fc000ff03ffc00003ffc003fffffc000000f07f8001fe07ff800007ff8007fffff8000003c3fc0017e87fc000015fb60dbff0c300000003c1fe0007f81ffe00001ffe001fffffe000000783fc000ff03ffc00003ffc003fffffc000000f07f8001fe07ff800007ff8007fffff80000000000000000002a0000000000000a28a000000000000000000054000000000000145140000000000000000000a800000000000028a28000000000000000000150000000000000514500000000000000000000000000000000000000000000000000000000054000000000000145140000000000000000000a800000000000028a28000000000000000000150000000000000514500000000000000000000000000000000000000000000000000000000054000000000000145140000000000000000000a800000000000028a28000000000000000000000000000000000000000000000000000000002a0000000000000a28a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000150000000000000514500000000000000000002a0000000000000a28a0000000000000000000540000000000001451400000000000000000000000000000000000000000000000000000000150000000000000514500000000000000000002a0000000000000a28a000000000000000000000000000000000000000000000000000000000a800000000000028a28000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000054000000000000145140000000000000000000a800000000000028a28000000000000000000000000000000000000000000000000000000002a0000000000000a28a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000150000000000000514500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f69826b19808c96c3180086095b00c49860001ed304d63301192d8630010c12b6018930c0003da609ac6602325b0c600218256c03126180007fffd31c0fc6703e80fc073f00fb6000ff0c30000000787f8002fd0ff800002bf6c1b7fe1861ed304d63301192d8630010c12b6018930c0003da609ac6602325b0c600218256c03126180007fffd31c0fc6703e80fc073f00fb6000ff0c30000000787f8002fd0ff800002bf6c1b7fe1861ed304d63301192d8630010c12b6018930c0003fffe98e07e3381f407e039f807db0007f86180000003c3fc0017e87fc000015fb60dbff0c30ffffa6381f8ce07d01f80e7e01f6c001fe1860000000f0ff0005fa1ff0000057ed836ffc30c0000000f07f8001fe07ff800007ff8007ffffffb4c1358cc0464b618c004304ad80624c30000f69826b19808c96c3180086095b00c49860001ffff4c703f19c0fa03f01cfc03ed8003fc30c0000001e1fe000bf43fe00000afdb06dff86187b4c1358cc0464b618c004304ad80624c30000ffffa6381f8ce07d01f80e7e01f6c001fe1860000000f0ff0005fa1ff0000057ed836ffc30c3fffe98e07e3381f407e039f807db0007f86180000003c3fc0017e87fc000015fb60dbff0c300000003c1fe0007f81ffe00001ffe001ffffffed304d63301192d8630010c12b6018930c0003fffe98e07e3381f407e039f807db0007f86180000003c3fc0017e87fc000015fb60dbff0c30ffffa6381f8ce07d01f80e7e01f6c001fe1860000000f0ff0005fa1ff0000057ed836ffc30c0000000f07f8001fe07ff800007ff8007fffffffffd31c0fc6703e80fc073f00fb6000ff0c30000000787f8002fd0ff800002bf6c1b7fe1860000000783fc000ff03ffc00003ffc003fffffc000000f07f8001fe07ff800007ff8007fffff873c001c0d42600686281330001920d22808610e7800381a84c00d0c502660003241a45010c21cf000703509801a18a04cc000648348a021841c7e00e07e038034380001f800db06d80000000000000000000000002a0000000000000a28a0e7800381a84c00d0c502660003241a45010c21cf000703509801a18a04cc000648348a021841c7e00e07e038034380001f800db06d80000000000000000000000002a0000000000000a28a0e7800381a84c00d0c502660003241a45010c20e3f00703f01c01a1c0000fc006d836c0000000000000000000000001500000000000005145038fc01c0fc070068700003f001b60db000000000000000000000000054000000000000145140000000000000000000000000000000000000039e000e06a1300343140998000c9069140430873c001c0d42600686281330001920d2280861071f80381f80e00d0e00007e0036c1b60000000000000000000000000a800000000000028a2839e000e06a1300343140998000c9069140430838fc01c0fc070068700003f001b60db000000000000000000000000054000000000000145140e3f00703f01c01a1c0000fc006d836c0000000000000000000000001500000000000005145000000000000000000000000000000000000000e7800381a84c00d0c502660003241a45010c20e3f00703f01c01a1c0000fc006d836c0000000000000000000000001500000000000005145038fc01c0fc070068700003f001b60db00000000000000000000000005400000000000014514000000000000000000000000000000000000001c7e00e07e038034380001f800db06d80000000000000000000000002a0000000000000a28a0000000000000000000000000000000000000000000000000000000000000000000000000000001400001400000000000050001200000000000028000028000000000000a000240000000000005000005000000000000140004800000000000000000000000000000000000000000000000000000000000000000000000000000000000000028000028000000000000a000240000000000005000005000000000000140004800000000000000000000000000000000000000000000000000000000000000000000000000000000000000028000028000000000000a00024000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a00000a000000000000280009000000000000140000140000000000005000120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a00000a00000000000028000900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028000028000000000000a00024000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010200001400400000014000120000000000000204000028008000000280002400000003da61f8c0606f01b00600678006c00006180007b4c1358cc0464b618c004304ad80624c30000f69826b19808c96c3180086095b00c4986000000000204000028008000000280002400000003da61f8c0606f01b00600678006c00006180007b4c1358cc0464b618c004304ad80624c30000f69826b19808c96c3180086095b00c49860001ed30fc60303780d8030033c0036000030c0003da609ac6602325b0c600218256c03126180007b4c1358cc0464b618c004304ad80624c30000ffffa6381f8ce07d01f80e7e01f6c001fe1861ffff4c703f19c0fa03f01cfc03ed8003fc30c0000001e1fe000bf43fe00000afdb06dff86180000008100000a0020000000a0000900000000f6987e30181bc06c018019e001b00001860001ed304d63301192d8630010c12b6018930c0003da609ac6602325b0c600218256c03126180007b4c3f180c0de03600c00cf000d80000c30000f69826b19808c96c3180086095b00c49860001ed304d63301192d8630010c12b6018930c0003fffe98e07e3381f407e039f807db0007f86187fffd31c0fc6703e80fc073f00fb6000ff0c30000000787f8002fd0ff800002bf6c1b7fe1861ed30fc60303780d8030033c0036000030c0003da609ac6602325b0c600218256c03126180007b4c1358cc0464b618c004304ad80624c30000ffffa6381f8ce07d01f80e7e01f6c001fe1861ffff4c703f19c0fa03f01cfc03ed8003fc30c0000001e1fe000bf43fe00000afdb06dff86187fffd31c0fc6703e80fc073f00fb6000ff0c30ffffa6381f8ce07d01f80e7e01f6c001fe1860000000f0ff0005fa1ff0000057ed836ffc30c0000000f07f8001fe07ff800007ff8007fffff8840006ea52c00d2d4844c000c4984b0861014108000dd4a5801a5a9089800189309610c2029cc30fdfbf5c783db780003c03f66dbd800000039e000e06a1300343140998000c9069140430873c001c0d42600686281330001920d2280861108000dd4a5801a5a9089800189309610c2029cc30fdfbf5c783db780003c03f66dbd800000039e000e06a1300343140998000c9069140430873c001c0d42600686281330001920d2280861e6187efdfae3c1edbc0001e01fb36dec0000001cf000703509801a18a04cc000648348a0218439e000e06a1300343140998000c9069140430838fc01c0fc070068700003f001b60db000000071f80381f80e00d0e00007e0036c1b60000000000000000000000000a800000000000028a284200037529600696a4226000624c25843080a730c3f7efd71e0f6de0000f00fd9b6f60000000e7800381a84c00d0c502660003241a45010c21cf000703509801a18a04cc000648348a021879861fbf7eb8f07b6f00007807ecdb7b000000073c001c0d42600686281330001920d22808610e7800381a84c00d0c502660003241a45010c20e3f00703f01c01a1c0000fc006d836c0000001c7e00e07e038034380001f800db06d80000000000000000000000002a0000000000000a28ae6187efdfae3c1edbc0001e01fb36dec0000001cf000703509801a18a04cc000648348a0218439e000e06a1300343140998000c9069140430838fc01c0fc070068700003f001b60db000000071f80381f80e00d0e00007e0036c1b60000000000000000000000000a800000000000028a281c7e00e07e038034380001f800db06d800000038fc01c0fc070068700003f001b60db00000000000000000000000005400000000000014514000000000000000000000000000000000000020943804542850090f1541508648181b00051441287008a850a0121e2a82a10c903036000a2866601e31e003c06c3c5506001e00006c001450000a00000a0000000000002800090000000000001400001400000000000050001200000000041287008a850a0121e2a82a10c903036000a2866601e31e003c06c3c5506001e00006c001450000a00000a0000000000002800090000000000001400001400000000000050001200000000033300f18f001e0361e2a83000f000036000a2800050000050000000000001400048000000000000a00000a00000000000028000900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000104a1c022a142804878aa0a843240c0d80028a1998078c7800f01b0f1541800780001b00051400028000028000000000000a0002400000000000050000050000000000001400048000000000ccc03c63c00780d878aa0c003c0000d80028a0001400001400000000000050001200000000000028000028000000000000a000240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000033300f18f001e0361e2a83000f000036000a2800050000050000000000001400048000000000000a00000a00000000000028000900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008800284000050090000000000000000000000110005080000a012000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000110005080000a0120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000044001420000280480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000408000050010000000500004800000000000008100000a0020000000a0000900000000000001020000140040000001400012000000000000000000000000000000000000000000000000000408000050010000000500004800000000000008100000a0020000000a000090000000000000102000014004000000140001200000001ed30fc60303780d8030033c0036000030c0003da61f8c0606f01b00600678006c00006180007b4c3f180c0de03600c00cf000d80000c30000f69826b19808c96c3180086095b00c49860001ed304d63301192d8630010c12b6018930c0003da609ac6602325b0c600218256c031261800000000000000000000000000000000000000000000001020000140040000001400012000000000000020400002800800000028000240000000000000408000050010000000500004800000007b4c3f180c0de03600c00cf000d80000c30000f6987e30181bc06c018019e001b00001860001ed30fc60303780d8030033c0036000030c0003da609ac6602325b0c600218256c03126180007b4c1358cc0464b618c004304ad80624c30000f69826b19808c96c3180086095b00c49860001ed30fc60303780d8030033c0036000030c0003da61f8c0606f01b00600678006c00006180007b4c3f180c0de03600c00cf000d80000c30000f69826b19808c96c3180086095b00c49860001ed304d63301192d8630010c12b6018930c0003da609ac6602325b0c600218256c03126180007fffd31c0fc6703e80fc073f00fb6000ff0c30ffffa6381f8ce07d01f80e7e01f6c001fe1861ffff4c703f19c0fa03f01cfc03ed8003fc30c0000001e1fe000bf43fe00000afdb06dff861800000000000000000051000000000000514500000001df4a401fb7e8000001f8db1b60000000210001ba94b0034b52113000312612c21840504200037529600696a4226000624c25843080a0840006ea52c00d2d4844c000c4984b0861014000001df4a401fb7e8000001f8db1b60000000210001ba94b0034b52113000312612c21840504200037529600696a4226000624c25843080a0840006ea52c00d2d4844c000c4984b0861014e6187efdfae3c1edbc0001e01fb36dec000001cc30fdfbf5c783db780003c03f66dbd80000039861fbf7eb8f07b6f00007807ecdb7b000000073c001c0d42600686281330001920d22808610e7800381a84c00d0c502660003241a45010c21cf000703509801a18a04cc000648348a021840000077d29007edfa0000007e36c6d80000000840006ea52c00d2d4844c000c4984b0861014108000dd4a5801a5a9089800189309610c2028210001ba94b0034b52113000312612c21840539861fbf7eb8f07b6f00007807ecdb7b000000730c3f7efd71e0f6de0000f00fd9b6f6000000e6187efdfae3c1edbc0001e01fb36dec0000001cf000703509801a18a04cc000648348a0218439e000e06a1300343140998000c9069140430873c001c0d42600686281330001920d2280861e6187efdfae3c1edbc0001e01fb36dec000001cc30fdfbf5c783db780003c03f66dbd80000039861fbf7eb8f07b6f00007807ecdb7b000000073c001c0d42600686281330001920d22808610e7800381a84c00d0c502660003241a45010c21cf000703509801a18a04cc000648348a021841c7e00e07e038034380001f800db06d800000038fc01c0fc070068700003f001b60db000000071f80381f80e00d0e00007e0036c1b60000000000000000000000000a800000000000028a280028000029000001fd7782a0036c6dbd1451f8de000efa00ebfdbffaefe00fc000db7a28a3f8250e01150a140243c5505421920606c00145104a1c022a142804878aa0a843240c0d80028a20943804542850090f1541508648181b0005140de000efa00ebfdbffaefe00fc000db7a28a3f8250e01150a140243c5505421920606c00145104a1c022a142804878aa0a843240c0d80028a20943804542850090f1541508648181b00051433300f18f001e0361e2a83000f000036000a2866601e31e003c06c3c5506001e00006c001450ccc03c63c00780d878aa0c003c0000d80028a0001400001400000000000050001200000000000028000028000000000000a0002400000000000050000050000000000001400048000000000378003be803aff6ffebbf803f00036de8a28fe0943804542850090f1541508648181b00051441287008a850a0121e2a82a10c903036000a288250e01150a140243c5505421920606c001450ccc03c63c00780d878aa0c003c0000d80028a1998078c7800f01b0f1541800780001b00051433300f18f001e0361e2a83000f000036000a2800050000050000000000001400048000000000000a00000a0000000000002800090000000000001400001400000000000050001200000000033300f18f001e0361e2a83000f000036000a2866601e31e003c06c3c5506001e00006c001450ccc03c63c00780d878aa0c003c0000d80028a0001400001400000000000050001200000000000028000028000000000000a0002400000000000050000050000000000001400048000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000047a8143ea802c06fd2883aa3f24836c28a28026351870d50707e01a5107547e4906d851450022000a1000014024000000000000000000000044001420000280480000000000000000000000880028400005009000000000000000000000026351870d50707e01a5107547e4906d851450022000a100001402400000000000000000000004400142000028048000000000000000000000088002840000500900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000098d461c3541c1f8069441d51f9241b614514008800284000050090000000000000000000000110005080000a012000000000000000000000022000a10000140240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020400002800800000028000240000000000000408000050010000000500004800000000000008100000a0020000000a00009000000000000010200001400400000014000120000000000000204000028008000000280002400000000000004080000500100000005000048000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008100000a0020000000a0000900000000000001020000140040000001400012000000000000020400002800800000028000240000000000000408000050010000000500004800000000000008100000a0020000000a000090000000000000102000014004000000140001200000001ed30fc60303780d8030033c0036000030c0003da61f8c0606f01b00600678006c00006180007b4c3f180c0de03600c00cf000d80000c30000f6987e30181bc06c018019e001b00001860001ed30fc60303780d8030033c0036000030c0003da61f8c0606f01b00600678006c00006180007b4c1358cc0464b618c004304ad80624c30000f69826b19808c96c3180086095b00c49860001ed304d63301192d8630010c12b6018930c0003da609ac6602325b0c600218256c031261800000000000000000000000000000000000000000000000000000000000a2000000000000a28a0000000000000000000144000000000001451400000000000000000002880000000000028a28000000000000000000051000000000000514500000001df4a401fb7e8000001f8db1b60000000000003be94803f6fd0000003f1b636c00000000000077d29007edfa0000007e36c6d8000000000000efa5200fdbf4000000fc6d8db0000000108000dd4a5801a5a9089800189309610c2028210001ba94b0034b52113000312612c21840504200037529600696a4226000624c25843080a0840006ea52c00d2d4844c000c4984b0861014108000dd4a5801a5a9089800189309610c2028210001ba94b0034b52113000312612c21840500000077d29007edfa0000007e36c6d8000000000000efa5200fdbf4000000fc6d8db0000000000001df4a401fb7e8000001f8db1b60000000000003be94803f6fd0000003f1b636c00000004200037529600696a4226000624c25843080a0840006ea52c00d2d4844c000c4984b0861014108000dd4a5801a5a9089800189309610c2028210001ba94b0034b52113000312612c21840504200037529600696a4226000624c25843080a0840006ea52c00d2d4844c000c4984b0861014e6187efdfae3c1edbc0001e01fb36dec000001cc30fdfbf5c783db780003c03f66dbd80000039861fbf7eb8f07b6f00007807ecdb7b000000730c3f7efd71e0f6de0000f00fd9b6f6000000e6187efdfae3c1edbc0001e01fb36dec000001cc30fdfbf5c783db780003c03f66dbd800000039e000e06a1300343140998000c9069140430873c001c0d42600686281330001920d22808610e7800381a84c00d0c502660003241a45010c21cf000703509801a18a04cc000648348a021840000000000000001ffff800000007ffffffff80050000052000003faef054006d8db7a28a3f000a00000a4000007f5de0a800db1b6f45147e0014000014800000febbc15001b636de8a28fc0028000029000001fd7782a0036c6dbd1451f8de000efa00ebfdbffaefe00fc000db7a28a3f1bc001df401d7fb7ff5dfc01f8001b6f45147e378003be803aff6ffebbf803f00036de8a28fc6f00077d0075fedffd77f007e0006dbd1451fc1287008a850a0121e2a82a10c903036000a288250e01150a140243c5505421920606c00145104a1c022a142804878aa0a843240c0d80028a20943804542850090f1541508648181b00051441287008a850a0121e2a82a10c903036000a288250e01150a140243c5505421920606c001450378003be803aff6ffebbf803f00036de8a28fc6f00077d0075fedffd77f007e0006dbd1451f8de000efa00ebfdbffaefe00fc000db7a28a3f1bc001df401d7fb7ff5dfc01f8001b6f45147f04a1c022a142804878aa0a843240c0d80028a20943804542850090f1541508648181b00051441287008a850a0121e2a82a10c903036000a288250e01150a140243c5505421920606c00145104a1c022a142804878aa0a843240c0d80028a20943804542850090f1541508648181b00051433300f18f001e0361e2a83000f000036000a2866601e31e003c06c3c5506001e00006c001450ccc03c63c00780d878aa0c003c0000d80028a1998078c7800f01b0f1541800780001b00051433300f18f001e0361e2a83000f000036000a2866601e31e003c06c3c5506001e00006c001450000a00000a0000000000002800090000000000001400001400000000000050001200000000000028000028000000000000a000240000000000005000005000000000000140004800000000001ff0007ffc00000fffffffffffffffffffffc8f50287d500580dfa5107547e4906d851450011ea050faa00b01bf4a20ea8fc920db0a28a0023d40a1f54016037e9441d51f9241b6145140047a8143ea802c06fd2883aa3f24836c28a28026351870d50707e01a5107547e4906d85145004c6a30e1aa0e0fc034a20ea8fc920db0a28a0098d461c3541c1f8069441d51f9241b6145140131a8c386a8383f00d2883aa3f24836c28a280110005080000a012000000000000000000000022000a10000140240000000000000000000000440014200002804800000000000000000000008800284000050090000000000000000000000110005080000a012000000000000000000000022000a1000014024000000000000000000000098d461c3541c1f8069441d51f9241b6145140131a8c386a8383f00d2883aa3f24836c28a28026351870d50707e01a5107547e4906d85145004c6a30e1aa0e0fc034a20ea8fc920db0a28a00440014200002804800000000000000000000008800284000050090000000000000000000000110005080000a012000000000000000000000022000a10000140240000000000000000000000440014200002804800000000000000000000008800284000050090000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020400002800800000028000240000000000000408000050010000000500004800000000000008100000a0020000000a0000900000000000001020000140040000001400012000000000000020400002800800000028000240000000000000408000050010000000500004800000000000008100000a0020000000a000090000000000000102000014004000000140001200000000000002040000280080000002800024000000000000040800005001000000050000480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a2000000000000a28a0000000000000000000144000000000001451400000000000000000002880000000000028a28000000000000000000051000000000000514500000000000000000000a2000000000000a28a0000000000000000000144000000000001451400000000000000000002880000000000028a28000000000000000000051000000000000514500000000000000000000a2000000000000a28a00000000000000000001440000000000014514000000077d29007edfa0000007e36c6d8000000000000efa5200fdbf4000000fc6d8db0000000000001df4a401fb7e8000001f8db1b60000000000003be94803f6fd0000003f1b636c00000000000077d29007edfa0000007e36c6d8000000000000efa5200fdbf4000000fc6d8db0000000000001df4a401fb7e8000001f8db1b60000000000003be94803f6fd0000003f1b636c00000000000077d29007edfa0000007e36c6d8000000000000efa5200fdbf4000000fc6d8db0000000108000dd4a5801a5a9089800189309610c2028210001ba94b0034b52113000312612c21840504200037529600696a4226000624c25843080a0840006ea52c00d2d4844c000c4984b0861014108000dd4a5801a5a9089800189309610c2028210001ba94b0034b52113000312612c21840504200037529600696a4226000624c25843080a0840006ea52c00d2d4844c000c4984b0861014108000dd4a5801a5a9089800189309610c2028210001ba94b0034b52113000312612c21840500000000000000001ffff800000007ffffffff80000000000000003ffff00000000fffffffff00000000000000007fffe00000001ffffffffe0000000000000000ffffc00000003ffffffffc0000000000000001ffff800000007ffffffff80050000052000003faef054006d8db7a28a3f000a00000a4000007f5de0a800db1b6f45147e0014000014800000febbc15001b636de8a28fc0028000029000001fd7782a0036c6dbd1451f80050000052000003faef054006d8db7a28a3f000a00000a4000007f5de0a800db1b6f45147e0014000014800000febbc15001b636de8a28fc0028000029000001fd7782a0036c6dbd1451f80050000052000003faef054006d8db7a28a3f000a00000a4000007f5de0a800db1b6f45147e378003be803aff6ffebbf803f00036de8a28fc6f00077d0075fedffd77f007e0006dbd1451f8de000efa00ebfdbffaefe00fc000db7a28a3f1bc001df401d7fb7ff5dfc01f8001b6f45147e378003be803aff6ffebbf803f00036de8a28fc6f00077d0075fedffd77f007e0006dbd1451f8de000efa00ebfdbffaefe00fc000db7a28a3f1bc001df401d7fb7ff5dfc01f8001b6f45147e378003be803aff6ffebbf803f00036de8a28fc6f00077d0075fedffd77f007e0006dbd1451fc1287008a850a0121e2a82a10c903036000a288250e01150a140243c5505421920606c00145104a1c022a142804878aa0a843240c0d80028a20943804542850090f1541508648181b00051441287008a850a0121e2a82a10c903036000a288250e01150a140243c5505421920606c00145104a1c022a142804878aa0a843240c0d80028a20943804542850090f1541508648181b00051441287008a850a0121e2a82a10c903036000a288250e01150a140243c5505421920606c00145001ff0007ffc00000fffffffffffffffffffffc03fe000fff800001fffffffffffffffffffff807fc001fff000003fffffffffffffffffffff00ff8003ffe000007ffffffffffffffffffffe01ff0007ffc00000fffffffffffffffffffffc8f50287d500580dfa5107547e4906d851450011ea050faa00b01bf4a20ea8fc920db0a28a0023d40a1f54016037e9441d51f9241b6145140047a8143ea802c06fd2883aa3f24836c28a28008f50287d500580dfa5107547e4906d851450011ea050faa00b01bf4a20ea8fc920db0a28a0023d40a1f54016037e9441d51f9241b6145140047a8143ea802c06fd2883aa3f24836c28a28008f50287d500580dfa5107547e4906d851450011ea050faa00b01bf4a20ea8fc920db0a28a0098d461c3541c1f8069441d51f9241b6145140131a8c386a8383f00d2883aa3f24836c28a28026351870d50707e01a5107547e4906d85145004c6a30e1aa0e0fc034a20ea8fc920db0a28a0098d461c3541c1f8069441d51f9241b6145140131a8c386a8383f00d2883aa3f24836c28a28026351870d50707e01a5107547e4906d85145004c6a30e1aa0e0fc034a20ea8fc920db0a28a0098d461c3541c1f8069441d51f9241b6145140131a8c386a8383f00d2883aa3f24836c28a280110005080000a012000000000000000000000022000a10000140240000000000000000000000440014200002804800000000000000000000008800284000050090000000000000000000000110005080000a012000000000000000000000022000a10000140240000000000000000000000440014200002804800000000000000000000008800284000050090000000000000000000000110005080000a012000000000000000000000022000a100001402400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002880000000000028a28000000000000000000051000000000000514500000000000000000000a2000000000000a28a0000000000000000000144000000000001451400000000000000000002880000000000028a28000000000000000000051000000000000514500000000000000000000a2000000000000a28a0000000000000000000144000000000001451400000000000000000002880000000000028a28000000000000000000051000000000000514500000000000000000000a2000000000000a28a0000000000000000000144000000000001451400000000000000000002880000000000028a28000000000000000000051000000000000514500000000000000000000a2000000000000a28a0000000000000000000144000000000001451400000000000000000002880000000000028a28000000000000000000051000000000000514500000000000000000000a2000000000000a28a00000000000000000001440000000000014514000000000000000001ffff800000007ffffffff80000000000000003ffff00000000fffffffff00000000000000007fffe00000001ffffffffe0000000000000000ffffc00000003ffffffffc0000000000000001ffff800000007ffffffff80000000000000003ffff00000000fffffffff00000000000000007fffe00000001ffffffffe0000000000000000ffffc00000003ffffffffc0000000000000001ffff800000007ffffffff80000000000000003ffff00000000fffffffff00000000000000007fffe00000001ffffffffe0000000000000000ffffc00000003ffffffffc0000000000000001ffff800000007ffffffff80000000000000003ffff00000000fffffffff00000000000000007fffe00000001ffffffffe0014000014800000febbc15001b636de8a28fc0028000029000001fd7782a0036c6dbd1451f80050000052000003faef054006d8db7a28a3f000a00000a4000007f5de0a800db1b6f45147e0014000014800000febbc15001b636de8a28fc0028000029000001fd7782a0036c6dbd1451f80050000052000003faef054006d8db7a28a3f000a00000a4000007f5de0a800db1b6f45147e0014000014800000febbc15001b636de8a28fc0028000029000001fd7782a0036c6dbd1451f80050000052000003faef054006d8db7a28a3f000a00000a4000007f5de0a800db1b6f45147e0014000014800000febbc15001b636de8a28fc0028000029000001fd7782a0036c6dbd1451f80050000052000003faef054006d8db7a28a3f000a00000a4000007f5de0a800db1b6f45147e0014000014800000febbc15001b636de8a28fc0028000029000001fd7782a0036c6dbd1451f80050000052000003faef054006d8db7a28a3f000a00000a4000007f5de0a800db1b6f45147e01ff0007ffc00000fffffffffffffffffffffc03fe000fff800001fffffffffffffffffffff807fc001fff000003fffffffffffffffffffff00ff8003ffe000007ffffffffffffffffffffe01ff0007ffc00000fffffffffffffffffffffc03fe000fff800001fffffffffffffffffffff807fc001fff000003fffffffffffffffffffff00ff8003ffe000007ffffffffffffffffffffe01ff0007ffc00000fffffffffffffffffffffc03fe000fff800001fffffffffffffffffffff807fc001fff000003fffffffffffffffffffff00ff8003ffe000007ffffffffffffffffffffe01ff0007ffc00000fffffffffffffffffffffc03fe000fff800001fffffffffffffffffffff807fc001fff000003fffffffffffffffffffff23d40a1f54016037e9441d51f9241b6145140047a8143ea802c06fd2883aa3f24836c28a28008f50287d500580dfa5107547e4906d851450011ea050faa00b01bf4a20ea8fc920db0a28a0023d40a1f54016037e9441d51f9241b6145140047a8143ea802c06fd2883aa3f24836c28a28008f50287d500580dfa5107547e4906d851450011ea050faa00b01bf4a20ea8fc920db0a28a0023d40a1f54016037e9441d51f9241b6145140047a8143ea802c06fd2883aa3f24836c28a28008f50287d500580dfa5107547e4906d851450011ea050faa00b01bf4a20ea8fc920db0a28a0023d40a1f54016037e9441d51f9241b6145140047a8143ea802c06fd2883aa3f24836c28a28008f50287d500580dfa5107547e4906d851450011ea050faa00b01bf4a20ea8fc920db0a28a0023d40a1f54016037e9441d51f9241b6145140047a8143ea802c06fd2883aa3f24836c28a28008f50287d500580dfa5107547e4906d851450011ea050faa00b01bf4a20ea8fc920db0a28a00000027bb9f8cf87071f80e7f81c01c01f8000000004f773f19f0e0e3f01cff03803803f0000000009eee7e33e1c1c7e039fe07007007e0000000013ddcfc67c3838fc073fc0e00e00fc0000000001ffffe01fffffffe001fffffffffffffe00004f773f19f0e0e3f01cff03803803f0000000009eee7e33e1c1c7e039fe07007007e0000000013ddcfc67c3838fc073fc0e00e00fc0000000001ffffe01fffffffe001fffffffffffffe00004f773f19f0e0e3f01cff03803803f0000000009eee7e33e1c1c7e039fe07007007e0000000000fffff00ffffffff000ffffffffffffff000027bb9f8cf87071f80e7f81c01c01f80000000003ffffc03fffffffc003fffffffffffffc000007ffff807fffffff8007fffffffffffff800013ddcfc67c3838fc073fc0e00e00fc0000000027bb9f8cf87071f80e7f81c01c01f8000000004f773f19f0e0e3f01cff03803803f00000000007ffff807fffffff8007fffffffffffff800013ddcfc67c3838fc073fc0e00e00fc0000000027bb9f8cf87071f80e7f81c01c01f80000000003ffffc03fffffffc003fffffffffffffc00009eee7e33e1c1c7e039fe07007007e0000000000fffff00ffffffff000ffffffffffffff000001ffffe01fffffffe001fffffffffffffe00004f773f19f0e0e3f01cff03803803f0000000009eee7e33e1c1c7e039fe07007007e0000000000fffff00ffffffff000ffffffffffffff000027bb9f8cf87071f80e7f81c01c01f80000000003ffffc03fffffffc003fffffffffffffc000007ffff807fffffff8007fffffffffffff800013ddcfc67c3838fc073fc0e00e00fc0000000001ffffe01fffffffe001fffffffffffffe000003ffffc03fffffffc003fffffffffffffc000007ffff807fffffff8007fffffffffffff8000000000000286bffd50002a1b6edbfc5145000000000000050d7ffaa0005436ddb7f8a28a0000000000000a1afff54000a86dbb6ff145140000000000001435ffea800150db76dfe28a280000000000000003ffff00000000fffffffff000000000000050d7ffaa0005436ddb7f8a28a0000000000000a1afff54000a86dbb6ff145140000000000001435ffea800150db76dfe28a280000000000000003ffff00000000fffffffff000000000000050d7ffaa0005436ddb7f8a28a0000000000000a1afff54000a86dbb6ff145140000000000000001ffff800000007ffffffff8000000000000286bffd50002a1b6edbfc514500000000000000007fffe00000001ffffffffe0000000000000000ffffc00000003ffffffffc0000000000001435ffea800150db76dfe28a28000000000000286bffd50002a1b6edbfc5145000000000000050d7ffaa0005436ddb7f8a28a0000000000000000ffffc00000003ffffffffc0000000000001435ffea800150db76dfe28a28000000000000286bffd50002a1b6edbfc514500000000000000007fffe00000001ffffffffe0000000000000a1afff54000a86dbb6ff145140000000000000001ffff800000007ffffffff80000000000000003ffff00000000fffffffff000000000000050d7ffaa0005436ddb7f8a28a0000000000000a1afff54000a86dbb6ff145140000000000000001ffff800000007ffffffff8000000000000286bffd50002a1b6edbfc514500000000000000007fffe00000001ffffffffe0000000000000000ffffc00000003ffffffffc0000000000001435ffea800150db76dfe28a280000000000000003ffff00000000fffffffff00000000000000007fffe00000001ffffffffe0000000000000000ffffc00000003ffffffffc000000000000000000000000000009201861800000000000000000000000000000124030c3000000000000000000000000000000248061860000000000000000000000000000004900c30c0000000000000000000000000000000000000000000000000000000000000000000124030c3000000000000000000000000000000248061860000000000000000000000000000004900c30c0000000000000000000000000000000000000000000000000000000000000000000124030c30000000000000000000000000000002480618600000000000000000000000000000000000000000000000000000000000000000000920186180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004900c30c0000000000000000000000000000009201861800000000000000000000000000000124030c3000000000000000000000000000000000000000000000000000000000000000000004900c30c00000000000000000000000000000092018618000000000000000000000000000000000000000000000000000000000000000000024806186000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000124030c30000000000000000000000000000002480618600000000000000000000000000000000000000000000000000000000000000000000920186180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004900c30c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000058000013000000001180000000000000000000b00000260000000023000000000000000000016000004c00000000460000000000000007fffc0ddcfc00c3838fc0000c0e00e00fc0000000027bb9f8cf87071f80e7f81c01c01f800000000b00000260000000023000000000000000000016000004c00000000460000000000000007fffc0ddcfc00c3838fc0000c0e00e00fc0000000027bb9f8cf87071f80e7f81c01c01f800000000b000002600000000230000000000000003fffe06ee7e0061c1c7e0000607007007e0000000013ddcfc67c3838fc073fc0e00e00fc0000ffff81bb9f80187071f8000181c01c01f8000000004f773f19f0e0e3f01cff03803803f00000000007ffff807fffffff8007fffffffffffff80002c0000098000000008c00000000000000000005800001300000000118000000000000001ffff03773f0030e0e3f0000303803803f0000000009eee7e33e1c1c7e039fe07007007e000000002c0000098000000008c000000000000000ffff81bb9f80187071f8000181c01c01f8000000004f773f19f0e0e3f01cff03803803f00003fffe06ee7e0061c1c7e0000607007007e0000000013ddcfc67c3838fc073fc0e00e00fc0000000001ffffe01fffffffe001fffffffffffffe0000b000002600000000230000000000000003fffe06ee7e0061c1c7e0000607007007e0000000013ddcfc67c3838fc073fc0e00e00fc0000ffff81bb9f80187071f8000181c01c01f8000000004f773f19f0e0e3f01cff03803803f00000000007ffff807fffffff8007fffffffffffffffffc0ddcfc00c3838fc0000c0e00e00fc0000000027bb9f8cf87071f80e7f81c01c01f80000000003ffffc03fffffffc003fffffffffffffc000007ffff807fffffff8007ffffffffffffff0000044c14468705e15443085c096c0145000e00000898288d0e0bc2a88610b812d8028a001c00001130511a1c1785510c217025b005140007ffe06ee7e338001ffeab9f8000076dfe28a28000000000000286bffd50002a1b6edbfc5145e00000898288d0e0bc2a88610b812d8028a001c00001130511a1c1785510c217025b005140007ffe06ee7e338001ffeab9f8000076dfe28a28000000000000286bffd50002a1b6edbfc5145e00000898288d0e0bc2a88610b812d8028a0003fff03773f19c000fff55cfc00003b6ff145140000000000001435ffea800150db76dfe28a28fffc0ddcfc670003ffd573f00000edbfc5145000000000000050d7ffaa0005436ddb7f8a28a0000000000000000ffffc00000003fffffffff800002260a234382f0aa21842e04b600a280070000044c14468705e15443085c096c01450001fff81bb9f8ce0007ffaae7e00001db7f8a28a0000000000000a1afff54000a86dbb6ff14517800002260a234382f0aa21842e04b600a28000fffc0ddcfc670003ffd573f00000edbfc5145000000000000050d7ffaa0005436ddb7f8a28a3fff03773f19c000fff55cfc00003b6ff145140000000000001435ffea800150db76dfe28a280000000000000003ffff00000000fffffffffe00000898288d0e0bc2a88610b812d8028a0003fff03773f19c000fff55cfc00003b6ff145140000000000001435ffea800150db76dfe28a28fffc0ddcfc670003ffd573f00000edbfc5145000000000000050d7ffaa0005436ddb7f8a28a0000000000000000ffffc00000003ffffffffc7ffe06ee7e338001ffeab9f8000076dfe28a28000000000000286bffd50002a1b6edbfc514500000000000000007fffe00000001ffffffffe0000000000000000ffffc00000003ffffffffc598a04c60a000000c1e039a950c94096001860b314098c1400000183c07352a192812c0030c166281318280000030780e6a5432502580061801ff00073f000000e3f01cfca86d800000000000000000000000000000000000000920186180b314098c1400000183c07352a192812c0030c166281318280000030780e6a5432502580061801ff00073f000000e3f01cfca86d800000000000000000000000000000000000000920186180b314098c1400000183c07352a192812c0030c00ff80039f80000071f80e7e5436c000000000000000000000000000000000000004900c30c003fe000e7e000001c7e039f950db00000000000000000000000000000000000000124030c30000000000000000000000000000000000000002cc502630500000060f01cd4a864a04b000c30598a04c60a000000c1e039a950c9409600186007fc001cfc0000038fc073f2a1b6000000000000000000000000000000000000002480618602cc502630500000060f01cd4a864a04b000c3003fe000e7e000001c7e039f950db00000000000000000000000000000000000000124030c3000ff80039f80000071f80e7e5436c000000000000000000000000000000000000004900c30c000000000000000000000000000000000000000b314098c1400000183c07352a192812c0030c00ff80039f80000071f80e7e5436c000000000000000000000000000000000000004900c30c003fe000e7e000001c7e039f950db00000000000000000000000000000000000000124030c300000000000000000000000000000000000000001ff00073f000000e3f01cfca86d800000000000000000000000000000000000000920186180000000000000000000000000000000000000000000000000000000000000000000000000000013000043000000083000000000000000000000260000860000001060000000000000000000004c00010c00000020c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000260000860000001060000000000000000000004c00010c00000020c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000260000860000001060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009800021800000041800000000000000000000130000430000000830000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000980002180000004180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000026000086000000106000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c0000098000000008c0000000000000000000580000130000000011800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c0000098000000008c000000000000000000058000013000000001180000000000000000000000000000000000000000000000000000000016000004c000000004600000000000000000002c0000098000000008c000000000000000ffff81bb9f80187071f8000181c01c01f80001ffff03773f0030e0e3f0000303803803f0000000009eee7e33e1c1c7e039fe07007007e000000000000000000000000000000000000000000000000000000000000000000000000000000000000b00000260000000023000000000000000000016000004c000000004600000000000000000000000000000000000000000000000000000000058000013000000001180000000000000000000b000002600000000230000000000000003fffe06ee7e0061c1c7e0000607007007e00007fffc0ddcfc00c3838fc0000c0e00e00fc0000000027bb9f8cf87071f80e7f81c01c01f800000000000000000000000000000000000000000000016000004c000000004600000000000000000002c0000098000000008c000000000000000ffff81bb9f80187071f8000181c01c01f80001ffff03773f0030e0e3f0000303803803f0000000009eee7e33e1c1c7e039fe07007007e00007fffc0ddcfc00c3838fc0000c0e00e00fc0000ffff81bb9f80187071f8000181c01c01f8000000004f773f19f0e0e3f01cff03803803f00000000007ffff807fffffff8007fffffffffffff800000000000050900000000502400000000000000000000000a1200000000a04800000000000000fd9bc5f78000785533c000001b00514003800002260a234382f0aa21842e04b600a280070000044c14468705e15443085c096c01450000000000000000a1200000000a04800000000000000fd9bc5f78000785533c000001b00514003800002260a234382f0aa21842e04b600a280070000044c14468705e15443085c096c014500000007ecde2fbc0003c2a99e000000d8028a001c00001130511a1c1785510c217025b00514003800002260a234382f0aa21842e04b600a28000fffc0ddcfc670003ffd573f00000edbfc51451fff81bb9f8ce0007ffaae7e00001db7f8a28a0000000000000a1afff54000a86dbb6ff14514000000000000284800000002812000000000000003f66f17de0001e154cf0000006c0145000e00000898288d0e0bc2a88610b812d8028a001c00001130511a1c1785510c217025b005140000001fb378bef0000f0aa678000003600a280070000044c14468705e15443085c096c0145000e00000898288d0e0bc2a88610b812d8028a0003fff03773f19c000fff55cfc00003b6ff145147ffe06ee7e338001ffeab9f8000076dfe28a28000000000000286bffd50002a1b6edbfc514500007ecde2fbc0003c2a99e000000d8028a001c00001130511a1c1785510c217025b00514003800002260a234382f0aa21842e04b600a28000fffc0ddcfc670003ffd573f00000edbfc51451fff81bb9f8ce0007ffaae7e00001db7f8a28a0000000000000a1afff54000a86dbb6ff145147ffe06ee7e338001ffeab9f8000076dfe28a28fffc0ddcfc670003ffd573f00000edbfc5145000000000000050d7ffaa0005436ddb7f8a28a0000000000000000ffffc00000003ffffffffc2400033000655090506672a5624c24098600184800066000caa120a0cce54ac49848130c003e062fe01e2fbd46c3c7f9feb5fb360000000002cc502630500000060f01cd4a864a04b000c30598a04c60a000000c1e039a950c940960018604800066000caa120a0cce54ac49848130c003e062fe01e2fbd46c3c7f9feb5fb360000000002cc502630500000060f01cd4a864a04b000c30598a04c60a000000c1e039a950c940960018670317f00f17dea361e3fcff5afd9b000000000166281318280000030780e6a543250258006182cc502630500000060f01cd4a864a04b000c3003fe000e7e000001c7e039f950db000000000007fc001cfc0000038fc073f2a1b600000000000000000000000000000000000000248061860120001980032a84828333952b1261204c3000f818bf8078bef51b0f1fe7fad7ecd8000000000b314098c1400000183c07352a192812c0030c166281318280000030780e6a54325025800619c0c5fc03c5f7a8d878ff3fd6bf66c000000000598a04c60a000000c1e039a950c94096001860b314098c1400000183c07352a192812c0030c00ff80039f80000071f80e7e5436c00000000001ff00073f000000e3f01cfca86d8000000000000000000000000000000000000009201861870317f00f17dea361e3fcff5afd9b000000000166281318280000030780e6a543250258006182cc502630500000060f01cd4a864a04b000c3003fe000e7e000001c7e039f950db000000000007fc001cfc0000038fc073f2a1b60000000000000000000000000000000000000024806186001ff00073f000000e3f01cfca86d800000000003fe000e7e000001c7e039f950db00000000000000000000000000000000000000124030c3000000000000000000000000000000000000001648cd6228cb2a84850cc33c2836024030c0002c919ac4519655090a198678506c04806180007b003f98000dea3600000cf0a0d80900c300000098000218000000418000000000000000000001300004300000008300000000000000000002c919ac4519655090a198678506c04806180007b003f98000dea3600000cf0a0d80900c300000098000218000000418000000000000000000001300004300000008300000000000000000003d801fcc0006f51b00000678506c0480618000004c00010c00000020c00000000000000000000098000218000000418000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b2466b1146595424286619e141b01201860001ec00fe600037a8d8000033c2836024030c00000260000860000001060000000000000000000004c00010c00000020c0000000000000000000f6007f30001bd46c000019e141b01201860000013000043000000083000000000000000000000260000860000001060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003d801fcc0006f51b00000678506c0480618000004c00010c00000020c000000000000000000000980002180000004180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000058000013000000001180000000000000000000b00000260000000023000000000000000000016000004c0000000046000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016000004c000000004600000000000000000002c0000098000000008c0000000000000000000580000130000000011800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000058000013000000001180000000000000000000b00000260000000023000000000000000000016000004c00000000460000000000000007fffc0ddcfc00c3838fc0000c0e00e00fc0000ffff81bb9f80187071f8000181c01c01f80001ffff03773f0030e0e3f0000303803803f0000000009eee7e33e1c1c7e039fe07007007e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014240000000140900000000000000000000000284800000002812000000000000000000000005090000000050240000000000000000000000000000000000000000000000000000000000001424000000014090000000000000000000000028480000000281200000000000000000000000509000000005024000000000000007ecde2fbc0003c2a99e000000d8028a0000000fd9bc5f78000785533c000001b005140000001fb378bef0000f0aa678000003600a280070000044c14468705e15443085c096c0145000e00000898288d0e0bc2a88610b812d8028a001c00001130511a1c1785510c217025b005140000000000000000000000000000000000000000000000000000050900000000502400000000000000000000000a1200000000a0480000000000000000000000142400000001409000000000000001fb378bef0000f0aa678000003600a280000003f66f17de0001e154cf0000006c014500000007ecde2fbc0003c2a99e000000d8028a001c00001130511a1c1785510c217025b00514003800002260a234382f0aa21842e04b600a280070000044c14468705e15443085c096c014500000007ecde2fbc0003c2a99e000000d8028a0000000fd9bc5f78000785533c000001b005140000001fb378bef0000f0aa678000003600a280070000044c14468705e15443085c096c0145000e00000898288d0e0bc2a88610b812d8028a001c00001130511a1c1785510c217025b005140007ffe06ee7e338001ffeab9f8000076dfe28a28fffc0ddcfc670003ffd573f00000edbfc51451fff81bb9f8ce0007ffaae7e00001db7f8a28a0000000000000a1afff54000a86dbb6ff14514000000000000000000000000000012406186000000000000ebfdbcb0cfe54fc6d8000000000090000cc0019542414199ca958930902618006120001980032a84828333952b1261204c3000c2400033000655090506672a5624c24098600180000000000ebfdbcb0cfe54fc6d8000000000090000cc0019542414199ca958930902618006120001980032a84828333952b1261204c3000c2400033000655090506672a5624c240986001f0317f00f17dea361e3fcff5afd9b000000000e062fe01e2fbd46c3c7f9feb5fb36000000001c0c5fc03c5f7a8d878ff3fd6bf66c000000000598a04c60a000000c1e039a950c94096001860b314098c1400000183c07352a192812c0030c166281318280000030780e6a5432502580061800000000003aff6f2c33f953f1b600000000002400033000655090506672a5624c24098600184800066000caa120a0cce54ac49848130c003090000cc0019542414199ca958930902618007c0c5fc03c5f7a8d878ff3fd6bf66c000000003818bf8078bef51b0f1fe7fad7ecd80000000070317f00f17dea361e3fcff5afd9b000000000166281318280000030780e6a543250258006182cc502630500000060f01cd4a864a04b000c30598a04c60a000000c1e039a950c940960018670317f00f17dea361e3fcff5afd9b000000000e062fe01e2fbd46c3c7f9feb5fb36000000001c0c5fc03c5f7a8d878ff3fd6bf66c000000000598a04c60a000000c1e039a950c94096001860b314098c1400000183c07352a192812c0030c166281318280000030780e6a5432502580061801ff00073f000000e3f01cfca86d800000000003fe000e7e000001c7e039f950db000000000007fc001cfc0000038fc073f2a1b60000000000000000000000000000000000000024806186000430001434000002c33fbf3f3fe36c3cf3c02ec01af700075fede000077e7e7fc6d879e78059233588a32caa1214330cf0a0d80900c30000b2466b1146595424286619e141b01201860001648cd6228cb2a84850cc33c2836024030c0002ec01af700075fede000077e7e7fc6d879e78059233588a32caa1214330cf0a0d80900c30000b2466b1146595424286619e141b01201860001648cd6228cb2a84850cc33c2836024030c0003d801fcc0006f51b00000678506c04806180007b003f98000dea3600000cf0a0d80900c30000f6007f30001bd46c000019e141b01201860000013000043000000083000000000000000000000260000860000001060000000000000000000004c00010c00000020c0000000000000000000bb006bdc001d7fb780001df9f9ff1b61e79e01648cd6228cb2a84850cc33c2836024030c0002c919ac4519655090a198678506c048061800059233588a32caa1214330cf0a0d80900c30000f6007f30001bd46c000019e141b01201860001ec00fe600037a8d8000033c2836024030c0003d801fcc0006f51b00000678506c0480618000004c00010c00000020c00000000000000000000098000218000000418000000000000000000001300004300000008300000000000000000003d801fcc0006f51b00000678506c04806180007b003f98000dea3600000cf0a0d80900c30000f6007f30001bd46c000019e141b01201860000013000043000000083000000000000000000000260000860000001060000000000000000000004c00010c00000020c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c0000098000000008c000000000000000000058000013000000001180000000000000000000b00000260000000023000000000000000000016000004c000000004600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a1200000000a0480000000000000000000000142400000001409000000000000000000000002848000000028120000000000000000000000050900000000502400000000000000000000000a1200000000a04800000000000000000000001424000000014090000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002848000000028120000000000000000000000050900000000502400000000000000000000000a1200000000a04800000000000000000000001424000000014090000000000000000000000028480000000281200000000000000000000000509000000005024000000000000007ecde2fbc0003c2a99e000000d8028a0000000fd9bc5f78000785533c000001b005140000001fb378bef0000f0aa678000003600a280000003f66f17de0001e154cf0000006c014500000007ecde2fbc0003c2a99e000000d8028a0000000fd9bc5f78000785533c000001b00514003800002260a234382f0aa21842e04b600a280070000044c14468705e15443085c096c0145000e00000898288d0e0bc2a88610b812d8028a001c00001130511a1c1785510c217025b005140000000000000000000000000000000000000000000000000000000000000000000002480c30c0000000000000000000000000000004901861800000000000000000000000000000092030c300000000000000000000000000000012406186000000000000ebfdbcb0cfe54fc6d800000000000000000001d7fb79619fca9f8db000000000000000000003aff6f2c33f953f1b60000000000000000000075fede5867f2a7e36c00000000004800066000caa120a0cce54ac49848130c003090000cc0019542414199ca958930902618006120001980032a84828333952b1261204c3000c2400033000655090506672a5624c24098600184800066000caa120a0cce54ac49848130c003090000cc0019542414199ca95893090261800600000000003aff6f2c33f953f1b60000000000000000000075fede5867f2a7e36c00000000000000000000ebfdbcb0cfe54fc6d800000000000000000001d7fb79619fca9f8db0000000000120001980032a84828333952b1261204c3000c2400033000655090506672a5624c24098600184800066000caa120a0cce54ac49848130c003090000cc0019542414199ca958930902618006120001980032a84828333952b1261204c3000c2400033000655090506672a5624c240986001f0317f00f17dea361e3fcff5afd9b000000000e062fe01e2fbd46c3c7f9feb5fb36000000001c0c5fc03c5f7a8d878ff3fd6bf66c000000003818bf8078bef51b0f1fe7fad7ecd80000000070317f00f17dea361e3fcff5afd9b000000000e062fe01e2fbd46c3c7f9feb5fb360000000002cc502630500000060f01cd4a864a04b000c30598a04c60a000000c1e039a950c94096001860b314098c1400000183c07352a192812c0030c166281318280000030780e6a54325025800618000000000000000000003ffffffffffffffffc00860002868000005867f7e7e7fc6d879e7800010c00050d000000b0cfefcfcff8db0f3cf0000218000a1a000001619fdf9f9ff1b61e79e0000430001434000002c33fbf3f3fe36c3cf3c02ec01af700075fede000077e7e7fc6d879e7805d8035ee000ebfdbc0000efcfcff8db0f3cf00bb006bdc001d7fb780001df9f9ff1b61e79e017600d7b8003aff6f00003bf3f3fe36c3cf3c02c919ac4519655090a198678506c048061800059233588a32caa1214330cf0a0d80900c30000b2466b1146595424286619e141b01201860001648cd6228cb2a84850cc33c2836024030c0002c919ac4519655090a198678506c048061800059233588a32caa1214330cf0a0d80900c30000bb006bdc001d7fb780001df9f9ff1b61e79e017600d7b8003aff6f00003bf3f3fe36c3cf3c02ec01af700075fede000077e7e7fc6d879e7805d8035ee000ebfdbc0000efcfcff8db0f3cf00b2466b1146595424286619e141b01201860001648cd6228cb2a84850cc33c2836024030c0002c919ac4519655090a198678506c048061800059233588a32caa1214330cf0a0d80900c30000b2466b1146595424286619e141b01201860001648cd6228cb2a84850cc33c2836024030c0003d801fcc0006f51b00000678506c04806180007b003f98000dea3600000cf0a0d80900c30000f6007f30001bd46c000019e141b01201860001ec00fe600037a8d8000033c2836024030c0003d801fcc0006f51b00000678506c04806180007b003f98000dea3600000cf0a0d80900c3000000980002180000004180000000000000000000013000043000000083000000000000000000000260000860000001060000000000000000000004c00010c00000020c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a1200000000a0480000000000000000000000142400000001409000000000000000000000002848000000028120000000000000000000000050900000000502400000000000000000000000a1200000000a0480000000000000000000000142400000001409000000000000000000000002848000000028120000000000000000000000050900000000502400000000000000000000000a1200000000a04800000000000000000000001424000000014090000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002480c30c0000000000000000000000000000004901861800000000000000000000000000000092030c3000000000000000000000000000000124061860000000000000000000000000000002480c30c0000000000000000000000000000004901861800000000000000000000000000000092030c3000000000000000000000000000000124061860000000000000000000000000000002480c30c00000000000000000000000000000049018618000000000003aff6f2c33f953f1b60000000000000000000075fede5867f2a7e36c00000000000000000000ebfdbcb0cfe54fc6d800000000000000000001d7fb79619fca9f8db000000000000000000003aff6f2c33f953f1b60000000000000000000075fede5867f2a7e36c00000000000000000000ebfdbcb0cfe54fc6d800000000000000000001d7fb79619fca9f8db000000000000000000003aff6f2c33f953f1b60000000000000000000075fede5867f2a7e36c00000000004800066000caa120a0cce54ac49848130c003090000cc0019542414199ca958930902618006120001980032a84828333952b1261204c3000c2400033000655090506672a5624c24098600184800066000caa120a0cce54ac49848130c003090000cc0019542414199ca958930902618006120001980032a84828333952b1261204c3000c2400033000655090506672a5624c24098600184800066000caa120a0cce54ac49848130c003090000cc0019542414199ca958930902618006000000000000000000003ffffffffffffffffc000000000000000000007ffffffffffffffff800000000000000000000fffffffffffffffff000000000000000000001ffffffffffffffffe000000000000000000003ffffffffffffffffc00860002868000005867f7e7e7fc6d879e7800010c00050d000000b0cfefcfcff8db0f3cf0000218000a1a000001619fdf9f9ff1b61e79e0000430001434000002c33fbf3f3fe36c3cf3c0000860002868000005867f7e7e7fc6d879e7800010c00050d000000b0cfefcfcff8db0f3cf0000218000a1a000001619fdf9f9ff1b61e79e0000430001434000002c33fbf3f3fe36c3cf3c0000860002868000005867f7e7e7fc6d879e7800010c00050d000000b0cfefcfcff8db0f3cf00bb006bdc001d7fb780001df9f9ff1b61e79e017600d7b8003aff6f00003bf3f3fe36c3cf3c02ec01af700075fede000077e7e7fc6d879e7805d8035ee000ebfdbc0000efcfcff8db0f3cf00bb006bdc001d7fb780001df9f9ff1b61e79e017600d7b8003aff6f00003bf3f3fe36c3cf3c02ec01af700075fede000077e7e7fc6d879e7805d8035ee000ebfdbc0000efcfcff8db0f3cf00bb006bdc001d7fb780001df9f9ff1b61e79e017600d7b8003aff6f00003bf3f3fe36c3cf3c02c919ac4519655090a198678506c048061800059233588a32caa1214330cf0a0d80900c30000b2466b1146595424286619e141b01201860001648cd6228cb2a84850cc33c2836024030c0002c919ac4519655090a198678506c048061800059233588a32caa1214330cf0a0d80900c30000b2466b1146595424286619e141b01201860001648cd6228cb2a84850cc33c2836024030c0002c919ac4519655090a198678506c048061800059233588a32caa1214330cf0a0d80900c30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000092030c3000000000000000000000000000000124061860000000000000000000000000000002480c30c0000000000000000000000000000004901861800000000000000000000000000000092030c3000000000000000000000000000000124061860000000000000000000000000000002480c30c0000000000000000000000000000004901861800000000000000000000000000000092030c3000000000000000000000000000000124061860000000000000000000000000000002480c30c0000000000000000000000000000004901861800000000000000000000000000000092030c3000000000000000000000000000000124061860000000000000000000000000000002480c30c0000000000000000000000000000004901861800000000000000000000000000000092030c3000000000000000000000000000000124061860000000000000000000000000000002480c30c000000000000000000000000000000490186180000000000000000000003ffffffffffffffffc000000000000000000007ffffffffffffffff800000000000000000000fffffffffffffffff000000000000000000001ffffffffffffffffe000000000000000000003ffffffffffffffffc000000000000000000007ffffffffffffffff800000000000000000000fffffffffffffffff000000000000000000001ffffffffffffffffe000000000000000000003ffffffffffffffffc000000000000000000007ffffffffffffffff800000000000000000000fffffffffffffffff000000000000000000001ffffffffffffffffe000000000000000000003ffffffffffffffffc000000000000000000007ffffffffffffffff800000000000000000000fffffffffffffffff00218000a1a000001619fdf9f9ff1b61e79e0000430001434000002c33fbf3f3fe36c3cf3c0000860002868000005867f7e7e7fc6d879e7800010c00050d000000b0cfefcfcff8db0f3cf0000218000a1a000001619fdf9f9ff1b61e79e0000430001434000002c33fbf3f3fe36c3cf3c0000860002868000005867f7e7e7fc6d879e7800010c00050d000000b0cfefcfcff8db0f3cf0000218000a1a000001619fdf9f9ff1b61e79e0000430001434000002c33fbf3f3fe36c3cf3c0000860002868000005867f7e7e7fc6d879e7800010c00050d000000b0cfefcfcff8db0f3cf0000218000a1a000001619fdf9f9ff1b61e79e0000430001434000002c33fbf3f3fe36c3cf3c0000860002868000005867f7e7e7fc6d879e7800010c00050d000000b0cfefcfcff8db0f3cf0000218000a1a000001619fdf9f9ff1b61e79e0000430001434000002c33fbf3f3fe36c3cf3c0000860002868000005867f7e7e7fc6d879e7800010c00050d000000b0cfefcfcff8db0f3cf00ffff8000000000000000000000000000000001ffff0000000000000000000000000000000003fffe0000000000000000000000000000000007fffc00000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffff0000000000000000000000000000000003fffe0000000000000000000000000000000007fffc00000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffff0000000000000000000000000000000003fffe00000000000000000000000000000000000003fffffffffffffffffffffffffffffffffffff80000000000000000000000000000000000000fffffffffffffffffffffffffffffffffc0001fffffffffffffffffffffffffffffffffffffc000000000000000000000000000000000ffff8000000000000000000000000000000001ffff00000000000000000000000000000000000001fffffffffffffffffffffffffffffffffffffc000000000000000000000000000000000ffff80000000000000000000000000000000000000fffffffffffffffffffffffffffffffffffffe00000000000000000000000000000000000003fffffffffffffffffffffffffffffffff00007fffffffffffffffffffffffffffffffffffff0000000000000000000000000000000003fffe00000000000000000000000000000000000003fffffffffffffffffffffffffffffffffffff80000000000000000000000000000000000000fffffffffffffffffffffffffffffffffc0001fffffffffffffffffffffffffffffffffffffc00000000000000000000000000000000000007ffffffffffffffffffffffffffffffffe0000fffffffffffffffffffffffffffffffffc0001fffffffffffffffffffffffffffffffff80002cddcfc671414701573f150490db005145000059bb9f8ce2828e02ae7e2a0921b600a28a0000b3773f19c5051c055cfc5412436c014514000166ee7e338a0a380ab9f8a82486d8028a280000000000fffffffffffffffffffffffffff000059bb9f8ce2828e02ae7e2a0921b600a28a0000b3773f19c5051c055cfc5412436c014514000166ee7e338a0a380ab9f8a82486d8028a280000000000fffffffffffffffffffffffffff000059bb9f8ce2828e02ae7e2a0921b600a28a0000b3773f19c5051c055cfc5412436c01451400000000007ffffffffffffffffffffffffff80002cddcfc671414701573f150490db00514500000000001ffffffffffffffffffffffffffe00000000003ffffffffffffffffffffffffffc000166ee7e338a0a380ab9f8a82486d8028a280002cddcfc671414701573f150490db005145000059bb9f8ce2828e02ae7e2a0921b600a28a00000000003ffffffffffffffffffffffffffc000166ee7e338a0a380ab9f8a82486d8028a280002cddcfc671414701573f150490db00514500000000001ffffffffffffffffffffffffffe0000b3773f19c5051c055cfc5412436c01451400000000007ffffffffffffffffffffffffff80000000000fffffffffffffffffffffffffff000059bb9f8ce2828e02ae7e2a0921b600a28a0000b3773f19c5051c055cfc5412436c01451400000000007ffffffffffffffffffffffffff80002cddcfc671414701573f150490db00514500000000001ffffffffffffffffffffffffffe00000000003ffffffffffffffffffffffffffc000166ee7e338a0a380ab9f8a82486d8028a280000000000fffffffffffffffffffffffffff00000000001ffffffffffffffffffffffffffe00000000003ffffffffffffffffffffffffffc00000000004c61c1c7e039f9f8ff86d8079e78000000000098c3838fc073f3f1ff0db00f3cf000000000013187071f80e7e7e3fe1b601e79e00000000002630e0e3f01cfcfc7fc36c03cf3c000000000000000000007ffffffffffffffff8000000000098c3838fc073f3f1ff0db00f3cf000000000013187071f80e7e7e3fe1b601e79e00000000002630e0e3f01cfcfc7fc36c03cf3c000000000000000000007ffffffffffffffff8000000000098c3838fc073f3f1ff0db00f3cf000000000013187071f80e7e7e3fe1b601e79e000000000000000000003ffffffffffffffffc00000000004c61c1c7e039f9f8ff86d8079e7800000000000000000000fffffffffffffffff000000000000000000001ffffffffffffffffe00000000002630e0e3f01cfcfc7fc36c03cf3c00000000004c61c1c7e039f9f8ff86d8079e78000000000098c3838fc073f3f1ff0db00f3cf000000000000000000001ffffffffffffffffe00000000002630e0e3f01cfcfc7fc36c03cf3c00000000004c61c1c7e039f9f8ff86d8079e7800000000000000000000fffffffffffffffff000000000013187071f80e7e7e3fe1b601e79e000000000000000000003ffffffffffffffffc000000000000000000007ffffffffffffffff8000000000098c3838fc073f3f1ff0db00f3cf000000000013187071f80e7e7e3fe1b601e79e000000000000000000003ffffffffffffffffc00000000004c61c1c7e039f9f8ff86d8079e7800000000000000000000fffffffffffffffff000000000000000000001ffffffffffffffffe00000000002630e0e3f01cfcfc7fc36c03cf3c000000000000000000007ffffffffffffffff800000000000000000000fffffffffffffffff000000000000000000001ffffffffffffffffe00000000000000000000230303803803f0000000000000000000000000460607007007e00000000000000000000000008c0c0e00e00fc000000000000000000000000118181c01c01f800000000000000000000000000000000000000000000000000000000000000460607007007e00000000000000000000000008c0c0e00e00fc000000000000000000000000118181c01c01f800000000000000000000000000000000000000000000000000000000000000460607007007e00000000000000000000000008c0c0e00e00fc00000000000000000000000000000000000000000000000000000000000000230303803803f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000118181c01c01f8000000000000000000000000230303803803f0000000000000000000000000460607007007e00000000000000000000000000000000000000000000000000000000000000118181c01c01f8000000000000000000000000230303803803f0000000000000000000000000000000000000000000000000000000000000008c0c0e00e00fc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000460607007007e00000000000000000000000008c0c0e00e00fc00000000000000000000000000000000000000000000000000000000000000230303803803f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000118181c01c01f80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffff800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffff80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffc00000000000000000000000000000000000000000000000000000000000000000000001ffff00000000000000000000000000000000000001fffffffffffffffffffffffffffffffff800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffff000000000000000000000000000000000000000000000000000000000000000000000007fffc00000000000000000000000000000000000007ffffffffffffffffffffffffffffffffe0000000000000000000000000000000000000000000000000000000000000000000000000007fffc00000000000000000000000000000000000000000000000000000000000000000000001ffff00000000000000000000000000000000000001fffffffffffffffffffffffffffffffff80000000000000000000000000000000000000ffff80000000000000000000000000000000000000fffffffffffffffffffffffffffffffffc0001fffffffffffffffffffffffffffffffff800013223030000000000000000000000000000000264460600000000000000000000000000000004c88c0c000000000000000000000000003fffe000000338a0a380ab9f8a82486d8028a280002cddcfc671414701573f150490db0051450000264460600000000000000000000000000000004c88c0c000000000000000000000000003fffe000000338a0a380ab9f8a82486d8028a280002cddcfc671414701573f150490db00514500002644606000000000000000000000000001ffff00000019c5051c055cfc5412436c014514000166ee7e338a0a380ab9f8a82486d8028a2ffffc000000671414701573f150490db005145000059bb9f8ce2828e02ae7e2a0921b600a28a00000000003ffffffffffffffffffffffffffc000099118180000000000000000000000000000001322303000000000000000000000000000ffff8000000ce2828e02ae7e2a0921b600a28a0000b3773f19c5051c055cfc5412436c01451400009911818000000000000000000000000007fffc000000671414701573f150490db005145000059bb9f8ce2828e02ae7e2a0921b600a28bffff00000019c5051c055cfc5412436c014514000166ee7e338a0a380ab9f8a82486d8028a280000000000fffffffffffffffffffffffffff00002644606000000000000000000000000001ffff00000019c5051c055cfc5412436c014514000166ee7e338a0a380ab9f8a82486d8028a2ffffc000000671414701573f150490db005145000059bb9f8ce2828e02ae7e2a0921b600a28a00000000003ffffffffffffffffffffffffffffffe000000338a0a380ab9f8a82486d8028a280002cddcfc671414701573f150490db00514500000000001ffffffffffffffffffffffffffe00000000003fffffffffffffffffffffffffffa58b62260a231838301e1828780d804800061f4b16c44c14463070603c3050f01b0090000c3e962d8898288c60e0c07860a1e036012000187ffffb3773f00000000001cfcfc7fc36c03cf3c00000000004c61c1c7e039f9f8ff86d8079e7f4b16c44c14463070603c3050f01b0090000c3e962d8898288c60e0c07860a1e036012000187ffffb3773f00000000001cfcfc7fc36c03cf3c00000000004c61c1c7e039f9f8ff86d8079e7f4b16c44c14463070603c3050f01b0090000c3ffffd9bb9f80000000000e7e7e3fe1b601e79e00000000002630e0e3f01cfcfc7fc36c03cf3fffff66ee7e000000000039f9f8ff86d8079e78000000000098c3838fc073f3f1ff0db00f3cf000000000000000000001fffffffffffffffffd2c5b11305118c1c180f0c143c06c02400030fa58b62260a231838301e1828780d804800061ffffecddcfc000000000073f3f1ff0db00f3cf000000000013187071f80e7e7e3fe1b601e79fd2c5b11305118c1c180f0c143c06c02400030fffff66ee7e000000000039f9f8ff86d8079e78000000000098c3838fc073f3f1ff0db00f3cfffffd9bb9f80000000000e7e7e3fe1b601e79e00000000002630e0e3f01cfcfc7fc36c03cf3c000000000000000000007fffffffffffffffff4b16c44c14463070603c3050f01b0090000c3ffffd9bb9f80000000000e7e7e3fe1b601e79e00000000002630e0e3f01cfcfc7fc36c03cf3fffff66ee7e000000000039f9f8ff86d8079e78000000000098c3838fc073f3f1ff0db00f3cf000000000000000000001fffffffffffffffffffffb3773f00000000001cfcfc7fc36c03cf3c00000000004c61c1c7e039f9f8ff86d8079e7800000000000000000000fffffffffffffffff000000000000000000001ffffffffffffffffffecfb3730f2630e060f010c0c07007000fc003fd9f66e61e4c61c0c1e0218180e00e001f8007fb3ecdcc3c98c38183c0430301c01c003f000ffffd9bb9f93187071f800000000000000000000000000000000000000230303803803f00003fd9f66e61e4c61c0c1e0218180e00e001f8007fb3ecdcc3c98c38183c0430301c01c003f000ffffd9bb9f93187071f800000000000000000000000000000000000000230303803803f00003fd9f66e61e4c61c0c1e0218180e00e001f8007fffecddcfc98c3838fc00000000000000000000000000000000000000118181c01c01f80001ffffb3773f2630e0e3f000000000000000000000000000000000000000460607007007e000000000000000000000000000000000000000000ff67d9b987931870307808606038038007e001fecfb3730f2630e060f010c0c07007000fc003ffff66ee7e4c61c1c7e0000000000000000000000000000000000000008c0c0e00e00fc0000ff67d9b987931870307808606038038007e001ffffb3773f2630e0e3f000000000000000000000000000000000000000460607007007e00007fffecddcfc98c3838fc00000000000000000000000000000000000000118181c01c01f8000000000000000000000000000000000000000003fd9f66e61e4c61c0c1e0218180e00e001f8007fffecddcfc98c3838fc00000000000000000000000000000000000000118181c01c01f80001ffffb3773f2630e0e3f000000000000000000000000000000000000000460607007007e000000000000000000000000000000000000000000ffffd9bb9f93187071f800000000000000000000000000000000000000230303803803f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffff00000000000000000000000000000000000001fffffffffffffffffffffffffffffffff80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009911818000000000000000000000000000000132230300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000991181800000000000000000000000000000013223030000000000000000000000000000000000000000000000000000000000000000000004c88c0c00000000000000000000000000000009911818000000000000000000000000007fffc000000671414701573f150490db005145ffff8000000ce2828e02ae7e2a0921b600a28a0000b3773f19c5051c055cfc5412436c0145140000000000000000000000000000000000000000000000000000000000000000000000000000000264460600000000000000000000000000000004c88c0c00000000000000000000000000000000000000000000000000000000000000000000132230300000000000000000000000000000002644606000000000000000000000000001ffff00000019c5051c055cfc5412436c014517fffe000000338a0a380ab9f8a82486d8028a280002cddcfc671414701573f150490db0051450000000000000000000000000000000000000000004c88c0c00000000000000000000000000000009911818000000000000000000000000007fffc000000671414701573f150490db005145ffff8000000ce2828e02ae7e2a0921b600a28a0000b3773f19c5051c055cfc5412436c014517fffe000000338a0a380ab9f8a82486d8028a2ffffc000000671414701573f150490db005145000059bb9f8ce2828e02ae7e2a0921b600a28a00000000003ffffffffffffffffffffffffffc000000000010860608018000000000000000000000000000210c0c100300000000000000000e962fecde2e000000000060a1e036012000187d2c5b11305118c1c180f0c143c06c02400030fa58b62260a231838301e1828780d80480006180000000000210c0c100300000000000000000e962fecde2e000000000060a1e036012000187d2c5b11305118c1c180f0c143c06c02400030fa58b62260a231838301e1828780d804800061f4b17f66f1700000000003050f01b0090000c3e962d8898288c60e0c07860a1e036012000187d2c5b11305118c1c180f0c143c06c02400030fffff66ee7e000000000039f9f8ff86d8079e7ffffecddcfc000000000073f3f1ff0db00f3cf000000000013187071f80e7e7e3fe1b601e79e00000000000843030400c00000000000000003a58bfb378b80000000001828780d804800061f4b16c44c14463070603c3050f01b0090000c3e962d8898288c60e0c07860a1e036012000187d2c5fd9bc5c0000000000c143c06c02400030fa58b62260a231838301e1828780d804800061f4b16c44c14463070603c3050f01b0090000c3ffffd9bb9f80000000000e7e7e3fe1b601e79fffffb3773f00000000001cfcfc7fc36c03cf3c00000000004c61c1c7e039f9f8ff86d8079e7f4b17f66f1700000000003050f01b0090000c3e962d8898288c60e0c07860a1e036012000187d2c5b11305118c1c180f0c143c06c02400030fffff66ee7e000000000039f9f8ff86d8079e7ffffecddcfc000000000073f3f1ff0db00f3cf000000000013187071f80e7e7e3fe1b601e79fffffb3773f00000000001cfcfc7fc36c03cf3fffff66ee7e000000000039f9f8ff86d8079e78000000000098c3838fc073f3f1ff0db00f3cf000000000000000000001fffffffffffffffff7643d7b94372bc6c28330830300e00e0003f02ec87af7286e578d850661060601c01c0007e07fb3fffef3fdef3f1e3fc00000000000000000ff67d9b987931870307808606038038007e001fecfb3730f2630e060f010c0c07007000fc002ec87af7286e578d850661060601c01c0007e07fb3fffef3fdef3f1e3fc00000000000000000ff67d9b987931870307808606038038007e001fecfb3730f2630e060f010c0c07007000fc003fd9ffff79fef79f8f1fe000000000000000007fb3ecdcc3c98c38183c0430301c01c003f000ff67d9b987931870307808606038038007e001ffffb3773f2630e0e3f0000000000000000003ffff66ee7e4c61c1c7e0000000000000000000000000000000000000008c0c0e00e00fc0000bb21ebdca1b95e361419841818070070001f81fecffffbcff7bcfc78ff000000000000000003fd9f66e61e4c61c0c1e0218180e00e001f8007fb3ecdcc3c98c38183c0430301c01c003f000ff67fffde7fbde7e3c7f800000000000000001fecfb3730f2630e060f010c0c07007000fc003fd9f66e61e4c61c0c1e0218180e00e001f8007fffecddcfc98c3838fc000000000000000000ffffd9bb9f93187071f800000000000000000000000000000000000000230303803803f00003fd9ffff79fef79f8f1fe000000000000000007fb3ecdcc3c98c38183c0430301c01c003f000ff67d9b987931870307808606038038007e001ffffb3773f2630e0e3f0000000000000000003ffff66ee7e4c61c1c7e0000000000000000000000000000000000000008c0c0e00e00fc0000ffffd9bb9f93187071f8000000000000000001ffffb3773f2630e0e3f000000000000000000000000000000000000000460607007007e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013223030000000000000000000000000000000264460600000000000000000000000000000004c88c0c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004c88c0c00000000000000000000000000000009911818000000000000000000000000000000132230300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013223030000000000000000000000000000000264460600000000000000000000000000000004c88c0c000000000000000000000000003fffe000000338a0a380ab9f8a82486d8028a2ffffc000000671414701573f150490db005145ffff8000000ce2828e02ae7e2a0921b600a28a0000b3773f19c5051c055cfc5412436c0145140000000000000000000000000000000000000000000000000000000000000000000000000000000000000042181820060000000000000000000000000000843030400c000000000000000000000000000108606080180000000000000000000000000000000000000000000000000000000000000000042181820060000000000000000000000000000843030400c00000000000000000000000000010860608018000000000000000074b17f66f1700000000003050f01b0090000c3e962fecde2e000000000060a1e036012000187d2c5fd9bc5c0000000000c143c06c02400030fa58b62260a231838301e1828780d804800061f4b16c44c14463070603c3050f01b0090000c3e962d8898288c60e0c07860a1e03601200018600000000000000000000000000000000000000000000000010860608018000000000000000000000000000210c0c10030000000000000000000000000000421818200600000000000000001d2c5fd9bc5c0000000000c143c06c02400030fa58bfb378b80000000001828780d804800061f4b17f66f1700000000003050f01b0090000c3e962d8898288c60e0c07860a1e036012000187d2c5b11305118c1c180f0c143c06c02400030fa58b62260a231838301e1828780d804800061f4b17f66f1700000000003050f01b0090000c3e962fecde2e000000000060a1e036012000187d2c5fd9bc5c0000000000c143c06c02400030fa58b62260a231838301e1828780d804800061f4b16c44c14463070603c3050f01b0090000c3e962d8898288c60e0c07860a1e036012000187ffffb3773f00000000001cfcfc7fc36c03cf3fffff66ee7e000000000039f9f8ff86d8079e7ffffecddcfc000000000073f3f1ff0db00f3cf000000000013187071f80e7e7e3fe1b601e79e00000000000000000000040c0c01c01c0000feec87af7286f5fede5867800000000000000005d90f5ee50dcaf1b0a0cc20c0c038038000fc0bb21ebdca1b95e361419841818070070001f817643d7b94372bc6c28330830300e00e0003f02ec87af7286f5fede5867800000000000000005d90f5ee50dcaf1b0a0cc20c0c038038000fc0bb21ebdca1b95e361419841818070070001f817643d7b94372bc6c28330830300e00e0003f03fd9ffff79fef79f8f1fe000000000000000007fb3fffef3fdef3f1e3fc00000000000000000ff67fffde7fbde7e3c7f800000000000000001fecfb3730f2630e060f010c0c07007000fc003fd9f66e61e4c61c0c1e0218180e00e001f8007fb3ecdcc3c98c38183c0430301c01c003f000bb21ebdca1bd7fb79619e000000000000000017643d7b94372bc6c28330830300e00e0003f02ec87af7286e578d850661060601c01c0007e05d90f5ee50dcaf1b0a0cc20c0c038038000fc0ff67fffde7fbde7e3c7f800000000000000001fecffffbcff7bcfc78ff000000000000000003fd9ffff79fef79f8f1fe000000000000000007fb3ecdcc3c98c38183c0430301c01c003f000ff67d9b987931870307808606038038007e001fecfb3730f2630e060f010c0c07007000fc003fd9ffff79fef79f8f1fe000000000000000007fb3fffef3fdef3f1e3fc00000000000000000ff67fffde7fbde7e3c7f800000000000000001fecfb3730f2630e060f010c0c07007000fc003fd9f66e61e4c61c0c1e0218180e00e001f8007fb3ecdcc3c98c38183c0430301c01c003f000ffffd9bb9f93187071f8000000000000000001ffffb3773f2630e0e3f0000000000000000003ffff66ee7e4c61c1c7e0000000000000000000000000000000000000008c0c0e00e00fc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000991181800000000000000000000000000000013223030000000000000000000000000000000264460600000000000000000000000000000004c88c0c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000210c0c1003000000000000000000000000000042181820060000000000000000000000000000843030400c00000000000000000000000000010860608018000000000000000000000000000210c0c10030000000000000000000000000000421818200600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000843030400c00000000000000000000000000010860608018000000000000000000000000000210c0c1003000000000000000000000000000042181820060000000000000000000000000000843030400c00000000000000000000000000010860608018000000000000000074b17f66f1700000000003050f01b0090000c3e962fecde2e000000000060a1e036012000187d2c5fd9bc5c0000000000c143c06c02400030fa58bfb378b80000000001828780d804800061f4b17f66f1700000000003050f01b0090000c3e962fecde2e000000000060a1e036012000187d2c5b11305118c1c180f0c143c06c02400030fa58b62260a231838301e1828780d804800061f4b16c44c14463070603c3050f01b0090000c3e962d8898288c60e0c07860a1e03601200018600000000000000000000000000000000000000000000000000000000000818180380380001f8000000000000000000001030300700700003f0000000000000000000002060600e00e00007e00000000000000000000040c0c01c01c0000feec87af7286f5fede5867800000000000000005d90f5ee50debfdbcb0cf00000000000000000bb21ebdca1bd7fb79619e000000000000000017643d7b9437aff6f2c33c00000000000000002ec87af7286e578d850661060601c01c0007e05d90f5ee50dcaf1b0a0cc20c0c038038000fc0bb21ebdca1b95e361419841818070070001f817643d7b94372bc6c28330830300e00e0003f02ec87af7286e578d850661060601c01c0007e05d90f5ee50dcaf1b0a0cc20c0c038038000fc0bb21ebdca1bd7fb79619e000000000000000017643d7b9437aff6f2c33c00000000000000002ec87af7286f5fede5867800000000000000005d90f5ee50debfdbcb0cf00000000000000000bb21ebdca1b95e361419841818070070001f817643d7b94372bc6c28330830300e00e0003f02ec87af7286e578d850661060601c01c0007e05d90f5ee50dcaf1b0a0cc20c0c038038000fc0bb21ebdca1b95e361419841818070070001f817643d7b94372bc6c28330830300e00e0003f03fd9ffff79fef79f8f1fe000000000000000007fb3fffef3fdef3f1e3fc00000000000000000ff67fffde7fbde7e3c7f800000000000000001fecffffbcff7bcfc78ff000000000000000003fd9ffff79fef79f8f1fe000000000000000007fb3fffef3fdef3f1e3fc00000000000000000ff67d9b987931870307808606038038007e001fecfb3730f2630e060f010c0c07007000fc003fd9f66e61e4c61c0c1e0218180e00e001f8007fb3ecdcc3c98c38183c0430301c01c003f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000210c0c1003000000000000000000000000000042181820060000000000000000000000000000843030400c00000000000000000000000000010860608018000000000000000000000000000210c0c1003000000000000000000000000000042181820060000000000000000000000000000843030400c00000000000000000000000000010860608018000000000000000000000000000210c0c10030000000000000000000000000000421818200600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000818180380380001f8000000000000000000001030300700700003f0000000000000000000002060600e00e00007e00000000000000000000040c0c01c01c0000fc000000000000000000000818180380380001f8000000000000000000001030300700700003f0000000000000000000002060600e00e00007e00000000000000000000040c0c01c01c0000fc000000000000000000000818180380380001f8000000000000000000001030300700700003fbb21ebdca1bd7fb79619e000000000000000017643d7b9437aff6f2c33c00000000000000002ec87af7286f5fede5867800000000000000005d90f5ee50debfdbcb0cf00000000000000000bb21ebdca1bd7fb79619e000000000000000017643d7b9437aff6f2c33c00000000000000002ec87af7286f5fede5867800000000000000005d90f5ee50debfdbcb0cf00000000000000000bb21ebdca1bd7fb79619e000000000000000017643d7b9437aff6f2c33c00000000000000002ec87af7286e578d850661060601c01c0007e05d90f5ee50dcaf1b0a0cc20c0c038038000fc0bb21ebdca1b95e361419841818070070001f817643d7b94372bc6c28330830300e00e0003f02ec87af7286e578d850661060601c01c0007e05d90f5ee50dcaf1b0a0cc20c0c038038000fc0bb21ebdca1b95e361419841818070070001f817643d7b94372bc6c28330830300e00e0003f02ec87af7286e578d850661060601c01c0007e05d90f5ee50dcaf1b0a0cc20c0c038038000fc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002060600e00e00007e00000000000000000000040c0c01c01c0000fc000000000000000000000818180380380001f8000000000000000000001030300700700003f0000000000000000000002060600e00e00007e00000000000000000000040c0c01c01c0000fc000000000000000000000818180380380001f8000000000000000000001030300700700003f0000000000000000000002060600e00e00007e00000000000000000000040c0c01c01c0000fc000000000000000000000818180380380001f8000000000000000000001030300700700003f0000000000000000000002060600e00e00007e00000000000000000000040c0c01c01c0000fc000000000000000000000818180380380001f8000000000000000000001030300700700003f0000000000000000000002060600e00e00007e00000000000000000000040c0c01c01c0000fc000000000000000000000818180380380001f8000000000000000000001030300700700003f 5285
set_option maxRecDepth 60000 in
set_option maxHeartbeats 4000000 in
def col := get 0x7fffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000003fffffffffffffffffffffffffffffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffffffffffffffffffffffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000001fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000001fffffffffffffffffffffffffffffffffffffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0000000000000000000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fffffffffffffffffffffffffffffffffffffc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff80000000000000000000000000000000000000fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc00000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000003ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe00000000000000000000000000000000000003fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000001fffffffffffffffffffffffffffffffffffffc000000000000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc00000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000003fffffffffffffffffffffffffffffffffffff800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc00000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffffffffffffffffffffffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffffffffffffffffffffffe0000000000000000000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000001fffffffffffffffffffffffffffffffffffffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0000000000000000000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fffffffffffffffffffffffffffffffffffffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc00000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000003ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe00000000000000000000000000000000000003fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000001fffffffffffffffffffffffffffffffffffffc000000000000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc00000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000003fffffffffffffffffffffffffffffffffffff80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000001fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fffffffffffffffffffffffffffffffffffffc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fffffffffffffffffffffffffffffffffffffc00000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fffffffffffffffffffffffffffffffffffff800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0000000000000000000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe00000000000000000000000000000000000003fffffffffffffffffffffffffffffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000001fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff80000000000000000000000000000000000000fffffffffffffffffffffffffffffffffffffe0000000000000000000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000003fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000003fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000001fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0000000000000000000000000000000000000000000000000000000000000000000000000007ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000001fffffffffffffffffffffffffffffffffffffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe00000000000000000000000000000000000003ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff80000000000000000000000000000000000000fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe00000000000000000000000000000000000003fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000003fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc00000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fffffffffffffffffffffffffffffffffffff800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0000000000000000000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000001fffffffffffffffffffffffffffffffffffffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc00000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000003fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000001fffffffffffffffffffffffffffffffffffffc000000000000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffffffffffffffffffffffe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0000000000000000000000000000000000000000000000000000000000000000000000000007ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe00000000000000000000000000000000000003ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000001fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000003ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fffffffffffffffffffffffffffffffffffffc00000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffffffffffffffffffffffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0000000000000000000000000000000000000000000000000000000000000000000000000007ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe00000000000000000000000000000000000003fffffffffffffffffffffffffffffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000001fffffffffffffffffffffffffffffffffffffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fffffffffffffffffffffffffffffffffffffc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fffffffffffffffffffffffffffffffffffffc000000000000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffffffffffffffffffffffe00000000000000000000000000000000000003fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000003fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000003ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fffffffffffffffffffffffffffffffffffff800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0000000000000000000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe00000000000000000000000000000000000003fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000001fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff80000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0000000000000000000000000000000000000000000000000000000000000000000000000007ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe00000000000000000000000000000000000003ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fffffffffffffffffffffffffffffffffffffc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fffffffffffffffffffffffffffffffffffffc000000000000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000003ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc00000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0000000000000000000000000000000000000000000000000000000000000000000000000007ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0000000000000000000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000003fffffffffffffffffffffffffffffffffffff80000000000000000000000000000000000000fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fffffffffffffffffffffffffffffffffffffc000000000000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffffffffffffffffffffffe00000000000000000000000000000000000003fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000003fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffffffffffffffffffffffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fffffffffffffffffffffffffffffffffffff80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000001fffffffffffffffffffffffffffffffffffffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffffffffffffffffffffffe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffffffffffffffffffffffe0000000000000000000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000001fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fffffffffffffffffffffffffffffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000001fffffffffffffffffffffffffffffffffffffc00000000000000000000000000000000000007ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0000000000000000000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000001fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fffffffffffffffffffffffffffffffffffffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fffffffffffffffffffffffffffffffffffffc00000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffff 5285
set_option maxRecDepth 60000 in
set_option maxHeartbeats 4000000 in
def adj (i : Nat) :=
  let x := vertex i
  col (i/151) &&& cell (get x 5 0) &&& cell (28+get x 5 1) &&& cell (56+get x 5 2) &&& cell (84+get x 5 3) &&& (2^i-1)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 4000000 in
def run (s w : Nat) := (List.range' s w).flatMap fun i => (Low.visit lut 5285 adj 4 (adj i)).map (i :: ·)
end J.Cut.Graph.Census
end

section
namespace J.Cut.Graph.Census

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def cl24 : List (List Nat) := [[3684,2507,2468,2384,2366],[3684,2689,2633,2384,2366],[3684,2690,2633,2384,2366],[3684,2690,2686,2633,2366],[3685,2507,2468,1478,1460],[3685,2689,2633,1478,1460],[3685,2690,2633,1478,1460],[3685,2690,2686,2633,1460],[3734,2507,2468,1478,1460],[3734,2689,2632,1478,1460],[3734,2689,2633,1478,1460],[3734,2689,2668,2632,1478],[3734,3685,2468,1478,1460],[3734,3685,2507,1478,1460],[3734,3685,2507,2468,1460],[3734,3685,2507,2468,1478],[3734,3685,2633,1478,1460],[3734,3685,2689,1478,1460],[3734,3685,2689,2633,1460],[3734,3685,2689,2633,1478],[3736,2507,2468,2384,2366],[3736,2689,2632,2384,2366],[3736,2689,2633,2384,2366],[3736,2689,2668,2632,2384],[3736,3684,2468,2384,2366],[3736,3684,2507,2384,2366],[3736,3684,2507,2468,2366],[3736,3684,2507,2468,2384],[3736,3684,2633,2384,2366],[3736,3684,2689,2384,2366],[3736,3684,2689,2633,2366],[3736,3684,2689,2633,2384]]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem slice24 : run 3624 151 = cl24 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def cl25 : List (List Nat) := []
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem slice25 : run 3775 151 = cl25 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def cl26 : List (List Nat) := [[3926,3347,2195,1469,1409],[3927,3378,2689,2668,1424],[3930,3661,2641,1442,1410],[3931,3359,2642,1442,1410],[3935,3366,2595,1448,1441],[3941,3668,2598,1448,1441],[3943,3437,2686,2633,1482],[3949,3399,2198,1451,1420],[3954,2690,2632,1478,1460],[3954,3383,2237,1478,1460],[3954,3383,2632,1478,1460],[3954,3383,2642,2632,1442],[3954,3383,2690,1478,1460],[3954,3383,2690,2632,1460],[3954,3383,2690,2632,1478],[3954,3383,2690,2632,2384],[3954,3432,2632,1478,1460],[3954,3432,2690,1478,1460],[3954,3432,2690,2632,1460],[3954,3432,2690,2632,1478],[3954,3432,3383,1478,1460],[3954,3432,3383,2632,1460],[3954,3432,3383,2632,1478],[3954,3432,3383,2690,1460],[3954,3432,3383,2690,1478],[3954,3432,3383,2690,2632],[3954,3432,3383,2995,2975],[3954,3433,2237,1478,1460],[3954,3433,2632,1478,1460],[3954,3434,2690,2632,1460],[3954,3434,2690,2632,2384],[3954,3734,2632,1478,1460],[3957,2689,2633,1478,1460],[3957,3432,2633,1478,1460],[3957,3685,2633,1478,1460],[3957,3685,2641,2633,1442],[3957,3685,2689,1478,1460],[3957,3685,2689,2633,1460],[3957,3685,2689,2633,1478],[3957,3685,2689,2633,2384],[3957,3734,2633,1478,1460],[3957,3734,2689,1478,1460],[3957,3734,2689,2633,1460],[3957,3734,2689,2633,1478],[3957,3734,3685,1478,1460],[3957,3734,3685,2633,1460],[3957,3734,3685,2633,1478],[3957,3734,3685,2689,1460],[3957,3734,3685,2689,1478],[3957,3734,3685,2689,2633],[3957,3734,3685,2844,2824],[3957,3736,2689,2633,1460],[3957,3736,2689,2633,2384],[3963,3951,3688,2677,2383],[3963,3951,3688,2995,2975],[3965,3353,2617,1469,1440],[3966,2689,2632,1478,1460],[3966,2689,2632,2384,2366],[3966,2689,2668,2632,1478],[3966,2689,2668,2632,2384],[3966,3382,2236,2215,1478],[3966,3382,2632,2384,2366],[3966,3382,2689,2384,2366],[3966,3382,2689,2632,1478],[3966,3382,2689,2632,2366],[3966,3382,2689,2632,2384],[3966,3736,2632,2384,2366],[3966,3736,2668,2632,2384],[3966,3736,2689,2384,2366],[3966,3736,2689,2632,1460],[3966,3736,2689,2632,2366],[3966,3736,2689,2632,2384],[3966,3736,2689,2668,2384],[3966,3736,2689,2668,2632],[3966,3954,1878,1478,1460],[3966,3954,2632,1478,1460],[3966,3954,3736,2632,1460],[3966,3954,3736,2632,2384],[3966,3954,3736,2995,2975],[3968,3655,2619,1469,1440],[3969,2690,2633,1478,1460],[3969,2690,2633,2384,2366],[3969,2690,2686,2633,1460],[3969,2690,2686,2633,2366],[3969,3434,2233,2180,1460],[3969,3434,2633,2384,2366],[3969,3434,2690,2384,2366],[3969,3434,2690,2633,1460],[3969,3434,2690,2633,2366],[3969,3434,2690,2633,2384],[3969,3684,2633,2384,2366],[3969,3684,2686,2633,2366],[3969,3684,2690,2384,2366],[3969,3684,2690,2633,1478],[3969,3684,2690,2633,2366],[3969,3684,2690,2633,2384],[3969,3684,2690,2686,2366],[3969,3684,2690,2686,2633],[3969,3957,2180,1478,1460],[3969,3957,2633,1478,1460],[3969,3957,3434,2180,1460],[3969,3957,3434,2633,1460],[3969,3957,3434,2633,2384],[3969,3957,3434,2844,2824],[3971,3698,2658,1443,1420],[3972,3396,2659,1443,1420],[3972,3960,3396,2659,1462],[3972,3960,3396,2659,2331],[3972,3960,3434,2693,1492],[3972,3960,3708,2659,1462],[3972,3960,3708,2659,2331],[3976,3444,3388,2391,2371],[3976,3746,3725,2673,2391],[3976,3894,3876,2844,2824],[3977,3444,3388,2240,2220],[3977,3445,3388,2693,2371],[3977,3743,3725,2693,2673],[3978,3746,3690,2391,2371],[3979,3747,3690,2694,2371],[3996,3965,3353,2617,1476],[3996,3965,3353,2617,2387],[3996,3965,3382,2673,1491],[3996,3965,3705,2617,1476],[3996,3965,3705,2617,2387],[4000,2689,2633,1478,1460],[4000,3383,2689,1478,1460],[4000,3684,2689,2633,1478],[4000,3684,2689,2633,2366],[4000,3685,2633,1478,1460],[4000,3685,2689,1478,1460],[4000,3685,2689,2633,1460],[4000,3685,2689,2633,1478],[4000,3734,2633,1478,1460],[4000,3734,2689,1478,1460],[4000,3734,2689,2598,1441],[4000,3734,2689,2633,1460],[4000,3734,2689,2633,1478],[4000,3734,2689,2633,2366],[4000,3734,3685,1478,1460],[4000,3734,3685,2633,1460],[4000,3734,3685,2633,1478],[4000,3734,3685,2689,1460],[4000,3734,3685,2689,1478],[4000,3734,3685,2689,2633],[4000,3734,3685,2844,2824],[4000,3954,3383,1478,1460],[4000,3954,3734,1478,1460],[4000,3957,2633,1478,1460],[4000,3957,2689,1478,1460],[4000,3957,2689,2633,1460],[4000,3957,2689,2633,1478],[4000,3957,3685,1478,1460],[4000,3957,3685,2633,1460],[4000,3957,3685,2633,1478],[4000,3957,3685,2689,1460],[4000,3957,3685,2689,1478],[4000,3957,3685,2689,2633],[4000,3957,3685,2844,2824],[4000,3957,3734,1478,1460],[4000,3957,3734,2633,1460],[4000,3957,3734,2633,1478],[4000,3957,3734,2689,1460],[4000,3957,3734,2689,1478],[4000,3957,3734,2689,2633],[4000,3957,3734,2844,2824],[4000,3957,3734,3685,1460],[4000,3957,3734,3685,1478],[4000,3957,3734,3685,2633],[4000,3957,3734,3685,2689],[4000,3957,3734,3685,2824],[4000,3957,3734,3685,2844],[4000,3966,2236,1478,1460],[4000,3966,2689,1478,1460],[4000,3966,3382,2236,1478],[4000,3966,3382,2689,1478],[4000,3966,3382,2689,2366],[4000,3966,3382,2844,2824],[4000,3966,3954,1478,1460],[4000,3966,3954,2714,1509],[4000,3976,3734,2689,2366],[4000,3976,3734,2844,2824],[4000,3992,3734,2689,1489],[4001,2690,2632,1478,1460],[4001,3381,2179,1478,1460],[4001,3381,2690,1478,1460],[4001,3382,2690,2632,1478],[4001,3382,2690,2632,2366],[4001,3383,2632,1478,1460],[4001,3383,2690,1478,1460],[4001,3383,2690,2632,1460],[4001,3383,2690,2632,1478],[4001,3432,2179,1478,1460],[4001,3432,2632,1478,1460],[4001,3432,2690,1478,1460],[4001,3432,2690,2595,1441],[4001,3432,2690,2632,1460],[4001,3432,2690,2632,1478],[4001,3432,2690,2632,2366],[4001,3432,3383,1478,1460],[4001,3432,3383,2632,1460],[4001,3432,3383,2632,1478],[4001,3432,3383,2690,1460],[4001,3432,3383,2690,1478],[4001,3432,3383,2690,2632],[4001,3432,3383,2995,2975],[4001,3685,2690,1478,1460],[4001,3954,2632,1478,1460],[4001,3954,2690,1478,1460],[4001,3954,2690,2632,1460],[4001,3954,2690,2632,1478],[4001,3954,3383,1478,1460],[4001,3954,3383,2632,1460],[4001,3954,3383,2632,1478],[4001,3954,3383,2690,1460],[4001,3954,3383,2690,1478],[4001,3954,3383,2690,2632],[4001,3954,3383,2995,2975],[4001,3954,3432,1478,1460],[4001,3954,3432,2632,1460],[4001,3954,3432,2632,1478],[4001,3954,3432,2690,1460],[4001,3954,3432,2690,1478],[4001,3954,3432,2690,2632],[4001,3954,3432,2995,2975],[4001,3954,3432,3383,1460],[4001,3954,3432,3383,1478],[4001,3954,3432,3383,2632],[4001,3954,3432,3383,2690],[4001,3954,3432,3383,2975],[4001,3954,3432,3383,2995],[4001,3957,3432,1478,1460],[4001,3957,3685,1478,1460],[4001,3969,1934,1478,1460],[4001,3969,2690,1478,1460],[4001,3969,3684,2690,1478],[4001,3969,3684,2690,2366],[4001,3969,3684,2995,2975],[4001,3969,3957,1478,1460],[4001,3969,3957,2713,1509],[4001,3991,3432,2690,1489],[4003,3970,3748,2628,2367],[4003,3970,3748,2995,2975],[4007,2689,2668,2632,1478],[4007,3380,2236,2179,1478],[4007,3380,2689,2668,1478],[4007,3734,2668,2632,1478],[4007,3734,2689,2632,1478],[4007,3734,2689,2668,1478],[4007,3734,2689,2668,2632],[4007,3734,3689,2689,2668],[4007,3966,2668,2632,1478],[4007,3966,2689,2632,1478],[4007,3966,2689,2668,1478],[4007,3966,2689,2668,2632],[4007,3976,3734,2689,2668],[4009,3977,3456,2711,1507],[4010,2690,2686,2633,1460],[4010,3436,2237,2180,1460],[4010,3436,2686,2633,1460],[4010,3685,2686,2633,1460],[4010,3685,2690,2633,1460],[4010,3685,2690,2686,1460],[4010,3685,2690,2686,2633],[4010,3747,3685,2686,2633],[4010,3969,2686,2633,1460],[4010,3969,2690,2633,1460],[4010,3969,2690,2686,1460],[4010,3969,2690,2686,2633],[4010,3987,3747,2686,1490],[4013,3746,3689,2672,2391],[4015,3444,3387,2673,2391],[4015,3444,3388,2240,2220],[4015,3743,3725,2693,2673],[4015,3977,3388,2240,2220],[4015,3977,3444,2240,2220],[4015,3977,3444,3388,2220],[4015,3977,3444,3388,2240],[4015,3977,3466,3463,2415],[4015,3977,3725,2693,2673],[4015,3977,3743,2693,2673],[4015,3977,3743,3725,2673],[4015,3977,3743,3725,2693],[4015,4008,3461,2708,1508],[4017,3746,3690,2391,2371],[4017,3978,3690,2391,2371],[4017,3978,3746,2391,2371],[4017,3978,3746,3690,2371],[4017,3978,3746,3690,2391],[4018,3444,3388,2391,2371],[4018,3743,3690,2693,2371],[4018,3894,3876,2844,2824],[4018,3957,3685,2633,2384],[4018,3957,3685,2844,2824],[4018,3976,3388,2391,2371],[4018,3976,3444,2391,2371],[4018,3976,3444,3388,2371],[4018,3976,3444,3388,2391],[4018,3976,3466,3463,2264],[4018,3976,3876,2844,2824],[4018,3976,3894,2844,2824],[4018,3976,3894,3876,2824],[4018,3976,3894,3876,2844],[4018,3992,3466,3463,2264],[4018,3992,3743,2693,2398],[4018,4010,3685,2686,2633],[4018,4010,3987,2686,1490],[4036,4007,3689,2668,1487],[4036,4007,3976,2668,1487],[4048,3957,3685,2633,1488],[4048,3976,3466,3463,2264],[4048,3976,3725,2673,2397],[4048,3992,3466,3463,2264],[4048,4027,3991,3765,2713],[4049,3954,3383,2632,1488],[4049,4045,3992,3768,2714]]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem slice26 : run 3926 151 = cl26 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def cl27 : List (List Nat) := [[4142,3894,3876,2995,2975],[4143,3894,3876,2844,2824],[4199,3894,3876,2844,2824],[4199,4142,3894,3876,2844],[4199,4142,3894,3876,2975],[4199,4143,3876,2844,2824],[4199,4143,3894,2844,2824],[4199,4143,3894,3876,2824],[4199,4143,3894,3876,2844],[4199,4178,4142,3894,2844],[4200,3894,3876,2995,2975],[4200,4142,3876,2995,2975],[4200,4142,3894,2995,2975],[4200,4142,3894,3876,2975],[4200,4142,3894,3876,2995],[4200,4143,3894,3876,2824],[4200,4143,3894,3876,2995],[4200,4196,4143,3876,2824]]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem slice27 : run 4077 151 = cl27 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def cl28 : List (List Nat) := []
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem slice28 : run 4228 151 = cl28 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def cl29 : List (List Nat) := []
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem slice29 : run 4379 151 = cl29 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def cl30 : List (List Nat) := [[4530,3885,3856,3825,2840],[4530,4158,3885,3825,2840],[4530,4158,3885,3825,2963],[4531,3380,2689,2668,2330],[4531,3734,2689,2366,2330],[4531,3734,2689,2668,2330],[4531,4199,4178,3840,2974],[4532,3885,3856,3825,2991],[4533,3432,2690,2366,2330],[4534,3664,2641,2348,2316],[4535,3362,2642,2348,2316],[4536,3382,2632,2387,2366],[4536,4142,3897,3876,2975],[4538,4105,3887,3857,2768],[4538,4105,3887,3857,2991],[4539,3365,2595,2354,2347],[4541,3383,2632,2388,2384],[4542,3684,2633,2387,2366],[4542,4143,3897,3876,2824],[4544,4108,3887,3857,2840],[4544,4108,3887,3857,2919],[4544,4108,3887,3857,2965],[4545,3667,2598,2354,2347],[4547,3436,2686,2633,2388],[4547,3685,2633,2388,2384],[4547,3685,2686,2633,2388],[4547,4196,4143,3898,2996],[4548,4151,3858,3835,2784],[4548,4151,3858,3835,2961],[4548,4151,3858,3835,2967],[4549,4152,3858,3835,2810],[4549,4152,3858,3835,2935],[4550,3736,2689,2384,2331],[4550,4199,3894,3841,2844],[4551,3867,3859,3836,2935],[4552,3434,2690,2384,2331],[4552,4200,3894,3841,2995],[4553,3867,3859,3836,2784],[4553,4161,3867,3836,2784],[4553,4161,3867,3836,2968],[4555,3734,3689,2995,2975],[4555,4187,3893,2995,2975],[4558,2690,2632,2384,2366],[4558,3382,2632,2384,2366],[4558,3382,2642,2632,2348],[4558,3382,2690,2384,2366],[4558,3382,2690,2632,1478],[4558,3382,2690,2632,2366],[4558,3382,2690,2632,2384],[4558,3432,2690,2632,1478],[4558,3432,2690,2632,2366],[4558,3434,2632,2384,2366],[4558,3434,2690,2384,2366],[4558,3434,2690,2632,2366],[4558,3434,2690,2632,2384],[4558,3434,3382,2384,2366],[4558,3434,3382,2632,2366],[4558,3434,3382,2632,2384],[4558,3434,3382,2690,2366],[4558,3434,3382,2690,2384],[4558,3434,3382,2690,2632],[4558,3434,3382,2995,2975],[4558,3736,2632,2384,2366],[4558,3894,3876,2995,2975],[4558,4142,3876,2995,2975],[4558,4142,3894,2995,2975],[4558,4142,3894,3876,2975],[4558,4142,3894,3876,2995],[4558,4151,4117,3858,2769],[4558,4152,4142,3858,2810],[4558,4187,4142,2995,2975],[4558,4200,3876,2995,2975],[4558,4200,3894,2995,2975],[4558,4200,3894,3876,2824],[4558,4200,3894,3876,2975],[4558,4200,3894,3876,2995],[4558,4200,4142,2995,2975],[4558,4200,4142,3876,2975],[4558,4200,4142,3876,2995],[4558,4200,4142,3894,2975],[4558,4200,4142,3894,2995],[4558,4200,4142,3894,3876],[4561,2689,2633,2384,2366],[4561,3434,2633,2384,2366],[4561,3684,2633,2384,2366],[4561,3684,2641,2633,2348],[4561,3684,2689,2384,2366],[4561,3684,2689,2633,1478],[4561,3684,2689,2633,2366],[4561,3684,2689,2633,2384],[4561,3734,2689,2633,1478],[4561,3734,2689,2633,2366],[4561,3736,2633,2384,2366],[4561,3736,2689,2384,2366],[4561,3736,2689,2633,2366],[4561,3736,2689,2633,2384],[4561,3736,3684,2384,2366],[4561,3736,3684,2633,2366],[4561,3736,3684,2633,2384],[4561,3736,3684,2689,2366],[4561,3736,3684,2689,2384],[4561,3736,3684,2689,2633],[4561,3736,3684,2844,2824],[4561,3894,3876,2844,2824],[4561,4143,3876,2844,2824],[4561,4143,3894,2844,2824],[4561,4143,3894,3876,2824],[4561,4143,3894,3876,2844],[4561,4151,4143,3858,2961],[4561,4151,4143,3858,2967],[4561,4152,4120,3858,2920],[4561,4199,3876,2844,2824],[4561,4199,3894,2844,2824],[4561,4199,3894,3876,2824],[4561,4199,3894,3876,2844],[4561,4199,3894,3876,2975],[4561,4199,4143,2844,2824],[4561,4199,4143,3876,2824],[4561,4199,4143,3876,2844],[4561,4199,4143,3894,2824],[4561,4199,4143,3894,2844],[4561,4199,4143,3894,3876],[4567,3381,2179,1478,1460],[4567,4187,3893,2995,2975],[4567,4187,4158,3825,2963],[4567,4555,3689,2677,1477],[4567,4555,3689,2995,2975],[4567,4555,3764,2711,2413],[4567,4555,3893,2995,2975],[4567,4555,4187,2995,2975],[4567,4555,4187,3893,2819],[4567,4555,4187,3893,2975],[4567,4555,4187,3893,2995],[4567,4555,4221,3923,2868],[4567,4555,4329,2995,2975],[4569,4127,3885,3856,2840],[4569,4127,3885,3856,2965],[4569,4158,4127,3885,2840],[4570,2689,2632,1478,1460],[4570,2689,2632,2384,2366],[4570,2689,2668,2632,1478],[4570,2689,2668,2632,2384],[4570,3383,2632,1478,1460],[4570,3383,2689,1478,1460],[4570,3383,2689,2632,1460],[4570,3383,2689,2632,1478],[4570,3383,2689,2632,2384],[4570,3734,2632,1478,1460],[4570,3734,2668,2632,1478],[4570,3734,2689,1478,1460],[4570,3734,2689,2632,1460],[4570,3734,2689,2632,1478],[4570,3734,2689,2632,2366],[4570,3734,2689,2668,1478],[4570,3734,2689,2668,2632],[4570,3894,3876,2844,2824],[4570,3894,3876,2995,2975],[4570,4142,3876,2995,2975],[4570,4142,3894,2995,2975],[4570,4142,3894,3876,2844],[4570,4142,3894,3876,2975],[4570,4142,3894,3876,2995],[4570,4178,4142,3894,2844],[4570,4199,3876,2844,2824],[4570,4199,3894,2844,2824],[4570,4199,3894,3876,2824],[4570,4199,3894,3876,2844],[4570,4199,3894,3876,2975],[4570,4199,4142,3876,2844],[4570,4199,4142,3876,2975],[4570,4199,4142,3894,2844],[4570,4199,4142,3894,2975],[4570,4199,4142,3894,3876],[4570,4199,4178,3894,2844],[4570,4199,4178,4142,2844],[4570,4199,4178,4142,3894],[4570,4558,2632,2384,2366],[4570,4558,3463,2258,1507],[4570,4558,3463,2714,2415],[4570,4558,3734,2632,1478],[4570,4558,3734,2632,2366],[4570,4558,3734,2995,2975],[4570,4558,3768,2714,2415],[4570,4558,3768,3765,2415],[4570,4558,3876,2995,2975],[4570,4558,3894,2995,2975],[4570,4558,3894,3876,2824],[4570,4558,3894,3876,2975],[4570,4558,3894,3876,2995],[4570,4558,4142,2995,2975],[4570,4558,4142,3858,2961],[4570,4558,4142,3876,2975],[4570,4558,4142,3876,2995],[4570,4558,4142,3894,2975],[4570,4558,4142,3894,2995],[4570,4558,4142,3894,3876],[4570,4558,4151,3858,2961],[4572,4129,3885,3856,2814],[4573,2690,2633,1478,1460],[4573,2690,2633,2384,2366],[4573,2690,2686,2633,1460],[4573,2690,2686,2633,2366],[4573,3432,2633,1478,1460],[4573,3432,2690,1478,1460],[4573,3432,2690,2633,1460],[4573,3432,2690,2633,1478],[4573,3432,2690,2633,2366],[4573,3685,2633,1478,1460],[4573,3685,2686,2633,1460],[4573,3685,2690,1478,1460],[4573,3685,2690,2633,1460],[4573,3685,2690,2633,1478],[4573,3685,2690,2633,2384],[4573,3685,2690,2686,1460],[4573,3685,2690,2686,2633],[4573,3894,3876,2844,2824],[4573,3894,3876,2995,2975],[4573,4143,3876,2844,2824],[4573,4143,3894,2844,2824],[4573,4143,3894,3876,2824],[4573,4143,3894,3876,2844],[4573,4143,3894,3876,2995],[4573,4196,4143,3876,2824],[4573,4200,3876,2995,2975],[4573,4200,3894,2995,2975],[4573,4200,3894,3876,2824],[4573,4200,3894,3876,2975],[4573,4200,3894,3876,2995],[4573,4200,4143,3876,2824],[4573,4200,4143,3876,2995],[4573,4200,4143,3894,2824],[4573,4200,4143,3894,2995],[4573,4200,4143,3894,3876],[4573,4200,4196,3876,2824],[4573,4200,4196,4143,2824],[4573,4200,4196,4143,3876],[4573,4561,2633,2384,2366],[4573,4561,3432,2633,1478],[4573,4561,3432,2633,2366],[4573,4561,3432,2844,2824],[4573,4561,3466,2255,1508],[4573,4561,3466,2713,2415],[4573,4561,3466,3463,2415],[4573,4561,3765,2713,2415],[4573,4561,3876,2844,2824],[4573,4561,3894,2844,2824],[4573,4561,3894,3876,2824],[4573,4561,3894,3876,2844],[4573,4561,3894,3876,2975],[4573,4561,4143,2844,2824],[4573,4561,4143,3858,2810],[4573,4561,4143,3876,2824],[4573,4561,4143,3876,2844],[4573,4561,4143,3894,2824],[4573,4561,4143,3894,2844],[4573,4561,4143,3894,3876],[4573,4561,4152,3858,2810],[4574,3433,2237,1478,1460],[4574,4138,3877,2995,2975],[4574,4161,4138,3867,2968],[4575,4168,3859,3836,2816],[4576,4169,3859,3836,2784],[4576,4169,3859,3836,2967],[4576,4169,4161,3836,2784],[4576,4564,3432,2693,2398],[4576,4564,3466,3463,2264],[4576,4564,3707,2659,2368],[4576,4564,3743,2693,2398],[4576,4564,4169,3878,2825],[4600,4569,3383,2673,2397],[4600,4569,3466,3463,2264],[4600,4569,3706,2617,2382],[4600,4569,3725,2673,2397],[4600,4569,4127,3892,2843],[4604,2689,2633,2384,2366],[4604,3382,2689,2384,2366],[4604,3684,2633,2384,2366],[4604,3684,2689,2384,2366],[4604,3684,2689,2633,2366],[4604,3684,2689,2633,2384],[4604,3685,2689,2633,1460],[4604,3685,2689,2633,2384],[4604,3736,2633,2384,2366],[4604,3736,2689,2384,2366],[4604,3736,2689,2598,2347],[4604,3736,2689,2633,1460],[4604,3736,2689,2633,2366],[4604,3736,2689,2633,2384],[4604,3736,3684,2384,2366],[4604,3736,3684,2633,2366],[4604,3736,3684,2633,2384],[4604,3736,3684,2689,2366],[4604,3736,3684,2689,2384],[4604,3736,3684,2689,2633],[4604,3736,3684,2844,2824],[4604,3894,3876,2844,2824],[4604,4117,4105,3857,2958],[4604,4143,3876,2844,2824],[4604,4143,3894,2844,2824],[4604,4143,3894,3876,2824],[4604,4143,3894,3876,2844],[4604,4143,3894,3876,2995],[4604,4199,3876,2844,2824],[4604,4199,3894,2844,2824],[4604,4199,3894,3876,2824],[4604,4199,3894,3876,2844],[4604,4199,4108,3857,2919],[4604,4199,4108,3857,2965],[4604,4199,4143,2844,2824],[4604,4199,4143,3876,2824],[4604,4199,4143,3876,2844],[4604,4199,4143,3894,2824],[4604,4199,4143,3894,2844],[4604,4199,4143,3894,3876],[4604,4558,3382,2384,2366],[4604,4558,3463,2258,1507],[4604,4558,3463,2714,2415],[4604,4558,3736,2384,2366],[4604,4558,3768,2714,2415],[4604,4558,3894,3876,2824],[4604,4558,3894,3876,2995],[4604,4561,2633,2384,2366],[4604,4561,2689,2384,2366],[4604,4561,2689,2633,2366],[4604,4561,2689,2633,2384],[4604,4561,3466,3463,2264],[4604,4561,3466,3463,2415],[4604,4561,3684,2384,2366],[4604,4561,3684,2633,2366],[4604,4561,3684,2633,2384],[4604,4561,3684,2689,2366],[4604,4561,3684,2689,2384],[4604,4561,3684,2689,2633],[4604,4561,3684,2844,2824],[4604,4561,3736,2384,2366],[4604,4561,3736,2633,2366],[4604,4561,3736,2633,2384],[4604,4561,3736,2689,2366],[4604,4561,3736,2689,2384],[4604,4561,3736,2689,2633],[4604,4561,3736,2844,2824],[4604,4561,3736,3684,2366],[4604,4561,3736,3684,2384],[4604,4561,3736,3684,2633],[4604,4561,3736,3684,2689],[4604,4561,3736,3684,2824],[4604,4561,3736,3684,2844],[4604,4561,3876,2844,2824],[4604,4561,3894,2844,2824],[4604,4561,3894,3876,2824],[4604,4561,3894,3876,2844],[4604,4561,4143,2844,2824],[4604,4561,4143,3876,2824],[4604,4561,4143,3876,2844],[4604,4561,4143,3894,2824],[4604,4561,4143,3894,2844],[4604,4561,4143,3894,3876],[4604,4561,4199,2844,2824],[4604,4561,4199,3876,2824],[4604,4561,4199,3876,2844],[4604,4561,4199,3894,2824],[4604,4561,4199,3894,2844],[4604,4561,4199,3894,3876],[4604,4561,4199,4143,2824],[4604,4561,4199,4143,2844],[4604,4561,4199,4143,3876],[4604,4561,4199,4143,3894],[4604,4570,2689,2384,2366],[4604,4570,3383,2689,1460],[4604,4570,3383,2689,2384],[4604,4570,3383,2844,2824],[4604,4570,3463,2258,1507],[4604,4570,3463,2714,2415],[4604,4570,3466,3463,2415],[4604,4570,3768,2714,2415],[4604,4570,3876,2844,2824],[4604,4570,3894,2844,2824],[4604,4570,3894,3876,2824],[4604,4570,3894,3876,2844],[4604,4570,3894,3876,2995],[4604,4570,4105,3857,2768],[4604,4570,4199,2844,2824],[4604,4570,4199,3857,2768],[4604,4570,4199,3876,2824],[4604,4570,4199,3876,2844],[4604,4570,4199,3894,2824],[4604,4570,4199,3894,2844],[4604,4570,4199,3894,3876],[4604,4570,4558,1953,1508],[4604,4570,4558,2258,1507],[4604,4570,4558,2384,2366],[4604,4570,4558,2714,2415],[4604,4570,4558,3463,1507],[4604,4570,4558,3463,2258],[4604,4570,4558,3463,2415],[4604,4570,4558,3463,2714],[4604,4570,4558,3768,1508],[4604,4570,4558,3768,2415],[4604,4570,4558,3768,2714],[4604,4570,4558,3876,2824],[4604,4570,4558,3876,2995],[4604,4570,4558,3894,2824],[4604,4570,4558,3894,2995],[4604,4570,4558,3894,3876],[4604,4570,4558,4224,3925],[4604,4580,4199,2844,2824],[4605,2690,2632,2384,2366],[4605,3382,2632,2384,2366],[4605,3382,2690,2384,2366],[4605,3382,2690,2632,2366],[4605,3382,2690,2632,2384],[4605,3383,2690,2632,1460],[4605,3383,2690,2632,2384],[4605,3434,2632,2384,2366],[4605,3434,2690,2384,2366],[4605,3434,2690,2595,2347],[4605,3434,2690,2632,1460],[4605,3434,2690,2632,2366],[4605,3434,2690,2632,2384],[4605,3434,3382,2384,2366],[4605,3434,3382,2632,2366],[4605,3434,3382,2632,2384],[4605,3434,3382,2690,2366],[4605,3434,3382,2690,2384],[4605,3434,3382,2690,2632],[4605,3434,3382,2995,2975],[4605,3684,2690,2384,2366],[4605,3894,3876,2995,2975],[4605,4120,4108,3857,2807],[4605,4142,3876,2995,2975],[4605,4142,3894,2995,2975],[4605,4142,3894,3876,2844],[4605,4142,3894,3876,2975],[4605,4142,3894,3876,2995],[4605,4200,3876,2995,2975],[4605,4200,3894,2995,2975],[4605,4200,3894,3876,2975],[4605,4200,3894,3876,2995],[4605,4200,4105,3857,2768],[4605,4200,4138,2995,2975],[4605,4200,4142,2995,2975],[4605,4200,4142,3876,2975],[4605,4200,4142,3876,2995],[4605,4200,4142,3894,2975],[4605,4200,4142,3894,2995],[4605,4200,4142,3894,3876],[4605,4558,2632,2384,2366],[4605,4558,2690,2384,2366],[4605,4558,2690,2632,2366],[4605,4558,2690,2632,2384],[4605,4558,3382,2384,2366],[4605,4558,3382,2632,2366],[4605,4558,3382,2632,2384],[4605,4558,3382,2690,2366],[4605,4558,3382,2690,2384],[4605,4558,3382,2690,2632],[4605,4558,3382,2995,2975],[4605,4558,3434,2384,2366],[4605,4558,3434,2632,2366],[4605,4558,3434,2632,2384],[4605,4558,3434,2690,2366],[4605,4558,3434,2690,2384],[4605,4558,3434,2690,2632],[4605,4558,3434,2995,2975],[4605,4558,3434,3382,2366],[4605,4558,3434,3382,2384],[4605,4558,3434,3382,2632],[4605,4558,3434,3382,2690],[4605,4558,3434,3382,2975],[4605,4558,3434,3382,2995],[4605,4558,3768,3765,2415],[4605,4558,3768,3765,2868],[4605,4558,3876,2995,2975],[4605,4558,3894,2995,2975],[4605,4558,3894,3876,2975],[4605,4558,3894,3876,2995],[4605,4558,4142,2995,2975],[4605,4558,4142,3876,2975],[4605,4558,4142,3876,2995],[4605,4558,4142,3894,2975],[4605,4558,4142,3894,2995],[4605,4558,4142,3894,3876],[4605,4558,4200,2995,2975],[4605,4558,4200,3876,2975],[4605,4558,4200,3876,2995],[4605,4558,4200,3894,2975],[4605,4558,4200,3894,2995],[4605,4558,4200,3894,3876],[4605,4558,4200,4142,2975],[4605,4558,4200,4142,2995],[4605,4558,4200,4142,3876],[4605,4558,4200,4142,3894],[4605,4561,3434,2384,2366],[4605,4561,3466,2255,1508],[4605,4561,3466,2713,2415],[4605,4561,3684,2384,2366],[4605,4561,3765,2713,2415],[4605,4561,3894,3876,2844],[4605,4561,3894,3876,2975],[4605,4573,2690,2384,2366],[4605,4573,3466,2255,1508],[4605,4573,3466,2713,2415],[4605,4573,3685,2690,1460],[4605,4573,3685,2690,2384],[4605,4573,3685,2995,2975],[4605,4573,3765,2713,2415],[4605,4573,3768,3765,2415],[4605,4573,3876,2995,2975],[4605,4573,3894,2995,2975],[4605,4573,3894,3876,2844],[4605,4573,3894,3876,2975],[4605,4573,3894,3876,2995],[4605,4573,4108,3857,2919],[4605,4573,4200,2995,2975],[4605,4573,4200,3857,2919],[4605,4573,4200,3876,2975],[4605,4573,4200,3876,2995],[4605,4573,4200,3894,2975],[4605,4573,4200,3894,2995],[4605,4573,4200,3894,3876],[4605,4573,4561,1956,1507],[4605,4573,4561,2255,1508],[4605,4573,4561,2384,2366],[4605,4573,4561,2713,2415],[4605,4573,4561,3466,1508],[4605,4573,4561,3466,2255],[4605,4573,4561,3466,2415],[4605,4573,4561,3466,2713],[4605,4573,4561,3765,1507],[4605,4573,4561,3765,2415],[4605,4573,4561,3765,2713],[4605,4573,4561,3876,2844],[4605,4573,4561,3876,2975],[4605,4573,4561,3894,2844],[4605,4573,4561,3894,2975],[4605,4573,4561,3894,3876],[4605,4573,4561,4223,3925],[4605,4595,4200,3905,2851],[4607,3747,3685,2995,2975],[4607,4138,3877,2995,2975],[4607,4574,3747,2628,1461],[4607,4574,3747,2995,2975],[4607,4574,3769,2708,2414],[4607,4574,3877,2995,2975],[4607,4574,4138,2995,2975],[4607,4574,4138,3877,2837],[4607,4574,4138,3877,2975],[4607,4574,4138,3877,2995],[4607,4574,4218,3924,2868],[4607,4574,4347,2995,2975],[4611,2689,2668,2632,2384],[4611,3736,2668,2632,2384],[4611,3736,2689,2632,2384],[4611,3736,2689,2668,2384],[4611,3736,2689,2668,2632],[4611,4178,4142,3894,2844],[4611,4199,4142,3894,2844],[4611,4199,4178,3894,2844],[4611,4199,4178,4142,2844],[4611,4199,4178,4142,3894],[4611,4570,2668,2632,2384],[4611,4570,2689,2632,2384],[4611,4570,2689,2668,2384],[4611,4570,2689,2668,2632],[4611,4570,3765,2713,2415],[4611,4570,3894,2689,2668],[4611,4570,4142,3894,2844],[4611,4570,4178,3894,2844],[4611,4570,4178,4142,2844],[4611,4570,4178,4142,3894],[4611,4570,4199,3894,2844],[4611,4570,4199,4142,2844],[4611,4570,4199,4142,3894],[4611,4570,4199,4178,2384],[4611,4570,4199,4178,2844],[4611,4570,4199,4178,3894],[4611,4570,4199,4178,4142],[4611,4580,4178,3903,2850],[4611,4580,4199,4178,2844],[4613,4581,4221,3923,2868],[4613,4590,3743,2693,2398],[4614,2690,2686,2633,2366],[4614,3684,2686,2633,2366],[4614,3684,2690,2633,2366],[4614,3684,2690,2686,2366],[4614,3684,2690,2686,2633],[4614,4196,4143,3876,2824],[4614,4200,4143,3876,2824],[4614,4200,4196,3876,2824],[4614,4200,4196,4143,2824],[4614,4200,4196,4143,3876],[4614,4573,2686,2633,2366],[4614,4573,2690,2633,2366],[4614,4573,2690,2686,2366],[4614,4573,2690,2686,2633],[4614,4573,3768,2714,2415],[4614,4573,3876,2686,2633],[4614,4573,4143,3876,2824],[4614,4573,4196,3876,2824],[4614,4573,4196,4143,2366],[4614,4573,4196,4143,2824],[4614,4573,4196,4143,3876],[4614,4573,4200,3876,2824],[4614,4573,4200,4143,2824],[4614,4573,4200,4143,3876],[4614,4573,4200,4196,2824],[4614,4573,4200,4196,3876],[4614,4573,4200,4196,4143],[4614,4591,4196,3906,2851],[4614,4591,4200,4196,2851],[4619,4612,4218,3924,2868],[4622,4561,4143,2844,2824],[4622,4591,4196,3906,2851],[4622,4614,4196,3906,2851],[4622,4614,4196,4143,2824],[4622,4614,4591,2686,2396],[4622,4614,4591,3773,2717],[4622,4614,4591,3906,2851],[4622,4614,4591,4196,2851],[4622,4614,4591,4196,3906],[4640,4580,4178,3903,2850],[4640,4611,4178,3903,2850],[4640,4611,4178,4142,2850],[4640,4611,4580,2668,2393],[4640,4611,4580,3772,2717],[4640,4611,4580,3903,2850],[4640,4611,4580,4178,2850],[4640,4611,4580,4178,3903],[4642,4612,3725,2673,2397],[4653,4558,4142,3904,2850]]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem slice30 : run 4530 151 = cl30 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def cl31 : List (List Nat) := [[4741,4347,4329,2995,2975],[4742,3894,3876,2995,2975],[4791,3894,3876,2995,2975],[4791,4742,3876,2995,2975],[4791,4742,3894,2995,2975],[4791,4742,3894,3876,2975],[4791,4742,3894,3876,2995],[4791,4746,4329,2995,2975],[4793,4347,4329,2995,2975],[4793,4741,4329,2995,2975],[4793,4741,4347,2995,2975],[4793,4741,4347,4329,2975],[4793,4741,4347,4329,2995],[4804,4742,4347,2995,2975]]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem slice31 : run 4681 151 = cl31 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def cl32 : List (List Nat) := []
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem slice32 : run 4832 151 = cl32 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def cl33 : List (List Nat) := []
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem slice33 : run 4983 151 = cl33 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def cl34 : List (List Nat) := []
set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem slice34 : run 5134 151 = cl34 := by decide +kernel
def catalogue : List (List (List Nat)) := [cl24,cl25,cl26,cl27,cl28,cl29,cl30,cl31,cl32,cl33,cl34]
private theorem glue {x y : List (List Nat)} {xs ys : List (List (List Nat))}
    (a : x = y) (b : xs = ys) : x :: xs = y :: ys := by cases a; cases b; rfl
set_option maxRecDepth 60000 in
theorem slices : ((List.range' 24 11).map fun k => run (151*k) 151) = catalogue := (glue slice24 (glue slice25 (glue slice26 (glue slice27 (glue slice28 (glue slice29 (glue slice30 (glue slice31 (glue slice32 (glue slice33 (glue slice34 (rfl : ([] : List (List (List Nat))) = []))))))))))))
theorem covers {i : Nat} {xs : List Nat}
    (len : xs.length = 4) (b_lo : 3624 ≤ i) (b_hi : i < 5285)
    (ord : (i :: xs).Pairwise (· > ·))
    (edge : ∀ a ∈ i :: xs, ∀ j ∈ i :: xs, j < a → (adj a).testBit j = true) :
    i :: xs ∈ catalogue.flatten := by
  obtain ⟨first,rest⟩ := List.pairwise_cons.mp ord
  have bd (n : Nat) (b : i < n) : adj i < 2^n := by
    have t : 2^i ≤ 2^n := Nat.pow_le_pow_right (by decide) (Nat.le_of_lt b)
    have p := Nat.sub_lt (show 0 < 2^i from Nat.pow_pos (by decide)) (show 0 < 1 from by decide)
    unfold adj
    exact Nat.lt_of_le_of_lt Nat.and_le_right (Nat.lt_of_lt_of_le p t)
  have e : xs ∈ Low.visit lut 5285 adj 4 (adj i) := by
    rw [← len]
    refine Low.mem_visit (bd _ (by omega)) xs rest ?_ ?_
    · exact fun j hj => edge i (by simp) j (List.mem_cons_of_mem i hj) (first j hj)
    · exact fun a ha j hj => edge a (List.mem_cons_of_mem i ha) j (List.mem_cons_of_mem i hj)
  rw [← slices]
  let k := i / 151
  have hk : k ∈ List.range' 24 11 := List.mem_range'_1.mpr (by unfold k; omega)
  have hi : i ∈ List.range' (151*k) 151 := List.mem_range'_1.mpr (by unfold k; omega)
  exact List.mem_flatten.mpr ⟨run (151*k) 151,List.mem_map.mpr ⟨k,hk,rfl⟩,
    List.mem_flatMap.mpr ⟨i,hi,List.mem_map.mpr ⟨xs,e,rfl⟩⟩⟩
end J.Cut.Graph.Census
end


section
namespace J.Cut.Graph

def selected (m w i : Nat) := (m >>> (w*i)) &&& (2^w-1)
def index (x r : Nat) := 28*r + selected x 5 r

def compat (u v : Nat) : Bool :=
  let a := u / 28
  let b := v / 28
  let c := u % 28 / 4
  let d := v % 28 / 4
  let s := u % 4
  let t := v % 4
  if a = b ∧ c = d then s == t
  else if a ≤ b ∧ c ≤ d then decide (s < t)
  else if b ≤ a ∧ d ≤ c then decide (t < s)
  else true

def unions (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => unions f n ||| f n

theorem mem_unions {f : Nat → Nat} {i j n : Nat}
    (l : i < n) (e : (f i).testBit j = true) : (unions f n).testBit j = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [unions, Nat.testBit_or, Bool.or_eq_true]
    by_cases u : i = n
    · subst i; exact Or.inr e
    · exact Or.inl (ih (by omega))

def accept (raw : Nat → Nat) (u r : Nat) :=
  unions (fun i => if compat u (28*r+i) then raw (28*r+i) else 0) 28

def allowed (raw : Nat → Nat) (u : Nat) :=
  accept raw u 0 &&& accept raw u 1 &&& accept raw u 2 &&& accept raw u 3

def masks (vertex cell col : Nat → Nat) (i : Nat) :=
  let x := vertex i
  col i &&& cell (index x 0) &&& cell (index x 1) &&&
    cell (index x 2) &&& cell (index x 3) &&& (2^i-1)

def legal (x : Nat) := ∀ r < 4, selected x 5 r < 28

def consistent (x y : Nat) := ∀ r < 4, ∀ s < 4, compat (index x r) (index y s) = true

theorem masks_test {vertex cell col raw : Nat → Nat} {i j : Nat}
    (cert : ∀ u < 112, cell u = allowed raw u)
    (li : legal (vertex i)) (lj : legal (vertex j))
    (rawj : ∀ r < 4, (raw (index (vertex j) r)).testBit j = true)
    (h : consistent (vertex i) (vertex j))
    (c : (col i).testBit j = true) (ord : j < i) :
    (masks vertex cell col i).testBit j = true := by
  have p (r : Nat) (hr : r < 4) : (cell (index (vertex i) r)).testBit j = true := by
    have m (s : Nat) (hs : s < 4) :
        (accept raw (index (vertex i) r) s).testBit j = true := by
      apply mem_unions (lj s hs)
      change (if compat (index (vertex i) r) (index (vertex j) s) then
        raw (index (vertex j) s) else 0).testBit j = true
      rw [h r hr s hs, if_pos rfl]
      exact rawj s hs
    rw [cert _ (by unfold index; have := li r hr; omega)]
    simp only [allowed, Nat.testBit_and, Bool.and_eq_true]
    exact ⟨⟨⟨m 0 (by decide),m 1 (by decide)⟩,m 2 (by decide)⟩,m 3 (by decide)⟩
  simp only [masks, Nat.testBit_and, Nat.testBit_two_pow_sub_one,
    Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨⟨⟨c,p 0 (by decide)⟩,p 1 (by decide)⟩,p 2 (by decide)⟩,p 3 (by decide)⟩,ord⟩

def starts (n d : Nat) (G : Nat → Nat) (xs : List Nat) :=
  xs.flatMap fun i => (walk n G d (G i)).map (i :: ·)

theorem mem_starts {n d : Nat} {G : Nat → Nat} {xs : List Nat} {i : Nat} {ys : List Nat}
    (l : ys.length = d) (mi : i ∈ xs) (b : G i < 2^n)
    (ord : (i :: ys).Pairwise (· > ·))
    (edge : ∀ a ∈ i :: ys, ∀ j ∈ i :: ys, j < a → (G a).testBit j = true) :
    i :: ys ∈ starts n d G xs := by
  obtain ⟨first,rest⟩ := List.pairwise_cons.mp ord
  subst d
  refine List.mem_flatMap.mpr ⟨i,mi,List.mem_map.mpr ⟨ys,mem_walk b ys rest ?_ ?_,rfl⟩⟩
  · exact fun j hj => edge i (by simp) j (List.mem_cons_of_mem i hj) (first j hj)
  · exact fun a ha j hj => edge a (List.mem_cons_of_mem i ha) j (List.mem_cons_of_mem i hj)

end J.Cut.Graph
end

section
/- The graph is supplied as packed data. Its validation separates charts
(the 35 sorted choices of four columns), relative orders, and bit masks.
Only completeness is needed for the rank order and occurrence tables. -/
namespace J.Cut.Graph.Three

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def allN (n : Nat) (f : Nat → Bool) := (List.range n).all f

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def anyN (n : Nat) (f : Nat → Bool) := (List.range n).any f

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem and_elim {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  rwa [Bool.and_eq_true] at h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem useAll {n : Nat} {f : Nat → Bool} (h : allN n f = true) {i : Nat} (l : i < n) :
    f i = true := List.all_eq_true.mp h i (List.mem_range.mpr l)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem useAny {n : Nat} {f : Nat → Bool} (h : anyN n f = true) :
    ∃ i < n, f i = true := by
  obtain ⟨i,hi,z⟩ := List.any_eq_true.mp h
  exact ⟨i,List.mem_range.mp hi,z⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def submask (a b : Nat) : Bool := a &&& b == a

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem propagate {a b i : Nat} (s : submask a b = true) (h : a.testBit i = true) :
    b.testBit i = true := by
  have e : a &&& b = a := eq_of_beq s
  have v := congrArg (fun m => Nat.testBit m i) e
  simpa only [Nat.testBit_and,h,Bool.true_and] using v

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def chunk (w g : Nat) := (2^w - 1) <<< (w*g)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem bitChunk {i w : Nat} (pos : 0 < w) :
    (chunk w (i/w)).testBit i = true := by
  have h := Nat.div_add_mod i w
  have k := Nat.mod_lt i pos
  simp only [chunk,Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one,Bool.and_eq_true,
    decide_eq_true_eq]
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def lab (t i : Nat) := if t < i then i-1 else i
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def digit (x r : Nat) := selected x 2 r
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def order (t p s r : Nat) := 4*digit p r + lab t (digit s r)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def increasing (n t p s : Nat) : Bool :=
  allN n fun r => allN n fun u =>
    if r < u ∧ digit p r ≤ digit p u then decide (lab t (digit s r) < lab t (digit s u))
    else true

-- The four-slot choices and their sorted three-slot complements.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def groups : Nat := 0x22358d91ac508d5aa468d622c69a1ac310d59a868ce42c6631aa358d11cc588d83347415a3a88d168eb0447562a3a3191b188cea85674433362161cd0d0d686a634235a915ad08cd58458b32345591aa8c8b1e4468ea2357111ac688
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def perms (n : Nat) : List Nat := if n = 4 then [228,180,216,120,156,108,225,177,201,57,141,45,210,114,198,54,78,30,147,99,135,39,75,27] else [36,24,33,9,18,6]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def slot (n g r : Nat) := selected groups 3 (7*g + (if n = 4 then 0 else 4) + r)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def below (g k : Nat) := allN 4 (fun r => decide (slot 4 g r ≤ slot 4 k r))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def comparableOK (g k : Nat) := (g == k) || (!below g k && !below k g)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
structure Table where
  n : Nat
  t : Nat
  w : Nat
  pat : Nat → Nat
  vertex : Nat → Nat
  cell : Nat → Nat
  col : Nat → Nat
  raw : Nat → Nat
  code : Nat → Nat
  edge : Nat → Nat
  alt : Nat → Nat

namespace Table

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def size (D : Table) := D.w*35
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def group (D : Table) (i : Nat) := i/D.w
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def val (D : Table) (i r : Nat) := selected (D.vertex i) 5 r
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def pos (D : Table) (i r : Nat) := index (D.vertex i) r
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def localVal (D : Table) (i r : Nat) := selected (D.pat i) 5 r
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def expand (D : Table) (g y : Nat) := 4*slot D.n g (y/4) + y%4
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def packed (D : Table) (y : Nat) := y/4 + 8*((if D.n = 4 then 0 else 4) + y%4)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def rankTest (D : Table) := (perms D.n).all fun p => (perms D.n).all fun s =>
  if increasing D.n D.t p s then
    anyN D.w fun j => allN D.n fun r => D.localVal j r == order D.t p s r
  else true

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def rowTest (D : Table) (g j : Nat) :=
  let i := D.w*g+j
  (decide (D.code i < 2^(6*D.n))) && allN D.n fun r =>
    let y := D.val i r
    (y == D.expand g (D.localVal j r)) && decide (y < 28) &&
    (D.raw (D.pos i r)).testBit i && ((D.code i >>> (6*r)) % 64 == D.packed y)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def rows (D : Table) := allN 35 fun g => allN D.w (D.rowTest g)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def cols (D : Table) := allN 35 fun g => allN 35 fun k =>
  if comparableOK g k then submask (chunk D.w k) (D.col g) else true

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def allows (D : Table) (u : Nat) :=
  let a := accept D.raw u 0 &&& accept D.raw u 1 &&& accept D.raw u 2
  if D.n = 4 then a &&& accept D.raw u 3 else a
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def masks (D : Table) := allN (28*D.n) fun u => submask (D.allows u) (D.cell u)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def overlap (D : Table) (i : Nat) :=
  let x := D.vertex i
  let a := D.col (i/D.w) &&& D.cell (selected x 5 0) &&& D.cell (28+selected x 5 1)
    &&& D.cell (56+selected x 5 2)
  if D.n = 4 then a &&& D.cell (84+selected x 5 3) else a
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def adj (D : Table) (i : Nat) := D.overlap i &&& (2^i-1)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def pairTest (D : Table) (i : Nat) :=
  let j := D.alt i
  let z := 2^i ||| 2^j
  submask (D.overlap i) (D.edge i) &&
    submask (D.edge i &&& chunk D.w (D.group i)) z &&
    (let m := D.edge i &&& D.edge j
     if submask m z then true else allN D.size fun k =>
       if m.testBit k = true ∧ i ≠ k ∧ j ≠ k then
         submask (m &&& D.edge k) (z ||| 2^k)
       else true)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def pairs (D : Table) := allN D.size D.pairTest

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
structure Valid (D : Table) : Prop where
  positive : 0 < D.w
  dim : D.n = 4 ∨ D.n = 3
  rank : D.rankTest = true
  row : D.rows = true
  col : D.cols = true
  mask : D.masks = true

variable {D : Table} {i j : Nat}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem row_at (v : D.Valid) (b : i < D.size) :
    D.code i < 2^(6*D.n) ∧
    ∀ r < D.n, D.val i r = D.expand (D.group i) (D.localVal (i%D.w) r) ∧
      D.val i r < 28 ∧ (D.raw (D.pos i r)).testBit i = true ∧
      (D.code i >>> (6*r)) % 64 = D.packed (D.val i r) := by
  have g : i/D.w < 35 := (Nat.div_lt_iff_lt_mul v.positive).mpr (by
    rw [Nat.mul_comm]; exact b)
  have h := useAll (useAll v.row g) (Nat.mod_lt i v.positive)
  unfold rowTest at h
  rw [Nat.div_add_mod] at h
  obtain ⟨small,rows'⟩ := and_elim h
  refine ⟨of_decide_eq_true small,fun r hr => ?_⟩
  have a := useAll rows' hr
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at a
  exact ⟨a.1.1.1,a.1.1.2,a.1.2,a.2⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem vertex_exists (v : D.Valid) {g p s : Nat} (b : g < 35)
    (mp : p ∈ perms D.n) (ms : s ∈ perms D.n)
    (asc : increasing D.n D.t p s = true) :
    ∃ i < D.size, D.group i = g ∧
      ∀ r < D.n, D.val i r = D.expand g (order D.t p s r) := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp v.rank p mp) s ms
  rw [if_pos asc] at h
  obtain ⟨k,hk,hv⟩ := useAny h
  let a := D.w*g+k
  have ag : a/D.w = g := by
    unfold a
    rw [Nat.mul_add_div v.positive,Nat.div_eq_of_lt hk,Nat.add_zero]
  have ab : a < D.size := by
    rw [size,Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul v.positive).mp (by rw [ag]; exact b)
  have ak : a%D.w = k := by
    have e := Nat.div_add_mod a D.w
    rw [ag] at e
    exact Nat.add_left_cancel e
  refine ⟨a,ab,ag,fun r hr => ?_⟩
  have t := ((row_at v ab).2 r hr).1
  rw [group,ag,ak,show D.localVal k r = order D.t p s r from eq_of_beq (useAll hv hr)] at t
  exact t

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem compatible (v : D.Valid) (a : i < D.size) (b : j < D.size)
    (c : comparableOK (D.group i) (D.group j) = true)
    (e : ∀ r < D.n, ∀ u < D.n, compat (D.pos i r) (D.pos j u) = true) :
    (D.overlap i).testBit j = true := by
  have bd {x : Nat} (h : x < D.size) : D.group x < 35 :=
    (Nat.div_lt_iff_lt_mul v.positive).mpr (by rw [Nat.mul_comm]; exact h)
  have col := useAll (useAll v.col (bd a)) (bd b)
  rw [if_pos c] at col
  have x := propagate col (bitChunk (i:=j) v.positive)
  have p (r : Nat) (hr : r < D.n) : (D.cell (D.pos i r)).testBit j = true := by
    have y (u : Nat) (hu : u < D.n) : (accept D.raw (D.pos i r) u).testBit j = true := by
      obtain ⟨_,l,o,_⟩ := (row_at v b).2 u hu
      apply mem_unions l
      change (if compat (D.pos i r) (D.pos j u) then D.raw (D.pos j u) else 0).testBit j = true
      rw [e r hr u hu,if_pos rfl]
      exact o
    have k : D.pos i r < 28*D.n := by
      change 28*r + D.val i r < 28*D.n
      have := ((row_at v a).2 r hr).2.1
      omega
    apply propagate (useAll v.mask k)
    have d := v.dim
    unfold allows
    split <;> simp only [Nat.testBit_and,Bool.and_eq_true]
    · exact ⟨⟨⟨y 0 (by omega),y 1 (by omega)⟩,y 2 (by omega)⟩,y 3 (by omega)⟩
    exact ⟨⟨y 0 (by omega),y 1 (by omega)⟩,y 2 (by omega)⟩
  have d := v.dim
  simp only [pos,index] at p
  have p0 := p 0 (by omega)
  rw [Nat.mul_zero,Nat.zero_add] at p0
  unfold overlap
  split <;> simp only [Nat.testBit_and,Bool.and_eq_true]
  · exact ⟨⟨⟨⟨x,p0⟩,p 1 (by omega)⟩,p 2 (by omega)⟩,p 3 (by omega)⟩
  exact ⟨⟨⟨x,p0⟩,p 1 (by omega)⟩,p 2 (by omega)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem edge_of_overlap (ok : D.pairs = true) (b : i < D.size)
    (h : (D.overlap i).testBit j = true) : (D.edge i).testBit j = true :=
  propagate (and_elim (and_elim (useAll ok b)).1).1 h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem fork {α : Type} (v : D.Valid) (ok : D.pairs = true) (b : i < D.size) (ne : i ≠ j)
    (g : D.group i = D.group j) (e : (D.edge i).testBit j = true)
    (y : α → Nat) (bd : ∀ a, y a < D.size)
    (left : ∀ a, (D.edge i).testBit (y a) = true)
    (right : ∀ a, (D.edge j).testBit (y a) = true)
    (edges : ∀ a c, (D.edge (y a)).testBit (y c) = true) :
    (∀ a, D.group i = D.group (y a) → i = y a ∨ j = y a) ∧
    ∃ k, ∀ a, i = y a ∨ j = y a ∨ k = y a := by
  have h := useAll ok b
  unfold pairTest at h
  obtain ⟨h₁,h₂⟩ := and_elim h
  have edge : (D.edge i &&& chunk D.w (D.group i)).testBit j = true := by
    rw [Nat.testBit_and,e,g,Bool.true_and]
    exact bitChunk v.positive
  have l := propagate (and_elim h₁).2 edge
  simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at l
  have t := l.resolve_left ne
  constructor
  · intro a ga
    have u : (D.edge i &&& chunk D.w (D.group i)).testBit (y a) = true := by
      rw [Nat.testBit_and,left,ga,Bool.true_and]
      exact bitChunk v.positive
    have z := propagate (and_elim h₁).2 u
    simpa only [t,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] using z
  have bit (a : α) : (D.edge i &&& D.edge j).testBit (y a) = true := by
    rw [Nat.testBit_and,left,right]; rfl
  by_cases other : ∃ a, i ≠ y a ∧ j ≠ y a
  · obtain ⟨a,ai,aj⟩ := other
    dsimp only at h₂
    rw [t] at h₂
    split at h₂
    · rename_i good
      have z := propagate good (bit a)
      simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at z
      exact (z.elim ai aj).elim
    have k := useAll h₂ (bd a)
    rw [if_pos ⟨bit a,ai,aj⟩] at k
    refine ⟨y a,fun c => ?_⟩
    have u : (D.edge i &&& D.edge j &&& D.edge (y a)).testBit (y c) = true := by
      rw [Nat.testBit_and,bit,edges]; rfl
    have z := propagate k u
    simpa only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,
      or_assoc] using z
  refine ⟨i,fun a => ?_⟩
  by_cases ai : i = y a
  · exact .inl ai
  by_cases aj : j = y a
  · exact .inr (.inl aj)
  exact (other ⟨a,ai,aj⟩).elim

end Table
end J.Cut.Graph.Three

namespace J.Cut.Graph.Three

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
abbrev Pair := Nat × Nat
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
def ascending (a b : Pair) : Prop := a.1 = b.1 → a.2 < b.2

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
def options (D F : Table) (a i : Nat) (p : Pair) :=
  let m := a &&& chunk F.w (D.group i)
  if p.1 = i then m ^^^ (m &&& (2^(p.2+1)-1)) else m

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
def join (D F : Table) : List Nat → Nat → Pair → List (List Pair)
  | [], _, _ => [[]]
  | i :: is, a, p =>
    (Low.scan Census.lut F.size 20 (options D F a i p)).flatMap fun j =>
      (join D F is (a &&& F.edge j) (i,j)).map ((i,j) :: ·)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem options_bit {D F : Table} {z p : Pair} {a : Nat} (pos : 0 < F.w)
    (fit : D.group z.1 = F.group z.2) (v : a.testBit z.2 = true) (ord : ascending p z) :
    (options D F a z.1 p).testBit z.2 = true := by
  have b : (a &&& chunk F.w (D.group z.1)).testBit z.2 = true := by
    rw [fit,Nat.testBit_and,v,Bool.true_and]
    exact bitChunk pos
  unfold options
  split
  · rename_i h
    have r : ¬ z.2 < p.2+1 := Nat.not_lt_of_le (ord h)
    rw [Nat.testBit_xor,b,Nat.testBit_and,b,Nat.testBit_two_pow_sub_one,decide_eq_false r]
    rfl
  exact b

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem options_bound {D F : Table} {i a : Nat} {p : Pair} (h : a < 2^F.size) :
    options D F a i p < 2^F.size := by
  have v : a &&& chunk F.w (D.group i) < 2^F.size := Nat.lt_of_le_of_lt Nat.and_le_left h
  unfold options
  split
  · exact Nat.xor_lt_two_pow v (Nat.lt_of_le_of_lt Nat.and_le_left v)
  exact v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem mem_join {D F : Table} {a : Nat} {p : Pair} (zs : List Pair)
    (pos : 0 < F.w) (bd : a < 2^F.size)
    (fit : ∀ z ∈ zs, D.group z.1 = F.group z.2)
    (avail : ∀ z ∈ zs, a.testBit z.2 = true)
    (prior : ∀ z ∈ zs, ascending p z)
    (ord : zs.Pairwise ascending)
    (edge : ∀ z ∈ zs, ∀ w ∈ zs, (F.edge z.2).testBit w.2 = true) :
    zs ∈ join D F (zs.map Prod.fst) a p := by
  induction zs generalizing p a with
  | nil => simp [join]
  | cons z zs ih =>
    obtain ⟨head,rest⟩ := List.pairwise_cons.mp ord
    have h : z ∈ z :: zs := by simp
    have hit := options_bit pos (fit z h) (avail z h) (prior z h)
    rw [List.map_cons,join]
    refine List.mem_flatMap.mpr ⟨z.2,(Low.mem_scan _ (options_bound bd)).mpr hit,
      List.mem_map.mpr ⟨zs,?_,rfl⟩⟩
    refine ih (Nat.lt_of_le_of_lt Nat.and_le_left bd) ?_ ?_ head rest ?_
    · exact fun w hw => fit w (List.mem_cons_of_mem z hw)
    · intro w hw
      have t := List.mem_cons_of_mem z hw
      rw [Nat.testBit_and,avail w t,edge z h w t]; rfl
    exact fun w hw r hr => edge w (List.mem_cons_of_mem z hw) r (List.mem_cons_of_mem z hr)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
def stack (D F : Table) : List Pair → Nat
  | [] => 0
  | z :: zs => D.code z.1 + 2^24 * (F.code z.2 + 2^18 * stack D F zs)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
def complete (D F : Table) (xs : List Nat) : List Nat :=
  (join D F xs (2^F.size-1) (D.size,0)).map (stack D F)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem mem_complete {D F : Table} (zs : List Pair) (pos : 0 < F.w)
    (bx : ∀ z ∈ zs, z.1 < D.size) (by' : ∀ z ∈ zs, z.2 < F.size)
    (fit : ∀ z ∈ zs, D.group z.1 = F.group z.2)
    (ord : zs.Pairwise ascending)
    (edge : ∀ z ∈ zs, ∀ w ∈ zs, (F.edge z.2).testBit w.2 = true) :
    stack D F zs ∈ complete D F (zs.map Prod.fst) := by
  refine List.mem_map.mpr ⟨zs,mem_join zs pos (Nat.sub_lt (Nat.pow_pos (by decide))
    (by decide)) fit ?_ ?_ ord edge,rfl⟩
  · intro z hz
    rw [Nat.testBit_two_pow_sub_one]
    exact decide_eq_true (by' z hz)
  · intro z hz e
    exact (Nat.ne_of_lt (bx z hz) e.symm).elim

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem low {r k : Nat} (a b : Nat) (h : r+6 ≤ k) :
    ((a + 2^k*b) >>> r) % 64 = (a >>> r) % 64 := by
  obtain ⟨x,z⟩ := Nat.exists_eq_add_of_le h
  rw [z,Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,Nat.pow_add,Nat.pow_add,
    Nat.mul_assoc,Nat.mul_assoc,Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide))]
  change (a / 2^r + 64 * (2^x * b)) % 64 = a / 2^r % 64
  exact Nat.add_mul_mod_self_left _ _ _

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem high {r k a : Nat} (b : Nat) (h : a < 2^k) :
    (a + 2^k*b) >>> (k+r) = b >>> r := by
  rw [Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,Nat.pow_add,
    ← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)),
    Nat.div_eq_of_lt h,Nat.zero_add]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem stack_get {D F : Table} (v : D.Valid) (w : F.Valid) (d : D.n = 4) (f : F.n = 3)
    (zs : List Pair) (bx : ∀ z ∈ zs, z.1 < D.size) (by' : ∀ z ∈ zs, z.2 < F.size)
    {i r : Nat} (hi : i < zs.length) (hr : r < 7) :
    (stack D F zs >>> (6*(7*i + r))) % 64 =
      if r < 4 then D.packed (D.val zs[i].1 r) else F.packed (F.val zs[i].2 (r-4)) := by
  induction zs generalizing i with
  | nil => simp at hi
  | cons z zs ih =>
    have hd := Table.row_at v (bx z (by simp))
    have hf := Table.row_at w (by' z (by simp))
    have x : D.code z.1 < 2^24 := by simpa only [d] using hd.1
    have y : F.code z.2 < 2^18 := by simpa only [f] using hf.1
    rw [stack]
    cases i with
    | zero =>
      simp only [Nat.mul_zero,Nat.zero_add,List.getElem_cons_zero]
      split
      · rw [low _ _ (by omega)]
        exact (hd.2 r (by omega)).2.2.2
      rw [show 6*r = 24+6*(r-4) by omega,high _ x,low _ _ (by omega)]
      exact (hf.2 (r-4) (by omega)).2.2.2
    | succ i =>
      rw [show 6*(7*(i+1)+r) = 24+(18+6*(7*i+r)) by omega,high _ x,high _ y,
        List.getElem_cons_succ]
      exact ih (fun a ha => bx a (List.mem_cons_of_mem z ha))
        (fun a ha => by' a (List.mem_cons_of_mem z ha)) (by simpa using hi)

end J.Cut.Graph.Three

namespace J.Cut.Graph.Three

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
def Covers (D : Table) (L : List (List Nat)) : Prop :=
  ∀ {i : Nat} {xs : List Nat}, xs.length = 4 → i < D.size →
    (i :: xs).Pairwise (· > ·) →
    (∀ a ∈ i :: xs, ∀ j ∈ i :: xs, j < a → (D.adj a).testBit j = true) →
    i :: xs ∈ L

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
def near (D : Table) (a b c d e : Nat) :=
  [b,c,d].all fun i => (D.group i == D.group a) || (D.group i == D.group e)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
def variants (D : Table) : List Nat → List (List Nat)
  | [a,b,c,d,e] =>
    let common := D.adj a &&& D.adj b &&& D.adj c &&& D.adj d &&& D.adj e
    ((Low.scan Census.lut D.size 180 common).map fun f => [a,b,c,d,e,f]) ++
    if near D a b c d e then [[a,a,b,c,d,e],[a,b,b,c,d,e],[a,b,c,c,d,e],
      [a,b,c,d,d,e],[a,b,c,d,e,e]] else []
  | _ => []

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
def six (x : Fin 6 → Nat) := [x 0,x 1,x 2,x 3,x 4,x 5]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
structure Search (D : Table) (x : Fin 6 → Nat) : Prop where
  bd : ∀ i, x i < D.size
  adj : ∀ i j, x j < x i → (D.adj (x i)).testBit (x j) = true
  ord : ∀ i j, i ≤ j → x j ≤ x i
  uniq : ∀ i j k l, i < j → k < l → x i = x j → x k = x l → i = k ∧ j = l
  few : ∀ i j, i < j → x i = x j →
    ∃ u v, ∀ k, D.group (x k) = u ∨ D.group (x k) = v

variable {D : Table} {x : Fin 6 → Nat} {L : List (List Nat)}

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem Search.five (s : Search D x) (cover : Covers D L)
    (a b c d e : Fin 6) (ab : x b < x a) (bc : x c < x b)
    (cd : x d < x c) (de : x e < x d) : [x a,x b,x c,x d,x e] ∈ L := by
  refine cover rfl (s.bd a) ?_ ?_
  · simp [List.pairwise_cons]
    omega
  have hit : ∀ t ∈ [x a,x b,x c,x d,x e], ∃ k, x k = t := by
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact ⟨a,rfl⟩
    · exact ⟨b,rfl⟩
    · exact ⟨c,rfl⟩
    · exact ⟨d,rfl⟩
    exact ⟨e,rfl⟩
  intro v hv u hu
  obtain ⟨i,rfl⟩ := hit _ hv
  obtain ⟨j,rfl⟩ := hit _ hu
  exact s.adj i j

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem Search.two (s : Search D x) (i j : Fin 6) (lt : i < j) (eq : x i = x j)
    (a b c : Fin 6) : near D (x 0) (x a) (x b) (x c) (x 5) = true := by
  obtain ⟨u,v,m⟩ := s.few i j lt eq
  have t (k : Fin 6) : D.group (x k) = D.group (x 0) ∨ D.group (x k) = D.group (x 5) := by
    have lo : D.group (x 5) ≤ D.group (x k) := Nat.div_le_div_right (s.ord k 5 (by omega))
    have hi : D.group (x k) ≤ D.group (x 0) := Nat.div_le_div_right (s.ord 0 k (by omega))
    have h := m k
    have l := m 0
    have r := m 5
    omega
  apply List.all_eq_true.mpr
  intro y hy
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  simp only [Bool.or_eq_true,beq_iff_eq]
  rcases hy with rfl | rfl | rfl
  · exact t a
  · exact t b
  exact t c

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem Search.extend (s : Search D x) (cover : Covers D L) :
    six x ∈ L.flatMap (variants D) := by
  have strict (i j : Fin 6) (h : i < j) (ne : x i ≠ x j) : x j < x i := by
    have k := s.ord i j (Fin.le_of_lt h)
    omega
  by_cases h0 : x 0 = x 1
  · have other (k l : Fin 6) (kl : k < l) (ne : (0 : Fin 6) ≠ k ∨ (1 : Fin 6) ≠ l) :
        x l < x k := strict k l kl fun eq => by
      obtain ⟨u,v⟩ := s.uniq 0 1 k l (by decide) kl h0 eq
      exact ne.elim (fun f => f u) (fun f => f v)
    have mem := s.five cover 0 2 3 4 5
      (other 0 2 (by decide) (by decide))
      (other 2 3 (by decide) (by decide))
      (other 3 4 (by decide) (by decide))
      (other 4 5 (by decide) (by decide))
    have few := s.two 0 1 (by decide) h0 2 3 4
    refine List.mem_flatMap.mpr ⟨_,mem,?_⟩
    rw [variants,if_pos few]
    apply List.mem_append_right
    simp only [six,List.mem_cons]
    exact .inl (by rw [h0])
  by_cases h1 : x 1 = x 2
  · have other (k l : Fin 6) (kl : k < l) (ne : (1 : Fin 6) ≠ k ∨ (2 : Fin 6) ≠ l) :
        x l < x k := strict k l kl fun eq => by
      obtain ⟨u,v⟩ := s.uniq 1 2 k l (by decide) kl h1 eq
      exact ne.elim (fun f => f u) (fun f => f v)
    have mem := s.five cover 0 1 3 4 5
      (other 0 1 (by decide) (by decide))
      (other 1 3 (by decide) (by decide))
      (other 3 4 (by decide) (by decide))
      (other 4 5 (by decide) (by decide))
    have few := s.two 1 2 (by decide) h1 1 3 4
    refine List.mem_flatMap.mpr ⟨_,mem,?_⟩
    rw [variants,if_pos few]
    apply List.mem_append_right
    simp only [six,List.mem_cons]
    exact .inr (.inl (by rw [h1]))
  by_cases h2 : x 2 = x 3
  · have other (k l : Fin 6) (kl : k < l) (ne : (2 : Fin 6) ≠ k ∨ (3 : Fin 6) ≠ l) :
        x l < x k := strict k l kl fun eq => by
      obtain ⟨u,v⟩ := s.uniq 2 3 k l (by decide) kl h2 eq
      exact ne.elim (fun f => f u) (fun f => f v)
    have mem := s.five cover 0 1 2 4 5
      (other 0 1 (by decide) (by decide))
      (other 1 2 (by decide) (by decide))
      (other 2 4 (by decide) (by decide))
      (other 4 5 (by decide) (by decide))
    have few := s.two 2 3 (by decide) h2 1 2 4
    refine List.mem_flatMap.mpr ⟨_,mem,?_⟩
    rw [variants,if_pos few]
    apply List.mem_append_right
    simp only [six,List.mem_cons]
    exact .inr (.inr (.inl (by rw [h2])))
  by_cases h3 : x 3 = x 4
  · have other (k l : Fin 6) (kl : k < l) (ne : (3 : Fin 6) ≠ k ∨ (4 : Fin 6) ≠ l) :
        x l < x k := strict k l kl fun eq => by
      obtain ⟨u,v⟩ := s.uniq 3 4 k l (by decide) kl h3 eq
      exact ne.elim (fun f => f u) (fun f => f v)
    have mem := s.five cover 0 1 2 3 5
      (other 0 1 (by decide) (by decide))
      (other 1 2 (by decide) (by decide))
      (other 2 3 (by decide) (by decide))
      (other 3 5 (by decide) (by decide))
    have few := s.two 3 4 (by decide) h3 1 2 3
    refine List.mem_flatMap.mpr ⟨_,mem,?_⟩
    rw [variants,if_pos few]
    apply List.mem_append_right
    simp only [six,List.mem_cons]
    exact .inr (.inr (.inr (.inl (by rw [h3]))))
  by_cases h4 : x 4 = x 5
  · have other (k l : Fin 6) (kl : k < l) (ne : (4 : Fin 6) ≠ k ∨ (5 : Fin 6) ≠ l) :
        x l < x k := strict k l kl fun eq => by
      obtain ⟨u,v⟩ := s.uniq 4 5 k l (by decide) kl h4 eq
      exact ne.elim (fun f => f u) (fun f => f v)
    have mem := s.five cover 0 1 2 3 5
      (other 0 1 (by decide) (by decide))
      (other 1 2 (by decide) (by decide))
      (other 2 3 (by decide) (by decide))
      (other 3 5 (by decide) (by decide))
    have few := s.two 4 5 (by decide) h4 1 2 3
    refine List.mem_flatMap.mpr ⟨_,mem,?_⟩
    rw [variants,if_pos few]
    apply List.mem_append_right
    simp only [six,List.mem_cons]
    exact .inr (.inr (.inr (.inr (.inl (by rw [h4])))))
  have a := strict 0 1 (by decide) h0
  have b := strict 1 2 (by decide) h1
  have c := strict 2 3 (by decide) h2
  have d := strict 3 4 (by decide) h3
  have e := strict 4 5 (by decide) h4
  have mem := s.five cover 0 1 2 3 4 a b c d
  refine List.mem_flatMap.mpr ⟨_,mem,?_⟩
  rw [variants]
  apply List.mem_append_left
  refine List.mem_map.mpr ⟨x 5,?_,rfl⟩
  have bd : D.adj (x 0) < 2^D.size := by
    have p : 2^(x 0) ≤ 2^D.size := Nat.pow_le_pow_right (by decide) (Nat.le_of_lt (s.bd 0))
    exact Nat.lt_of_le_of_lt Nat.and_le_right (Nat.lt_of_lt_of_le
      (Nat.sub_lt (Nat.pow_pos (by decide)) (by decide)) p)
  apply (Low.mem_scan _ (Nat.lt_of_le_of_lt
    (Nat.le_trans Nat.and_le_left (Nat.le_trans Nat.and_le_left
      (Nat.le_trans Nat.and_le_left Nat.and_le_left))) bd)).mpr
  simp only [Nat.testBit_and,Bool.and_eq_true]
  exact ⟨⟨⟨⟨s.adj 0 5 (by omega),s.adj 1 5 (by omega)⟩,s.adj 2 5 (by omega)⟩,
    s.adj 3 5 (by omega)⟩,s.adj 4 5 e⟩

end J.Cut.Graph.Three
end

section
namespace J.Cut.Graph.Three
set_option maxRecDepth 64000 in
set_option maxHeartbeats 20000000 in
def F3 : Table := ⟨3,3,17,
  (Census.get 0xaa0048a0140a000c900145008890180902805004c80054401540008a801828009240282401920028a0 20),
  (Census.get 0xaa0048a0140a000c900145008890180902805004c80054401540008a801828009240282401920028a0000ae0048e0140e000cd001c50088d0180d03805004cc005c4015c0008ac0182c009a403824019a0038a0000b20049201412000d100245008910181104805004d00064401640008b00183000a240482401a20048a0000b60049601416000d5002c5008950181505805004d4006c4016c0008b40183400aa40582401aa0058a0000ba0049a0141a000d900345008990181906805004d80074401740008b80183800b240682401b20068a00012e0050e0240e0014d001c90090d0280d038090054c005c8025c00092c0282c009a803828029a0039200013200512024120015100249009110281104809005500064802640009300283000a280482802a200492000136005160241600155002c900915028150580900554006c8026c0009340283400aa80582802aa0059200013a0051a0241a0015900349009190281906809005580074802740009380283800b280682802b2006920001b20059203412001d10024d00991038110480d005d00064c03640009b00383000a2c0482c03a20049a0001b60059603416001d5002cd00995038150580d005d4006cc036c0009b40383400aac0582c03aa0059a0001ba0059a0341a001d90034d00999038190680d005d80074c03740009b80383800b2c0682c03b20069a000236006160441600255002d100a15048150581100654006d0046c000a340483400ab00583004aa005a200023a0061a0441a002590035100a19048190681100658007500474000a380483800b300683004b2006a20002ba0069a0541a002d90035500a990581906815006d8007540574000ab80583800b340683405b2006aa00112e0150e0248e0114d011c90190d0288d038890154c015c8025c40192c028ac019a8038a8029a403924011320151202492011510124901911028910488901550016480264401930028b001a28048a802a240492401136015160249601155012c901915028950588901554016c8026c401934028b401aa8058a802aa4059240113a0151a0249a011590134901919028990688901558017480274401938028b801b28068a802b2406924011b20159203492011d10124d01991038910488d015d00164c03644019b0038b001a2c048ac03a24049a4011b60159603496011d5012cd01995038950588d015d4016cc036c4019b4038b401aac058ac03aa4059a4011ba0159a0349a011d90134d01999038990688d015d80174c03744019b8038b801b2c068ac03b24069a401236016160449601255012d101a15048950589101654016d0046c401a34048b401ab0058b004aa405a240123a0161a0449a012590135101a19048990689101658017500474401a38048b801b30068b004b2406a24012ba0169a0549a012d90135501a990589906895016d8017540574401ab8058b801b34068b405b2406aa4021b20259203512021d10224d02991039110490d025d00264c03648029b00393002a2c0492c03a28049a8021b60259603516021d5022cd02995039150590d025d4026cc036c8029b40393402aac0592c03aa8059a8021ba0259a0351a021d90234d02999039190690d025d80274c03748029b80393802b2c0692c03b28069a802236026160451602255022d102a15049150591102654026d0046c802a340493402ab00593004aa805a280223a0261a0451a022590235102a19049190691102658027500474802a380493802b300693004b2806a28022ba0269a0551a022d90235502a990591906915026d8027540574802ab80593802b340693405b2806aa803236036160459603255032d103a15049950599103654036d0046cc03a34049b403ab0059b004aac05a2c0323a0361a0459a032590335103a19049990699103658037500474c03a38049b803b30069b004b2c06a2c032ba0369a0559a032d90335503a990599906995036d8037540574c03ab8059b803b34069b405b2c06aac042ba0469a0561a042d90435504a9905a1906a15046d8047540575004ab805a3804b3406a3405b3006ab0 20),
  (Census.get 0xffffffffffffffffffefd7fffffffffffffefd7fffffffffdfaffffff7ebfbf5ffffffffffffffbf5ffffffffff7ebfffffdfafefd7fffffffffdfaffffff7ebfbf5fffffefd7f7ebfbf400000000000000000020500000000000000205000000000040a00000102808140000000000000081400000000010280000040a0205000000000040a000001028081400000205010280814000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffdfafefd7fffffffffdfafefd7fffffbf5fdfafefd7f7eb7351ffffffffff7ebfbf5fffffefd7f7ebfbf5fdfadcd47fffffbf5fdfafefd7f7eb7351fdfafefd6e6a373500000000000000040bd0c0000000000040bd0c0000000817a1800205e86065248000000000102f430000000205e86000817a1819492000000817a1800205e86065248040bd0c0ca4965248000000000000000000000000000000000000000000000000000000000002020000000000000000000000000000000000000000808000000000000000000000020200000000004040202000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffbf5fdfafefd7fffffbf5fdfafefd7f7ebfbf5fdfadcd46e6a37351fffffefd7f7ebfbf5fdfafefd7f7eb7351b9a8dcd47f7ebfbf5fdfadcd46e6a37351b9a8dcd46e6a000000000000000817a181d0c0000000817a181d0c00102f4303a1819492ca496c60000000205e86074300040bd0c0e8606524b2925b1800102f4303a1819492ca496c60329259492d8c0020a0000000000000000000000000000000000000000000000000000808040409b018000000000000000000000000000002020101026c060000000000000808040409b01901008081360343c180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013000ffffff7ebfbf5fdfafefd7f7ebfbf5fdfafefd6e6a37351b9a8dcd46e6a37351fdfafefd7f7ebfbf5b9a8dcd46e6a37351b9a8dcd46e6a37351b9a8dcd46e6a373500000000000000000000000102f4303a181d0c00102f4303a181d0c0ca496524b2925b180d8c06c600040bd0c0e8607430329259492ca496c6036301b180ca496524b2925b180d8c06c600105008280414000000000000000000000000000000000000000000040402020101026c0736039b018000000000000000010100808040409b01cd80e6c0640402020101026c0736039b01a1e0d0f068783071f80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000098004c0026000cffffefd7f7ebfbf5fdfafefd6e6a37351b9a8dcd46e6a37351b9a8dcd46e6a37351b9a8dcd46e6a37351b9a8dcd46e6a37351b9a8dcd400000000000000000000000000000000000000000000205e86074303a181d0c0ca496524b29259492d8c06c6036301b180d8c06c60329259492ca496524b6301b180d8c06c6036301b1800414020a0105008280414020a0000000000000000000000000000000000000004040202010100808136039b01cd80e6c0736039b01901008080404020204d80e6c0736039b01cd80e6c06878343c1a1e0d0f06878343c1838fc1c7e0e3f071f800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000026001300098004c0026001300067ffb3ffd9ffecfffdcd46e6a37351b9a8dcd46e6a37351b9a8dcd46e6a37351b9a8dcd46e6a3735000000000000000000000000000000000000000000000000000000000000000000000000000000000000019492ca496524b29259492d8c06c6036301b180d8c06c6036301b180d8c06c600105008280414020a0105008280414020a010500828000000000000000000000000000000000000000000080804040202010100808136039b01cd80e6c0736039b01cd80e6c0736039b01a1e0d0f06878343c1a1e0d0f06878343c1a1e0d0f060e3f071f838fc1c7e0e3f071f838fc1c7e0e3f071f800000000000000000000000000000000000000000000000000000000000000098004c0026001300098004c0026001300098004c0019ffecfff67ffb3ffd9ffecfff67ffb3ffd9ffecfff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008280414020a0105008280414020a0105008280414020a0105008280414020a000000000000000000000000000000000000000000000000000000000000000000000000000000000000010f06878343c1a1e0d0f06878343c1a1e0d0f06878343c1a1e0d0f06878343c1838fc1c7e0e3f071f838fc1c7e0e3f071f838fc1c7e0e3f071f838fc1c7e0e3f071f838fc1c7e0e3f071fcc0026001300098004c0026001300098004c0026001300098004c0026001300067ffb3ffd9ffecfff67ffb3ffd9ffecfff67ffb3ffd9ffecfff67ffb3ffd9ffecfff67ffb3ffd9ffecfffffffffffffffffffff6987fffffffffffff6987ffffffffed30fffffb4c3da61fffffffffffffda61fffffffffb4c3ffffed30f6987ffffffffed30fffffb4c3da61fffff6987b4c3da600e3f071f838fc1c7e1cf0071f838fc1c7e1cf0071f838fc39e00e3f0e78073c01c7e0e3f071f873c01c7e0e3f0e78038fc39e01cf0071f838fc39e00e3f0e78073c01c7e1cf00e78073c00000000000000000000140000000000000001400000000000280000000a000500000000000000005000000000000a000000028001400000000000280000000a0005000000014000a000500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fffffffffffffed30f6987ffffffffed30f6987ffffda61ed30f6987b4c00001fffffffffb4c3da61fffff6987b4c3da61ed3000007ffffda61ed30f6987b4c00001ed30f6980000000000e3f071f838fc39e1cc30071f838fc39e1cc30071f873c398601cf0e618084001c7e0e3f0e78730c01c7e1cf0e618073c398602100071f873c398601cf0e6180840039e1cc301080084000000000000000002999800000000000029998000000005333000014ccc08250800000000000a6660000000014ccc0000533302094200000005333000014ccc0825080029998104a1825080000000000000000000000000000000000000000000000000000000000088000000000000000000000000000000000000000022000000000000000000000000880000000000110008800fffffffffda61ed30f6987ffffda61ed30f6987b4c3da61ed300000000000001fffff6987b4c3da61ed30f6987b4c00000000000007b4c3da61ed300000000000000000000000000000000e3f071f873c39861cc30071f873c39861cc300e78730c3986021001080000001c7e1cf0e618730c039e1cc30e61808400420000000e78730c3986021001080000004200210000000000000000000000533301998000000005333019980000a666033302094304a11bc0000000014ccc06660000299980ccc08250c12846f00000a666033302094304a11bc04128609423780000a00000000000000000000000000000000000000000000000000022001100131a8000000000000000000000000000000880044004c6a000000000000022001100131a8440022002635047a8fffffb4c3da61ed30f6987b4c3da61ed30f69800000000000000000000000001ed30f6987b4c3da60000000000000000000000000000000000000000000000000000000000000000000000e3f0e78730c39861cc300e78730c39861cc301080084004200000000000000039e1cc30e618730c0420021001080000000000000010800840042000000000000000000000000000000000000000a6660333019980000a666033301998104a18250c12846f0037801bc0000299980ccc0666041286094304a11bc00de006f0104a18250c12846f0037801bc0000500028001400000000000000000000000000000000000000000011000880044004c6a2635131a800000000000000000440022001100131a898d44c6a11000880044004c6a2635131a823d411ea08f5001fff6987b4c3da61ed30f698000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001cf0e618730c39861cc30108008400420021000000000000000000000000000042002100108008400000000000000000000000000000000000000000000000000000000000000000000000014ccc0666033301998104a18250c1286094237801bc00de006f0037801bc041286094304a182508de006f0037801bc00de006f000014000a0005000280014000a00000000000000000000000000000000000000110008800440022002635131a898d44c6a2635131a84400220011000880098d44c6a2635131a898d44c6a08f5047a823d411ea08f5047a800ff807fc03fe01ff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021001080084004200210000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002094304a18250c1286094237801bc00de006f0037801bc00de006f0037801bc00005000280014000a0005000280014000a0005000280000000000000000000000000000000000000000002200110008800440022002635131a898d44c6a2635131a898d44c6a2635131a823d411ea08f5047a823d411ea08f5047a823d411ea003fe01ff00ff807fc03fe01ff00ff807fc03fe01ff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000280014000a0005000280014000a0005000280014000a0005000280014000a000000000000000000000000000000000000000000000000000000000000000000000000000000000000011ea08f5047a823d411ea08f5047a823d411ea08f5047a823d411ea08f5047a800ff807fc03fe01ff00ff807fc03fe01ff00ff807fc03fe01ff00ff807fc03fe01ff00ff807fc03fe01fffffffffffffffffff00007ffffffffffff00007fffffffe0000ffff800000001ffffffffffffc0001ffffffff80003fffe000000007fffffffe0000ffff800000001ffff00000000000003fff1fff8fffc7fffc0001fff8fffc7fffc0001fff8ffff80003fffe000700007ffe3fff1ffff00007ffe3fffe0000ffff8001c0001fff8ffff80003fffe000700007fffc000e0007000003fe01ff00ff807fc598a01ff00ff807fc598a01ff00ff8b31403fe2cc51662807fc03fe01ff1662807fc03fe2cc500ff8b314598a01ff00ff8b31403fe2cc51662807fc598a2cc5166280000000000000000004c0000000000000004c0000000000098000000260013000000000000000130000000000026000000098004c000000000009800000026001300000004c002600130ffffffffffffe000000007fffffffe000000007fffc000000000000000000001ffffffff800000001ffff0000000000000000000007fffc000000000000000000000000000000000000003fff1fff8ffff800000001fff8ffff800000001ffff00000001c0000000000007ffe3fffe000000007fffc000000070000000000001ffff00000001c0000000000038000000000000000003fe01ff00ff8b317818a01ff00ff8b317818a01ff1662f0314598bc0c50900007fc03fe2cc5e062807fc598bc0c51662f0314240001ff1662f0314598bc0c509000b317818a12000900000000000000000987b0000000000000987b00000000130f600004c3d801648c0000000000261ec000000004c3d8000130f6005923000000130f600004c3d801648c00987b002c919648cffffffffc0000000000007fffc00000000000000000000000000000000000001ffff0000000000000000000000000000000000000000000000000000000000000000000000000000000003fff1ffff0000000000001ffff000000000000e00000000000000000000000007fffc0000000000038000000000000000000000000e00000000000000000000000000000000000000000003fe01ff1662f0317818a01ff1662f0317818a2cc5e062f0314240012000000007fc598bc0c5e0628b317818bc0c509000480000002cc5e062f0314240012000000048002400000000000000000000130f6007b00000000130f6007b0000261ec00f60059232c91976000000004c3d801ec0000987b003d801648cb2465d8000261ec00f60059232c9197600b24659232ec000043ffff80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fffe0000000000000000e000000000000000000000000000000000000000003800000000000000000000000000000000000000000000000000000000000000000000000000000000000003fe2cc5e062f0317818a2cc5e062f0317818a12000900048000000000000000b317818bc0c5e06284800240012000000000000000120009000480000000000000000000000000000000000000261ec00f6007b0000261ec00f6007b002c919648cb2465d802ec01760000987b003d801ec00b24659232c9197600bb005d802c919648cb2465d802ec01760000218010c0086000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000598bc0c5e062f0317818a1200090004800240000000000000000000000000000480024001200090000000000000000000000000000000000000000000000000000000000000000000000004c3d801ec00f6007b002c919648cb24659232ec017600bb005d802ec017600b24659232c919648cbb005d802ec017600bb005d8000086004300218010c00860043000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000240012000900048002400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000059232c919648cb24659232ec017600bb005d802ec017600bb005d802ec01760000218010c0086004300218010c0086004300218010c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010c0086004300218010c0086004300218010c0086004300218010c008600430000000000000000000000000000000000000000000000000000000000000000000000000000000000000 595),
  (Census.get 0x1ffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffff000000003fffe00000000000000000000000000000000000000ffff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffff00007fffffffe000000007fffc000000000000000000001ffffffff800000001ffff0000000000000000000007fffc0000000000000000000000000000000000000000000000000000001ffffffffffffffffe0000ffffffffc0001ffff000000003ffffffffffff80003ffffffff00007fffc00000000ffffffffc0001ffff000000003fffe000000000000000000000fffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffc0001ffff0000000000000000000000000000000000ffff80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffff800000001ffff00007fffc000000000000000000001ffffffff800000001ffff0000000000000000000007fffc000000000000000000000000000000000000000000000000000000000000000000000001ffffffffffffc0001ffff000000003ffffffffffff80003ffffffff00007fffc00000000ffffffffc0001ffff000000003fffe00000000000000000000000007fffffffe000000007ffffffffffff0000000000000000000007ffffffffffffffff80000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffc0000000000007fffc0001ffff00000000000000000fffffffffffffffffffff8000000000000000000003fffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffffffff800000001fffffffffffffffffffffffff80003fffe000000007fffffffe0000ffff800000001ffff000000000000000000000000000001ffff0000000000001ffff000000003ffffffff000000003fffffffffffffffffffffffffffff8000000000000ffffffffffffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffff00007fffffffffffffffffffffffffffffffff800000001ffffffffffffffffe000000007fffc000000000000000000000000000000000000000000000000000000000000000000000001ffffffffffffffffffffffffffffffffffffffffff80003ffffffffffffffffffffe0000ffffffffc00000000000000003ffffffffffff80003ffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffffffff000000003fffffffffffffffffffffffffffffffffc0001ffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fffe0000000000003fffffffffffffffffffffffffffff800000001ffff00007fffc000000000000000000001ffff00000000000000000000000000000000000000000000000000000000000000000000000000003fffffffffffffffffffffffff0000000000001ffffffffffffc0001ffff000000003ffffffff00007fffc00000000ffff80000000000000000000000001ffffffff800000001ffffffff80003ffffffffffffffffffffe000000007ffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000001ffff0000000000001ffff000000003ffffffffffffffffc0000000000007fffc0001ffff00000000000000000ffff800000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffffffffffff80000000000000000000000001ffffffff800000001ffffffff80003fffe000000007fffc000000000000000000000000000007fffc0000000000007fffc00000000ffff80003ffffffff0000000000001ffff000000003ffffffff000000003ffffffffffff800000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fffe0000000000000000000000000000000001ffff00007ffffffffffffffff800000001ffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fffffffffffffffffffffffff80003ffffffff0000000000000000000007fffffffe000000007fffffffe0000fffffffffffffffffffff800000001ffffffff80003fffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000007fffc0000000000007fffc00000000fffffffffffffffff0000000000001ffff000000003ffffffffffffffffc0001ffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffe000000000000000000000000000003ffffffffffff800000001ffffffff800000001ffff000000000000000000000000000001ffff0000000000001ffff000000003fffe0000ffffffffc0000000000007fffc00000000ffff80003ffffffff000000003ffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffff800000000000000000000000000000000000003fffe00000000000000001ffff00007fffc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffffffffffffc0000000000000000000000000ffff8000000000000ffff800000001ffff00007fffffffe0000000000003fffe000000007fffc0001ffffffff800000001ffff00007ffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000007fffc00000000000000000000000000000000000001ffff0000000000000000000007fffc0001ffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffff 595),
  (Census.get 0x20500000000000000205000000000040a00000102808140000000000000081400000000010280000040a0205000000000040a000001028081400000205010280814000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040a0000000000000040a00000000008140000020500000104800000000010280000000002050000008140000041200000081400000205000001048040a000002090104800000000000000000000000000000000000000000000000000000000000202000000000000000000000000000000000000000080800000000000000000000002020000000000404020200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000081400000000000000814000000000102800000000041202090000000000205000000000040a00000000010480824000001028000000000412020900000082404120000020a000000000000000000000000000000000000000000000000000080804040000000000000000000000000000000000020201010000000000000000000808040400000101008080000040c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010280000000000000102800000000000002090104808240000000000000040a000000000000008240412020900000000000000209010480824000000000000010500828041400000000000000000000000000000000000000000004040202010100000000000000000000000000000001010080804040000000000000040402020101000000000000002060103008180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000098004c002600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002050000000000000000002090104808240412000000000000000000000000000824041202090104800000000000000000000000000414020a0105008280414020a0000000000000000000000000000000000000004040202010100808000000000000000000000000001010080804040202000000000000000000000000000818040c0206010300818040c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000026001300098004c0026001300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000412020901048082404120000000000000000000000000000000000000000000105008280414020a0105008280414020a0105008280000000000000000000000000000000000000000000808040402020101008080000000000000000000000000000000000000000000206010300818040c0206010300818040c0206010300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000098004c0026001300098004c0026001300098004c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008280414020a0105008280414020a0105008280414020a0105008280414020a000000000000000000000000000000000000000000000000000000000000000000000000000000000000010300818040c0206010300818040c0206010300818040c0206010300818040c000000000000000000000000000000000000000000000000000000000000000000000000000000000000004c0026001300098004c0026001300098004c0026001300098004c002600130000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010c0000000000000010c0000000000218000000860043000000000000000430000000000086000000218010c000000000021800000086004300000010c00860043000000000000000000000140000000000000001400000000000280000000a000500000000000000005000000000000a000000028001400000000000280000000a0005000000014000a0005000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002180000000000000021800000000004300000010c000000840000000000086000000000010c000000430000002100000004300000010c000000840021800000108008400000000000000000280000000000000002800000000000500000001400008010800000000000a00000000000140000000500002004200000005000000014000080108002800010021801080000000000000000000000000000000000000000000000000000000000088000000000000000000000000000000000000000022000000000000000000000000880000000000110008800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004300000000000000043000000000008600000000002100108000000000010c00000000002180000000000840042000000086000000000021001080000004200210000000000000000000000500000000000000005000000000000a0000000020043002100000000000140000000000028000000008010c00840000000a0000000020043002100004008600420000000a0000000000000000000000000000000000000000000000000002200110000000000000000000000000000000000000880044000000000000000000022001100000004400220000000460000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008600000000000000086000000000000001080084004200000000000000021800000000000000420021001080000000000000010800840042000000000000000000000000000000000000000a0000000000000000a000000000000100218010c0084000000000000000280000000000004008600430021000000000000100218010c0084000000000000000500028001400000000000000000000000000000000000000000011000880044000000000000000000000000000000004400220011000000000000000110008800440000000000000002300118008c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010c0000000000000000001080084004200210000000000000000000000000000420021001080084000000000000000000000000000000000000000000000000000000000000000000000000140000000000000000100218010c00860042000000000000000000000000040086004300218010800000000000000000000000000014000a0005000280014000a00000000000000000000000000000000000000110008800440022000000000000000000000000000044002200110008800000000000000000000000000008c0046002300118008c004600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021001080084004200210000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002004300218010c008600420000000000000000000000000000000000000000000005000280014000a0005000280014000a00050002800000000000000000000000000000000000000000022001100088004400220000000000000000000000000000000000000000000002300118008c0046002300118008c004600230011800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000280014000a0005000280014000a0005000280014000a0005000280014000a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000118008c0046002300118008c0046002300118008c0046002300118008c00460000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c0000000000000001c00000000000380000000e000700000000000000007000000000000e000000038001c00000000000380000000e000700000001c000e0007000000000000000000000580000000000000005800000000000b00000002c001600000000000000016000000000002c0000000b0005800000000000b00000002c0016000000058002c00160000000000000000000004c0000000000000004c0000000000098000000260013000000000000000130000000000026000000098004c000000000009800000026001300000004c00260013000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000380000000000000003800000000000700000001c00000000000000000000e000000000001c000000070000000000000000700000001c000000000003800000000000000000000000000000b0000000000000000b000000000001600000005800000009000000000002c0000000000058000000160000000240000001600000005800000009000b000000012000900000000000000000980000000000000009800000000001300000004c00000008c000000000026000000000004c000000130000000230000001300000004c00000008c0098000000118008c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000700000000000000007000000000000e00000000000000000000000000001c0000000000038000000000000000000000000e000000000000000000000000000000000000000000000000001600000000000000016000000000002c00000000000240012000000000005800000000000b0000000000009000480000002c000000000002400120000000480024000000000000000000001300000000000000013000000000002600000000000230011800000000004c0000000000098000000000008c004600000026000000000002300118000000460023000000043000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e0000000000000000e000000000000000000000000000000000000000003800000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c0000000000000002c00000000000000012000900048000000000000000b000000000000000048002400120000000000000001200090004800000000000000000000000000000000000002600000000000000026000000000000000118008c0046000000000000000980000000000000004600230011800000000000000118008c0046000000000000000218010c0086000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005800000000000000000001200090004800240000000000000000000000000000480024001200090000000000000000000000000000000000000000000000000000000000000000000000004c0000000000000000000118008c00460023000000000000000000000000000046002300118008c000000000000000000000000000086004300218010c008600430000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002400120009000480024000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002300118008c00460023000000000000000000000000000000000000000000000218010c0086004300218010c0086004300218010c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010c0086004300218010c0086004300218010c0086004300218010c008600430000000000000000000000000000000000000000000000000000000000000000000000000000000000000 595),
  (Census.get 0x20a72a21ca9832831aa0ca9c21ab182aca0a68c62a32869ca0c298b1a22c2a872a21c6a832a60829ce8873a60ce0c6b833a7086bc60af3829a318e8ce1a73830a63c688f0ae1ce8871ae0ce9820a74a21d29834831b20d29c21b3182cd20a68c64a34869d20c29931a24c2c874a21c6c834a60829d68875a60d60c6d835a7086dc60b75829a31968d61a75830a65c68970b61d68871b60d69820a76a21da9836831ba0da9c21bb182eda0a68c66a36869da0c299b1a26c2e876a21c6e836a6082ace88b3aa0ce0cab833ab08abca0af382aa328e8ce2ab3830aa3ca88f0ae2ce88b2ae0cea820ab4a22d2a834832b20d2ac22b3282cd20aa8ca4a348aad20c2a932a24c2c8b4a22cac834aa082ad688b5aa0d60cad835ab08adca0b7582aa32968d62ab5830aa5ca8970b62d688b2b60d6a820ab6a22daa836832ba0daac22bb282eda0aa8ca6a368aada0c2a9b2a26c2e8b6a22cae836aa082bd288f4ae0d20cec834af08ecce0b3482ba33928d23af4830ae4ce8930b23d288f3b20d2b820af5a23d6b835833b60d6bc23b7382dd60ae8ce5a358ebd60c2b973a25c2d8f5a23ced835ae082bda88f6ae0da0cee836af08eece0bb682ba339a8da3af6830ae6ce89b0ba3da88f3ba0dab820b35a24d6c835834b60d6cc24b7482dd60b28d25a3592cd60c2c974a25c2d935a24d2d835b2082cda8936b20da0d2e836b3092ed20bb682ca349a8da4b36830b26d289b0ba4da8934ba0dac820b76a25dad836835ba0dadc25bb582eda0b68d66a3696dda0c2d9b5a26c2e976a25d6e836b6086ace98b3aa1ce1cab873ab18abca1af386aa728e9ce2ab3871aa3ca98f1ae2ce98b2ae1cea861ab4a62d2a874872b21d2ac62b3286cd21aa9ca4a748aad21c6a932a64c6c8b4a62cac874aa186ad698b5aa1d61cad875ab18adca1b7586aa72969d62ab5871aa5ca9971b62d698b2b61d6a861ab6a62daa876872ba1daac62bb286eda1aa9ca6a768aada1c6a9b2a66c6e8b6a62cae876aa186bd298f4ae1d21cec874af18ecce1b3486ba73929d23af4871ae4ce9931b23d298f3b21d2b861af5a63d6b875873b61d6bc63b7386dd61ae9ce5a758ebd61c6b973a65c6d8f5a63ced875ae186bda98f6ae1da1cee876af18eece1bb686ba739a9da3af6871ae6ce99b1ba3da98f3ba1dab861b35a64d6c875874b61d6cc64b7486dd61b29d25a7592cd61c6c974a65c6d935a64d2d875b2186cda9936b21da1d2e876b3192ed21bb686ca749a9da4b36871b26d299b1ba4da9934ba1dac861b76a65dad876875ba1dadc65bb586eda1b69d66a7696dda1c6d9b5a66c6e976a65d6e876b618abd2a8f4ae2d22cec8b4af28ecce2b348abab392ad23af48b2ae4cea932b23d2a8f3b22d2b8a2af5aa3d6b8b58b3b62d6bca3b738add62aeace5ab58ebd62cab973aa5cad8f5aa3ced8b5ae28abdaa8f6ae2da2cee8b6af28eece2bb68abab39aada3af68b2ae6cea9b2ba3daa8f3ba2dab8a2b35aa4d6c8b58b4b62d6cca4b748add62b2ad25ab592cd62cac974aa5cad935aa4d2d8b5b228acdaa936b22da2d2e8b6b3292ed22bb68acab49aada4b368b2b26d2a9b2ba4daa934ba2dac8a2b76aa5dad8b68b5ba2dadca5bb58aeda2b6ad66ab696dda2cad9b5aa6cae976aa5d6e8b6b628ecd6b935b23d63d2d8f5b3392dd23b758ecaf496bd64b358f3b25d2b973b64d6b934b63d6c8e3b36ae4dac8f68f4ba3dacce4bb48eeda3b2bd26af692cda3cec9b4ae6cee936ae4d2e8f6b238eddab976b63da3d6e8f6b7396ed63bb68edaf59abda5b768f3b66d6b9b3ba5dab975ba3dad8e4b76b25dad936935ba4dadd25bb592eda4b6cd66b3696dda4d2d9b5b26d2e976b25d6e936b64 18),
  (Census.get 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000600000000000000000000000000000000000000000000a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000060000000000000000000000000000000000000000062800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000003000000000000000000000000000000000000000000306000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012000000000000c00000000000000000000000000000000000000000050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000090000000000018000000000000000000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000001800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000c0006000000000000c0000000000000000000000000014000a0000000000014000000000000000000000000000000000000000000000000000000000000000000000000000010000000000c0006000000000000c000000000000000000000000c5006280000000000c50000000000000000000000001f8000000000000000000000000000000000000000000000000001000000000600030000000000006000000000000000000000000060c0306000000000060c000000000000000000000003f0000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000014000a000000000001400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012000000018000c00000000000180000000000000000000000000a0005000000000000a000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000090000000300018000000000003000000000000000000000000000600030000000000006000000000000000000000000000000000000000000000000000000000000000000000000000000100000000030001800000000000300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000018000c0006000000018000c0000000300000000000000280014000a0000000280014000000050000000000000000000000000000000000000000000000000000000000000000000010000018000c0006000000018000c000000030000000000018a00c5006280000018a00c5000000314000000000003f001f80000007e00000000000fc00000000000000000000000000000100000c0006000300000000c0006000000018000000000000c18060c0306000000c18060c00000183000000000007e003f0000000fc00000000001f8000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000280014000a000000028001400000005000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012000300018000c00000003000180000000600000000000014000a0005000000014000a00000002800000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009000600030001800000006000300000000c00000000000000c0006000300000000c0006000000018000000000000000000000000000000000000000000000000000000000000000000000100000600030001800000006000300000000c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400020001000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000400020000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000810040802040012000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010200810040800100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000420021001080001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008400420021000090000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200010000800001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080004000200000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000080004000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020001000080000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000250800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040002000000001000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800040000000010000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000081004080000001200000000000000000000000000000000000001240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001020081000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000042002100000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000840042000000009000000000000000000000000000000000000040c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200010000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080004000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000080000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020001000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000c00000000000000000000000004a10250800000000078000000000000000000000000050000000000000000000000000000000000000000000000000000000000000000000010000000000c000000000000000000000001000080000000000000500000000000000000000000314000000000000000000000000000000000000000000000000000000000000000000001000000000600000000000000000000000001000080000000000000c0000000000000000000000183000000000000000000000000000000000000000000000000000000040000000000001000000000000000000000000000000000008000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000010000000000000000000000000000000000200010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000014000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000081000000000001200000001800000000000000000000000024801240000000000600000000000000000000000002800000000000000000000000000000000000000000000000000000001020000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000042000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000840000000000009000000030000000000000000000000000818040c0000000000c0000000000000000000000000018000000000000000000000000000000000000000000000000000000000000000000000100000000030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000018000c00000003000000000000094204a10250800000f000780000001e0000000000000a00050000000140000000000000000000000000000000000000000000000000000000000010000018000c00000003000000000002000100008000000000a000500000001400000000006280314000000c5000000000000fc0000000000000000000000000000000000000000000000100000c000600000001800000000000020001000080000000018000c000000030000000000306018300000060c00000000001f80000000000000000000000000000000000000000000000100000000000000000000000000000010000800040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000400020001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000028001400000005000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000120003000180000000600000000000049002480124000000c00060000000180000000000005000280000000a0000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000090006000300000000c0000000000010300818040c0000018000c00000003000000000000003000180000000600000000000000000000000000000000000000000000000000000000000001000006000300000000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000029800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200010000000000002000100001000000000000000000000000001e00c0060003000000000000000000000000000000000000000000000000000000000000000000000000000000000000400020000000000004000200001000000000000000000000000030140180c0006000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004080204000000000040802040012000000000000000000000000005006000300018000000000000000000000000000000000000000000000000000000000000000000000000000000000081004080000000000810040800100000000000000000000000000000005006000300000000000000000000000000000000000000000000000000000000000000000000000000000000002100108000000000021001080001000000000000000000000000000000600c00060000000000000000000000000000000000000000000000000000000000000000000000000000000000042002100000000000420021000090000000000000000000000000180300018000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100008000000000001000080000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040002000000000000400020000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800040000000000008000400001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000800000000000100008000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000050330180000000025080000000000000000000000942000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000800000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000800000000000000000000000020000000000000000000000000000000000000000000000000000000020000000000000000200000000100000000000000000000003c000600c0060000040000000000000000000000001000000000000000000000000000000000000000000000000000000000400000000000000004000000001000000000000000000000602800140180c00001000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040800000000000000408000000120000000000000000000000a00c0006000300012400000000000000000000000490000000000000000000000000000000000000000000000000000000081000000000000000810000000100000000000000000000000000000005006000000000000000000000000000000000000000000000000000000000000000000000000000000000000002100000000000000021000000001000000000000000000000000000000600c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000004200000000000000042000000009000000000000000000000300600030001800040c00000000000000000000001030000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000001000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000400000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000008000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000100000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100001800000000000000a066003301800004a10250800000f0000000000012840942000003c000000000000140000000000000000000000000000000000000000000000000000000000010000018000000000000000000000000000100008000000000a000000000040002000000000280000000000c5000000000000000000000000000000000000000000000000000000000000100000c0000000000000000000000000000010000800000000180000000000400020000000006000000000060c00000000000000000000000000000000000000000000000000000000000100000000000000000078000c000600c000080004000000000000000000002000100000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000c050002800140180020001000000000000000000000800040000000000000000000000000000000000000000000000000000000000000000000000000000000000010000028000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000120003000000000000014018000c00060002480124000000c00000000000092004900000030000000000000a00000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000006000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000900060000000000000600c000600030000818040c00000180000000000020601030000006000000000000006000000000000000000000000000000000000000000000000000000000000010000060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000a6000000000014c0000000000000000000000053000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000800000000000100001000000000000003f007803001800000f0060030000000000000000003c01800c0000000000000000000000000000000000000000000000000100000000000000001000000000000200001000000000000007e0c05006030000180a00c060000000000000000060280301800000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010200000000000000102000000000020400120000000000000000014018000c000028030001800000000000000000a00c00060000000000000000000000000000000000000000000000002040000000000000020400000000004080010000000000000000000000140180000000028030000000000000000000000a00c000000000000000000000000000000000000000000000000840000000000000008400000000001080001000000000000000000000180300000000030060000000000000000000000c018000000000000000000000000000000000000000000000000108000000000000001080000000000210000900000000000000000600c000600000c018000c00000000000000000300600030000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000004000000000000800001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000001000000000000200000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000020000000000004000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000400000000000080000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000140cc06000000281980c0000250800000000000a0660300000942000000000128400000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000800000000000000000000000020000000000004000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000800000000000000000000000020000000000004000000000000000000000000000000000000000000000000000000000000000000000100000000007e00f000180300001e00030060000400000000000078000c01800010000000000002000000000000000000000000000000000000000000000000000000000000000000000010000000000fc180a0005006003014000a00c001000000000000c050002803000400000000000080000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001200000000000002803000180000500600030001240000000000014018000c00049000000000009200000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000140000000000028000000000000000000000000a000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000180000000000030000000000000000000000000c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000090000000000000c018000c000018030001800040c00000000000600c00060001030000000000206000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000014c0000000000298000000a6000000000000000a60000002980000000000530000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000fc007e00f00600000fc01e00c000078030000000003f00780300001e00c000000003c01800000000000000000000000000000000000000000000000000000000000000000000001000001f800fc180a00c0001f8301401800c05006000000007e0c05006003014018000000602803000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000120000000000000280300000000050060000140180000000000001401800005006000000000a00c00000000000000000000000000000000000000000000000000000000000000000000001000000000000000000280000000000050000000140000000000000001400000005000000000000a000000000000000000000000000000000000000000000000000000000000000000000100000000000000000300000000000060000000180000000000000001800000006000000000000c000000000000000000000000000000000000000000000000000000000000000000000090000000000000c01800000000180300000600c0000000000000600c0000180300000000030060000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000100008000080004000200000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000200010000000080404020201001000080004000000000000000012000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080004000200000000100008000400000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800040002000000004000200010000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000800040000000410020801040010000800040000000000000000090000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000100008000200010000800000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008400420021000000100008000400004100208010400c00060003000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200010000800000000080004000200082004100208018000c00060000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002100108008400000000200010000808000400020000300018000c00000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080004000200000000004000200010014000a000500060003000180000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004080204010200000004000200010020001000080000c00060003000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000081004080204000002000100008000050002800140018000c00060000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000100002080804040200200010000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000200000000000080404020041010080804004000200000000000012000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080004000000000000100008000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800040000000000004000200000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000800000000000410020800140082004100040002000000000000090000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000100002801040082000800040000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008400420000000000100008000004004000200010400820060000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200010000000000000080004000080080004000208010400c00000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002100108000000000000200010000000000000020001000018000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080004000000000000004000200040010000800050002800300000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000408020400000000000400020000000000000008000400006000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008100408000000000200010000010004000200014000a000c0000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000c00000000000000000000000000140000000000000000000000000000000000000000000000000000000000000000000000000000060010000000040000000000000000000010000000000c000000000000000000000000c5000000000000000000000000000000000000000000000000000000000000000000000000000000c0020000000080000000000000000000010000000006000000000000000000000000060c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000030020808040082020100100000000000010000000001400000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000804000600410100801040402002000000000000120000000180000000000000000000000000a0000000000000000000000000000000000000000000000000000000080000000000000000100000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000004000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000410000c0014008200050020800200000000000009000000030000000000000000000000000006000000000000000000000000000000000000000000000000000000000000000000000000200001800280104000a004100040000000000000100000000030000000000000000000000000000000000000000000000000000000000000000000000000000000008400000000000000100000000004004000010010000820000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000080000000080080000200200010400000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002100000000000000000200000000000000000000001000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000004000000040010000100040002800000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000408000000000000000400000000000000000000000400000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008100000000000000200000000010004000040010000a00000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000018000c00000003000000000000002800140000000500000000000000000000000000000000000000000000000000000000000000000c00060010000180040002000000000000000010000018000c000000030000000000018a00c5000000314000000000003f00000000000000000000000000000000000000000000000000018000c00200003000800040000000000000000100000c0006000000018000000000000c18060c00000183000000000007e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006000300208000c008200410000000000000001000002800140000000500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c000600410001801040082000000000000000120003000180000000600000000000014000a0000000280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018000c00140003000500028000000000000000090006000300000000c00000000000000c0006000000018000000000000000000000000000000000000000000000000000000000000000030001800280006000a0005000000000000000001000006000300000000c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000001000080000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000020001000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000010000800000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000004000200000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200010000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000200001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020001000010000800000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000200010000000000004020201000000804040200200010000000000000000408020400120000000000000000000000000000000000000000000000000000000000000000000000000000004000200000000000080404020000001000080000000000000000000000008100408001000000000000000000000000000000000000000000000000000000000000000000000000000000040002000000000001040082000000040002000000000000000000000000210010800010000000000000000000000000000000000000000000000000000000000000000000000000000000800040000000000020801040000004100208002000100000000000000004200210000900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020001000040002000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000420021000000000004000200000001000080000820041003000000000000100008000010000000000000000000000000000000000000000000000000000000000000000000000000000010000800000000000000000000000000800040010400820060000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000108008400000000001000080000000002000101000080000c00000000000040002000001000000000000000000000000000000000000000000000000000000000000000000000000000004000200000000000000000000000000040002002800140018000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000020401020000000000200010000000004000200400020000300000000000000800040000100000000000000000000000000000000000000000000000000000000000000000000000000000408020400000000004000200000002000100000a00050006000000000000010000800001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000250800000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000100000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000001000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000010000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000100000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000041010080080000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000402000000000080400820201001000000000000000040800000012000000000000000000001240000000000000000000000000000000000000000000000000000000400000000000000008040000000000100000000000000000000000000000810000000100000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000104000000000004000000000000000000000000000021000000001000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000002080000000000410002801040010000000000000000420000000090000000000000000000040c000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000500208002000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000420000000000000004000000000001000000800800041000000000000000100000000010000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000800010010000820000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000108000000000000001000000000000002000000000080000000000000000040000000001000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000040008002000140000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000020400000000000000200000000000004000000000020000000000000000000800000000100000000000000000000000000000000000000000000000000000000000000000000000000000408000000000000004000000000002000002000800050000000000000000010000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000180000000000004a10250800000f0000000000000500000000000000000000000000000000000000000000000000000000000000000c002000100000000000000000000000000000100000180000000000100008000000000a0000000000314000000000000000000000000000000000000000000000000000000000000000018004000200000000000000000000000000000100000c000000000000100008000000001800000000018300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000008000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000200010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000060041002080000000000000000000000000001000002800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c0082004100000000000000000000000000001200030000000000002480124000000c000000000000280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018002800140000000000000000000000000000090006000000000000818040c0000018000000000000018000000000000000000000000000000000000000000000000000000000000000030005000280000000000000000000000000000010000060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000400000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100008000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080004000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020001000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000014c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000010000100000000000000f00600300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000200001000000000000180a00c0600000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000020000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000008000000000000000100800000000020100000080400400000000000000010200000000002040012000000000000028030001800000000000000000000000000000000000000000000000100000000000000002010000000000402000000100000000000000000000204000000000040800100000000000000000028030000000000000000000000000000000000000000000000001000000000000000041000000000008200000004000000000000000000008400000000001080001000000000000000003006000000000000000000000000000000000000000000000000020000000000000000820000000000104000000410004000000000000000108000000000021000090000000000000c018000c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200008000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000001080000000000000010000000000002000000010000104000000000000000400000000000080000100000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000008002080000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000420000000000000004000000000000800000000020200000000000000000100000000000020000010000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000400500000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000081000000000000000800000000000100000000040080000000000000000002000000000000400001000000000000000000000000000000000000000000000000000000000000000000001020000000000000010000000000002000000020000140000000000000000040000000000008000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000281980c000025080000000004a100000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000100000000000000000000008000000000001000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000001000000000000000000000008000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000001e000300600004000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000003014000a00c0010000000000002000000000000000000000000000000000000000000000000000000000000000000000000000820000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010400000000000000000000000000000000000012000000000500600030001240000000000248000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000028000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050000000000000000000000000000000000000090000000018030001800040c00000000008180000000000000000000000000000000000000000000000000000000000000000000000000a0000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000298000000a6000000000014c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000fc01e00c00007803000000000f006000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000001f8301401800c05006000000180a00c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000120000000005006000014018000000002803000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000005000000014000000000002800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000600000001800000000000300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000900000000180300000600c000000000c01800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000800040000400020000000000000000000000000000200010000100008000000010000000000000000000000000000000000000000000000000000000000000000000000080004000000020101008008000400000000000000020001000000008040402002000100000000120000000000000000000000000000000000000000000000000000000000000000000001000080000000040002000000000000000000000000400020000000010000800000000000000001000000000000000000000000000000000000000000000000000000000000000000000010000800000001000080000000000000000000000004000200000000400020000000000000000010000000000000000000000000000000000000000000000000000000000000000000000200010000000104008200080004000000000000000080004000000041002080020001000000000900000000000000000000000000000000000000000000000000000000000000000000000000000000000800040001000080000000000000000000000000000200010000400020000000001000000000000000000000000000000000000000000000000000018000c000000000001080084000000400020000208010400c000000000004200210000001000080000820041003000001000000000000000000000000000000000000000000000000000030001800000000000400020000000002000100041002080180000000000100008000000000800040010400820060000010000000000000000000000000000000000000000000000000000600030000000000004200210000000008000404000200003000000000001080084000000002000101000080000c0000010000000000000000000000000000000000000000000000000000c00060000000000010000800000000010000800a00050006000000000004000200000000004000200280014001800000100000000000000000000000000000000000000000000000000018000c000000000000810040800000010000801000080000c00000000000204010200000004000200400020000300000010000000000000000000000000000000000000000000000000003000180000000000010200810000008000400002800140018000000000004080204000002000100000a0005000600000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000200000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000004000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000800010404020020000000000000000000000000000200004101008008000000010000000000000000000000000000000000000000000000000000000000000000000000080000000000020100208080400400000000000000020000000000008040082020100100000000120000000000000000000000000000000000000000000000000000000000000000000001000000000000040000000000000000000000000000400000000000010000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000010000000000001000000000000000000000000000004000000000000400000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000200000000000104000a004100040000000000000000800000000000410002801040010000000009000000000000000000000000000000000000000000000000000000000000000000000000000000000008000140082000800000000000000000000000000002000050020800200000000010000000000000000000000000000000000000000000000000000180000000000000001080000000000400000200200010400000000000000420000000000100000080080004100000000100000000000000000000000000000000000000000000000000003000000000000000040000000000000200004004000208000000000000010000000000000080001001000082000000001000000000000000000000000000000000000000000000000000060000000000000000420000000000000800000000020000000000000000108000000000000200000000008000000000010000000000000000000000000000000000000000000000000000c00000000000000010000000000000010002000800050000000000000004000000000000004000800200014000000000100000000000000000000000000000000000000000000000000018000000000000000081000000000001000000000008000000000000000020400000000000400000000002000000000001000000000000000000000000000000000000000000000000000300000000000000001020000000000800000800200014000000000000000408000000000200000200080005000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100001800000000000001400000000000000000000000000000000000000000000000000000000000000003000800040000000000000000000000000000000000c00200010000000000001000001800000000000c500000000000000000000000000000000000000000000000000000000000000000600100008000000000000000000000000000000000180040002000000000000100000c00000000000060c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000180104008200000000000000000000000000000000060041002080000000000100000280000000000000000000000000000000000000000000000000000000000000000000000000000003002080104000000000000000000000000000000000c00820041000000000001200030000000000000a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000006000a000500000000000000000000000000000000018002800140000000000009000600000000000000600000000000000000000000000000000000000000000000000000000000000000c0014000a0000000000000000000000000000000003000500028000000000000100000600000000000000000000000000000000000000000000000000000000000000000000000000000000002000100000000000000000000000000000000000000800040000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040002000000000000000000000000000000000000010000800000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000020001000000000000000000000000000000000000008000400000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000400000000000000000000000000000000000002000100000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000010000000000000000000000000000000000000000000000000000000000000000000000000000000000008000080000000000000000000000000000000000002000020000000000000000100000000000000000000000000000000000000000000000000000000000000200000000000080400000201001000000000000000080000000000020100000080400400000000000204001200000000000000000000000000000000000000000000000000000000000004000000000001008000000400000000000000000001000000000000402000000100000000000000004080010000000000000000000000000000000000000000000000000000000000000040000000000020800000010000000000000000000010000000000008200000004000000000000000108000100000000000000000000000000000000000000000000000000000000000000800000000000410000001040010000000000000000200000000000104000000410004000000000002100009000000000000000000000000000000000000000000000000000000000000000000000000000000000008000200000000000000000000000000000000000002000080000000000000000010000000000000000000000000000000000000000000060000000000000000420000000000080000000400004100000000000000108000000000020000000100001040000000000080000100000000000000000000000000000000000000000000c000000000000000100000000000000000000002000820000000000000040000000000000000000000800208000000000000000010000000000000000000000000000000000000000000180000000000000001080000000000200000000008080000000000000000420000000000080000000002020000000000000200000100000000000000000000000000000000000000000003000000000000000040000000000000000000000100140000000000000010000000000000000000000040050000000000000000001000000000000000000000000000000000000000000060000000000000000204000000000040000000010020000000000000000081000000000010000000004008000000000000004000010000000000000000000000000000000000000000000c00000000000000004080000000000800000008000050000000000000001020000000000200000002000014000000000000080000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000128400000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000040000000000000000000010000000004000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000800000000000000000000100000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000008000000000000000000000000000000000000000000000000000000000000000000000000002080000000000000000000000000000000000000000820000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000041000000000000000000000000000000000000000010400000000000000000001200000000920000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000140000000000000000000000000000000000000000050000000000000000000009000000020600000000000000000000000000000000000000000000000000000000000000000000000002800000000000000000000000000000000000000000a000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000010000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000200000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000100000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000040000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000053000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000003c01800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000602803000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001200000a00c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000090000300600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000040000400000000000000000000000000000000000010000100000000000000000000400004000100000000000000000000000000000000000000000000000000000000000000200000001008008000000000000000000000000000080000000402002000000000002000000010080080001200000000000000000000000000000000000000000000000000000000000004000000002000000000000000000000000000000001000000000800000000000000040000000020000000010000000000000000000000000000000000000000000000000000000000000040000000080000000000000000000000000000000010000000020000000000000000400000000800000000100000000000000000000000000000000000000000000000000000000000000800000008200080000000000000000000000000000200000002080020000000000008000000082000800009000000000000000000000000000000000000000000000000000000000000000000000040001000000000000000000000000000000000000010000400000000000000000000400010000010000000000000000000000000000000300000000000000003000000000000420000002000020800000000000000c000000000001080000008000082000000000042000000200002080001000000000000000000000000000000060000000000000000600000000000100000000010004100000000000000180000000000040000000004001040000000001000000000100041000010000000000000000000000000000000c0000000000000000c000000000001080000000040400000000000000003000000000000420000000010100000000000010800000000404000000100000000000000000000000000000018000000000000000180000000000040000000000800a0000000000000006000000000001000000000020028000000000040000000000800a000001000000000000000000000000000000300000000000000003000000000000204000000080100000000000000000c000000000000810000000200400000000000020400000008010000000100000000000000000000000000000060000000000000000600000000000040800000400002800000000000000180000000000010200000100000a0000000000040800000400002800000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000200000000000000000000000008000000010000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000004000000000000000000000000100000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000010400000000000000000000000000000000000000004100000000000000000000000104000000100000000000000000000000000000000000000000000000000000000000000000000000208000000000000000000000000000000000000000082000000000000000000000002080000001200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000a0000000000000000000000000000000000000000028000000000000000000000000a0000000090000000000000000000000000000000000000000000000000000000000000000000000140000000000000000000000000000000000000000050000000000000000000000001400000000100000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000080000000000000000000000002000000001000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000001000000000000000000000000040000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000800000000000000000000000020000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000200000000000000000000000008000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 595),
  (Census.get 0x25394e5394e5394e4994e539325394e5394e5394e5394e5394e5394e538e25394e3b94e5394e5394e5394e5394e5394e5394e2794e538aa5394e5394e5394e5394e5394e5394e5385a5394e1994e5394e5394e5394e5394e5394e5394e0594e538225394e5394e5394e5394e5394e5394e537d25394df794e5394e5394e5394e5394e5394e5394de394e5379a5394e5394e5394e5394e5394e5394e5374a5394dd594e5394e5394e5394e5394e5394e5394dc194e537125394e5394e5394e5394e5394e5394e536c25394db394e5394e5394e5394e5394e5394e5394d9f94e5368a5394e5394e5394e5394e5394e5394e5363a5394d9194e5394e5394e5394e5394e5394e5394d7d94e536025394e5394e5394e5394e5394e5394e535b25394d6f94e5394e5394e5394e5394e5394e5394d5b94e5357a5394e5394e5394e5394e5394e5394e5352a5394d4d94e5394e5394e5394e5394e5394e5394d3994e534f25394e5394e5394e5394e5394e5394e534a25394d2b94e5394e5394e5394e5394e5394e5394d1794e5346a5394e5394e5394e5394e5394e5394e5341a5394d0994e5394e5394e5394e5394e5394e5394cf594e533e25394e5394e5394e5394e5394e5394e533925394ce794e5394e5394e5394e5394e5394e5394cd394e5335a5394e5394e5394e5394e5394e5394e5330a5394cc594e5394e5394e5394e5394e5394e5394cb194e532d25394e5394e5394e5394e5394e5394e532825394ca394e5394e5394e5394e5394e5394e5394c8f94e5324a5394e5394e5394e5394e5394e5394e531fa5394c8194e5394e5394e5394e5394e5394e5394c6d94e531c25394e5394e5394e5394e5394e5394e531725394c5f94e5394e5394e5394e5394e5394e5394c4b94e5313a5394e5394e5394e5394e5394e5394e530ea5394c3d94e5394e5394e5394e5394e5394e5394c2994e530b25394e5394e5394e5394e5394e5394e530625394c1b94e5394e5394e5394e5394e5394e5394c0794e5302a5394e5394e5394e53 10)⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 20000000 in
theorem F3_rankTest : F3.rankTest = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 20000000 in
theorem F3_cols : F3.cols = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 20000000 in
theorem F3_masks : F3.masks = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 20000000 in
theorem F3_rows : F3.rows = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 20000000 in
theorem F3_pairs : F3.pairs = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 20000000 in
theorem F3_ok : F3.Valid := ⟨by decide,by decide,F3_rankTest,F3_rows,F3_cols,F3_masks⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 20000000 in
def F0 : Table := ⟨3,0,6,
  (Census.get 0x89000a800124004880140802404 20),
  (Census.get 0x89000a8001240048801408024040008d000ac001a40048c0140c0340400091000b00022400490014100440400095000b4002a400494014140540400099000b8003240049801418064040010d0012c001a80050c0240c034080011100130002280051002410044080011500134002a800514024140540800119001380032800518024180640800191001b00022c00590034100440c00195001b4002ac00594034140540c00199001b80032c00598034180640c0021500234002b000614044140541000219002380033000618044180641000299002b8003340069805418064140110d0112c011a80150c0248c034880111101130012280151002490044880111501134012a801514024940548801119011380132801518024980648801191011b00122c01590034900448c01195011b4012ac01594034940548c01199011b80132c01598034980648c0121501234012b001614044940549001219012380133001618044980649001299012b80133401698054980649402191021b00222c02590035100450c02195021b4022ac02594035140550c02199021b80232c02598035180650c0221502234022b002614045140551002219022380233002618045180651002299022b8023340269805518065140321503234032b003614045940559003219032380333003618045980659003299032b80333403698055980659404299042b804334046980561806614 20),
  (Census.get 0xfffffffbfffffbfffeffefbfffffbfffeffefbfffeffefbffbefbffffffefffffeffffbffbefffffeffffbffbeffffbffbeffefbe000000040000040001001040000040001001040001001040041040000000000000000000000000000000000000000000000000000fffffefbfffefbffbefbef3fffefbffbefbef3ffbefbef3efbcf3fffffbeffffbeffefbefbcffffbeffefbefbcffefbefbcfbef3c000001a00001a00068068a80001a00068068a80068068a81a2aa80000000000000000000000000000000000000000000000000000ffffbefbffbefbefbef3cf3ffbefbefbef3cf3efbef3cf3cf3c03fffefbeffefbefbefbcf3cffefbefbefbcf3cfbefbcf3cf3cf00000068a00068a01a28aaae00068a01a28aaae01a28aaae2aab8100000000000000000000000000000000000000000000000000038ffefbefbefbefbcf3cf3cf3efbefbcf3cf3cf3cf3cf3cf0000003ffbefbefbefbef3cf3cf3cfbefbef3cf3cf3cf3cf3cf3c000000001a28a01a28a2aaaae38e01a28a2aaaae38e2aaaae38e04104000000000000000000000000000000000000000000000000e38e07fbefbefbcf3cf3cf3cf3cf3cf3cf3cf3cf3cf0000000000000003efbefbef3cf3cf3cf3cf3cf3cf3cf3cf3cf3c000000000000000068a28a2aaaaab8e38e38e2aaaaab8e38e38e04104104100000000000000000000000000000000000000000000e38e38e381c71c7f3cf3cf3cf3cf3cf3cf3cf0000000000000000000000000000003cf3cf3cf3cf3cf3cf3cf3c000000000000000000000000000000aaaaaaab8e38e38e38e38e04104104104104100000000000000000000000000000000000000e38e38e38e38e381c71c71c71c71c7000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000104104104104104104104100000000000000000000000000000038e38e38e38e38e38e38e381c71c71c71c71c71c71c71c71c71c7ffffffdbffffdbfff6ff6dbffffdbfff6ff6dbfff6ff6dbfdb6dbffffff6fffff6fffdbfdb6fffff6fffdbfdb6fffdbfdb6ff6db61c71c73871c73871ce1ce3871c73871ce1ce3871ce1ce38738e380000000000000000000000000000000000000000000000000000fffff6dbfff6dbfdb6db603fff6dbfdb6db603fdb6db6036d8003ffffdb6fffdb6ff6db6d80fffdb6ff6db6d80ff6db6d80db60001c71ce9871ce9873a63a64071ce9873a63a64073a63a640e990400000000000000000000024000000000000024000000024000924fffdb6dbfdb6db6db600003fdb6db6db6000036db600000000003fff6db6ff6db6db6d80000ff6db6db6d80000db6d800000000001c73a69873a698e9a64100073a698e9a641000e9a6410010400000000000000000000024918000000000024918000024918924603ff6db6db6db6d80000000036db6d8000000000000000000000003fdb6db6db6db6000000000db6db60000000000000000000000001ce9a698e9a699041000000e9a69904100000104100000000000000000000000009249186180000009249186189249186180c30c0db6db6d80000000000000000000000000000000000000000000036db6db60000000000000000000000000000000000000000000003a69a69904104000000000104104000000000000000000000000000000009249246186186189249246186186180c30c30c30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004104104000000000000000000000000000000000000000000000249249246186186186186180c30c30c30c30c30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030c30c30c30c30c30c30c3000000000000000000000000000000ffffff03ffff03ffc0fc003ffff03ffc0fc003ffc0fc003f00003fffffc0ffffc0fff03f000ffffc0fff03f000fff03f000fc00007df7df81f7df81f7e07e081f7df81f7e07e081f7e07e081f820800000016000016000580596000016000580596000580596016596ffffc003ffc003f00000003ffc003f00000003f00000000000003ffff000fff000fc0000000fff000fc0000000fc00000000000007df7e001f7e001f80080001f7e001f80080001f8008000200000000005a00005a00168168090005a00168168090168168095a0249fff00003f00000000000003f00000000000000000000000000003ffc0000fc0000000000000fc00000000000000000000000000007df80001f80002000000001f8000200000000200000000000000000168200168205a08092400168205a08092405a0809240249000fc000000000000000000000000000000000000000000000000003f0000000000000000000000000000000000000000000000000007e00000200000000000000200000000000000000000000000000005a08205a08202492400005a0820249240000249240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000016820820249249000000000249249000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009249249000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 210),
  (Census.get 0x3f00000000000000000000000000000000000000000000000000003f00000000000000000000000000000000000000000000000000003f000fc0000000000000fc000000000000000000000000000000003f03ffc003f00000003ffc003f00000003f00000000000000000003fffffc0fff03f000ffffc0fff03f000fff03f000fc0000000ffffff000000000000000000000000000000000000000000000000fff03f000000000000fc0000000000000000000000000000000000fc003f03f00000003ffc003f00000003f00000000000000000000000003ffff03f000ffffc0fff03f000fff03f000fc000000003ffc003ffff00000003fffffc000000000000000000000000000003f00003f03f000000fffffffc0000000fc000000000000000000000000000003ffc003ffffffffc0fc003ffc0fc003f00000000003f00003f000fff000ffffffffffc0000ffffc000000000000000000000000000003f03fffffffffffc003fffffc003f00000000000000000000000003ffffffffffffffc0fffffffc0fff000000ffffc0fffffffffffffff000000000000000000000000000000000fff000ffffffffffff03f000000000000000000000000000000000fc0000ffffffffffc003f03f00000003f000000000000000000000000000fffffffff00003ffff03f000fff03f000fc000000003ffc003ffc0fffffffc003ffff00000000000000000000000000003f00003f000ffffff00003f03f000000fc0000000000000000000000000000000ffffc000000003ffc003ffc0fc003f00000000003f00003f000fc0fff00003f000fff000ffffc0000000000000000000000000000000fc000000000003f03fffffc003f00000000000000000000000000000000000000003ffffffffc0fff00000003ffc003ffc0fffffffc003ffc0fffffffff00000000000000000003f00003f000ffffff00003f000ffffff03f000000000000000000000000000000ffffc0000000000ffffc003ffc003f00000000003f00003f000fc0fff00003f000fc0fff000fff000000000000000000000000000000fc0000000000000fc000003f03f00000000000000000000000000000000000000000000000003ffff000000000fc0000fc003f03ffc0000fc003f03ffc003f03ffff00000000000000000000000003f00000000000003f00000003f03f00000000000000000000000000000000000000000000000000003f00000000000000000000000000000000000000000000000000003f 210),
  (Census.get 0x40000040001001040000040001001040001001040041040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000001000040040080001000040040080040040081002080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000040001000082000040001000082001000082002080100000000000000000000000000000000000000000000000000038000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000001000002082000001000002082000002082000004104000000000000000000000000000000000000000000000000e38e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000002082080000000002082080000000004104104100000000000000000000000000000000000000000000e38e38e38000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000082082080000000000000004104104104104100000000000000000000000000000000000000e38e38e38e38e38000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000104104104104104104104100000000000000000000000000000038e38e38e38e38e38e38e380000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000002000080082000002000080082000080082002082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000080002002004000080002002004002002004080104000000000000000000000240000000000000240000000240009240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000002000080004100002000080004100080004100104000000000000000000000249000000000000249000000249009240030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000080000104100000080000104100000104100000000000000000000000009249000000000009249000009249000000c30c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000104104000000000104104000000000000000000000000000000009249240000000009249240000000000c30c30c30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004104104000000000000000000000000000000000000000000000249249240000000000000000c30c30c30c30c30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030c30c30c30c30c30c30c3000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000800020020800000800020020800020020800820800000016000016000580596000016000580596000580596016596000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000020000800800000020000800800000800800020000000000580000580016016009000580016016009016016009580249000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000800020000000000800020000000020000000000000000016000016000580009240016000580009240580009240249000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000020000000000000020000000000000000000000000000000580000580000249240000580000249240000249240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000016000000249249000000000249249000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009249249000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 210),
  (Census.get 0x821aa0a6282a868862a608aa821821ae0a6382b868863a608eb821821b20a6482c868864a6092c821821b60a6582d868865a6096d821821ba0a6682e868866a609ae821822ae0aa382b8a88a3aa08eb822822b20aa482c8a88a4aa092c822822b60aa582d8a88a5aa096d822822ba0aa682e8a88a6aa09ae822823b20ae482c8e88e4ae092c823823b60ae582d8e88e5ae096d823823ba0ae682e8e88e6ae09ae823824b60b2582d928925b2096d824824ba0b2682e928926b209ae824825ba0b6682e968966b609ae825862ae1aa386b8a98a3aa18eb862862b21aa486c8a98a4aa192c862862b61aa586d8a98a5aa196d862862ba1aa686e8a98a6aa19ae862863b21ae486c8e98e4ae192c863863b61ae586d8e98e5ae196d863863ba1ae686e8e98e6ae19ae863864b61b2586d929925b2196d864864ba1b2686e929926b219ae864865ba1b6686e969966b619ae8658a3b22ae48ac8ea8e4ae292c8a38a3b62ae58ad8ea8e5ae296d8a38a3ba2ae68ae8ea8e6ae29ae8a38a4b62b258ad92a925b2296d8a48a4ba2b268ae92a926b229ae8a48a5ba2b668ae96a966b629ae8a58e4b63b258ed92b925b2396d8e48e4ba3b268ee92b926b239ae8e48e5ba3b668ee96b966b639ae8e5925ba4b6692e96c966b649ae925 18),
  (Census.get 0x8000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000008000180000000000000030000000000000000000000000000000100000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000200186000180000000030c00030000000000000000000000000004000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000008186180186006000030c30030c00c00000000000000000000000100000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000208204000000000000000000000000000000000000000000000008208080000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000008000000000000040000000000000000000000000000000008200100000000000000000000000000000000000000000000000208002000000000000010000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000200180000000041000000000000030000000000000000000200004000000000000000000000000000000000000000000000008000080000000000010400000000000000000000000000000000000001000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000008186006000041040000000000030c00c00000000000000000000100000000000000000000000000000000000000000000000000002000000000010410000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000008200008204000000000060000000000000000000000000000000208000208080000000060000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000008000000000000040000000040000000000000000000200000200100000000001800000000000000000000000000000008000008002000000060000010000000010000000000000000000000000000040000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000206000000000041000000041000000030000000000000000000004000000000060000000000000000000000000000000000000000080000060000010400000010400000000000000000000000000001000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000200000200008100000001800060000000060000000000000000008000008000202000001800060000000060000000000000000000000000000000040000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000200000000000001000000001000040000000000000000000000004000000060001800000001800000000000000000000000000000080001800060000400060000400010000000000000000000000001000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000100000060001801800001801800060000000000000000000000002000060001801800001801800060000000000000000000000000040000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000208202082000001000000000000000000000000000000008208000000082080000020000000000000000000000000000000208200082080000000000400000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000002000000000000000000000000000000000000008204000082000040000000000000000000000000000000208000000100002080000800000000000000000000000000000008200002080000000000010000000000000000000000000000000000000000000000000000200180000000030000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000200100100080001000000000000000000000000000000008000000004004002000020000000000000000000000000000000200000080000000000000400000000000000000000000000000000000000000000000000008186006000030c00c0000000000000000000000000000000000010000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000400410000004000000000000000000000000000000000000000010010400000080000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000820400000000000000000000000000000000000000000000000020808000000000000000000000000000000000000020808200000000100000000000000000000000000020800000000000208000000002000000000000000000000000000820000000008200000000000040000000000000000000000000000000000000000000000000000800000004000000000000000000000000000000000000000020010000000000000000000000000000000000000000000000000800200000001000000000000000000000000000000810008000000004000000000000000000000000000800000000000400200000000080000000000000000000000000020000000000200000000000001000000000000000000000000000000000000000000000000000020600004100000003000000000000000000000000000000000000400000000000000000000000000000000000000000000000000008000001040000000000000000000000000000000410000000000100000000000000000000000000000000000000010400000000002000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000020000810000006000000000000000000000000000000000000000800020200006000000000000000000000000000000000808000000000004000000000000000000000000800000000000000200000000000080000000000000000000000020000000000000200000000000001000000000000000000000000000000000000000000000000000020000000100004000000000000000000000000000000000000000400000180000000000000000000000000000000000000000000008006000040001000000000000000000000000010000000000000100000000000000000000000000000000000000400000000000002000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000010000180180006000000000000000000000000000000000000000200180180006000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000008000000000000000000000000000020808200000000020808200100000000000000000000000020800000208000020800000208002000000000000000000000000820008200000000820008200000040000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000200000000000000000000000000000810008000000000810008004000000000000000000000000800000400200000800000400200080000000000000000000000020000200000000020000200000001000000000000000000000000000000000000000000000000000020600003000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000008000000000000000000000000000000410000000000000410000100000000000000000000000000000010400000000000010400002000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000810000000000000000000000000000000000000000000000000020200000000000000000000000000000808000000000000808000004000000000000000000000800000000200000800000000200000080000000000000000000020000000200000020000000200000001000000000000000000000000000000000000000000000000000020004000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000008001000000000000000000000000010000000000000010000000100000000000000000000000000000400000000000000400000002000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000010006000000000000000000000000000000000000000000000000206000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000008000000000000000000000000808000000000000808000000808100000000000000000000020000200000000020000200020000202000000000000000000000800200000000000800200000800200040000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000200000000000000000000000010000000000000010000000010004000000000000000000000000400000000000000400000000400080000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000001 210),
  (Census.get 0x348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2 10)⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 20000000 in
theorem F0_rankTest : F0.rankTest = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 20000000 in
theorem F0_cols : F0.cols = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 20000000 in
theorem F0_masks : F0.masks = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 20000000 in
theorem F0_rows : F0.rows = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 20000000 in
theorem F0_pairs : F0.pairs = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 20000000 in
theorem F0_ok : F0.Valid := ⟨by decide,by decide,F0_rankTest,F0_rows,F0_cols,F0_masks⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 20000000 in
def F1 : Table := ⟨3,1,6,
  (Census.get 0xa90048901409004a80052401520 20),
  (Census.get 0xa90048901409004a80052401520000ad0048d0140d004ac005a4015a0000b10049101411004b00062401620000b50049501415004b4006a4016a0000b90049901419004b800724017200012d0050d0240d0052c005a8025a000131005110241100530006280262000135005150241500534006a8026a0001390051902419005380072802720001b10059103411005b00062c03620001b50059503415005b4006ac036a0001b90059903419005b80072c0372000235006150441500634006b0046a0002390061904419006380073004720002b90069905419006b800734057200112d0150d0248d0152c015a8025a401131015110249101530016280262401135015150249501534016a8026a4011390151902499015380172802724011b10159103491015b00162c03624011b50159503495015b4016ac036a4011b90159903499015b80172c0372401235016150449501634016b0046a4012390161904499016380173004724012b90169905499016b80173405724021b10259103511025b00262c03628021b50259503515025b4026ac036a8021b90259903519025b80272c0372802235026150451502634026b0046a8022390261904519026380273004728022b90269905519026b8027340572803235036150459503634036b0046ac03239036190459903638037300472c032b90369905599036b8037340572c042b90469905619046b80473405730 20),
  (Census.get 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffffffdbfffffffffffffdbfffffffdbfff6dbfffffffffffffffffffff6ffffffffffffff6ffffffff6fffdb6000000000000000000000240000000000000240000000240009240000000000000000000000000000000000000000000000000000ffffffffffffffffffdb6dbffffffffffdb6dbffffdb6db6db603ffffffffffffffffff6db6fffffffffff6db6fffff6db6db6d80000000000000000000249800000000000249800000249809260580000000000000000000000000000000000000000000000000020ffffffffffffff6db6db6dbffffff6db6db6db6db6db6d8000003fffffffffffffdb6db6db6ffffffdb6db6db6db6db6db600000000000000000000924982080000000924982080924982081659600000000000000000000000000000000000000000000000082081fffffffff6db6db6db6db6db6db6db6db6db6d8000000000000003fffffffdb6db6db6db6db6db6db6db6db6db60000000000000000000000092492608208208092492608208208165965965800000000000000000000000000000000000000000008208208207df7dfdb6db6db6db6db6db6db6d80000000000000000000000000000036db6db6db6db6db6db6db60000000000000000000000000000002492492608208208208208165965965965965800000000000000000000000000000000000008208208208208207df7df7df7df7df0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005965965965965965965965800000000000000000000000000000208208208208208208208207df7df7df7df7df7df7df7df7df7dffffffff3fffff3fffcffcf3fffff3fffcffcf3fffcffcf3ff3cf3ffffffcfffffcffff3ff3cfffffcffff3ff3cffff3ff3cffcf3c0000000c00000c00030030c00000c00030030c00030030c00c30c0000000000000000000000000000000000000000000000000000fffffcf3fffcf3ff3cf3c03fffcf3ff3cf3c03ff3cf3c03cf0003fffff3cffff3cffcf3cf00ffff3cffcf3cf00ffcf3cf00f3c0000000036000036000d80d89000036000d80d89000d80d8903624900000000000000000000010000000000000010000000010000410ffff3cf3ff3cf3cf3c00003ff3cf3cf3c00003cf3c00000000003fffcf3cffcf3cf3cf00000ffcf3cf3cf00000f3cf000000000000000d86000d86036189240000d860361892400361892402490000000000000000000001042600000000001042600001042641098effcf3cf3cf3cf0000000003cf3cf0000000000000000000000003ff3cf3cf3cf3c000000000f3cf3c0000000000000000000000000036186036186249240000036186249240000249240000000000000000000000004104269a60000004104269a64104269a638e387f3cf3cf0000000000000000000000000000000000000000000003cf3cf3c0000000000000000000000000000000000000000000000d86186249249000000000249249000000000000000000000000000000004104109a69a69a64104109a69a69a638e38e38e1c71c70000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009249249000000000000000000000000000000000000000000000104104109a69a69a69a69a638e38e38e38e38e1c71c71c71c71c700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e38e38e38e38e38e38e38e1c71c71c71c71c71c71c71c71c71c7ffffff03ffff03ffc0fc003ffff03ffc0fc003ffc0fc003f00003fffffc0ffffc0fff03f000ffffc0fff03f000fff03f000fc00001c71c7e071c7e071f81f8e071c7e071f81f8e071f81f8e07e38e00000004000004000100104000004000100104000100104004104ffffc003ffc003f00000003ffc003f00000003f00000000000003ffff000fff000fc0000000fff000fc0000000fc00000000000001c71f80071f8007e00e000071f8007e00e00007e00e00038000000000138000138004e04e2a000138004e04e2a004e04e2a138aaafff00003f00000000000003f00000000000000000000000000003ffc0000fc0000000000000fc00000000000000000000000000001c7e00007e00038000000007e00038000000038000000000000000004e38004e38138e2aaa8004e38138e2aaa8138e2aaa8aaaa01fc000000000000000000000000000000000000000000000000003f0000000000000000000000000000000000000000000000000001f8000038000000000000038000000000000000000000000000000138e38138e38aaaaa8a28138e38aaaaa8a28aaaaa8a28041040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e00000000000000000000000000000000000000000000000000004e38e38aaaaaaa28a28a28aaaaaaa28a28a2804104104100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002aaaaaaaa28a28a28a28a28041041041041041000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001041041041041041041041000000000000000000000000000000 210),
  (Census.get 0x3f00000000000000000000000000000000000000000000000000003f00000000000000000000000000000000000000000000000000003f000fc0000000000000fc000000000000000000000000000000003f03ffc003f00000003ffc003f00000003f00000000000000000003fffffc0fff03f000ffffc0fff03f000fff03f000fc0000000ffffff000000000000000000000000000000000000000000000000fff03f000000000000fc0000000000000000000000000000000000fc003f03f00000003ffc003f00000003f00000000000000000000000003ffff03f000ffffc0fff03f000fff03f000fc000000003ffc003ffff00000003fffffc000000000000000000000000000003f00003f03f000000fffffffc0000000fc000000000000000000000000000003ffc003ffffffffc0fc003ffc0fc003f00000000003f00003f000fff000ffffffffffc0000ffffc000000000000000000000000000003f03fffffffffffc003fffffc003f00000000000000000000000003ffffffffffffffc0fffffffc0fff000000ffffc0fffffffffffffff000000000000000000000000000000000fff000ffffffffffff03f000000000000000000000000000000000fc0000ffffffffffc003f03f00000003f000000000000000000000000000fffffffff00003ffff03f000fff03f000fc000000003ffc003ffc0fffffffc003ffff00000000000000000000000000003f00003f000ffffff00003f03f000000fc0000000000000000000000000000000ffffc000000003ffc003ffc0fc003f00000000003f00003f000fc0fff00003f000fff000ffffc0000000000000000000000000000000fc000000000003f03fffffc003f00000000000000000000000000000000000000003ffffffffc0fff00000003ffc003ffc0fffffffc003ffc0fffffffff00000000000000000003f00003f000ffffff00003f000ffffff03f000000000000000000000000000000ffffc0000000000ffffc003ffc003f00000000003f00003f000fc0fff00003f000fc0fff000fff000000000000000000000000000000fc0000000000000fc000003f03f00000000000000000000000000000000000000000000000003ffff000000000fc0000fc003f03ffc0000fc003f03ffc003f03ffff00000000000000000000000003f00000000000003f00000003f03f00000000000000000000000000000000000000000000000000003f00000000000000000000000000000000000000000000000000003f 210),
  (Census.get 0x2400000000000002400000002400092400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002490000000000002490000002490092405800000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000092490000000000092490000092490000165960000000000000000000000000000000000000000000000008208000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000092492400000000092492400000000165965965800000000000000000000000000000000000000000008208208200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002492492400000000000000165965965965965800000000000000000000000000000000000008208208208208200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005965965965965965965965800000000000000000000000000000208208208208208208208200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c00000c00030030c00000c00030030c00030030c00c30c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030000030000c00c09000030000c00c09000c00c09030249000000000000000000000100000000000000100000000100004100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c00000c00030009240000c00030009240030009240249000000000000000000000104000000000000104000000104004100080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030000030000249240000030000249240000249240000000000000000000000004104000000000004104000004104000002082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c0000024924900000000024924900000000000000000000000000000000410410000000000410410000000000208208208000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000924924900000000000000000000000000000000000000000000010410410000000000000000208208208208208000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008208208208208208208208000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e00000e00038038e00000e00038038e00038038e00e38e00000004000004000100104000004000100104000100104004104000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000038000038000e00e00000038000e00e00000e00e00038000000000100000100004004002000100004004002004004002100082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e00000e00038000000000e00038000000038000000000000000004000004000100002080004000100002080100002080082001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000038000038000000000000038000000000000000000000000000000100000100000082080000100000082080000082080000041040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e00000000000000000000000000000000000000000000000000004000000082082000000000082082000000000041041041000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002082082000000000000000041041041041041000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001041041041041041041041000000000000000000000000000000 210),
  (Census.get 0x829aa886aa60aa8a62a2a869aa0829ae886ba60ae8a63a2b869ae0829b2886ca60b28a64a2c869b20829b6886da60b68a65a2d869b60829ba886ea60ba8a66a2e869ba082aae88abaa0ae8aa3a2b8aaae082ab288acaa0b28aa4a2c8aab2082ab688adaa0b68aa5a2d8aab6082aba88aeaa0ba8aa6a2e8aaba082bb288ecae0b28ae4a2c8ebb2082bb688edae0b68ae5a2d8ebb6082bba88eeae0ba8ae6a2e8ebba082cb6892db20b68b25a2d92cb6082cba892eb20ba8b26a2e92cba082dba896eb60ba8b66a2e96dba086aae98abaa1ae9aa3a6b8aaae186ab298acaa1b29aa4a6c8aab2186ab698adaa1b69aa5a6d8aab6186aba98aeaa1ba9aa6a6e8aaba186bb298ecae1b29ae4a6c8ebb2186bb698edae1b69ae5a6d8ebb6186bba98eeae1ba9ae6a6e8ebba186cb6992db21b69b25a6d92cb6186cba992eb21ba9b26a6e92cba186dba996eb61ba9b66a6e96dba18abb2a8ecae2b2aae4aac8ebb228abb6a8edae2b6aae5aad8ebb628abbaa8eeae2baaae6aae8ebba28acb6a92db22b6ab25aad92cb628acbaa92eb22baab26aae92cba28adbaa96eb62baab66aae96dba28ecb6b92db23b6bb25aed92cb638ecbab92eb23babb26aee92cba38edbab96eb63babb66aee96dba392dbac96eb64bacb66b2e96dba4 18),
  (Census.get 0x8000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000100001800000000000000000000000000000000000000000000002000000000000000000060000000000000000000000000000000040000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000004001860001800000000000000000000000000000000000000000080000000000000000061800060000000000000000000000000001000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000101861801860060000000000000000000000000000000000000002000000000000000061860061801800000000000000000000000040000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000104101000000000000000000000000000000000000000000000004104020000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000008000000000000040000000000000000000000000000000000000100000000000000000000000000000000000000000000000000002000000000000010000000000000000000000000000000004100040000000000000000000000000000000000000000000000104000800000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000200000000000041000000000000000000000000000000000000004001800000000000000000000000000000000000000000000000080000000000010400000000000060000000000000000000100001000000000000000000000000000000000000000000000004000020000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000008000000000041040000000000000000000000000000000000000101860060000000000000000000000000000000000000000000002000000000010410000000000061801800000000000000000000040000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000200000000036000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000004100004101000000000000000000000000000000000000000000104000104020000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000008000000030180040000000040000000000000000000000000000100000000000000000000000000000000000000000000000000002000000000000010000000010000000000000000000100000100040000000000000000000000000000000000000000004000004000800000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000200000030006041000000041000000000000000000000000000004060000000000000000000000000000000000000000000000000080000000000010400000010400000060000000000000000000001000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000008000000d80036000000036000000000000000000000000000000100000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000100000100004040000000000000000000000000000000000000004000004000100800000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000200000c06030181000030181000040000000000000000000000004000000000000000000000000000000000000000000000000000080000000000000400000000400010000000000000000000000001000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000008000036000d80d80000d80d80036000000000000000000000000100000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000080000000000000000000000000000000082080208200000000001000000000000000000000000000000002082000000208200000020000000000000000000000000000000000000082088208000000400000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000008000000000100000000000000000000000000000000000000000200000000002000000000000000000000000000000002080008200000000000040000000000000000000000000000000082000000000008200000800000000000000000000000000000000000002080000208000010000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000200200000004001800000000000000000000000000000000000008008000000080000000000060000000000000000000080000200000000000001000000000000000000000000000000002000000000000008000020000000000000000000000000000000000000080000000200000400000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000008008200000101860060000000000000000000000000000000000200208000002000000000061801800000000000000000000000000000000000040000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000080000000000000000000000000002080000000208000000004101000000000000000000000000000082000000000008200000104020000000000000000000000000000000000000082208000000000400000000000000000000000000000000000000000000000000008000000040000000000000000000000000000000200000000000100000000000000000000000000000000000000008000000000002000000010000000000000000000080000000008000000000100040000000000000000000000000002000000000000008000004000800000000000000000000000000000000000002000200000000010000000000000000000000000000000000000000000000000000200000041000000000000000000000000000000008200000000004060000000000000000000000000000000000000208000000000080000010400000060000000000000000000000000000000000001000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000008000036000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000002000000000000000000000000080000000000008000000100004040000000000000000000000002000000000000008000004000100800000000000000000000000000000000000002200000000000010000000000000000000000000000000000000000000000000000200030181000040000000000000000000000000200000000000004000000000000000000000000000000000000008000000000000080000000400010000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000008000d80d8003600000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000008000000000000000000000000208020800000000208020800000100000000000000000000000008200000820000008200000820002000000000000000000000000000008220800000000008220800040000000000000000000000000000000000000000000000000000800000000000000000000000000000020000000000000020000010000000000000000000000000000000800000000000000800000200000000000000000000000008000800000000008000800000004000000000000000000000000200000000800000200000000800080000000000000000000000000000200020000000000200020001000000000000000000000000000000000000000000000000000020000000000000000000000000000000820000000000000820000406000000000000000000000000000020800000000000020800008000006000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000200000000000000000000008000000800000008000000800000404000000000000000000000200000000800000200000000800010080000000000000000000000000000220000000000000220000001000000000000000000000000000000000000000000000000000020004000000000000000000000000020000000000000020000000400000000000000000000000000000800000000000000800000008001000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000803600000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000008000000000000000000000200800000000000200800000200800100000000000000000000008000800000000008000800008000802000000000000000000000000220000000000000220000000220040000000000000000000000000000000000000000000000000000800000000000000000000000020000000000000020000000020010000000000000000000000000800000000000000800000000800200000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000001 210),
  (Census.get 0x348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2348d2 10)⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 20000000 in
theorem F1_rankTest : F1.rankTest = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 20000000 in
theorem F1_cols : F1.cols = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 20000000 in
theorem F1_masks : F1.masks = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 20000000 in
theorem F1_rows : F1.rows = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 20000000 in
theorem F1_pairs : F1.pairs = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 20000000 in
theorem F1_ok : F1.Valid := ⟨by decide,by decide,F1_rankTest,F1_rows,F1_cols,F1_masks⟩


/- The raw occurrence mask repeats a short word in each chart containing the
column. For each possible rank, place one bit at the start of the charts
using that rank, and multiply by the corresponding short word. The result
is checked against every vertex by Table.rows and against the graph by
Table.masks. -/
set_option maxRecDepth 64000 in
set_option maxHeartbeats 20000000 in
def rawMask (w support faces u : Nat) : Nat :=
  let a := 4 * (u / 28) + (u % 4)
  let b := 4 * (u % 28 / 4)
  let part := fun k => Census.get support (35*w) (b+k) * Census.get faces w (4*a+k)
  part 0 + part 1 + part 2 + part 3
set_option maxRecDepth 64000 in
set_option maxHeartbeats 20000000 in
def D4 : Table := ⟨4,4,151,
  (Census.get 0x154f0914f2814f0192f028af1112f3012f500af0990f0a88f2a80f1150f3050f1248f5048f3240f5140f0156e015ea0916e2816e091ea281ea01d2e02cae03caa1912e3812e580ae780aa09d0e0ac8e2ac0e0bc8a2bc0a1950e3850e1a48e5848e3a40e5940e7848a7940a0196d019e9029e51116d3016d111e9301e9501e501d4d02ccd01dc903cc902dc503d451914d3814d580cd191c9381c9780c9581c57814511d0d12c8d32c0d13c8933c0953c051990d3890d1a88d5888d3a80d5980d1b889788893b809798095b8057a8050996c099e80a9e42a9e01156c3056c115e8305e8125e4505e4325e0515e009d4c0accc09dc80bcc80adc40bd442adc02bd401954c3854c584cc195c8385c8784c81a5c4585c4785443a5c0595c07954011d2c12cac32c2c11da813ca833c2812da413d2453c2432da033d2053ca01992c3892c1a8ac588ac3a82c5982c199a8389a81b8a8788a83b828798281a9a4589a41b924789245b8247a8243a9a0599a03b920799205b8a07a8a0 20),
  Census.vertex,
  Census.cell,
  Census.col,
  (rawMask 151 0x2000000000000000000000000000000000000040000000000000000000000000000000000000800000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000080000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000200000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000020000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000002000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000008000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000200000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000040000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000004000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000010000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000010000000000000000000000000000000000000200000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000200000000000000000000000000000000000004000000000000000000000000000000000000080000000000000000000000000000000000001000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000800000000000000000000000000000000000010000000000000000000000000000000000000200000000000000000000000000000000000004000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000001000000000000000000000000000000000000020000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000200000000000000000000000000000000000004000000000000000000000000000000000000080000000000000000000000000000000000001000000000000000000000000000000000000020000000000000000000000000000000000000400000000000000000000000000000000000008000000000000000000000000000000000000100000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000001000000000000000000000000000000000000020000000000000000000000000000000000000400000000000000000000000000000000000008000000000000000000000000000000000000100000000000000000000000000000000000002000000000000000000000000000000000000040000000000000000000000000000000000000800000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000040000000000000000000000000000000000000800000000000000000000000000000000000010000000000000000000000000000000000000200000000000000000000000000000000000004000000000000000000000000000000000000080000000000000000000000000000000000001000000000000000000000000000000000000020000000000000000000000000000000000000400000000000000000000000000000000000008000000000000000000000000000000000000100000000000000000000000000000000000002000000000000000000000000000000000000040000000000000000000000000000000000000800000000000000000000000000000000000010000000000000000000000000000000000000200000000000000000000000000000000000004000000000000000000000000000000000000080000000000000000000000000000000000001 0x4006000028002a0000009200000a28a000000100500002200508000008480005012480000004024000090024400000242000249014000000100a00002400a2000000920000a28a0000000000000000000000000000000000000000020500000000400004000014000000240000000824000000050000500002900000123000000020a000000014000340000a800000db00000000000000000000000000000000000000000000000000000000000000000000000000000000000808028028000000000000800180000000000020600a01a000000000000e00fc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004c0030e0000e0fc0000000000000000000000000000040600002800e0000002a0001b6000000000001030000120060000001280018900000000000040800005001000000050000480000000000000000000000000000000000000000000000000000000000000000540000000000001451410c000000008000000a04c0000000000a02184420000000060000004226000000000043080a0000000000000000005100000000000051450000000000000000000000000000000000000000000a00000a00000000000028000900000000020043800042800000000005080481800000000000500000520000000000054006d8000000000000000000000000000000000000000000000000000000000000000000000000000000000000110005080000a01200000000000000000000001180050e0000b01bc00000000000000000000000002600000ce00000000e7e000000000000000000b000002600000000230000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050d000000005436c000000001c0000000000021c10000000217024000000000000000000000284800000002812000000000000000000000000000000000000000000000000000000000000000000000000000002480618602c00026000000000000000000000204b000c302400033000000000000000000000240986001800000000000000000000000000002480c30c000000000000000000000000000000000000000013000043000000083000000000000000000000118000519000000a198000000000000000000010c00050d000000b0cf00000000000000000ffff800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000059bb9f800000000000000000000000000000004c88c0c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013187071f80000000000000000000000000000118c1c180f00000000000000000000000000001086060801800000000000000000000000000000000000000000000000000000000000000000000000000118181c01c01f800000000000000000000000010c0c07007000fc000000000000000000000001060601c01c0007e00000000000000000000001030300700700003f),
  (Census.get 0xcc55e2c455e30355e0d435e0d531e4c435e50335e54331e2d415e2d511e3150de4cc15e50b15e4cd11e54b11e50d0de54c0de0cc7560cc7952c47563037562c47953037950dc3560dd3160de3156c43567033567433167833152dc1562dd11631d0d62de11531e0d56cc15670b1566cd11674b11670d0d674c0d678b11578c0d50d474e0d478d0d578c4c474e50374e4c478d50378d54378c0dc54e0dd50e0dc58d0de50d0dd58c0de54c6c454e70354e74350e6c458d70358d78350d74358c78354c4dc14e4dd10e51d0ce4de10d51e0cd55e0cc6d414e71314e6d510e75310e7150ce7540ce6d610d79310d7160cd7940cd7560cc7950cc2d47462d47852d57843157834cc74650b7464cc78550b7854cd78454b78450d78354c7832dc5462dd5062dc5852de5052dd5842de54431d58331e5436cc54670b54674b5066cc58570b58578b5056cd58474b58478b54470d58374c58378c5434dc3464dd30651d2c64dc3854de30551e2c54dd3844de34455e2c451d38351e34355e3036d43467133466d53067533067152c67542c66d43857133856d63057933057162c57942c56d53847533846d63447933447562c47952c471538375438371634379434375630379530308c55e28455e30255e09435e09531e48435e50235e54231e29415e29511e31509e48c15e50a15e48d11e54a11e50d09e54c09e08c75608c79528475630275628479530279509c35609d31609e31568435670235674231678231529c15629d11631d09629e11531e09568c15670a15668d11674a11670d09674c09678a11578c09509474e09478d09578c48474e50274e48478d50278d54278c09c54e09d50e09c58d09e50d09d58c09e54c68454e70254e74250e68458d70258d78250d74258c78254c49c14e49d10e51d08e49e10d51e08d55e08c69414e71214e69510e75210e71508e75408e69610d79210d71608d79408d75608c79508c29474629478529578431578248c74650a74648c78550a78548d78454a78450d78254c78229c54629d50629c58529e50529d58429e54431d58231e54268c54670a54674a50668c58570a58578a50568d58474a58478a54470d58274c58278c54249c34649d30651d28649c38549e30551e28549d38449e34455e28451d38251e34255e30269434671234669530675230671528675428669438571238569630579230571628579428569538475238469634479234475628479528471538275438271634279434275630279530208b55e28355e2c255e09335e0952de48335e4c235e5422de29315e2950de2d509e48b15e4ca15e48d0de54a0de4cd09e54b09e08b75608b7952837562c27562837952c279509b35609d2d609e2d56833566c23567422d67822d529b15629d0d62dd09629e0d52de09568b1566ca15668d0d674a0d66cd09674b09678a0d578b09509374e09378d09578b48374e4c274e48378d4c278d54278b09b54e09d4ce09b58d09e4cd09d58b09e54b68354e6c254e7424ce68358d6c258d7824cd74258b78254b49b14e49d0ce4dd08e49e0cd4de08d55e08b69314e6d214e6950ce7520ce6d508e75308e6960cd7920cd6d608d79308d75608b79508b2937462937852957832d578248b7464ca74648b7854ca78548d78354a7834cd78254b78229b54629d4c629b58529e4c529d58329e5432dd5822de54268b5466ca54674a4c668b5856ca58578a4c568d58374a58378a5436cd58274b58278b54249b34649d2c64dd28649b38549e2c54de28549d38349e34355e2834dd3824de34255e2c26933466d23466952c67522c66d52867532866933856d23856962c57922c56d62857932856953837523836963437923437562837952836d53827533826d63427933427562c27952c208b51e28351e2c251e09331e0942de48331e4c231e5022de29311e2940de2d409e48b11e4ca11e48c0de50a0de4cc09e50b09e08b71608b7942837162c27162837942c279409b31609c2d609e2d46833166c23167022d67822d429b11629c0d62dc09629e0d42de09468b1166ca11668c0d670a0d66cc09670b09678a0d478b09409370e09378c09478b48370e4c270e48378c4c278c50278b09b50e09c4ce09b58c09e4cc09c58b09e50b68350e6c250e7024ce68358c6c258c7824cc70258b78250b49b10e49c0ce4dc08e49e0cc4de08c51e08b69310e6d210e6940ce7120ce6d408e71308e6960cc7920cc6d608c79308c71608b79408b2937062937842947832d478248b7064ca70648b7844ca78448c78350a7834cc78250b78229b50629c4c629b58429e4c429c58329e5032dc5822de50268b5066ca50670a4c668b5846ca58478a4c468c58370a58378a5036cc58270b58278b50249b30649c2c64dc28649b38449e2c44de28449c38349e30351e2834dc3824de30251e2c26933066d23066942c67122c66d42867132866933846d23846962c47922c46d62847932846943837123836963037923037162837942836d43827133826d63027933027162c27942c208b51d28351d2c251d09331d0942dd48331d4c231d5022dd29311d2940dd2d409d48b11d4ca11d48c0dd50a0dd4cc09d50b09d08b71508b7542837152c27152837542c275409b31509c2d509d2d46833156c23157022d57422d429b11529c0d52dc09529d0d42dd09468b1156ca11568c0d570a0d56cc09570b09574a0d474b09409370d09374c09474b48370d4c270d48374c4c274c50274b09b50d09c4cd09b54c09d4cc09c54b09d50b68350d6c250d7024cd68354c6c254c7424cc70254b74250b49b10d49c0cd4dc08d49d0cc4dd08c51d08b69310d6d210d6940cd7120cd6d408d71308d6950cc7520cc6d508c75308c71508b75408b2937052937442947432d474248b7054ca70548b7444ca74448c74350a7434cc74250b74229b50529c4c529b54429d4c429c54329d5032dc5422dd50268b5056ca50570a4c568b5446ca54474a4c468c54370a54374a5036cc54270b54274b50249b30549c2c54dc28549b34449d2c44dd28449c34349d30351d2834dc3424dd30251d2c26933056d23056942c57122c56d42857132856933446d23446952c47522c46d52847532846943437123436953037523037152837542836d43427133426d53027533027152c27542c204c55e24455e30155e05435e05531e44435e50135e54131e25415e25511e31505e44c15e50915e44d11e54911e50d05e54c05e04c75604c79524475630175624479530179505c35605d31605e31564435670135674131678131525c15625d11631d05625e11531e05564c15670915664d11674911670d05674c05678911578c05505474e05478d05578c44474e50174e44478d50178d54178c05c54e05d50e05c58d05e50d05d58c05e54c64454e70154e74150e64458d70158d78150d74158c78154c45c14e45d10e51d04e45e10d51e04d55e04c65414e71114e65510e75110e71504e75404e65610d79110d71604d79404d75604c79504c25474625478525578431578144c74650974644c78550978544d78454978450d78154c78125c54625d50625c58525e50525d58425e54431d58131e54164c54670954674950664c58570958578950564d58474958478954470d58174c58178c54145c34645d30651d24645c38545e30551e24545d38445e34455e24451d38151e34155e30165434671134665530675130671524675424665438571138565630579130571624579424565538475138465634479134475624479524471538175438171634179434175630179530104b55e24355e2c155e05335e0552de44335e4c135e5412de25315e2550de2d505e44b15e4c915e44d0de5490de4cd05e54b05e04b75604b7952437562c17562437952c179505b35605d2d605e2d56433566c13567412d67812d525b15625d0d62dd05625e0d52de05564b1566c915664d0d67490d66cd05674b0567890d578b05505374e05378d05578b44374e4c174e44378d4c178d54178b05b54e05d4ce05b58d05e4cd05d58b05e54b64354e6c154e7414ce64358d6c158d7814cd74158b78154b45b14e45d0ce4dd04e45e0cd4de04d55e04b65314e6d114e6550ce7510ce6d504e75304e6560cd7910cd6d604d79304d75604b79504b2537462537852557832d578144b7464c974644b7854c978544d7835497834cd78154b78125b54625d4c625b58525e4c525d58325e5432dd5812de54164b5466c95467494c664b5856c95857894c564d5837495837895436cd58174b58178b54145b34645d2c64dd24645b38545e2c54de24545d38345e34355e2434dd3814de34155e2c16533466d13466552c67512c66d52467532466533856d13856562c57912c56d62457932456553837513836563437913437562437952436d53817533816d63417933417562c17952c104b51e24351e2c151e05331e0542de44331e4c131e5012de25311e2540de2d405e44b11e4c911e44c0de5090de4cc05e50b05e04b71604b7942437162c17162437942c179405b31605c2d605e2d46433166c13167012d67812d425b11625c0d62dc05625e0d42de05464b1166c911664c0d67090d66cc05670b0567890d478b05405370e05378c05478b44370e4c170e44378c4c178c50178b05b50e05c4ce05b58c05e4cc05c58b05e50b64350e6c150e7014ce64358c6c158c7814cc70158b78150b45b10e45c0ce4dc04e45e0cc4de04c51e04b65310e6d110e6540ce7110ce6d404e71304e6560cc7910cc6d604c79304c71604b79404b2537062537842547832d478144b7064c970644b7844c978444c7835097834cc78150b78125b50625c4c625b58425e4c425c58325e5032dc5812de50164b5066c95067094c664b5846c95847894c464c5837095837895036cc58170b58178b50145b30645c2c64dc24645b38445e2c44de24445c38345e30351e2434dc3814de30151e2c16533066d13066542c67112c66d42467132466533846d13846562c47912c46d62447932446543837113836563037913037162437942436d43817133816d63017933017162c17942c104b51d24351d2c151d05331d0542dd44331d4c131d5012dd25311d2540dd2d405d44b11d4c911d44c0dd5090dd4cc05d50b05d04b71504b7542437152c17152437542c175405b31505c2d505d2d46433156c13157012d57412d425b11525c0d52dc05525d0d42dd05464b1156c911564c0d57090d56cc05570b0557490d474b05405370d05374c05474b44370d4c170d44374c4c174c50174b05b50d05c4cd05b54c05d4cc05c54b05d50b64350d6c150d7014cd64354c6c154c7414cc70154b74150b45b10d45c0cd4dc04d45d0cc4dd04c51d04b65310d6d110d6540cd7110cd6d404d71304d6550cc7510cc6d504c75304c71504b75404b2537052537442547432d474144b7054c970544b7444c974444c7435097434cc74150b74125b50525c4c525b54425d4c425c54325d5032dc5412dd50164b5056c95057094c564b5446c95447494c464c5437095437495036cc54170b54174b50145b30545c2c54dc24545b34445d2c44dd24445c34345d30351d2434dc3414dd30151d2c16533056d13056542c57112c56d42457132456533446d13446552c47512c46d52447532446543437113436553037513037152437542436d43417133416d53017533017152c17542c104a55e24255e28155e05235e05529e44235e48135e54129e25215e25509e29505e44a15e48915e44d09e54909e48d05e54a05e04a75604a79524275628175624279528179505a35605d29605e29564235668135674129678129525a15625d09629d05625e09529e05564a15668915664d09674909668d05674a05678909578a05505274e05278d05578a44274e48174e44278d48178d54178a05a54e05d48e05a58d05e48d05d58a05e54a64254e68154e74148e64258d68158d78148d74158a78154a45a14e45d08e49d04e45e08d49e04d55e04a65214e69114e65508e75108e69504e75204e65608d79108d69604d79204d75604a79504a25274625278525578229578144a74648974644a78548978544d78254978248d78154a78125a54625d48625a58525e48525d58225e54229d58129e54164a54668954674948664a58568958578948564d58274958278954268d58174a58178a54145a34645d28649d24645a38545e28549e24545d38245e34255e24249d38149e34155e28165234669134665528675128669524675224665238569138565628579128569624579224565538275138265634279134275624279524269538175238169634179234175628179528104a51e24251e28151e05231e05429e44231e48131e50129e25211e25409e29405e44a11e48911e44c09e50909e48c05e50a05e04a71604a79424271628171624279428179405a31605c29605e29464231668131670129678129425a11625c09629c05625e09429e05464a11668911664c09670909668c05670a05678909478a05405270e05278c05478a44270e48170e44278c48178c50178a05a50e05c48e05a58c05e48c05c58a05e50a64250e68150e70148e64258c68158c78148c70158a78150a45a10e45c08e49c04e45e08c49e04c51e04a65210e69110e65408e71108e69404e71204e65608c79108c69604c79204c71604a79404a25270625278425478229478144a70648970644a78448978444c78250978248c78150a78125a50625c48625a58425e48425c58225e50229c58129e50164a50668950670948664a58468958478948464c58270958278950268c58170a58178a50145a30645c28649c24645a38445e28449e24445c38245e30251e24249c38149e30151e28165230669130665428671128669424671224665238469138465628479128469624479224465438271138265630279130271624279424269438171238169630179230171628179428104a51d24251d28151d05231d05429d44231d48131d50129d25211d25409d29405d44a11d48911d44c09d50909d48c05d50a05d04a71504a75424271528171524275428175405a31505c29505d29464231568131570129574129425a11525c09529c05525d09429d05464a11568911564c09570909568c05570a05574909474a05405270d05274c05474a44270d48170d44274c48174c50174a05a50d05c48d05a54c05d48c05c54a05d50a64250d68150d70148d64254c68154c74148c70154a74150a45a10d45c08d49c04d45d08c49d04c51d04a65210d69110d65408d71108d69404d71204d65508c75108c69504c75204c71504a75404a25270525274425474229474144a70548970544a74448974444c74250974248c74150a74125a50525c48525a54425d48425c54225d50229c54129d50164a50568950570948564a54468954474948464c54270954274950268c54170a54174a50145a30545c28549c24545a34445d28449d24445c34245d30251d24249c34149d30151d28165230569130565428571128569424571224565234469134465528475128469524475224465434271134265530275130271524275424269434171234169530175230171528175428104a4de2424de2814de0522de05329e4422de4812de4c129e2520de25309e29305e44a0de4890de44b09e4c909e48b05e4ca05e04a6d604a7932426d62816d624279328179305a2d605b29605e2936422d66812d66c129678129325a0d625b09629b05625e09329e05364a0d66890d664b0966c909668b0566ca05678909378a0530526ce05278b05378a4426ce4816ce44278b48178b4c178a05a4ce05b48e05a58b05e48b05b58a05e4ca6424ce6814ce6c148e64258b68158b78148b6c158a7814ca45a0ce45b08e49b04e45e08b49e04b4de04a6520ce6910ce65308e6d108e69304e6d204e65608b79108b69604b79204b6d604a79304a2526c625278325378229378144a6c64896c644a78348978344b7824c978248b7814ca78125a4c625b48625a58325e48325b58225e4c229b58129e4c164a4c66894c66c948664a58368958378948364b5826c95827894c268b5816ca58178a4c145a2c645b28649b24645a38345e28349e24345b38245e2c24de24249b38149e2c14de2816522c66912c66532866d12866932466d22466523836913836562837912836962437922436533826d13826562c27912c26d62427932426933816d23816962c17922c16d628179328104a4dd2424dd2814dd0522dd05329d4422dd4812dd4c129d2520dd25309d29305d44a0dd4890dd44b09d4c909d48b05d4ca05d04a6d504a7532426d52816d524275328175305a2d505b29505d2936422d56812d56c129574129325a0d525b09529b05525d09329d05364a0d56890d564b0956c909568b0556ca05574909374a0530526cd05274b05374a4426cd4816cd44274b48174b4c174a05a4cd05b48d05a54b05d48b05b54a05d4ca6424cd6814cd6c148d64254b68154b74148b6c154a7414ca45a0cd45b08d49b04d45d08b49d04b4dd04a6520cd6910cd65308d6d108d69304d6d204d65508b75108b69504b75204b6d504a75304a2526c525274325374229374144a6c54896c544a74348974344b7424c974248b7414ca74125a4c525b48525a54325d48325b54225d4c229b54129d4c164a4c56894c56c948564a54368954374948364b5426c95427494c268b5416ca54174a4c145a2c545b28549b24545a34345d28349d24345b34245d2c24dd24249b34149d2c14dd2816522c56912c56532856d12856932456d22456523436913436552837512836952437522436533426d13426552c27512c26d52427532426933416d23416952c17522c16d528175328104a4dc2424dc2814dc0522dc05329c4422dc4812dc4c129c2520dc25309c29305c44a0dc4890dc44b09c4c909c48b05c4ca05c04a6d404a7132426d42816d424271328171305a2d405b29405c2936422d46812d46c129470129325a0d425b09429b05425c09329c05364a0d46890d464b0946c909468b0546ca05470909370a0530526cc05270b05370a4426cc4816cc44270b48170b4c170a05a4cc05b48c05a50b05c48b05b50a05c4ca6424cc6814cc6c148c64250b68150b70148b6c150a7014ca45a0cc45b08c49b04c45c08b49c04b4dc04a6520cc6910cc65308c6d108c69304c6d204c65408b71108b69404b71204b6d404a71304a2526c425270325370229370144a6c44896c444a70348970344b7024c970248b7014ca70125a4c425b48425a50325c48325b50225c4c229b50129c4c164a4c46894c46c948464a50368950370948364b5026c95027094c268b5016ca50170a4c145a2c445b28449b24445a30345c28349c24345b30245c2c24dc24249b30149c2c14dc2816522c46912c46532846d12846932446d22446523036913036542837112836942437122436533026d13026542c27112c26d42427132426933016d23016942c17122c16d428171328100c55e20455e30055e01435e01531e40435e50035e54031e21415e21511e31501e40c15e50815e40d11e54811e50d01e54c01e00c75600c79520475630075620479530079501c35601d31601e31560435670035674031678031521c15621d11631d01621e11531e01560c15670815660d11674811670d01674c01678811578c01501474e01478d01578c40474e50074e40478d50078d54078c01c54e01d50e01c58d01e50d01d58c01e54c60454e70054e74050e60458d70058d78050d74058c78054c41c14e41d10e51d00e41e10d51e00d55e00c61414e71014e61510e75010e71500e75400e61610d79010d71600d79400d75600c79500c21474621478521578431578040c74650874640c78550878540d78454878450d78054c78021c54621d50621c58521e50521d58421e54431d58031e54060c54670854674850660c58570858578850560d58474858478854470d58074c58078c54041c34641d30651d20641c38541e30551e20541d38441e34455e20451d38051e34055e30061434671034661530675030671520675420661438571038561630579030571620579420561538475038461634479034475620479520471538075438071634079434075630079530000b55e20355e2c055e01335e0152de40335e4c035e5402de21315e2150de2d501e40b15e4c815e40d0de5480de4cd01e54b01e00b75600b7952037562c07562037952c079501b35601d2d601e2d56033566c03567402d67802d521b15621d0d62dd01621e0d52de01560b1566c815660d0d67480d66cd01674b0167880d578b01501374e01378d01578b40374e4c074e40378d4c078d54078b01b54e01d4ce01b58d01e4cd01d58b01e54b60354e6c054e7404ce60358d6c058d7804cd74058b78054b41b14e41d0ce4dd00e41e0cd4de00d55e00b61314e6d014e6150ce7500ce6d500e75300e6160cd7900cd6d600d79300d75600b79500b2137462137852157832d578040b7464c874640b7854c878540d7835487834cd78054b78021b54621d4c621b58521e4c521d58321e5432dd5802de54060b5466c85467484c660b5856c85857884c560d5837485837885436cd58074b58078b54041b34641d2c64dd20641b38541e2c54de20541d38341e34355e2034dd3804de34055e2c06133466d03466152c67502c66d52067532066133856d03856162c57902c56d62057932056153837503836163437903437562037952036d53807533806d63407933407562c07952c000b51e20351e2c051e01331e0142de40331e4c031e5002de21311e2140de2d401e40b11e4c811e40c0de5080de4cc01e50b01e00b71600b7942037162c07162037942c079401b31601c2d601e2d46033166c03167002d67802d421b11621c0d62dc01621e0d42de01460b1166c811660c0d67080d66cc01670b0167880d478b01401370e01378c01478b40370e4c070e40378c4c078c50078b01b50e01c4ce01b58c01e4cc01c58b01e50b60350e6c050e7004ce60358c6c058c7804cc70058b78050b41b10e41c0ce4dc00e41e0cc4de00c51e00b61310e6d010e6140ce7100ce6d400e71300e6160cc7900cc6d600c79300c71600b79400b2137062137842147832d478040b7064c870640b7844c878440c7835087834cc78050b78021b50621c4c621b58421e4c421c58321e5032dc5802de50060b5066c85067084c660b5846c85847884c460c5837085837885036cc58070b58078b50041b30641c2c64dc20641b38441e2c44de20441c38341e30351e2034dc3804de30051e2c06133066d03066142c67102c66d42067132066133846d03846162c47902c46d62047932046143837103836163037903037162037942036d43807133806d63007933007162c07942c000b51d20351d2c051d01331d0142dd40331d4c031d5002dd21311d2140dd2d401d40b11d4c811d40c0dd5080dd4cc01d50b01d00b71500b7542037152c07152037542c075401b31501c2d501d2d46033156c03157002d57402d421b11521c0d52dc01521d0d42dd01460b1156c811560c0d57080d56cc01570b0157480d474b01401370d01374c01474b40370d4c070d40374c4c074c50074b01b50d01c4cd01b54c01d4cc01c54b01d50b60350d6c050d7004cd60354c6c054c7404cc70054b74050b41b10d41c0cd4dc00d41d0cc4dd00c51d00b61310d6d010d6140cd7100cd6d400d71300d6150cc7500cc6d500c75300c71500b75400b2137052137442147432d474040b7054c870540b7444c874440c7435087434cc74050b74021b50521c4c521b54421d4c421c54321d5032dc5402dd50060b5056c85057084c560b5446c85447484c460c5437085437485036cc54070b54074b50041b30541c2c54dc20541b34441d2c44dd20441c34341d30351d2034dc3404dd30051d2c06133056d03056142c57102c56d42057132056133446d03446152c47502c46d52047532046143437103436153037503037152037542036d43407133406d53007533007152c07542c000a55e20255e28055e01235e01529e40235e48035e54029e21215e21509e29501e40a15e48815e40d09e54809e48d01e54a01e00a75600a79520275628075620279528079501a35601d29601e29560235668035674029678029521a15621d09629d01621e09529e01560a15668815660d09674809668d01674a01678809578a01501274e01278d01578a40274e48074e40278d48078d54078a01a54e01d48e01a58d01e48d01d58a01e54a60254e68054e74048e60258d68058d78048d74058a78054a41a14e41d08e49d00e41e08d49e00d55e00a61214e69014e61508e75008e69500e75200e61608d79008d69600d79200d75600a79500a21274621278521578229578040a74648874640a78548878540d78254878248d78054a78021a54621d48621a58521e48521d58221e54229d58029e54060a54668854674848660a58568858578848560d58274858278854268d58074a58078a54041a34641d28649d20641a38541e28549e20541d38241e34255e20249d38049e34055e28061234669034661528675028669520675220661238569038561628579028569620579220561538275038261634279034275620279520269538075238069634079234075628079528000a51e20251e28051e01231e01429e40231e48031e50029e21211e21409e29401e40a11e48811e40c09e50809e48c01e50a01e00a71600a79420271628071620279428079401a31601c29601e29460231668031670029678029421a11621c09629c01621e09429e01460a11668811660c09670809668c01670a01678809478a01401270e01278c01478a40270e48070e40278c48078c50078a01a50e01c48e01a58c01e48c01c58a01e50a60250e68050e70048e60258c68058c78048c70058a78050a41a10e41c08e49c00e41e08c49e00c51e00a61210e69010e61408e71008e69400e71200e61608c79008c69600c79200c71600a79400a21270621278421478229478040a70648870640a78448878440c78250878248c78050a78021a50621c48621a58421e48421c58221e50229c58029e50060a50668850670848660a58468858478848460c58270858278850268c58070a58078a50041a30641c28649c20641a38441e28449e20441c38241e30251e20249c38049e30051e28061230669030661428671028669420671220661238469038461628479028469620479220461438271038261630279030271620279420269438071238069630079230071628079428000a51d20251d28051d01231d01429d40231d48031d50029d21211d21409d29401d40a11d48811d40c09d50809d48c01d50a01d00a71500a75420271528071520275428075401a31501c29501d29460231568031570029574029421a11521c09529c01521d09429d01460a11568811560c09570809568c01570a01574809474a01401270d01274c01474a40270d48070d40274c48074c50074a01a50d01c48d01a54c01d48c01c54a01d50a60250d68050d70048d60254c68054c74048c70054a74050a41a10d41c08d49c00d41d08c49d00c51d00a61210d69010d61408d71008d69400d71200d61508c75008c69500c75200c71500a75400a21270521274421474229474040a70548870540a74448874440c74250874248c74050a74021a50521c48521a54421d48421c54221d50229c54029d50060a50568850570848560a54468854474848460c54270854274850268c54070a54074a50041a30541c28549c20541a34441d28449d20441c34241d30251d20249c34049d30051d28061230569030561428571028569420571220561234469034461528475028469520475220461434271034261530275030271520275420269434071234069530075230071528075428000a4de2024de2804de0122de01329e4022de4802de4c029e2120de21309e29301e40a0de4880de40b09e4c809e48b01e4ca01e00a6d600a7932026d62806d620279328079301a2d601b29601e2936022d66802d66c029678029321a0d621b09629b01621e09329e01360a0d66880d660b0966c809668b0166ca01678809378a0130126ce01278b01378a4026ce4806ce40278b48078b4c078a01a4ce01b48e01a58b01e48b01b58a01e4ca6024ce6804ce6c048e60258b68058b78048b6c058a7804ca41a0ce41b08e49b00e41e08b49e00b4de00a6120ce6900ce61308e6d008e69300e6d200e61608b79008b69600b79200b6d600a79300a2126c621278321378229378040a6c64886c640a78348878340b7824c878248b7804ca78021a4c621b48621a58321e48321b58221e4c229b58029e4c060a4c66884c66c848660a58368858378848360b5826c85827884c268b5806ca58078a4c041a2c641b28649b20641a38341e28349e20341b38241e2c24de20249b38049e2c04de2806122c66902c66132866d02866932066d22066123836903836162837902836962037922036133826d03826162c27902c26d62027932026933806d23806962c07922c06d628079328000a4dd2024dd2804dd0122dd01329d4022dd4802dd4c029d2120dd21309d29301d40a0dd4880dd40b09d4c809d48b01d4ca01d00a6d500a7532026d52806d520275328075301a2d501b29501d2936022d56802d56c029574029321a0d521b09529b01521d09329d01360a0d56880d560b0956c809568b0156ca01574809374a0130126cd01274b01374a4026cd4806cd40274b48074b4c074a01a4cd01b48d01a54b01d48b01b54a01d4ca6024cd6804cd6c048d60254b68054b74048b6c054a7404ca41a0cd41b08d49b00d41d08b49d00b4dd00a6120cd6900cd61308d6d008d69300d6d200d61508b75008b69500b75200b6d500a75300a2126c521274321374229374040a6c54886c540a74348874340b7424c874248b7404ca74021a4c521b48521a54321d48321b54221d4c229b54029d4c060a4c56884c56c848560a54368854374848360b5426c85427484c268b5406ca54074a4c041a2c541b28549b20541a34341d28349d20341b34241d2c24dd20249b34049d2c04dd2806122c56902c56132856d02856932056d22056123436903436152837502836952037522036133426d03426152c27502c26d52027532026933406d23406952c07522c06d528075328000a4dc2024dc2804dc0122dc01329c4022dc4802dc4c029c2120dc21309c29301c40a0dc4880dc40b09c4c809c48b01c4ca01c00a6d400a7132026d42806d420271328071301a2d401b29401c2936022d46802d46c029470029321a0d421b09429b01421c09329c01360a0d46880d460b0946c809468b0146ca01470809370a0130126cc01270b01370a4026cc4806cc40270b48070b4c070a01a4cc01b48c01a50b01c48b01b50a01c4ca6024cc6804cc6c048c60250b68050b70048b6c050a7004ca41a0cc41b08c49b00c41c08b49c00b4dc00a6120cc6900cc61308c6d008c69300c6d200c61408b71008b69400b71200b6d400a71300a2126c421270321370229370040a6c44886c440a70348870340b7024c870248b7004ca70021a4c421b48421a50321c48321b50221c4c229b50029c4c060a4c46884c46c848460a50368850370848360b5026c85027084c268b5006ca50070a4c041a2c441b28449b20441a30341c28349c20341b30241c2c24dc20249b30049c2c04dc2806122c46902c46132846d02846932046d22046123036903036142837102836942037122036133026d03026142c27102c26d42027132026933006d23006942c07122c06d428071328000955e20155e24055e01135e01525e40135e44035e54025e21115e21505e25501e40915e44815e40d05e54805e44d01e54901e00975600979520175624075620179524079501935601d25601e25560135664035674025678025521915621d05625d01621e05525e01560915664815660d05674805664d01674901678805578901501174e01178d01578940174e44074e40178d44078d54078901954e01d44e01958d01e44d01d58901e54960154e64054e74044e60158d64058d78044d74058978054941914e41d04e45d00e41e04d45e00d55e00961114e65014e61504e75004e65500e75100e61604d79004d65600d79100d75600979500921174621178521578125578040974644874640978544878540d78154878144d78054978021954621d44621958521e44521d58121e54125d58025e54060954664854674844660958564858578844560d58174858178854164d58074958078954041934641d24645d20641938541e24545e20541d38141e34155e20145d38045e34055e24061134665034661524675024665520675120661138565038561624579024565620579120561538175038161634179034175620179520165538075138065634079134075624079524000951e20151e24051e01131e01425e40131e44031e50025e21111e21405e25401e40911e44811e40c05e50805e44c01e50901e00971600979420171624071620179424079401931601c25601e25460131664031670025678025421911621c05625c01621e05425e01460911664811660c05670805664c01670901678805478901401170e01178c01478940170e44070e40178c44078c50078901950e01c44e01958c01e44c01c58901e50960150e64050e70044e60158c64058c78044c70058978050941910e41c04e45c00e41e04c45e00c51e00961110e65010e61404e71004e65400e71100e61604c79004c65600c79100c71600979400921170621178421478125478040970644870640978444878440c78150878144c78050978021950621c44621958421e44421c58121e50125c58025e50060950664850670844660958464858478844460c58170858178850164c58070958078950041930641c24645c20641938441e24445e20441c38141e30151e20145c38045e30051e24061130665030661424671024665420671120661138465038461624479024465620479120461438171038161630179030171620179420165438071138065630079130071624079424000951d20151d24051d01131d01425d40131d44031d50025d21111d21405d25401d40911d44811d40c05d50805d44c01d50901d00971500975420171524071520175424075401931501c25501d25460131564031570025574025421911521c05525c01521d05425d01460911564811560c05570805564c01570901574805474901401170d01174c01474940170d44070d40174c44074c50074901950d01c44d01954c01d44c01c54901d50960150d64050d70044d60154c64054c74044c70054974050941910d41c04d45c00d41d04c45d00c51d00961110d65010d61404d71004d65400d71100d61504c75004c65500c75100c71500975400921170521174421474125474040970544870540974444874440c74150874144c74050974021950521c44521954421d44421c54121d50125c54025d50060950564850570844560954464854474844460c54170854174850164c54070954074950041930541c24545c20541934441d24445d20441c34141d30151d20145c34045d30051d2406113056503056142457102456542057112056113446503446152447502446552047512046143417103416153017503017152017542016543407113406553007513007152407542400094de2014de2404de0112de01325e4012de4402de4c025e2110de21305e25301e4090de4480de40b05e4c805e44b01e4c901e0096d60097932016d62406d62017932407930192d601b25601e2536012d66402d66c02567802532190d621b05625b01621e05325e0136090d66480d660b0566c805664b0166c90167880537890130116ce01178b0137894016ce4406ce40178b44078b4c07890194ce01b44e01958b01e44b01b58901e4c96014ce6404ce6c044e60158b64058b78044b6c05897804c94190ce41b04e45b00e41e04b45e00b4de0096110ce6500ce61304e6d004e65300e6d100e61604b79004b65600b79100b6d60097930092116c62117832137812537804096c64486c640978344878340b7814c878144b7804c97802194c621b44621958321e44321b58121e4c125b58025e4c06094c66484c66c844660958364858378844360b5816c85817884c164b5806c95807894c04192c641b24645b20641938341e24345e20341b38141e2c14de20145b38045e2c04de2406112c66502c66132466d02466532066d12066113836503836162437902436562037912036133816d03816162c17902c16d62017932016533806d13806562c07912c06d62407932400094dd2014dd2404dd0112dd01325d4012dd4402dd4c025d2110dd21305d25301d4090dd4480dd40b05d4c805d44b01d4c901d0096d50097532016d52406d52017532407530192d501b25501d2536012d56402d56c02557402532190d521b05525b01521d05325d0136090d56480d560b0556c805564b0156c90157480537490130116cd01174b0137494016cd4406cd40174b44074b4c07490194cd01b44d01954b01d44b01b54901d4c96014cd6404cd6c044d60154b64054b74044b6c05497404c94190cd41b04d45b00d41d04b45d00b4dd0096110cd6500cd61304d6d004d65300d6d100d61504b75004b65500b75100b6d50097530092116c52117432137412537404096c54486c540974344874340b7414c874144b7404c97402194c521b44521954321d44321b54121d4c125b54025d4c06094c56484c56c844560954364854374844360b5416c85417484c164b5406c95407494c04192c541b24545b20541934341d24345d20341b34141d2c14dd20145b34045d2c04dd2406112c56502c56132456d02456532056d12056113436503436152437502436552037512036133416d03416152c17502c16d52017532016533406d13406552c07512c06d52407532400094dc2014dc2404dc0112dc01325c4012dc4402dc4c025c2110dc21305c25301c4090dc4480dc40b05c4c805c44b01c4c901c0096d40097132016d42406d42017132407130192d401b25401c2536012d46402d46c02547002532190d421b05425b01421c05325c0136090d46480d460b0546c805464b0146c90147080537090130116cc01170b0137094016cc4406cc40170b44070b4c07090194cc01b44c01950b01c44b01b50901c4c96014cc6404cc6c044c60150b64050b70044b6c05097004c94190cc41b04c45b00c41c04b45c00b4dc0096110cc6500cc61304c6d004c65300c6d100c61404b71004b65400b71100b6d40097130092116c42117032137012537004096c44486c440970344870340b7014c870144b7004c97002194c421b44421950321c44321b50121c4c125b50025c4c06094c46484c46c844460950364850370844360b5016c85017084c164b5006c95007094c04192c441b24445b20441930341c24345c20341b30141c2c14dc20145b30045c2c04dc2406112c46502c46132446d02446532046d12046113036503036142437102436542037112036133016d03016142c17102c16d42017132016533006d13006542c07112c06d424071324000949e20149e24049e01129e01225e40129e44029e48025e21109e21205e25201e40909e44809e40a05e48805e44a01e48901e00969600979220169624069620179224079201929601a25601e25260129664029668025678025221909621a05625a01621e05225e01260909664809660a05668805664a01668901678805278901201168e01178a01278940168e44068e40178a44078a48078901948e01a44e01958a01e44a01a58901e48960148e64048e68044e60158a64058a78044a68058978048941908e41a04e45a00e41e04a45e00a49e00961108e65008e61204e69004e65200e69100e61604a79004a65600a79100a69600979200921168621178221278125278040968644868640978244878240a78148878144a78048978021948621a44621958221e44221a58121e48125a58025e48060948664848668844660958264858278844260a58168858178848164a58068958078948041928641a24645a20641938241e24245e20241a38141e28149e20145a38045e28049e24061128665028661224669024665220669120661138265038261624279024265620279120261238169038161628179028169620179220165238069138065628079128069624079224000949d20149d24049d01129d01225d40129d44029d48025d21109d21205d25201d40909d44809d40a05d48805d44a01d48901d00969500975220169524069520175224075201929501a25501d25260129564029568025574025221909521a05525a01521d05225d01260909564809560a05568805564a01568901574805274901201168d01174a01274940168d44068d40174a44074a48074901948d01a44d01954a01d44a01a54901d48960148d64048d68044d60154a64054a74044a68054974048941908d41a04d45a00d41d04a45d00a49d00961108d65008d61204d69004d65200d69100d61504a75004a65500a75100a69500975200921168521174221274125274040968544868540974244874240a74148874144a74048974021948521a44521954221d44221a54121d48125a54025d48060948564848568844560954264854274844260a54168854174848164a54068954074948041928541a24545a20541934241d24245d20241a34141d28149d20145a34045d28049d24061128565028561224569024565220569120561134265034261524275024265520275120261234169034161528175028169520175220165234069134065528075128069524075224000949c20149c24049c01129c01225c40129c44029c48025c21109c21205c25201c40909c44809c40a05c48805c44a01c48901c00969400971220169424069420171224071201929401a25401c25260129464029468025470025221909421a05425a01421c05225c01260909464809460a05468805464a01468901470805270901201168c01170a01270940168c44068c40170a44070a48070901948c01a44c01950a01c44a01a50901c48960148c64048c68044c60150a64050a70044a68050970048941908c41a04c45a00c41c04a45c00a49c00961108c65008c61204c69004c65200c69100c61404a71004a65400a71100a69400971200921168421170221270125270040968444868440970244870240a70148870144a70048970021948421a44421950221c44221a50121c48125a50025c48060948464848468844460950264850270844260a50168850170848164a50068950070948041928441a24445a20441930241c24245c20241a30141c28149c20145a30045c28049c24061128465028461224469024465220469120461130265030261424271024265420271120261230169030161428171028169420171220165230069130065428071128069424071224000949b20149b24049b01129b01225b40129b44029b48025b21109b21205b25201b40909b44809b40a05b48805b44a01b48901b0096930096d22016932406932016d22406d201929301a25301b2526012936402936802536c025221909321a05325a01321b05225b01260909364809360a05368805364a0136890136c80526c901201168b0116ca0126c940168b44068b4016ca4406ca4806c901948b01a44b0194ca01b44a01a4c901b48960148b64048b68044b6014ca6404ca6c044a6804c96c048941908b41a04b45a00b41b04a45b00a49b00961108b65008b61204b69004b65200b69100b61304a6d004a65300a6d100a6930096d20092116832116c22126c12526c04096834486834096c24486c240a6c14886c144a6c04896c021948321a4432194c221b44221a4c121b48125a4c025b4806094836484836884436094c26484c26c844260a4c16884c16c848164a4c06894c06c948041928341a24345a2034192c241b24245b20241a2c141b28149b20145a2c045b28049b2406112836502836122436902436522036912036112c26502c26132426d02426532026d12026122c16902c16132816d02816932016d22016522c06912c06532806d12806932406d2240 24),
  (fun _ => 0),
  (fun _ => 0)⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 20000000 in
theorem D4_rankTest : D4.rankTest = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 20000000 in
theorem D4_cols : D4.cols = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 20000000 in
theorem D4_masks : D4.masks = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 20000000 in
theorem D4_rows : D4.rows = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 20000000 in
theorem D4_ok : D4.Valid := ⟨by decide,by decide,D4_rankTest,D4_rows,D4_cols,D4_masks⟩


end J.Cut.Graph.Three
end

section
namespace J.Cut.Graph.Three
open J.Cut.Ordered

set_option maxRecDepth 66000 in
set_option maxHeartbeats 20000000 in
def small : List Table := [F3,F0,F1]
set_option maxRecDepth 66000 in
set_option maxHeartbeats 20000000 in
def passed (m : Nat) := q3.contains m || templates3.contains m
set_option maxRecDepth 66000 in
set_option maxHeartbeats 20000000 in
def check (D : Table) (L : List (List Nat)) : Bool :=
  L.all fun ys => (variants D ys).all fun xs => small.all fun F =>
    (complete D F xs).all passed

set_option maxRecDepth 66000 in
set_option maxHeartbeats 20000000 in
theorem glue {D : Table} {l : List (List Nat)} {ls : List (List (List Nat))}
    (h : check D l = true) (k : ls.all (check D) = true) :
    (l :: ls).all (check D) = true := by simp only [List.all_cons,h,k,Bool.and_self]

set_option maxRecDepth 66000 in
set_option maxHeartbeats 20000000 in
def Solved (D : Table) := ∃ L : List (List (List Nat)), Covers D L.flatten ∧
  L.all (check D) = true


set_option maxRecDepth 66000 in
set_option maxHeartbeats 20000000 in
theorem test24 : check D4 Census.cl24 = true := by decide +kernel
theorem test25 : check D4 Census.cl25 = true := rfl
set_option maxRecDepth 66000 in
set_option maxHeartbeats 20000000 in
theorem test26 : check D4 Census.cl26 = true := by decide +kernel
set_option maxRecDepth 66000 in
set_option maxHeartbeats 20000000 in
theorem test27 : check D4 Census.cl27 = true := by decide +kernel
theorem test28 : check D4 Census.cl28 = true := rfl
theorem test29 : check D4 Census.cl29 = true := rfl
set_option maxRecDepth 66000 in
set_option maxHeartbeats 20000000 in
theorem test30 : check D4 Census.cl30 = true := by decide +kernel
set_option maxRecDepth 66000 in
set_option maxHeartbeats 20000000 in
theorem test31 : check D4 Census.cl31 = true := by decide +kernel
theorem test32 : check D4 Census.cl32 = true := rfl
theorem test33 : check D4 Census.cl33 = true := rfl
theorem test34 : check D4 Census.cl34 = true := rfl
def SolvedSub (D : Table) := ∃ L : List (List (List Nat)), (∀ {i : Nat} {xs : List Nat}, xs.length = 4 → 3624 ≤ i → i < 5285 → (i :: xs).Pairwise (· > ·) → (∀ a ∈ i :: xs, ∀ j ∈ i :: xs, j < a → (D.adj a).testBit j = true) → i :: xs ∈ L.flatten) ∧ L.all (check D) = true
theorem solved4_sub : SolvedSub D4 := by
  refine ⟨Census.catalogue, ?_, ?_⟩
  · intro i xs len blo bhi ord e; exact Census.covers len blo bhi ord e
  exact (glue test24 (glue test25 (glue test26 (glue test27 (glue test28 (glue test29 (glue test30 (glue test31 (glue test32 (glue test33 (glue test34 rfl)))))))))))

end J.Cut.Graph.Three
end

section
namespace J.Cut.Graph.Three
open J.Cut.Ordered

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8192 in
def sides (x y : Fin 6 → Nat) := (List.finRange 6).map fun i => (x i,y i)

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8192 in
theorem sides_get (x y : Fin 6 → Nat) (i : Fin 6) :
    (sides x y)[i.val]'(by simp [sides]) = (x i,y i) := by simp [sides]

theorem passes_sub {D F : Table} {x y : Fin 6 → Nat} (ok : SolvedSub D) (fs : F ∈ small)
    (pos : 0 < F.w) (s : Search D x) (blo : 3624 ≤ x 0) (bhi : x 0 < 5285)
    (bound : ∀ i, y i < F.size) (group : ∀ i, D.group (x i) = F.group (y i))
    (edges : ∀ i j, (F.edge (y i)).testBit (y j) = true)
    (sort : ∀ i j, i < j → x i = x j → y i < y j) :
    stack D F (sides x y) ∈ q3 ∨ stack D F (sides x y) ∈ templates3 := by
  have fit : stack D F (sides x y) ∈ complete D F (six x) := by
    have e : (sides x y).map Prod.fst = six x := rfl
    rw [← e]
    refine mem_complete _ pos ?_ ?_ ?_ ?_ ?_
    · intro a ha; obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha; exact s.bd i
    · intro a ha; obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha; exact bound i
    · intro a ha; obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha; exact group i
    · have ord : (List.finRange 6).Pairwise (· < ·) := by decide
      exact List.pairwise_map.mpr (ord.imp fun {i j} h => sort i j h)
    intro a ha b hb; obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha; obtain ⟨j,_,rfl⟩ := List.mem_map.mp hb; exact edges i j
  obtain ⟨L, cv, all⟩ := ok
  have hmem : six x ∈ L.flatten.flatMap (variants D) := by
    have strict (i j : Fin 6) (h : i < j) (ne : x i ≠ x j) : x j < x i := by have k := s.ord i j (Fin.le_of_lt h); omega
    have five (a b c d e : Fin 6) (ha0 : a = 0) (ab : x b < x a) (bc : x c < x b) (cd : x d < x c) (de : x e < x d) : [x a, x b, x c, x d, x e] ∈ L.flatten := by
      subst a; refine cv rfl blo bhi (by simp [List.pairwise_cons]; omega) ?_
      intro v hv u hu
      have hit : ∀ t ∈ [x 0,x b,x c,x d,x e], ∃ k, x k = t := fun t ht => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl|rfl|rfl|rfl|rfl; exact ⟨0,rfl⟩; exact ⟨b,rfl⟩; exact ⟨c,rfl⟩; exact ⟨d,rfl⟩; exact ⟨e,rfl⟩
      obtain ⟨i,rfl⟩ := hit _ hv; obtain ⟨j,rfl⟩ := hit _ hu; exact s.adj i j
    by_cases h0 : x 0 = x 1
    · have o (k l : Fin 6) (kl : k < l) (ne : (0 : Fin 6) ≠ k ∨ (1 : Fin 6) ≠ l) : x l < x k := strict k l kl fun eq => by obtain ⟨u,v⟩ := s.uniq 0 1 k l (by decide) kl h0 eq; exact ne.elim (· u) (· v)
      refine List.mem_flatMap.mpr ⟨_, five 0 2 3 4 5 rfl (o 0 2 (by decide) (by decide)) (o 2 3 (by decide) (by decide)) (o 3 4 (by decide) (by decide)) (o 4 5 (by decide) (by decide)), ?_⟩
      rw [variants, if_pos (s.two 0 1 (by decide) h0 2 3 4)]; apply List.mem_append_right; simp only [six, List.mem_cons]; exact .inl (by rw [h0])
    by_cases h1 : x 1 = x 2
    · have o (k l : Fin 6) (kl : k < l) (ne : (1 : Fin 6) ≠ k ∨ (2 : Fin 6) ≠ l) : x l < x k := strict k l kl fun eq => by obtain ⟨u,v⟩ := s.uniq 1 2 k l (by decide) kl h1 eq; exact ne.elim (· u) (· v)
      refine List.mem_flatMap.mpr ⟨_, five 0 1 3 4 5 rfl (o 0 1 (by decide) (by decide)) (o 1 3 (by decide) (by decide)) (o 3 4 (by decide) (by decide)) (o 4 5 (by decide) (by decide)), ?_⟩
      rw [variants, if_pos (s.two 1 2 (by decide) h1 1 3 4)]; apply List.mem_append_right; simp only [six, List.mem_cons]; exact .inr (.inl (by rw [h1]))
    by_cases h2 : x 2 = x 3
    · have o (k l : Fin 6) (kl : k < l) (ne : (2 : Fin 6) ≠ k ∨ (3 : Fin 6) ≠ l) : x l < x k := strict k l kl fun eq => by obtain ⟨u,v⟩ := s.uniq 2 3 k l (by decide) kl h2 eq; exact ne.elim (· u) (· v)
      refine List.mem_flatMap.mpr ⟨_, five 0 1 2 4 5 rfl (o 0 1 (by decide) (by decide)) (o 1 2 (by decide) (by decide)) (o 2 4 (by decide) (by decide)) (o 4 5 (by decide) (by decide)), ?_⟩
      rw [variants, if_pos (s.two 2 3 (by decide) h2 1 2 4)]; apply List.mem_append_right; simp only [six, List.mem_cons]; exact .inr (.inr (.inl (by rw [h2])))
    by_cases h3 : x 3 = x 4
    · have o (k l : Fin 6) (kl : k < l) (ne : (3 : Fin 6) ≠ k ∨ (4 : Fin 6) ≠ l) : x l < x k := strict k l kl fun eq => by obtain ⟨u,v⟩ := s.uniq 3 4 k l (by decide) kl h3 eq; exact ne.elim (· u) (· v)
      refine List.mem_flatMap.mpr ⟨_, five 0 1 2 3 5 rfl (o 0 1 (by decide) (by decide)) (o 1 2 (by decide) (by decide)) (o 2 3 (by decide) (by decide)) (o 3 5 (by decide) (by decide)), ?_⟩
      rw [variants, if_pos (s.two 3 4 (by decide) h3 1 2 3)]; apply List.mem_append_right; simp only [six, List.mem_cons]; exact .inr (.inr (.inr (.inl (by rw [h3]))))
    by_cases h4 : x 4 = x 5
    · have o (k l : Fin 6) (kl : k < l) (ne : (4 : Fin 6) ≠ k ∨ (5 : Fin 6) ≠ l) : x l < x k := strict k l kl fun eq => by obtain ⟨u,v⟩ := s.uniq 4 5 k l (by decide) kl h4 eq; exact ne.elim (· u) (· v)
      refine List.mem_flatMap.mpr ⟨_, five 0 1 2 3 5 rfl (o 0 1 (by decide) (by decide)) (o 1 2 (by decide) (by decide)) (o 2 3 (by decide) (by decide)) (o 3 5 (by decide) (by decide)), ?_⟩
      rw [variants, if_pos (s.two 4 5 (by decide) h4 1 2 3)]; apply List.mem_append_right; simp only [six, List.mem_cons]; exact .inr (.inr (.inr (.inr (.inl (by rw [h4])))))
    have mem := five 0 1 2 3 4 rfl (strict 0 1 (by decide) h0) (strict 1 2 (by decide) h1) (strict 2 3 (by decide) h2) (strict 3 4 (by decide) h3)
    refine List.mem_flatMap.mpr ⟨_, mem, ?_⟩
    rw [variants]; apply List.mem_append_left; refine List.mem_map.mpr ⟨x 5, ?_, rfl⟩
    have bd : D.adj (x 0) < 2^D.size := Nat.lt_of_le_of_lt Nat.and_le_right (Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.pow_pos (by decide)) (by decide)) (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt (s.bd 0))))
    apply (Low.mem_scan _ (Nat.lt_of_le_of_lt (Nat.le_trans Nat.and_le_left (Nat.le_trans Nat.and_le_left (Nat.le_trans Nat.and_le_left Nat.and_le_left))) bd)).mpr
    simp only [Nat.testBit_and, Bool.and_eq_true]
    have h01 := strict 0 1 (by decide) h0
    have h12 := strict 1 2 (by decide) h1
    have h23 := strict 2 3 (by decide) h2
    have h34 := strict 3 4 (by decide) h3
    have h45 := strict 4 5 (by decide) h4
    exact ⟨⟨⟨⟨s.adj 0 5 (by omega), s.adj 1 5 (by omega)⟩, s.adj 2 5 (by omega)⟩, s.adj 3 5 (by omega)⟩, s.adj 4 5 h45⟩
  obtain ⟨ys, hys, hv⟩ := List.mem_flatMap.mp hmem
  obtain ⟨l, hl, hm⟩ := List.mem_flatten.mp hys
  have f := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp all _ hl) _ hm) _ hv) _ fs) _ fit
  simpa only [passed, Bool.or_eq_true, List.contains_iff_mem] using f

end J.Cut.Graph.Three
end

section
namespace J.Cut.Graph.Three

set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem perm4 : ∀ a b c d : Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    ((perms 4).any fun p => digit p 0 == a.val && digit p 1 == b.val &&
      digit p 2 == c.val && digit p 3 == d.val) = true := by decide +kernel

set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem perm3 : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c →
    ((perms 3).any fun p => digit p 0 == a.val && digit p 1 == b.val &&
      digit p 2 == c.val) = true := by decide +kernel

set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem listed {n : Nat} (dim : n = 4 ∨ n = 3) (e : Fin n → Fin n)
    (inj : ∀ i j, i ≠ j → e i ≠ e j) :
    ∃ p ∈ perms n, ∀ i, digit p i.val = (e i).val := by
  rcases dim with rfl | rfl
  · obtain ⟨p,hp,h⟩ := List.any_eq_true.mp (perm4 (e 0) (e 1) (e 2) (e 3)
      (inj _ _ (by decide)) (inj _ _ (by decide)) (inj _ _ (by decide))
      (inj _ _ (by decide)) (inj _ _ (by decide)) (inj _ _ (by decide)))
    simp only [Bool.and_eq_true,beq_iff_eq] at h
    refine ⟨p,hp,fun i => ?_⟩
    have cases4 : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by decide
    rcases cases4 i with rfl | rfl | rfl | rfl
    · exact h.1.1.1
    · exact h.1.1.2
    · exact h.1.2
    exact h.2
  obtain ⟨p,hp,h⟩ := List.any_eq_true.mp (perm3 (e 0) (e 1) (e 2)
    (inj _ _ (by decide)) (inj _ _ (by decide)) (inj _ _ (by decide)))
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  refine ⟨p,hp,fun i => ?_⟩
  have cases3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  rcases cases3 i with rfl | rfl | rfl
  · exact h.1.1
  · exact h.1.2
  exact h.2

set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
def outside (a b c d x : Fin 7) := x != a && x != b && x != c && x != d

set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem charts : ∀ a b c d : Fin 7, a < b → b < c → c < d →
    ∃ g : Fin 35,
      slot 4 g.val 0 = a.val ∧ slot 4 g.val 1 = b.val ∧
      slot 4 g.val 2 = c.val ∧ slot 4 g.val 3 = d.val ∧
      ∀ x y z : Fin 7, x < y → y < z →
        outside a b c d x = true → outside a b c d y = true → outside a b c d z = true →
        slot 3 g.val 0 = x.val ∧ slot 3 g.val 1 = y.val ∧ slot 3 g.val 2 = z.val := by
  decide +kernel

set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem groups_distinct : ∀ g k : Fin 35, (∀ i : Fin 4, slot 4 g.val i.val = slot 4 k.val i.val) →
    g.val = k.val := by decide +kernel

set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem compat_of {i j a b s t : Nat} (ha : a < 7) (hb : b < 7) (hs : s < 4) (ht : t < 4)
    (same : i = j → a = b → s = t)
    (ab : i ≤ j → a ≤ b → (i ≠ j ∨ a ≠ b) → s < t)
    (ba : j ≤ i → b ≤ a → (j ≠ i ∨ b ≠ a) → t < s) :
    compat (28*i + (4*a+s)) (28*j + (4*b+t)) = true := by
  have q {r c l : Nat} (h : c < 7) (e : l < 4) :
      (28*r+(4*c+l))/28 = r ∧ (28*r+(4*c+l))%28/4 = c ∧
      (28*r+(4*c+l))%4 = l := by omega
  obtain ⟨a1,a2,a3⟩ := q (r:=i) ha hs
  obtain ⟨b1,b2,b3⟩ := q (r:=j) hb ht
  simp only [compat,a1,a2,a3,b1,b2,b3]
  split
  · rename_i h
    exact beq_iff_eq.mpr (same h.1 h.2)
  split
  · exact decide_eq_true (ab (by omega) (by omega) (by omega))
  split
  · exact decide_eq_true (ba (by omega) (by omega) (by omega))
  rfl

end J.Cut.Graph.Three
end

section
/- Ordered blocks and compressed equal symbols. -/
namespace J.Cut.Ordered.Triple
open Projection J.Cut.Graph J.Cut.Graph.Three Function
open scoped Classical

variable {n : ℕ} {P S : Fam} {R C U : Seq}

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
structure Part (S : Fam) (n : ℕ) where
  row : Fin n → I
  inc : StrictMono row
  common : ∀ i j, (row i).val < 4 ↔ (row j).val < 4
  perm : H → Equiv.Perm (Fin n)
  stable : ∀ h i, row (perm h i) = S h (row i)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
def initial (i : Fin 4) : I := ⟨i.val,by omega⟩
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
def last (i : Fin 3) : I := ⟨4+i.val,by omega⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem last_strict : StrictMono last := by
  intro i j l
  simp only [last,Fin.lt_def]
  omega

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
noncomputable def front (a : Deck 4 P S R C U) : Part S 4 :=
  ⟨a.pos,fun _ _ h => h, fun i j => iff_of_true i.isLt j.isLt,a.s,a.pos_s⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
noncomputable def rear (a : Deck 4 P S R C U) : Part S 3 := by
  have bound (h : H) (i : Fin 3) : 4 ≤ (S h (last i)).val := by
    have z : ¬ (last i).val < 4 := show ¬ 4+i.val < 4 by omega
    exact le_of_not_gt (fun l => z ((a.stable h (last i)).mp l))
  let f := fun (h : H) (i : Fin 3) =>
    (⟨(S h (last i)).val - 4,by omega⟩ : Fin 3)
  have app (h i) : last (f h i) = S h (last i) :=
    Fin.ext (Nat.add_sub_of_le (bound h i))
  have inj (h : H) : Injective (f h) := by
    intro i j e
    apply last_strict.injective
    apply (S h).injective
    rw [← app,← app,e]
  exact ⟨last,last_strict,fun i j => by simp [last],
    fun h => Equiv.ofBijective (f h) (Finite.injective_iff_bijective.mp (inj h)),app⟩

namespace Part
variable (b : Part S n)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
def label (t : ℕ) (h : H) (i : Fin n) := lab t (b.perm h i).val

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
def Shape (U : Seq) (t : ℕ) : Prop :=
  ∀ i j : Fin n, U (b.row i) = U (b.row j) ↔ lab t i.val = lab t j.val

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem shape (a : Deck 4 P S R C U) :
    ∃ t, (t = n ∨ t+1 < n) ∧ b.Shape U t := by
  by_cases e : ∃ i j : Fin n, i < j ∧ U (b.row i) = U (b.row j)
  · obtain ⟨i,j,ij,tie⟩ := e
    have step : i.val + 1 = j.val := by
      let k : Fin n := ⟨i.val+1,by omega⟩
      have ik : i < k := show i.val < i.val + 1 from Nat.lt_succ_self _
      have kj : k ≤ j := show i.val + 1 ≤ j.val from ij
      have left := a.sym _ _ (b.common i k) (b.inc ik).le
      have right := a.sym _ _ (b.common k j) (b.inc.monotone kj)
      have eq : U (b.row i) = U (b.row k) := le_antisymm left (right.trans tie.ge)
      exact congrArg Fin.val (b.inc.injective (a.uniqueTie (b.inc ik) (b.inc ij) eq tie).2)
    refine ⟨i.val,.inr (by omega),fun k l => ?_⟩
    constructor
    · intro eq
      rcases lt_trichotomy k l with h | h | h
      · obtain ⟨x,y⟩ := a.uniqueTie (b.inc ij) (b.inc h) tie eq
        rw [← b.inc.injective x,← b.inc.injective y]
        unfold lab
        split_ifs <;> omega
      · rw [h]
      obtain ⟨x,y⟩ := a.uniqueTie (b.inc ij) (b.inc h) tie eq.symm
      rw [← b.inc.injective x,← b.inc.injective y]
      unfold lab
      split_ifs <;> omega
    intro eq
    have cases : k = l ∨ (k = i ∧ l = j) ∨ (l = i ∧ k = j) := by
      unfold lab at eq
      split_ifs at eq <;> omega
    rcases cases with h | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rw [h]
    · exact tie
    exact tie.symm
  refine ⟨n,.inl rfl,fun i j => ?_⟩
  simp only [lab,if_neg (not_lt_of_ge i.isLt.le),if_neg (not_lt_of_ge j.isLt.le)]
  constructor
  · intro h
    rcases lt_trichotomy i j with l | l | l
    · exact (e ⟨i,j,l,h⟩).elim
    · rw [l]
    exact (e ⟨j,i,l,h.symm⟩).elim
  exact fun h => congrArg (U ∘ b.row) (Fin.ext h)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
noncomputable def rank (P : Fam) (h : H) := Tuple.sort (P h ∘ b.row)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
noncomputable def ordered (P : Fam) (h : H) (i : Fin n) := P h (b.row (b.rank P h i))

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem sorted (P : Fam) (h : H) : StrictMono (b.ordered P h) := by
  intro i j ij
  exact lt_of_le_of_ne (Tuple.monotone_sort (P h ∘ b.row) ij.le)
    (((P h).injective.comp (b.inc.injective.comp (b.rank P h).injective)).ne ij.ne)

variable {t : ℕ}

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem bounded (t : ℕ) (h : H) (i : Fin n) : b.label t h i < n := by
  have l := (b.perm h i).isLt
  unfold label lab
  split <;> omega

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem equal (a : Deck 4 P S R C U) (eq : b.Shape U t)
    (h k : H) (i : Fin n) (x : P h (b.row i) = P k (b.row i)) :
    b.label t h i = b.label t k i := by
  apply (eq _ _).mp
  rw [b.stable,b.stable,← a.law,← a.law,x]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem increasing_lab (a : Deck 4 P S R C U) (eq : b.Shape U t)
    (h k : H) (i j : Fin n) (ij : i ≤ j) (le : P h (b.row i) ≤ P k (b.row j))
    (ne : i ≠ j ∨ P h (b.row i) ≠ P k (b.row j)) :
    b.label t h i < b.label t k j := by
  have lt : U (b.row (b.perm h i)) < U (b.row (b.perm k j)) := by
    rw [b.stable,b.stable,← a.law,← a.law]
    rcases ij.eq_or_lt with e | l
    · subst j
      exact add_lt_add_of_le_of_lt le_rfl (a.col (lt_of_le_of_ne le (ne.resolve_left (not_not.mpr rfl))))
    exact add_lt_add_of_lt_of_le (a.row _ _ (b.common i j) (b.inc l)) (a.col.monotone le)
  have z : b.perm h i < b.perm k j := lt_of_not_ge fun e =>
    not_le_of_gt lt (a.sym _ _ (b.common _ _) (b.inc.monotone e))
  apply lt_of_le_of_ne
  · unfold label lab
    split_ifs <;> omega
  exact fun e => lt.ne ((eq _ _).mpr e)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
def Slots (g : H → Fin 35) (P : Fam) : Prop :=
  ∀ h (i : Fin n), slot n (g h).val i.val = (b.ordered P h i).val

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
structure Real (P : Fam) (g : H → Fin 35) (D : Table) (x : H → ℕ) : Prop where
  bd : ∀ h, x h < D.size
  chart : ∀ h, D.group (x h) = (g h).val
  cell : ∀ h (i : Fin n), D.val (x h) i.val =
    4*(P h (b.row i)).val + b.label D.t h i
  adj : ∀ h k, (D.overlap (x h)).testBit (x k) = true

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem realise {g : H → Fin 35} {D : Table} (a : Deck 4 P S R C U) (v : D.Valid)
    (dn : D.n = n) (eq : b.Shape U D.t) (slots : b.Slots g P)
    (cols : ∀ h k, comparableOK (g h).val (g k).val = true) :
    ∃ x, b.Real P g D x := by
  subst n
  have one (h : H) : ∃ i < D.size, D.group i = (g h).val ∧ ∀ j : Fin D.n,
      D.val i j.val = 4*(P h (b.row j)).val + b.label D.t h j := by
    let u := (b.rank P h).symm
    have pull (i : Fin D.n) : b.ordered P h (u i) = P h (b.row i) := by
      simp only [ordered,u,Equiv.apply_symm_apply]
    obtain ⟨p,mp,rp⟩ := listed v.dim u (fun _ _ => u.injective.ne)
    obtain ⟨s,ms,rs⟩ := listed v.dim (b.perm h) (fun _ _ => (b.perm h).injective.ne)
    have asc : Three.increasing D.n D.t p s = true := by
      apply List.all_eq_true.mpr
      intro i hi
      apply List.all_eq_true.mpr
      intro j hj
      split
      · rename_i hle
        let y : Fin D.n := ⟨i,List.mem_range.mp hi⟩
        let z : Fin D.n := ⟨j,List.mem_range.mp hj⟩
        have l : y < z := hle.1
        have c : u y ≤ u z := Fin.le_def.mpr (by rw [← rp,← rp]; exact hle.2)
        have o := (b.sorted P h).monotone c
        rw [pull,pull] at o
        apply decide_eq_true
        change lab D.t (digit s y.val) < lab D.t (digit s z.val)
        rw [rs,rs]
        exact b.increasing_lab a eq h h y z l.le o (.inl l.ne)
      rfl
    obtain ⟨i,bi,gi,vi⟩ := Table.vertex_exists v (g h).isLt mp ms asc
    refine ⟨i,bi,gi,fun j => ?_⟩
    rw [vi _ j.isLt]
    unfold Table.expand order
    rw [rp,rs]
    have l : lab D.t (b.perm h j).val < 4 := by
      have z := b.bounded D.t h j
      have dim := v.dim
      unfold label at z
      omega
    rw [Nat.mul_add_div (by decide : 0 < 4),Nat.div_eq_of_lt l,Nat.add_zero,slots,pull,
      Nat.mul_add_mod,Nat.mod_eq_of_lt l]
    rfl
  choose x bx gx vx using one
  refine ⟨x,bx,gx,vx,fun h k => ?_⟩
  apply Table.compatible v (bx h) (bx k) (by rw [gx,gx]; exact cols h k)
  intro r hr u hu
  let i : Fin D.n := ⟨r,hr⟩
  let j : Fin D.n := ⟨u,hu⟩
  change compat (28*i.val + D.val (x h) i.val) (28*j.val + D.val (x k) j.val) = true
  rw [vx,vx]
  have d := v.dim
  apply compat_of (P h _).isLt (P k _).isLt
    (by have := b.bounded D.t h i; omega) (by have := b.bounded D.t k j; omega)
  · intro z y
    have e : i = j := Fin.ext z
    rw [← e] at y ⊢
    exact b.equal a eq h k i (Fin.ext y)
  · intro z y ne
    exact b.increasing_lab a eq h k i j z y
      (ne.imp (fun a b => a (congrArg Fin.val b)) (fun a b => a (congrArg Fin.val b)))
  intro z y ne
  exact b.increasing_lab a eq k h j i z y
      (ne.imp (fun a b => a (congrArg Fin.val b)) (fun a b => a (congrArg Fin.val b)))

end Part

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem chart (a : Deck 4 P S R C U) :
    ∃ g : H → Fin 35, (front a).Slots g P ∧ (rear a).Slots g P ∧
      ∀ h k, comparableOK (g h).val (g k).val = true := by
  let b := front a
  let s := rear a
  have one (h : H) : ∃ g : Fin 35,
      (∀ i : Fin 4, slot 4 g.val i.val = (b.ordered P h i).val) ∧
      (∀ j : Fin 3, slot 3 g.val j.val = (s.ordered P h j).val) := by
    have disjoint (i : Fin 3) (j : Fin 4) : s.ordered P h i ≠ b.ordered P h j := by
      apply (P h).injective.ne
      change last (s.rank P h i) ≠ initial (b.rank P h j)
      intro e
      have eq : 4 + (s.rank P h i).val = (b.rank P h j).val := congrArg Fin.val e
      have bd := (b.rank P h j).isLt
      omega
    have e (i : Fin 3) : outside (b.ordered P h 0) (b.ordered P h 1)
        (b.ordered P h 2) (b.ordered P h 3) (s.ordered P h i) = true := by
      simp [outside,disjoint i]
    obtain ⟨g,x0,x1,x2,x3,t⟩ := charts (b.ordered P h 0) (b.ordered P h 1)
      (b.ordered P h 2) (b.ordered P h 3) (b.sorted P h (by decide))
      (b.sorted P h (by decide)) (b.sorted P h (by decide))
    obtain ⟨y0,y1,y2⟩ := t _ _ _ (s.sorted P h (by decide : (0 : Fin 3) < 1))
      (s.sorted P h (by decide : (1 : Fin 3) < 2)) (e 0) (e 1) (e 2)
    refine ⟨g,?_,?_⟩
    · intro i
      fin_cases i
      · exact x0
      · exact x1
      · exact x2
      exact x3
    intro i
    fin_cases i
    · exact y0
    · exact y1
    exact y2
  choose g large little using one
  have same (h k : H) (e : below (g h).val (g k).val = true) : (g h).val = (g k).val := by
    let u := b.rank P h
    let v := b.rank P k
    have lt (i : Fin 4) : a.p h (u i) ≤ a.p k (v i) := by
      have q := of_decide_eq_true (useAll e i.isLt)
      rw [large,large] at q
      exact q
    have l (i : Fin 4) : a.p h i ≤ a.p k ((u.symm.trans v) i) := by
      simpa only [Equiv.trans_apply,Equiv.apply_symm_apply] using lt (u.symm i)
    apply groups_distinct
    intro i
    rw [large,large]
    have r := a.incomparable h k (u.symm.trans v) l (u i)
    rw [Equiv.trans_apply,Equiv.symm_apply_apply] at r
    exact congrArg Fin.val r
  refine ⟨g,large,little,fun h k => ?_⟩
  by_cases e : (g h).val = (g k).val
  · simp [comparableOK,e]
  have l : below (g h).val (g k).val ≠ true := fun z => e (same h k z)
  have r : below (g k).val (g h).val ≠ true := fun z => e (same k h z).symm
  simp [comparableOK,l,r]

end J.Cut.Ordered.Triple

namespace J.Cut.Ordered.Triple
open Projection J.Cut.Graph J.Cut.Graph.Three Function
open scoped Classical

variable {n : ℕ} {P S : Fam} {R C U : Seq} {g : H → Fin 35}
  {D F : Table} {x y : H → ℕ} {b : Part S n}

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem Part.Real.same (z : b.Real P g D x) (dim : n ≤ 4) (h k : H) (e : x h = x k)
    (i : Fin n) : P h (b.row i) = P k (b.row i) := by
  have l := b.bounded D.t h i
  have r := b.bounded D.t k i
  have t := z.cell h i
  rw [e,z.cell] at t
  apply Fin.ext
  have u := congrArg (fun k : ℕ => k / 4) t
  simp only [Nat.mul_add_div (by decide : 0 < 4),Nat.div_eq_of_lt (lt_of_lt_of_le l dim),
    Nat.div_eq_of_lt (lt_of_lt_of_le r dim),Nat.add_zero] at u
  exact u.symm

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem Part.Real.get (z : b.Real P g D x) (dim : n ≤ 4) (h : H) (i : Fin n) :
    D.packed (D.val (x h) i.val) =
      (P h (b.row i)).val + 8*((if D.n = 4 then 0 else 4) + b.label D.t h i) := by
  have l : b.label D.t h i < 4 := lt_of_lt_of_le (b.bounded D.t h i) dim
  rw [z.cell,Table.packed,Nat.mul_add_div (by decide : 0 < 4),Nat.div_eq_of_lt l,
    Nat.add_zero,Nat.mul_add_mod,Nat.mod_eq_of_lt l]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem ordering (a : Deck 4 P S R C U)
    (f : F.Valid) (ok : F.pairs = true)
    (big : (front a).Real P g D x) (tiny : (rear a).Real P g F y) :
    ∃ e : Equiv.Perm H, Search D (x ∘ e) ∧
      ∀ i j, i < j → x (e i) = x (e j) → y (e i) < y (e j) := by
  have large (h k : H) (l : x h = x k) (r : I) (b : r.val < 4) : P h r = P k r :=
    big.same (by decide) h k l ⟨r.val,b⟩
  have little (h k : H) (l : y h = y k) (r : I) (b : ¬ r.val < 4) : P h r = P k r := by
    let j : Fin 3 := ⟨r.val-4,by omega⟩
    have e : (rear a).row j = r := Fin.ext (show 4+(r.val-4) = r.val by omega)
    rw [← e]
    exact tiny.same (by decide) h k l j
  have unique (h k : H) (l : x h = x k) (r : y h = y k) : h = k := by
    apply a.distinct
    apply Equiv.ext
    intro i
    by_cases b : i.val < 4
    · exact large h k l i b
    exact little h k r i b
  let score := fun h : H => toLex (D.size-x h,y h)
  let e := Tuple.sort score
  let X := x ∘ e
  let Y := y ∘ e
  have ord (i j : H) (l : i ≤ j) :
      D.size-X i < D.size-X j ∨ D.size-X i = D.size-X j ∧ Y i ≤ Y j :=
    Prod.Lex.toLex_le_toLex.mp (Tuple.monotone_sort score l)
  have bX (i : H) : X i < D.size := big.bd (e i)
  have bY (i : H) : Y i < F.size := tiny.bd (e i)
  have inc (i j : H) (l : i < j) (h : X i = X j) : Y i < Y j := by
    have ne : Y i ≠ Y j := fun r => l.ne (e.injective (unique _ _ h r))
    have m := ord i j l.le
    omega
  have grp (i : H) : D.group (X i) = F.group (Y i) :=
    (big.chart (e i)).trans (tiny.chart (e i)).symm
  have edges (i j : H) : (F.edge (Y i)).testBit (Y j) = true :=
    Table.edge_of_overlap ok (bY i) (tiny.adj (e i) (e j))
  have pair (i j : H) (ij : i < j) (h : X i = X j) :
      (∀ k, F.group (Y i) = F.group (Y k) → Y i = Y k ∨ Y j = Y k) ∧
      ∃ u, ∀ k, Y i = Y k ∨ Y j = Y k ∨ u = Y k :=
    Table.fork f ok (bY i) (inc i j ij h).ne (by rw [← grp,← grp,h]) (edges i j)
      Y bY (edges i) (edges j) edges
  refine ⟨e,⟨bX,?_,?_,?_,?_⟩,inc⟩
  · intro i j lt
    rw [Table.adj,Nat.testBit_and,Nat.testBit_two_pow_sub_one]
    rw [Bool.and_eq_true]
    exact ⟨big.adj (e i) (e j),decide_eq_true lt⟩
  · intro i j le
    have z := ord i j le
    have u := bX i
    have v := bX j
    change X j ≤ X i
    omega
  · intro i j k l ij kl h t
    change X i = X j at h
    change X k = X l at t
    obtain ⟨one,u,all⟩ := pair i j ij h
    have ij' := inc i j ij h
    have kl' := inc k l kl t
    have gkl : F.group (Y k) = F.group (Y l) := by rw [← grp,← grp,t]
    have gik : F.group (Y i) = F.group (Y k) := by
      by_contra no
      have gij : F.group (Y i) = F.group (Y j) := by rw [← grp,← grp,h]
      have other (r : H) (same : F.group (Y r) = F.group (Y k)) : u = Y r := by
        rcases all r with z | z | z
        · exact (no ((congrArg F.group z).trans same)).elim
        · exact (no (gij.trans ((congrArg F.group z).trans same))).elim
        exact z
      exact kl'.ne ((other k rfl).symm.trans (other l gkl.symm))
    have gk := one k gik
    have gl := one l (gik.trans gkl)
    have ik : Y i = Y k := by omega
    have jl : Y j = Y l := by omega
    have eq : e i = e k := by
      refine a.rectangle (e i) (e j) (e k) (e l) (e.injective.ne ij.ne) ?_
      intro r
      by_cases b : r.val < 4
      · exact .inl ⟨large _ _ h r b,large _ _ t r b⟩
      exact .inr ⟨little _ _ ik r b,little _ _ jl r b⟩
    have eik := e.injective eq
    have xjl : X j = X l := by rw [← h,eik,t]
    exact ⟨eik,e.injective (unique _ _ xjl jl)⟩
  intro i j ij h
  obtain ⟨_,u,all⟩ := pair i j ij h
  refine ⟨F.group (Y i),F.group u,fun k => ?_⟩
  change D.group (X k) = _ ∨ D.group (X k) = _
  rw [grp]
  rcases all k with z | z | z
  · exact .inl (congrArg F.group z.symm)
  · left
    rw [← z,← grp,← grp]
    exact congrArg D.group h.symm
  exact .inr (congrArg F.group z.symm)


set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
def adjust (d f : ℕ) (i : I) : I :=
  ⟨if i.val < 4 then lab d i.val else 4+lab f (i.val-4),by
    unfold lab
    split_ifs <;> omega⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem adjust_front (d f : ℕ) (i : Fin 4) :
    (adjust d f (initial i)).val = lab d i.val := if_pos i.isLt

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem adjust_rear (d f : ℕ) (i : Fin 3) :
    (adjust d f (last i)).val = 4+lab f i.val := by
  unfold adjust last
  simp

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem identifies (a : Deck 4 P S R C U) {d f : ℕ}
    (t : (front a).Shape U d) (u : (rear a).Shape U f) :
    ∀ i j, adjust d f i = adjust d f j → U i = U j := by
  intro i j eq
  have e := congrArg Fin.val eq
  by_cases li : i.val < 4
  · by_cases lj : j.val < 4
    · apply (t ⟨i.val,li⟩ ⟨j.val,lj⟩).mpr
      simpa only [adjust,if_pos li,if_pos lj] using e
    simp only [adjust,if_pos li,if_neg lj] at e
    unfold lab at e
    split_ifs at e <;> omega
  by_cases lj : j.val < 4
  · simp only [adjust,if_neg li,if_pos lj] at e
    unfold lab at e
    split_ifs at e <;> omega
  let r : Fin 3 := ⟨i.val-4,by omega⟩
  let s : Fin 3 := ⟨j.val-4,by omega⟩
  have ri : (rear a).row r = i := Fin.ext (show 4+(i.val-4) = i.val by omega)
  have sj : (rear a).row s = j := Fin.ext (show 4+(j.val-4) = j.val by omega)
  rw [← ri,← sj]
  apply (u r s).mpr
  simp only [adjust,if_neg li,if_neg lj] at e
  exact Nat.add_left_cancel e

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem encodes (a : Deck 4 P S R C U)
    (v : D.Valid) (w : F.Valid) (d : D.n = 4) (f : F.n = 3)
    (big : (front a).Real P g D x) (tiny : (rear a).Real P g F y) (e : Equiv.Perm H) :
    Encodes (stack D F (sides (x ∘ e) (y ∘ e))) (P ∘ e) (S ∘ e) (adjust D.t F.t) := by
  let X := x ∘ e
  let Y := y ∘ e
  have both (z : Pair) (m : z ∈ sides X Y) : z.1 < D.size ∧ z.2 < F.size := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
    exact ⟨big.bd (e i),tiny.bd (e i)⟩
  intro h r
  have get := stack_get v w d f (sides X Y) (fun z m => (both z m).1)
    (fun z m => (both z m).2) (i:=h.val) (by simp [sides]) r.isLt
  rw [sides_get] at get
  refine get.trans ?_
  by_cases hr : r.val < 4
  · rw [if_pos hr]
    let i : Fin 4 := ⟨r.val,hr⟩
    change D.packed (D.val (x (e h)) i.val) = (P (e h) ((front a).row i)).val +
      8*(adjust D.t F.t (S (e h) ((front a).row i))).val
    rw [big.get (by decide),if_pos d,Nat.zero_add,← (front a).stable]
    exact congrArg (fun z => (P (e h) ((front a).row i)).val + 8*z)
      (adjust_front D.t F.t ((front a).perm (e h) i)).symm
  rw [if_neg hr]
  let i : Fin 3 := ⟨r.val-4,by omega⟩
  have ri : (rear a).row i = r := Fin.ext (show 4+(r.val-4) = r.val by omega)
  change F.packed (F.val (y (e h)) i.val) = (P (e h) r).val +
    8*(adjust D.t F.t (S (e h) r)).val
  rw [tiny.get (by decide),if_neg (by omega : F.n ≠ 4),← ri,← (rear a).stable]
  exact congrArg (fun z => (P (e h) ((rear a).row i)).val + 8*z)
    (adjust_rear D.t F.t ((rear a).perm (e h) i)).symm



set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem small_cases (t : ℕ) (ht : t = 3 ∨ t+1 < 3) :
    ∃ F : Table, F.Valid ∧ F.n = 3 ∧ F.t = t ∧ F.pairs = true ∧ F ∈ Three.small := by
  have q : t = 3 ∨ t = 0 ∨ t = 1 := by omega
  rcases q with rfl | rfl | rfl
  · exact ⟨F3,F3_ok,rfl,rfl,F3_pairs,.head _⟩
  · exact ⟨F0,F0_ok,rfl,rfl,F0_pairs,.tail _ (.head _)⟩
  exact ⟨F1,F1_ok,rfl,rfl,F1_pairs,.tail _ (.tail _ (.head _))⟩

theorem slot4_strict : ∀ g : Fin 35, StrictMono (fun r : Fin 4 => slot 4 g.val r.val) := by
  intro g; fin_cases g <;> intro a b h <;> fin_cases a <;> fin_cases b <;> simp_all [Fin.lt_def] <;> decide
theorem slot4_mem_subset (g₁ g₂ : Fin 35)
    (h : ∀ r : Fin 4, ∃ s : Fin 4, slot 4 g₂.val r.val = slot 4 g₁.val s.val) : g₁ = g₂ := by
  have hset : (Finset.univ.image fun r : Fin 4 => slot 4 g₂.val r.val) = (Finset.univ.image fun r : Fin 4 => slot 4 g₁.val r.val) := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy; obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hy; obtain ⟨s, hs⟩ := h r
      exact Finset.mem_image.mpr ⟨s, Finset.mem_univ _, hs.symm⟩
    · rw [Finset.card_image_of_injective _ (fun a b e => (slot4_strict g₁).injective e),
          Finset.card_image_of_injective _ (fun a b e => (slot4_strict g₂).injective e)]
  have heq : ∀ i : Fin 4, slot 4 g₁.val i.val = slot 4 g₂.val i.val := by
    have hm1 := (Finset.univ.image fun r : Fin 4 => slot 4 g₁.val r.val).orderEmbOfFin rfl
    have huniq : ∀ (f₁ f₂ : Fin 4 → ℕ), StrictMono f₁ → StrictMono f₂ →
        Finset.univ.image f₁ = Finset.univ.image f₂ → ∀ i : Fin 4, f₁ i = f₂ i := by
      intro f₁ f₂ h1 h2 hs
      have hle : ∀ (u v : Fin 4 → ℕ), StrictMono u → StrictMono v →
          Finset.univ.image u = Finset.univ.image v → ∀ i : Fin 4, u i ≤ v i := by
        intro u v hu hv hss i
        by_contra hgt; replace hgt : v i < u i := Nat.lt_of_not_ge hgt
        have hsub : (Finset.Iic i).image v ⊆ (Finset.Iio i).image u := by
          intro y hy; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
          have hmv : v j ∈ Finset.univ.image u := hss.symm ▸ Finset.mem_image_of_mem v (Finset.mem_univ j)
          obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hmv
          refine Finset.mem_image.mpr ⟨k, Finset.mem_Iio.mpr ?_, hk⟩
          by_contra hkge; replace hkge : i ≤ k := not_lt.mp hkge
          have : v i < u k := hgt.trans_le (hu.monotone hkge)
          have : v j ≤ v i := hv.monotone (Finset.mem_Iic.mp hj)
          omega
        have hc := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ hv.injective, Finset.card_image_of_injective _ hu.injective,
            Fin.card_Iic, Fin.card_Iio] at hc
        omega
      exact fun i => le_antisymm (hle f₁ f₂ h1 h2 hs i) (hle f₂ f₁ h2 h1 hs.symm i)
    exact huniq _ _ (slot4_strict g₁) (slot4_strict g₂) hset.symm
  exact Fin.ext (groups_distinct g₁ g₂ heq)
theorem classify_sub (a : Deck 4 P S R C U)
    (hstrict : ∀ i j : Fin 7, i.val < 4 → j.val < 4 → i < j → U i < U j)
    (hrange : (∀ h : H, ∃ g : Fin 35, (∀ i : Fin 4, slot 4 g.val i.val ∈ (({0,1,2,3} : Finset (Fin 7)).image (P h)).image Fin.val) ∧ g.val ≤ 34) ∧
              (∃ h : H, ∃ g : Fin 35, (∀ i : Fin 4, slot 4 g.val i.val ∈ (({0,1,2,3} : Finset (Fin 7)).image (P h)).image Fin.val) ∧ 24 ≤ g.val)) :
    ∃ (e : Equiv.Perm H) (mark : I → I) (m : ℕ), (∀ i j, mark i = mark j → U i = U j) ∧
      Encodes m (P ∘ e) (S ∘ e) mark ∧ (m ∈ q3 ∨ m ∈ templates3) := by
  have st : (front a).Shape U 4 := by
    intro i j
    change U (initial i) = U (initial j) ↔ lab 4 i.val = lab 4 j.val
    simp only [lab, if_neg (not_lt_of_ge i.isLt.le), if_neg (not_lt_of_ge j.isLt.le)]
    constructor
    · intro heq
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · exact ((hstrict (initial i) (initial j) i.isLt j.isLt (show initial i < initial j from hlt)).ne heq).elim
      · rfl
      · exact ((hstrict (initial j) (initial i) j.isLt i.isLt (show initial j < initial i from hgt)).ne heq.symm).elim
    · intro h; exact congrArg (U ∘ initial) (Fin.ext h)
  obtain ⟨u,hu,su⟩ := (rear a).shape a
  obtain ⟨F,fv,fn,ft,fp,fs⟩ := small_cases u hu
  obtain ⟨g,bg,sg,cols⟩ := chart a
  subst u
  obtain ⟨x,big⟩ := (front a).realise a D4_ok rfl st bg cols
  obtain ⟨y,tiny⟩ := (rear a).realise a fv fn su sg cols
  obtain ⟨e,search,sort⟩ := ordering a fv fp big tiny
  have hg_eq (h : H) (g' : Fin 35) (hsub : ∀ r : Fin 4, slot 4 g'.val r.val ∈ (({0,1,2,3} : Finset (Fin 7)).image (P h)).image Fin.val) : g h = g' := by
    apply slot4_mem_subset (g h) g'
    intro r
    obtain ⟨q, hq, hqval⟩ := Finset.mem_image.mp (hsub r)
    obtain ⟨i0, hi0, rfl⟩ := Finset.mem_image.mp hq
    have hi4 : i0.val < 4 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi0
      rcases hi0 with rfl|rfl|rfl|rfl <;> decide
    let i : Fin 4 := ⟨i0.val, hi4⟩
    let s := ((front a).rank P h).symm i
    refine ⟨s, ?_⟩
    have hbg := bg h s
    change slot 4 (g h).val s.val = (P h (initial ((front a).rank P h s))).val at hbg
    rw [Equiv.apply_symm_apply] at hbg
    exact hqval.symm.trans hbg.symm
  have hge_lo : 3624 ≤ x (e 0) := by
    obtain ⟨h0, g0, hsub0, hlo0⟩ := hrange.2
    have hg0 : (g h0).val = g0.val := congrArg Fin.val (hg_eq h0 g0 hsub0)
    have hx_le : x h0 ≤ x (e 0) := by have := search.ord 0 (e.symm h0) (Fin.zero_le _); simpa using this
    have hdx : (g h0).val = x h0 / 151 := (big.chart h0).symm
    omega
  have hlt_hi : x (e 0) < 5285 := by
    obtain ⟨g0, hsub0, hhi0⟩ := hrange.1 (e 0)
    have hg0 : (g (e 0)).val = g0.val := congrArg Fin.val (hg_eq (e 0) g0 hsub0)
    have hdx : (g (e 0)).val = x (e 0) / 151 := (big.chart (e 0)).symm
    omega
  refine ⟨e,adjust D4.t F.t,stack D4 F (sides (x ∘ e) (y ∘ e)),identifies a st su,
    encodes a D4_ok fv rfl fn big tiny e,?_⟩
  apply passes_sub solved4_sub fs fv.positive search hge_lo hlt_hi (fun i => tiny.bd (e i)) _ _ sort
  · exact fun i => (big.chart (e i)).trans (tiny.chart (e i)).symm
  exact fun i j => Table.edge_of_overlap fp (tiny.bd (e i)) (tiny.adj (e i) (e j))

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem noCancel (a : Deck 4 P S R C U) (e : Equiv.Perm H)
    {mark : I → I} (eq : ∀ i j, mark i = mark j → U i = U j) :
    NoCancel (P ∘ e) (S ∘ e) mark 4 := by
  have chooseLabel (j : I) : ∃ i, ∀ k, mark k = j → U i = U k := by
    by_cases h : ∃ r, mark r = j
    · obtain ⟨r,hr⟩ := h
      exact ⟨r,fun k hk => eq r k (hr.trans hk.symm)⟩
    exact ⟨0,fun k hk => (h ⟨k,hk⟩).elim⟩
  choose rep hrep using chooseLabel
  let m := rep ∘ mark
  have fix (i : I) : U (m i) = U i := hrep _ i rfl
  intro X Y f r j rows syms cols
  let rematch := fun p : H × I => (e p.1,p.2)
  exact a.noCancel fix 4 (rematch ∘ X) (rematch ∘ Y) f r j rows
    (fun i => congrArg rep (syms i)) cols

end J.Cut.Ordered.Triple

namespace J.Cut.Ordered.Triple
open Projection

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
def Recognises : Prop :=
  ∀ {P S : Fam} {R C U : Seq}, Deck 4 P S R C U → ∀ (e : Equiv.Perm H)
    (mark : I → I), (∀ i j, mark i = mark j → U i = U j) →
    ∀ m : ℕ, Encodes m (P ∘ e) (S ∘ e) mark → m ∈ templates3 → Realises Orbit.rules P R C

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem realises_of_sub (accept : Recognises) {P S : Fam} {R C U : Seq}
    (a : Deck 4 P S R C U)
    (hstrict : ∀ i j : Fin 7, i.val < 4 → j.val < 4 → i < j → U i < U j)
    (hrange : (∀ h : H, ∃ g : Fin 35, (∀ i : Fin 4, J.Cut.Graph.Three.slot 4 g.val i.val ∈ (({0,1,2,3} : Finset (Fin 7)).image (P h)).image Fin.val) ∧ g.val ≤ 34) ∧
              (∃ h : H, ∃ g : Fin 35, (∀ i : Fin 4, J.Cut.Graph.Three.slot 4 g.val i.val ∈ (({0,1,2,3} : Finset (Fin 7)).image (P h)).image Fin.val) ∧ 24 ≤ g.val)) :
    Realises Orbit.rules P R C := by
  obtain ⟨e,mark,m,agree,fit,mem⟩ := classify_sub a hstrict hrange
  rcases mem with bad | good
  · exact (Cycle.exclude3 bad (noCancel a e agree) fit).elim
  exact accept a e mark agree m fit good

end J.Cut.Ordered.Triple

namespace J.Cut.Ordered.Triple
open Projection

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem accepted : Recognises := by
  intro P S R C U a e mark agree m fit good
  exact templates3_realises a e mark agree m fit good

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem realises_sub {P S : Fam} {R C U : Seq} (a : Deck 4 P S R C U)
    (hstrict : ∀ i j : Fin 7, i.val < 4 → j.val < 4 → i < j → U i < U j)
    (hrange : (∀ h : H, ∃ g : Fin 35, (∀ i : Fin 4, J.Cut.Graph.Three.slot 4 g.val i.val ∈ (({0,1,2,3} : Finset (Fin 7)).image (P h)).image Fin.val) ∧ g.val ≤ 34) ∧
              (∃ h : H, ∃ g : Fin 35, (∀ i : Fin 4, J.Cut.Graph.Three.slot 4 g.val i.val ∈ (({0,1,2,3} : Finset (Fin 7)).image (P h)).image Fin.val) ∧ 24 ≤ g.val)) :
    Realises Orbit.rules P R C := realises_of_sub accepted a hstrict hrange


end J.Cut.Ordered.Triple
end

theorem OMA.solution : OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1.H4 := by
  rintro ⟨P, S, R, C, U, X, Y, Z, W, c, hstab, hlaw, hrow, hcol, hsym, hri, hci_col,
    hcnt, hdist, hmove, hrect, hleft, hright, hxi, hyi, hzi, hwi, hci, hcov, hap, hguard⟩
  have deck : J.Cut.Ordered.Deck 4 P S R C U :=
    ⟨by decide, hstab, hlaw, hrow, hcol, hsym, hri, hcnt, hdist, hmove, hrect⟩
  have hfit : J.Projection.Fits (fun h i => Z i + Y (P h i)) id c := ⟨hcov, hap⟩
  obtain ⟨hstrict, hnot23⟩ := hguard
  have hfind (h : Fin 6) : ∃ g : Fin 35, (∀ i : Fin 4, J.Cut.Graph.Three.slot 4 g.val i.val ∈ (({0,1,2,3} : Finset (Fin 7)).image (P h)).image Fin.val) := by
    have hcard : (({0,1,2,3} : Finset (Fin 7)).image (P h)).card = 4 := by rw [Finset.card_image_of_injective _ (P h).injective]; decide
    have hex : ∀ T : Finset (Fin 7), T.card = 4 → ∃ g : Fin 35, ∀ i : Fin 4, J.Cut.Graph.Three.slot 4 g.val i.val ∈ T.image Fin.val := by decide +kernel
    exact hex _ hcard
  have hle23_iff (g : Fin 35) : (0 ∈ (Finset.univ : Finset (Fin 4)).image (fun i => J.Cut.Graph.Three.slot 4 g.val i.val) ∨ (Finset.univ : Finset (Fin 4)).image (fun i => J.Cut.Graph.Three.slot 4 g.val i.val) = {1,2,3,4} ∨ (Finset.univ : Finset (Fin 4)).image (fun i => J.Cut.Graph.Three.slot 4 g.val i.val) = {1,2,3,5} ∨ (Finset.univ : Finset (Fin 4)).image (fun i => J.Cut.Graph.Three.slot 4 g.val i.val) = {1,2,3,6} ∨ (Finset.univ : Finset (Fin 4)).image (fun i => J.Cut.Graph.Three.slot 4 g.val i.val) = {1,2,4,5}) ↔ g.val ≤ 23 := by fin_cases g <;> decide
  have hrange : (∀ h : Fin 6, ∃ g : Fin 35, (∀ i : Fin 4, J.Cut.Graph.Three.slot 4 g.val i.val ∈ (({0,1,2,3} : Finset (Fin 7)).image (P h)).image Fin.val) ∧ g.val ≤ 34) ∧ (∃ h : Fin 6, ∃ g : Fin 35, (∀ i : Fin 4, J.Cut.Graph.Three.slot 4 g.val i.val ∈ (({0,1,2,3} : Finset (Fin 7)).image (P h)).image Fin.val) ∧ 24 ≤ g.val) := by
    refine ⟨fun h => by obtain ⟨g, hg⟩ := hfind h; exact ⟨g, hg, Nat.le_of_lt_succ g.isLt⟩, ?_⟩
    obtain ⟨h, hnot⟩ := not_forall.mp hnot23
    obtain ⟨h0n, hnot⟩ := not_or.mp hnot
    obtain ⟨h1n, hnot⟩ := not_or.mp hnot
    obtain ⟨h2n, hnot⟩ := not_or.mp hnot
    obtain ⟨h3n, h4n⟩ := not_or.mp hnot
    obtain ⟨g, hg⟩ := hfind h
    have hsame : (Finset.univ : Finset (Fin 4)).image (fun i => J.Cut.Graph.Three.slot 4 g.val i.val) = (({0,1,2,3} : Finset (Fin 7)).image (P h)).image Fin.val := by
      apply Finset.eq_of_subset_of_card_le (fun y hy => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy; exact hg i)
      rw [Finset.card_image_of_injective _ Fin.val_injective, Finset.card_image_of_injective _ (P h).injective,
          Finset.card_image_of_injective _ (fun a b e => (J.Cut.Ordered.Triple.slot4_strict g).injective e)]; decide
    refine ⟨h, g, hg, Nat.lt_of_not_ge fun hle => ?_⟩
    rcases (hle23_iff g).mpr hle with h0 | h1 | h2 | h3 | h4
    · rw [hsame] at h0; obtain ⟨x, hx, hx0⟩ := Finset.mem_image.mp h0; exact h0n ((show x = 0 from Fin.ext hx0) ▸ hx)
    · rw [hsame] at h1; exact h1n (by ext x; have := Finset.ext_iff.mp h1 x.val; fin_cases x <;> simpa [Fin.ext_iff] using this)
    · rw [hsame] at h2; exact h2n (by ext x; have := Finset.ext_iff.mp h2 x.val; fin_cases x <;> simpa [Fin.ext_iff] using this)
    · rw [hsame] at h3; exact h3n (by ext x; have := Finset.ext_iff.mp h3 x.val; fin_cases x <;> simpa [Fin.ext_iff] using this)
    · rw [hsame] at h4; exact h4n (by ext x; have := Finset.ext_iff.mp h4 x.val; fin_cases x <;> simpa [Fin.ext_iff] using this)
  have hreal : J.Cut.Ordered.Realises J.Cut.Orbit.rules P R C :=
    J.Cut.Ordered.Triple.realises_sub deck hstrict hrange
  obtain ⟨p, hp, hcap⟩ := J.Cut.Ordered.lift (r := Equiv.refl _) (c := Equiv.refl _) hreal
  obtain ⟨f, ρ, τ, perm, matchall⟩ := hcap
  obtain ⟨g, u, v, rows, cols⟩ := matchall X Y Z W hleft hright
  have hok := J.Cut.Atlas3.excludes p (by rwa [← J.Cut.Orbit.decode])
  apply hok g (fun h => c (f h) - (u + v))
  · intro i j e; exact ρ.injective (hzi (by rw [rows, rows, e]))
  · intro i j e; exact τ.injective (hyi (by rw [cols, cols, e]))
  · apply J.Chart.reorder hfit f (fun _ => ρ) (fun z => z - (u + v)) (fun _ _ e => sub_left_inj.mp e)
    intro h i; simp only [J.Probe.Chart.cells, rows, perm, cols]; ring
