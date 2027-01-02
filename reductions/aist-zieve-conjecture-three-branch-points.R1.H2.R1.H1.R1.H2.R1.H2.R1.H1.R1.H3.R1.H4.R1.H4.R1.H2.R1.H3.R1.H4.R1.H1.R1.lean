import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1

-- Reduction aist-zieve-conjecture-three-branch-points.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H3.R1.H4.R1.H4.R1.H2.R1.H3.R1.H4.R1.H1.R1
-- Credit: @pokemonlover1234

/-!
# Lossless Reduction H3.R1.H4.R1.H1.R1 for F3-A b4_c6_xb4 and b4_c5_db2_flip

Dispatches b4_c6_xb4 and b4_c5_db2_flip into universal H1 (high-regime), H2 (Dm<=2), H3 (box), and H4 (theta realization).
-/

namespace OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1

open Equiv Equiv.Perm
open Multiset (replicate)
open Finset (univ)
open OMA.S_aist_zieve_conjecture_three_branch_points

private lemma _an {d : ℕ} (p : Perm (Fin d)) :
   fullCycleType p⁻¹ = fullCycleType p := by
 simp [fullCycleType]

private inductive S5Op
 | pairW (x y : ℕ) (wsub csub : List S5Op)
 | attachC (x : ℕ) (csub : List S5Op)
 | pairC (x y : ℕ) (wsub csub : List S5Op)
 | attachW (x : ℕ) (wsub : List S5Op)

private noncomputable instance instDecEqS5Op : DecidableEq S5Op := Classical.decEq S5Op

private def S5Op.isW : S5Op → Bool
 | .pairW _ _ _ _ => true
 | .attachC _ _ => true
 | .pairC _ _ _ _ => false
 | .attachW _ _ => false

mutual
 private def _P : S5Op → ℕ
   | .pairW _ _ ws cs => 1 + _H ws + _H cs
   | .attachC _ cs => 1 + _H cs
   | .pairC _ _ ws cs => 1 + _H ws + _H cs
   | .attachW _ ws => 1 + _H ws

 private def _H : List S5Op → ℕ
   | [] => 0
   | op :: rest => _P op + _H rest
end

mutual
 private def _a9 : S5Op → Prop
   | .pairW x y ws cs => 2 ≤ x ∧ x < y ∧ _F true ws ∧ _F false cs
   | .attachC x cs => 2 ≤ x ∧ _F false cs
   | .pairC x y ws cs => 2 ≤ y ∧ y < x ∧ _F true ws ∧ _F false cs
   | .attachW x ws => 2 ≤ x ∧ _F true ws

 private def _F (side : Bool) : List S5Op → Prop
   | [] => True
   | op :: rest => op.isW = side ∧ _a9 op ∧ _F side rest
end

mutual
 private def _j : S5Op → ℕ
   | .pairW _ _ ws cs => 2 + _y ws + _y cs
   | .attachC _ cs => 1 + _y cs
   | .pairC _ _ ws cs => 2 + _y ws + _y cs
   | .attachW _ ws => 1 + _y ws

 private def _y : List S5Op → ℕ
   | [] => 0
   | op :: rest => _j op + _y rest
end

mutual
 private def _aI : S5Op → ℕ
   | .pairW _ y ws cs => (y - 2) + _W ws + _W cs
   | .attachC x cs => (x - 1) + _W cs
   | .pairC x _ ws cs => (x - 2) + _W ws + _W cs
   | .attachW x ws => (x - 1) + _W ws

 private def _W : List S5Op → ℕ
   | [] => 0
   | op :: rest => _aI op + _W rest
end

mutual
 private def _ac : S5Op → ℕ
   | .pairW x y _ _ => y - x
   | .attachC x _ => x
   | .pairC _ _ _ _ => 0
   | .attachW _ _ => 0

 private def _K : List S5Op → ℕ
   | [] => 0
   | op :: rest => _ac op + _K rest
end

mutual
 private def _aa : S5Op → ℕ
   | .pairW _ _ _ _ => 0
   | .attachC _ _ => 0
   | .pairC x y _ _ => x - y
   | .attachW x _ => x

 private def _L : List S5Op → ℕ
   | [] => 0
   | op :: rest => _aa op + _L rest
end

mutual
 private def _bv : S5Op → ℕ
   | .pairW _ y ws cs => y + _aw ws + _aw cs
   | .attachC x cs => x + _aw cs
   | .pairC x _ ws cs => x + _aw ws + _aw cs
   | .attachW x ws => x + _aw ws

 private def _aw : List S5Op → ℕ
   | [] => 0
   | op :: rest => _bv op + _aw rest
end

mutual
 private def _S : S5Op → Multiset ℕ
   | .pairW x _ ws cs => (x + _K ws) ::ₘ (_B ws + _B cs)
   | .attachC _ cs => _B cs
   | .pairC x _ ws cs => (x + _K ws) ::ₘ (_B ws + _B cs)
   | .attachW x ws => (x + _K ws) ::ₘ _B ws

 private def _B : List S5Op → Multiset ℕ
   | [] => 0
   | op :: rest => _S op + _B rest
end

mutual
 private def _T : S5Op → Multiset ℕ
   | .pairW _ y ws cs => (y + _L cs) ::ₘ (_C ws + _C cs)
   | .attachC x cs => (x + _L cs) ::ₘ _C cs
   | .pairC _ y ws cs => (y + _L cs) ::ₘ (_C ws + _C cs)
   | .attachW _ ws => _C ws

 private def _C : List S5Op → Multiset ℕ
   | [] => 0
   | op :: rest => _T op + _C rest
end

private lemma _a2 {α : Type*} {r : α → α → Prop} {L : List α}
   (hpw : List.Pairwise r L) (hne : L ≠ []) {z : α} (hz : z ∈ L) :
   z = L.head hne ∨ r (L.head hne) z := by
 cases L with
 | nil => exact (hne rfl).elim
 | cons hd tl =>
   rcases List.mem_cons.mp hz with rfl | htl
   · exact Or.inl rfl
   · exact Or.inr ((List.pairwise_cons.mp hpw).1 z htl)

private structure _b where
 deg : ℕ
 ops : List S5Op

private noncomputable instance instDecEqS5Item : DecidableEq _b := Classical.decEq _b

private def _b.valid (side : Bool) (it : _b) : Prop :=
 2 ≤ it.deg ∧ _F side it.ops

private def _b.dF (it : _b) : ℕ := _y it.ops

private def _b.ds (it : _b) : ℕ := _W it.ops

private def _b.dbw (it : _b) : ℕ := _K it.ops

private def _b.dbc (it : _b) : ℕ := _L it.ops

private def _b.dAdd (it : _b) : ℕ := _aw it.ops

private def _b.bExt (it : _b) : Multiset ℕ := _B it.ops

private def _b.cExt (it : _b) : Multiset ℕ := _C it.ops

private def _a (L : List _b) : ℕ := (L.map _b.dF).sum

private def _g (L : List _b) : ℕ := (L.map _b.ds).sum

private def _d (L : List _b) : Multiset ℕ := (L.map _b.bExt).sum

private def _e (L : List _b) : Multiset ℕ := (L.map _b.cExt).sum

private def _r (L : List _b) : Multiset ℕ := (L.map (fun it => it.deg + it.dbw) : Multiset ℕ)

private def _s (L : List _b) : Multiset ℕ := (L.map (fun it => it.deg + it.dbc) : Multiset ℕ)

private def _N (x : _b) : List _b → List _b
 | [] => [x]
 | hd :: tl =>
   if x.deg > hd.deg ∨ (x.deg = hd.deg ∧ x.dF ≥ hd.dF) then x :: hd :: tl
   else hd :: _N x tl

private def _R : List _b → List _b
 | [] => []
 | x :: rest => _N x (_R rest)

private lemma _aC (x : _b) (L : List _b)
   (hpw : List.Pairwise (fun a b => a.deg ≥ b.deg) L) :
   (_N x L).length = L.length + 1 ∧
   ((_N x L : Multiset _b) = x ::ₘ (L : Multiset _b)) ∧
   List.Pairwise (fun a b => a.deg ≥ b.deg) (_N x L) := by
 induction L with
 | nil => simp [_N]
 | cons hd tl ih =>
   rcases ih (List.pairwise_cons.mp hpw).2 with ⟨hl, hms, hpw'⟩
   have hhd := (List.pairwise_cons.mp hpw).1
   simp only [_N]
   split_ifs with h
   · refine ⟨by simp, by simp, List.pairwise_cons.mpr ⟨?_, hpw⟩⟩
     intro z hz
     rcases List.mem_cons.mp hz with rfl | hzt
     · omega
     · have := hhd z hzt; omega
   · refine ⟨by simp [hl], ?_, List.pairwise_cons.mpr ⟨?_, hpw'⟩⟩
     · simp only [← Multiset.cons_coe, hms, Multiset.cons_swap]
     · intro z hz
       have hm : z ∈ (_N x tl : Multiset _b) := Multiset.mem_coe.mpr hz
       rw [hms] at hm
       rcases Multiset.mem_cons.mp hm with rfl | hzt
       · omega
       · exact hhd z (Multiset.mem_coe.mp hzt)

private lemma _aL (L : List _b) :
   (_R L).length = L.length ∧
   ((_R L : Multiset _b) = (L : Multiset _b)) ∧
   List.Pairwise (fun a b => a.deg ≥ b.deg) (_R L) := by
 induction L with
 | nil => simp [_R]
 | cons x rest ih =>
   rcases ih with ⟨hl, hms, hpw⟩
   rcases _aC x (_R rest) hpw with ⟨hl', hms', hpw'⟩
   refine ⟨by simp [_R, hl', hl], ?_, hpw'⟩
   simp only [_R, hms', hms, Multiset.cons_coe]

private def _Q {α : Type*} (L : List α) (j : ℕ) : List α :=
 L.take j ++ L.drop (j + 1)

private lemma _aY {α : Type*} (L : List α) {j : ℕ} (hj : j < L.length) :
   (_Q L j).length = L.length - 1 ∧
   ((L[j] :: _Q L j : List α) : Multiset α) = (L : Multiset α) := by
 have hsplit : L = L.take j ++ L[j] :: L.drop (j + 1) := by
   have h1 : L.drop j = L[j] :: L.drop (j + 1) := List.drop_eq_getElem_cons hj
   rw [← h1, List.take_append_drop]
 refine ⟨?_, ?_⟩
 · simp [_Q]; omega
 · conv_rhs => rw [hsplit]
   simp only [_Q, ← Multiset.cons_coe, ← Multiset.coe_add, Multiset.add_cons]

private lemma _bl {α : Type*} (L : List α) {jh jp : ℕ} (hjh : jh < L.length)
   (hjp : jp < L.length) (hne : jp ≠ jh) (x' : α) :
   let Lrep := L.set jh x'
   let Lpop := _Q Lrep jp
   Lpop.length = L.length - 1 ∧
   ((L[jp]'hjp) ::ₘ (L[jh]'hjh) ::ₘ (Lpop : Multiset α)) = (x' ::ₘ (L : Multiset α)) := by
 dsimp only
 have hrep_len : (L.set jh x').length = L.length := by simp
 have hrep_jp : (L.set jh x')[jp]'(by omega) = L[jp]'hjp := List.getElem_set_ne (Ne.symm hne) (by omega)
 rcases _aY (L.set jh x') (j := jp) (by omega) with ⟨hpl, hpms⟩
 have hrep_ms : ((L[jh]'hjh) ::ₘ ((L.set jh x') : Multiset α)) = (x' ::ₘ (L : Multiset α)) := by
   have h1 : L = L.take jh ++ (L[jh]'hjh) :: L.drop (jh + 1) := by
     rw [← List.drop_eq_getElem_cons hjh, List.take_append_drop]
   have h2 : L.set jh x' = L.take jh ++ x' :: L.drop (jh + 1) := List.set_eq_take_cons_drop _ hjh
   conv_lhs => rw [h2]
   conv_rhs => rw [h1]
   simp only [← Multiset.cons_coe, ← Multiset.coe_add, Multiset.add_cons]
   exact Multiset.cons_swap _ _ _
 refine ⟨by omega, ?_⟩
 have h1 : ((L[jp]'hjp) ::ₘ (_Q (L.set jh x') jp : Multiset α)) =
     ((L.set jh x') : Multiset α) := by
   rw [← hrep_jp]; simpa [← Multiset.cons_coe] using hpms
 calc (L[jp]'hjp) ::ₘ (L[jh]'hjh) ::ₘ (_Q (L.set jh x') jp : Multiset α)
     = (L[jh]'hjh) ::ₘ (L[jp]'hjp) ::ₘ (_Q (L.set jh x') jp : Multiset α) := Multiset.cons_swap _ _ _
   _ = (L[jh]'hjh) ::ₘ ((L.set jh x') : Multiset α) := by rw [h1]
   _ = x' ::ₘ (L : Multiset α) := hrep_ms

private lemma _l {α : Type*} {r : α → α → Prop} {L : List α}
   (hpw : List.Pairwise r L) {i j : ℕ} (hij : i < j) (hj : j < L.length) :
   r (L[i]'(by omega)) (L[j]'hj) :=
 List.pairwise_iff_getElem.mp hpw i j (by omega) hj hij

private def _v (b_cur c_in : List _b) : ℕ :=
 ((b_cur.tail.zip c_in.tail).map (fun p => min (p.1.deg - 2) (p.2.deg - 2))).sum

private def _x (b_cur c_in : List _b) : ℕ :=
 min ((b_cur.headD ⟨3, []⟩).deg - 3) ((c_in.headD ⟨3, []⟩).deg - 3) + _v b_cur c_in

private def _bt (b_cur c_in : List _b) : ℕ :=
 let eb0 := (b_cur.headD ⟨3, []⟩).deg - 3
 let ec0 := (c_in.headD ⟨3, []⟩).deg - 3
 let max_ec := ((b_cur.tail.zip c_in.tail).map (fun p => p.2.deg - p.1.deg)).foldr max 0
 let max_eb := ((b_cur.tail.zip c_in.tail).map (fun p => p.1.deg - p.2.deg)).foldr max 0
 min eb0 max_ec + min ec0 max_eb

private def _I : List ℕ → ℕ → List ℕ
 | [], _ => []
 | a :: rest, rem => min a rem :: _I rest (rem - min a rem)

private lemma _ax : ∀ (L : List ℕ) (rem : ℕ), (_I L rem).length = L.length
 | [], _ => rfl
 | _ :: rest, rem => by simp [_I, _ax rest]

private lemma _aD :
   ∀ (L : List ℕ) (rem : ℕ),
     (_I L rem).length = L.length ∧
     (∀ i (hi : i < L.length), (_I L rem)[i]'(by rw [_ax]; exact hi) ≤ L[i]'hi) ∧
     (_I L rem).sum = min rem L.sum ∧
     (L.sum ≤ rem → _I L rem = L)
 | [], rem => by simp [_I]
 | a :: rest, rem => by
   rcases _aD rest (rem - min a rem) with ⟨hl, hle, hsum, hfull⟩
   refine ⟨by simp [_I, hl], ?_, ?_, ?_⟩
   · intro i hi
     cases i with
     | zero => simp [_I]
     | succ k => simpa [_I] using hle k (by simp at hi; omega)
   · simp only [_I, List.sum_cons, hsum]; omega
   · intro hge
     simp only [List.sum_cons] at hge
     have hmin : min a rem = a := Nat.min_eq_left (by omega)
     rw [hmin] at hfull
     rw [_I, hmin, hfull (by omega)]

private def _am (b_cur c_in : List _b) : List ℕ :=
 (b_cur.tail.zip c_in.tail).map (fun p => min (p.1.deg - 2) (p.2.deg - 2))

private lemma _aj :
   ∀ (m : ℕ) (La : List _b) (ua va : List ℕ)
     (_ : La.length = m) (_ : ua.length = m) (_ : va.length = m),
     (∀ i (hi : i < m), 2 + ua[i]'(by omega) + va[i]'(by omega) = (La[i]'(by omega)).deg) →
     2 * m + ua.sum + va.sum = (La.map _b.deg).sum
 | 0, La, ua, va, h1, h2, h3, _ => by
   cases La <;> cases ua <;> cases va <;> simp at h1 h2 h3 ⊢
 | m + 1, La, ua, va, h1, h2, h3, hp => by
   cases La with | nil => simp at h1 | cons b Lb =>
   cases ua with | nil => simp at h2 | cons ub ub' =>
   cases va with | nil => simp at h3 | cons vb vb' =>
   have hp0 := hp 0 (by omega); simp at hp0
   have hpr := _aj m Lb ub' vb' (by simp at h1; omega) (by simp at h2; omega)
     (by simp at h3; omega) (fun i hi => by simpa using hp (i + 1) (by omega))
   simp only [List.map_cons, List.sum_cons]; omega

private lemma _a3 :
   ∀ (n : ℕ) (L : List _b) (u v : List ℕ) (k x : ℕ)
     (_ : L.length = n) (_ : u.length = n) (_ : v.length = n) (_ : k < n),
     (∀ i (hi : i < n), 2 + u[i]'(by omega) + (if i = k then x else 0) + v[i]'(by omega) =
       (L[i]'(by omega)).deg) →
     2 * n + u.sum + x + v.sum = (L.map _b.deg).sum
 | 0, _, _, _, _, _, _, _, _, hk', _ => by omega
 | n + 1, L', u', v', k', x, hL', hu', hv', hk', hpt' => by
   cases L' with | nil => simp at hL' | cons a Lr =>
   cases u' with | nil => simp at hu' | cons ua ur =>
   cases v' with | nil => simp at hv' | cons va vr =>
   have h0 := hpt' 0 (by omega)
   simp only [List.getElem_cons_zero] at h0
   by_cases hk0 : k' = 0
   · subst hk0
     simp only [↓reduceIte] at h0
     have hr := _aj n Lr ur vr (by simp at hL'; omega) (by simp at hu'; omega)
       (by simp at hv'; omega)
       (fun i hi => by have := hpt' (i + 1) (by omega); simp at this; exact this)
     simp only [List.map_cons, List.sum_cons]; omega
   · simp only [if_neg (Ne.symm hk0), add_zero] at h0
     have hr := _a3 n Lr ur vr (k' - 1) x (by simp at hL'; omega)
       (by simp at hu'; omega) (by simp at hv'; omega) (by omega) (fun i hi => by
         have := hpt' (i + 1) (by omega)
         have hiff : (i + 1 = k') ↔ (i = k' - 1) := by omega
         simpa [hiff] using this)
     simp only [List.map_cons, List.sum_cons]; omega

private lemma _M :
   ∀ (L : List ℕ), (∀ x ∈ L, x ≤ L.foldr max 0) ∧ (L = [] ∨ L.foldr max 0 ∈ L)
 | [] => ⟨by simp, Or.inl rfl⟩
 | a :: rest => by
   rcases _M rest with ⟨h1, h2⟩
   refine ⟨fun x hx => ?_, Or.inr ?_⟩
   · rcases List.mem_cons.mp hx with rfl | hxr
     · simp
     · exact le_trans (h1 x hxr) (le_max_right _ _)
   · simp only [List.foldr_cons]
     by_cases h : a ≥ rest.foldr max 0
     · rw [max_eq_left h]; simp
     · rw [max_eq_right (le_of_not_ge h)]
       rcases h2 with rfl | hm
       · simp at h
       · exact List.mem_cons_of_mem _ hm

private lemma _b4 (caps : List ℕ) (s : ℕ) (hs : s ≤ caps.sum) :
   ∃ (d : List ℕ) (_ : d.length = caps.length),
     (∀ i (hi : i < caps.length), d[i]'(by omega) ≤ caps[i]'hi) ∧
     d.sum = s := by
 rcases _aD caps s with ⟨hl, hle, hsum, _⟩
 exact ⟨_I caps s, hl, fun i hi => hle i hi, hsum.trans (Nat.min_eq_left hs)⟩

private def _o (a b : _b) : Prop :=
 a.deg > b.deg ∨ (a.deg = b.deg ∧ a.dF ≥ b.dF)

private lemma _aE (x : _b) (L : List _b)
   (hpw : List.Pairwise _o L) :
   List.Pairwise _o (_N x L) := by
 induction L with
 | nil => simp [_N]
 | cons hd tl ih =>
   have hhd := (List.pairwise_cons.mp hpw).1
   have htl := (List.pairwise_cons.mp hpw).2
   have hpw' := ih htl
   simp only [_N]
   split_ifs with h
   · refine List.pairwise_cons.mpr ⟨?_, hpw⟩
     intro z hz
     rcases List.mem_cons.mp hz with rfl | hzt
     · exact h
     · have h1 := hhd z hzt
       dsimp only [_o] at h h1 ⊢
       omega
   · refine List.pairwise_cons.mpr ⟨?_, hpw'⟩
     intro z hz
     have hm : z ∈ (_N x tl : Multiset _b) := Multiset.mem_coe.mpr hz
     have hpw_deg : List.Pairwise (fun a b => a.deg ≥ b.deg) tl :=
       htl.imp (fun {a b} hab => by dsimp only [_o] at hab; omega)
     rw [(_aC x tl hpw_deg).2.1] at hm
     rcases Multiset.mem_cons.mp hm with rfl | hzt
     · dsimp only [_o] at h ⊢; omega
     · exact hhd z (Multiset.mem_coe.mp hzt)

private lemma _ad (L : List _b) :
   List.Pairwise _o (_R L) := by
 induction L with
 | nil => simp [_R]
 | cons x rest ih => exact _aE x (_R rest) ih

private lemma _U {M : ℕ} (b c : List _b) (hM1 : 1 ≤ M)
   (hb : b.length = M) (hc : c.length = M)
   (hb0 : 3 ≤ (b[0]'(by omega)).deg) (hc0 : 3 ≤ ((c)[0]'(by omega)).deg) :
   _x b c + 1 =
     (((b.map (fun it : _b => it.deg - 2)).zip (c.map (fun it : _b => it.deg - 2))).map
       (fun p => min p.1 p.2)).sum := by
 cases b with
 | nil => simp at hb; omega
 | cons b0 btl =>
   cases c with
   | nil => simp at hc; omega
   | cons c0 ctl =>
     simp only [_x, _v, List.headD_cons, List.tail_cons,
       List.map_cons, List.zip_cons_cons, List.sum_cons]
     have hzip : ((btl.map (fun it => it.deg - 2)).zip (ctl.map (fun it => it.deg - 2))).map
           (fun p => min p.1 p.2) =
         (btl.zip ctl).map (fun p => min (p.1.deg - 2) (p.2.deg - 2)) := by
       clear * -
       induction btl generalizing ctl with
       | nil => simp
       | cons x xs ih =>
         cases ctl with
         | nil => simp
         | cons y ys => simp [ih ys]
     rw [hzip]
     simp only [List.getElem_cons_zero] at hb0 hc0
     omega

private lemma _ap (L : List _b) (hpos : 0 < L.length) :
   (L.map _b.deg).sum = (L[0]'hpos).deg + (L.tail.map _b.deg).sum := by
 cases L with
 | nil => simp at hpos
 | cons a r => simp

private def _bh (b_cur c_in : List _b) : ℕ :=
 let A := (b_cur.headD ⟨3, []⟩).deg - 3
 let B := (c_in.headD ⟨3, []⟩).deg - 3
 let Es := ((b_cur.tail.zip c_in.tail).map (fun p => p.2.deg - p.1.deg)).foldr max 0
 let Ee := ((b_cur.tail.zip c_in.tail).map (fun p => p.1.deg - p.2.deg)).foldr max 0
 let ds := min A Es
 let de := min B Ee
 _v b_cur c_in + ds + de + min (A - ds) (B - de)

private lemma _aQ (U V : List ℕ) (hUV : U.length = V.length)
   (hle : ∀ j (hj : j < U.length), U[j]'hj ≤ V[j]'(hUV ▸ hj)) (hs : U.sum = V.sum) :
   ∀ j (hj : j < U.length), U[j]'hj = V[j]'(hUV ▸ hj) := by
 induction U generalizing V with
 | nil => intro j hj; simp at hj
 | cons a r ih =>
   cases V with
   | nil => simp at hUV
   | cons b s =>
     have h0 : a ≤ b := hle 0 (by simp)
     have hsum_le : ∀ (X Y : List ℕ) (hXY : X.length = Y.length),
         (∀ k (hk : k < X.length), X[k]'hk ≤ Y[k]'(by clear * - hXY hk; omega)) → X.sum ≤ Y.sum := by
       intro X; induction X with
       | nil => intro Y h _; cases Y with | nil => simp | cons _ _ => simp at h
       | cons x xs ihx =>
         intro Y h hxy; cases Y with | nil => simp at h | cons y ys =>
           have hx := hxy 0 (by simp)
           have hy := ihx ys (by simp at h; omega) (fun k hk => hxy (k + 1) (by simp; omega))
           simp at hx ⊢; omega
     have hrs := hsum_le r s (by simp at hUV; omega) (fun k hk => hle (k + 1) (by simp; omega))
     simp only [List.sum_cons] at hs
     intro j hj; cases j with
     | zero => simp; omega
     | succ k => exact ih s (by simp at hUV; omega) (fun t ht => hle (t + 1) (by simp; omega)) (by omega) k (by simp at hj; omega)

private lemma _aV {M sr b₁ c₁ : ℕ} (b_cur c_in : List _b)
   (hM3 : 3 ≤ M) (hblen : b_cur.length = M) (hclen : c_in.length = M)
   (hb2 : ∀ it ∈ b_cur, 2 ≤ it.deg) (hb0 : 3 ≤ (b_cur[0]'(by clear * - hblen hM3; omega)).deg)
   (hc2 : ∀ it ∈ c_in, 2 ≤ it.deg) (hc0 : 3 ≤ (c_in[0]'(by clear * - hclen hM3; omega)).deg)
   (hsum1 : (b_cur.map _b.deg).sum = (2 * M + 1) + sr + c₁)
   (hsum2 : (b_cur.map _b.deg).sum + b₁ = (c_in.map _b.deg).sum + c₁)
   (hfc : sr ≤ _bh b_cur c_in) :
   ∃ (d_00 d_start d_end : ℕ) (js je : Fin (M - 1))
     (d_int eb_int ec_int : List ℕ) (eb0 ec0 : ℕ)
     (hdil : d_int.length = M - 1) (hebl : eb_int.length = M - 1) (hecl : ec_int.length = M - 1),
     d_00 + d_start + d_end + d_int.sum = sr ∧
     3 + d_00 + d_start + eb0 = (b_cur[0]'(by clear * - hblen hM3; omega)).deg ∧
     3 + d_00 + d_end + ec0 = (c_in[0]'(by clear * - hclen hM3; omega)).deg ∧
     (∀ i (hi : i < M - 1),
       2 + d_int[i]'(by clear * - hdil hi; omega) + (if i = je.val then d_end else 0) + eb_int[i]'(by clear * - hebl hi; omega) =
         (b_cur[i + 1]'(by clear * - hblen hi; omega)).deg ∧
       2 + d_int[i]'(by clear * - hdil hi; omega) + (if i = js.val then d_start else 0) + ec_int[i]'(by clear * - hecl hi; omega) =
         (c_in[i + 1]'(by clear * - hclen hi; omega)).deg) ∧
     eb0 + eb_int.sum = c₁ ∧
     ec0 + ec_int.sum = b₁ ∧
     (0 < d_start → 0 < d_end → js ≠ je) ∧
     (0 < d_00 + d_start + d_end → ∀ i (hi : i < M - 1),
       eb_int[i]'(by clear * - hebl hi; omega) = 0 ∨ ec_int[i]'(by clear * - hecl hi; omega) = 0) ∧
     (0 < d_00 → ∀ i (hi : i < M - 1),
       eb_int[i]'(by clear * - hebl hi; omega) ≤ d_end ∧ ec_int[i]'(by clear * - hecl hi; omega) ≤ d_start) ∧
     (sr ≤ _v b_cur c_in + _bt b_cur c_in → d_00 = 0) ∧
     d_start ≤ min ((b_cur[0]'(by clear * - hblen hM3; omega)).deg - 3)
       (((b_cur.tail.zip c_in.tail).map (fun x : _b × _b => x.2.deg - x.1.deg)).foldr max 0) ∧
     d_end ≤ min ((c_in[0]'(by clear * - hclen hM3; omega)).deg - 3)
       (((b_cur.tail.zip c_in.tail).map (fun x : _b × _b => x.1.deg - x.2.deg)).foldr max 0) ∧
     d_int.sum ≤ _v b_cur c_in ∧
     (0 < d_00 → d_int.sum = _v b_cur c_in ∧
       d_start = min ((b_cur[0]'(by clear * - hblen hM3; omega)).deg - 3)
         (((b_cur.tail.zip c_in.tail).map (fun x : _b × _b => x.2.deg - x.1.deg)).foldr max 0) ∧
       d_end = min ((c_in[0]'(by clear * - hclen hM3; omega)).deg - 3)
         (((b_cur.tail.zip c_in.tail).map (fun x : _b × _b => x.1.deg - x.2.deg)).foldr max 0)) := by
 have hb_cons : b_cur = (b_cur[0]'(by omega)) :: b_cur.tail := by
   cases b_cur with | nil => simp at hblen; omega | cons _ _ => rfl
 have hc_cons : c_in = (c_in[0]'(by omega)) :: c_in.tail := by
   cases c_in with | nil => simp at hclen; omega | cons _ _ => rfl
 have hhd_b : b_cur.headD ⟨3, []⟩ = b_cur[0]'(by omega) := by
   cases b_cur with | nil => simp at hblen; omega | cons _ _ => rfl
 have hhd_c : c_in.headD ⟨3, []⟩ = c_in[0]'(by omega) := by
   cases c_in with | nil => simp at hclen; omega | cons _ _ => rfl
 have hcaps_len : (_am b_cur c_in).length = M - 1 := by simp [_am, hblen, hclen]
 have hcaps_get : ∀ i (hi : i < M - 1),
     (_am b_cur c_in)[i]'(by omega) =
       min ((b_cur[i + 1]'(by omega)).deg - 2) ((c_in[i + 1]'(by omega)).deg - 2) := fun i hi => by
   simp only [_am, List.getElem_map, List.getElem_zip, List.getElem_tail]
 have hcaps_sum : (_am b_cur c_in).sum = _v b_cur c_in := rfl
 let L_ec := (b_cur.tail.zip c_in.tail).map (fun p => p.2.deg - p.1.deg)
 let L_eb := (b_cur.tail.zip c_in.tail).map (fun p => p.1.deg - p.2.deg)
 have hL_ec_ne : L_ec ≠ [] := by
   intro h; have := congrArg List.length h; simp [L_ec, hblen, hclen] at this; omega
 have hL_eb_ne : L_eb ≠ [] := by
   intro h; have := congrArg List.length h; simp [L_eb, hblen, hclen] at this; omega
 rcases List.mem_iff_getElem.mp ((_M L_ec).2.resolve_left hL_ec_ne) with ⟨ks, hks_lt, hks_eq⟩
 rcases List.mem_iff_getElem.mp ((_M L_eb).2.resolve_left hL_eb_ne) with ⟨ke, hke_lt, hke_eq⟩
 have hks_m : ks < M - 1 := by simp [L_ec, hblen, hclen] at hks_lt; omega
 have hke_m : ke < M - 1 := by simp [L_eb, hblen, hclen] at hke_lt; omega
 let Es := L_ec.foldr max 0
 let Ee := L_eb.foldr max 0
 have hks_v : (c_in[ks + 1]'(by omega)).deg - (b_cur[ks + 1]'(by omega)).deg = Es := by
   simpa [L_ec, Es, List.getElem_tail] using hks_eq
 have hke_v : (b_cur[ke + 1]'(by omega)).deg - (c_in[ke + 1]'(by omega)).deg = Ee := by
   simpa [L_eb, Ee, List.getElem_tail] using hke_eq
 have hle_Es : ∀ i (hi : i < M - 1), (c_in[i + 1]'(by omega)).deg - (b_cur[i + 1]'(by omega)).deg ≤ Es := by
   intro i hi
   have hmem : (c_in[i + 1]'(by omega)).deg - (b_cur[i + 1]'(by omega)).deg ∈ L_ec :=
     List.mem_iff_getElem.mpr ⟨i, by simp [L_ec, hblen, hclen]; omega, by simp [L_ec, List.getElem_tail]⟩
   exact (_M L_ec).1 _ hmem
 have hle_Ee : ∀ i (hi : i < M - 1), (b_cur[i + 1]'(by omega)).deg - (c_in[i + 1]'(by omega)).deg ≤ Ee := by
   intro i hi
   have hmem : (b_cur[i + 1]'(by omega)).deg - (c_in[i + 1]'(by omega)).deg ∈ L_eb :=
     List.mem_iff_getElem.mpr ⟨i, by simp [L_eb, hblen, hclen]; omega, by simp [L_eb, List.getElem_tail]⟩
   exact (_M L_eb).1 _ hmem
 let A := (b_cur[0]'(by omega)).deg - 3
 let B := (c_in[0]'(by omega)).deg - 3
 let sr_int := min sr (_v b_cur c_in)
 rcases _b4 (_am b_cur c_in) sr_int (by rw [hcaps_sum]; exact Nat.min_le_right _ _) with
   ⟨d_int, hdil, hd_le, hd_sum⟩
 let rem := sr - sr_int
 let ds_cap := min A Es
 let de_cap := min B Ee
 let d_start := min rem ds_cap
 let d_end := min (rem - d_start) de_cap
 let d_00 := rem - d_start - d_end
 have hfc' : sr ≤ _v b_cur c_in + ds_cap + de_cap + min (A - ds_cap) (B - de_cap) := by
   dsimp only [_bh] at hfc; rw [hhd_b, hhd_c] at hfc; exact hfc
 have hd00_bd : d_00 ≤ min (A - ds_cap) (B - de_cap) := by
   dsimp only [d_00, d_end, d_start, rem, sr_int] at *
   clear * - hfc'; omega
 let eb0 := A - d_00 - d_start
 let ec0 := B - d_00 - d_end
 let eb_int := List.ofFn (fun i : Fin (M - 1) =>
   (b_cur[i.val + 1]'(by clear * - hblen; omega)).deg - 2 - d_int[i.val]'(by clear * - hdil hcaps_len; omega) - (if i.val = ke then d_end else 0))
 let ec_int := List.ofFn (fun i : Fin (M - 1) =>
   (c_in[i.val + 1]'(by clear * - hclen; omega)).deg - 2 - d_int[i.val]'(by clear * - hdil hcaps_len; omega) - (if i.val = ks then d_start else 0))
 have hdi_full : 0 < rem → ∀ i (hi : i < M - 1),
     d_int[i]'(by clear * - hdil hcaps_len hi; omega) = min ((b_cur[i + 1]'(by clear * - hblen hi; omega)).deg - 2) ((c_in[i + 1]'(by clear * - hclen hi; omega)).deg - 2) := by
   intro hrem i hi
   have hsr_ge : _v b_cur c_in ≤ sr := by dsimp only [rem, sr_int] at hrem; clear * - hrem; omega
   have hsum_eq : d_int.sum = (_am b_cur c_in).sum := by rw [hd_sum, hcaps_sum]; dsimp only [sr_int]; clear * - hsr_ge; omega
   rw [← hcaps_get i hi]
   exact _aQ d_int (_am b_cur c_in) (by clear * - hdil hcaps_len; omega)
     (fun j hj => hd_le j (by clear * - hdil hcaps_len hj; omega)) hsum_eq i (by clear * - hdil hcaps_len hi; omega)
 have hpt : ∀ i (hi : i < M - 1),
     2 + d_int[i]'(by clear * - hdil hcaps_len hi; omega) + (if i = ke then d_end else 0) + eb_int[i]'(by simp [eb_int]; exact hi) =
       (b_cur[i + 1]'(by clear * - hblen hi; omega)).deg ∧
     2 + d_int[i]'(by clear * - hdil hcaps_len hi; omega) + (if i = ks then d_start else 0) + ec_int[i]'(by simp [ec_int]; exact hi) =
       (c_in[i + 1]'(by clear * - hclen hi; omega)).deg := by
   intro i hi
   have hbi2 : 2 ≤ (b_cur[i + 1]'(by clear * - hblen hi; omega)).deg := hb2 _ (List.getElem_mem _)
   have hci2 : 2 ≤ (c_in[i + 1]'(by clear * - hclen hi; omega)).deg := hc2 _ (List.getElem_mem _)
   have hdi_le : d_int[i]'(by clear * - hdil hcaps_len hi; omega) ≤ min ((b_cur[i + 1]'(by clear * - hblen hi; omega)).deg - 2) ((c_in[i + 1]'(by clear * - hclen hi; omega)).deg - 2) := by
     rw [← hcaps_get i hi]; exact hd_le i (by clear * - hcaps_len hi; omega)
   simp only [eb_int, ec_int, List.getElem_ofFn]
   constructor
   · split_ifs with hke
     · subst hke
       by_cases hrem : 0 < rem
       · have hdi := hdi_full hrem i hi
         have hde_le : d_end ≤ Ee := by dsimp only [d_end, de_cap]; clear * - ; omega
         clear * - hbi2 hci2 hdi hke_v hde_le; omega
       · have hde0 : d_end = 0 := by dsimp only [d_end, d_start]; clear * - hrem; omega
         clear * - hbi2 hdi_le hde0; omega
     · clear * - hbi2 hdi_le; omega
   · split_ifs with hks
     · subst hks
       by_cases hrem : 0 < rem
       · have hdi := hdi_full hrem i hi
         have hds_le : d_start ≤ Es := by dsimp only [d_start, ds_cap]; clear * - ; omega
         clear * - hbi2 hci2 hdi hks_v hds_le; omega
       · have hds0 : d_start = 0 := by dsimp only [d_start]; clear * - hrem; omega
         clear * - hci2 hdi_le hds0; omega
     · clear * - hci2 hdi_le; omega
 have hd00_le_A : d_00 + d_start ≤ A := by
   have h1 : d_00 ≤ A - ds_cap := le_trans hd00_bd (Nat.min_le_left _ _)
   have h2 : d_start ≤ ds_cap := Nat.min_le_right _ _
   have h3 : ds_cap ≤ A := Nat.min_le_left _ _
   clear * - h1 h2 h3; omega
 have hd00_le_B : d_00 + d_end ≤ B := by
   have h1 : d_00 ≤ B - de_cap := le_trans hd00_bd (Nat.min_le_right _ _)
   have h2 : d_end ≤ de_cap := Nat.min_le_right _ _
   have h3 : de_cap ≤ B := Nat.min_le_left _ _
   clear * - h1 h2 h3; omega
 have hsum_arith : ∀ (x0 x1 x2 xs ebs hd_deg tl_sum tot_sum M0 sr0 : ℕ),
     3 ≤ M0 → 3 ≤ hd_deg → x0 + x1 + x2 + xs = sr0 → x0 + x1 ≤ hd_deg - 3 →
     2 * (M0 - 1) + xs + x2 + ebs = tl_sum → tot_sum = hd_deg + tl_sum →
     (hd_deg - 3 - x0 - x1) + ebs + (2 * M0 + 1) + sr0 = tot_sum := by
   clear * - ; intro x0 x1 x2 xs ebs hd_deg tl_sum tot_sum M0 sr0 hM3 hhd htot hle ht hsp; omega
 have htot_sr : d_00 + d_start + d_end + d_int.sum = sr := by
   dsimp only [d_00, d_end, d_start, rem, sr_int]; rw [hd_sum]; clear * - hfc'; omega
 have hbsum : eb0 + eb_int.sum + (2 * M + 1) + sr = (b_cur.map _b.deg).sum :=
   hsum_arith d_00 d_start d_end d_int.sum eb_int.sum (b_cur[0]'(by clear * - hblen hM3; omega)).deg
     (b_cur.tail.map _b.deg).sum (b_cur.map _b.deg).sum M sr hM3 hb0 htot_sr hd00_le_A
     (_a3 (M - 1) b_cur.tail d_int eb_int ke d_end
       (by simp [hblen]) (by clear * - hdil hcaps_len; omega) (by simp [eb_int]) hke_m
       (fun i hi => by simpa [List.getElem_tail] using (hpt i hi).1))
     (_ap b_cur (by clear * - hblen hM3; omega))
 have hcsum : ec0 + ec_int.sum + (2 * M + 1) + sr = (c_in.map _b.deg).sum :=
   hsum_arith d_00 d_end d_start d_int.sum ec_int.sum (c_in[0]'(by clear * - hclen hM3; omega)).deg
     (c_in.tail.map _b.deg).sum (c_in.map _b.deg).sum M sr hM3 hc0 (by clear * - htot_sr; omega) hd00_le_B
     (_a3 (M - 1) c_in.tail d_int ec_int ks d_start
       (by simp [hclen]) (by clear * - hdil hcaps_len; omega) (by simp [ec_int]) hks_m
       (fun i hi => by simpa [List.getElem_tail] using (hpt i hi).2))
     (_ap c_in (by clear * - hclen hM3; omega))
 refine ⟨d_00, d_start, d_end, ⟨ks, hks_m⟩, ⟨ke, hke_m⟩, d_int, eb_int, ec_int, eb0, ec0,
   by clear * - hdil hcaps_len; omega, by simp [eb_int], by simp [ec_int], htot_sr, ?_, ?_, hpt,
   by clear * - hbsum hsum1; omega, by clear * - hcsum hsum1 hsum2; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
 · dsimp only [eb0, A] at hd00_le_A ⊢; clear * - hd00_le_A hb0; omega
 · dsimp only [ec0, B] at hd00_le_B ⊢; clear * - hd00_le_B hc0; omega
 · intro hds hde heq
   have hk : ks = ke := congrArg Fin.val heq
   subst hk
   have hEs : 0 < Es := lt_of_lt_of_le hds (le_trans (Nat.min_le_right rem ds_cap) (Nat.min_le_right A Es))
   have hEe : 0 < Ee := lt_of_lt_of_le hde (le_trans (Nat.min_le_right (rem - d_start) de_cap) (Nat.min_le_right B Ee))
   clear * - hks_v hke_v hEs hEe; omega
 · intro hpos i hi
   have hrem : 0 < rem :=
     (by clear * - ; intro r a b h; omega : ∀ r a b : ℕ, 0 < (r - min r a - min (r - min r a) b) + min r a + min (r - min r a) b → 0 < r)
       rem ds_cap de_cap hpos
   have hdi := hdi_full hrem i hi
   have hbi2 : 2 ≤ (b_cur[i + 1]'(by clear * - hblen hi; omega)).deg := hb2 _ (List.getElem_mem _)
   have hci2 : 2 ≤ (c_in[i + 1]'(by clear * - hclen hi; omega)).deg := hc2 _ (List.getElem_mem _)
   simp only [eb_int, ec_int, List.getElem_ofFn]
   clear * - hdi hbi2 hci2; omega
 · intro hd00 i hi
   have hrem : 0 < rem :=
     (by clear * - ; intro r a b h; omega : ∀ r a b : ℕ, 0 < r - min r a - min (r - min r a) b → 0 < r)
       rem ds_cap de_cap hd00
   have hdi := hdi_full hrem i hi
   have hbi2 : 2 ≤ (b_cur[i + 1]'(by clear * - hblen hi; omega)).deg := hb2 _ (List.getElem_mem _)
   have hci2 : 2 ≤ (c_in[i + 1]'(by clear * - hclen hi; omega)).deg := hc2 _ (List.getElem_mem _)
   have h1 : d_00 ≤ A - ds_cap := le_trans hd00_bd (Nat.min_le_left _ _)
   have h2 : d_00 ≤ B - de_cap := le_trans hd00_bd (Nat.min_le_right _ _)
   have hmin_sat : ∀ r a b : ℕ, 0 < r - min r a - min (r - min r a) b → min r a = a ∧ min (r - min r a) b = b := by
     clear * - ; intro r a b h; omega
   have hds_c : d_start = ds_cap := (hmin_sat rem ds_cap de_cap hd00).1
   have hde_c : d_end = de_cap := (hmin_sat rem ds_cap de_cap hd00).2
   have hmin_r : ∀ x y z : ℕ, 0 < z → z ≤ x - min x y → min x y = y := by clear * - ; intro x y z h1 h2; omega
   have hds_eq : d_start = Es := hds_c.trans (hmin_r A Es d_00 hd00 h1)
   have hde_eq : d_end = Ee := hde_c.trans (hmin_r B Ee d_00 hd00 h2)
   have hb_le := hle_Ee i hi; have hc_le := hle_Es i hi
   simp only [eb_int, ec_int, List.getElem_ofFn]
   exact ⟨(by clear * - ; intro b c di de ee x h1 h2 h3 h4 h5; omega :
       ∀ b c di de ee x : ℕ, di = min (b - 2) (c - 2) → 2 ≤ b → 2 ≤ c → de = ee → b - c ≤ ee →
         b - 2 - di - x ≤ de)
       (b_cur[i + 1]'(by clear * - hblen hi; omega)).deg (c_in[i + 1]'(by clear * - hclen hi; omega)).deg
       (d_int[i]'(by clear * - hdil hcaps_len hi; omega)) d_end Ee (if i = ke then d_end else 0)
       hdi hbi2 hci2 hde_eq hb_le,
     (by clear * - ; intro b c di ds es x h1 h2 h3 h4 h5; omega :
       ∀ b c di ds es x : ℕ, di = min (b - 2) (c - 2) → 2 ≤ b → 2 ≤ c → ds = es → c - b ≤ es →
         c - 2 - di - x ≤ ds)
       (b_cur[i + 1]'(by clear * - hblen hi; omega)).deg (c_in[i + 1]'(by clear * - hclen hi; omega)).deg
       (d_int[i]'(by clear * - hdil hcaps_len hi; omega)) d_start Es (if i = ks then d_start else 0)
       hdi hbi2 hci2 hds_eq hc_le⟩
 · intro hend
   dsimp only [_bt] at hend; rw [hhd_b, hhd_c] at hend
   exact (by clear * - ; intro s d a b h; omega :
     ∀ s d a b : ℕ, s ≤ d + (a + b) →
       (s - min s d) - min (s - min s d) a - min ((s - min s d) - min (s - min s d) a) b = 0)
     sr (_v b_cur c_in) ds_cap de_cap hend
 · exact Nat.min_le_right rem ds_cap
 · exact Nat.min_le_right (rem - d_start) de_cap
 · rw [hd_sum]; exact Nat.min_le_right sr (_v b_cur c_in)
 · intro hd00
   have hmin_sat : ∀ r a b : ℕ, 0 < r - min r a - min (r - min r a) b → min r a = a ∧ min (r - min r a) b = b ∧ 0 < r := by
     clear * - ; intro r a b h; omega
   rcases hmin_sat rem ds_cap de_cap hd00 with ⟨hds_c, hde_c, hrem⟩
   exact ⟨by rw [hd_sum]; dsimp only [rem, sr_int] at hrem ⊢; clear * - hrem; omega, hds_c, hde_c⟩

private lemma _b5 (b_cur c_in : List _b) {sr b₁ c₁ : ℕ}
   (hblen : b_cur.length = 3) (hclen : c_in.length = 3)
   (hb2 : ∀ it ∈ b_cur, 2 ≤ it.deg) (hb0 : 3 ≤ (b_cur[0]'(by omega)).deg)
   (hc2 : ∀ it ∈ c_in, 2 ≤ it.deg) (hc0 : 3 ≤ (c_in[0]'(by omega)).deg)
   (hsum1 : (b_cur.map _b.deg).sum = 7 + sr + c₁)
   (hsum2 : (b_cur.map _b.deg).sum + b₁ = (c_in.map _b.deg).sum + c₁)
   (hsrb : sr ≤ b₁) (hsrc : sr ≤ c₁)
   (hsort : ((c_in[1]'(by omega)).deg ≤ (c_in[0]'(by omega)).deg ∧
             (c_in[2]'(by omega)).deg ≤ (c_in[0]'(by omega)).deg) ∨
            ((b_cur[1]'(by omega)).deg ≤ (b_cur[0]'(by omega)).deg ∧
             (b_cur[2]'(by omega)).deg ≤ (b_cur[0]'(by omega)).deg)) :
   ∃ (d_00 d_start d_end : ℕ) (js je : Fin 2)
     (d_int eb_int ec_int : List ℕ) (eb0 ec0 : ℕ)
     (hdil : d_int.length = 2) (hebl : eb_int.length = 2) (hecl : ec_int.length = 2),
     d_00 + d_start + d_end + d_int.sum = sr ∧
     3 + d_00 + d_start + eb0 = (b_cur[0]'(by omega)).deg ∧
     3 + d_00 + d_end + ec0 = (c_in[0]'(by omega)).deg ∧
     (∀ i (hi : i < 2),
       2 + d_int[i]'(by clear * - hdil hi; omega) + (if i = je.val then d_end else 0) + eb_int[i]'(by clear * - hebl hi; omega) =
         (b_cur[i + 1]'(by clear * - hblen hi; omega)).deg ∧
       2 + d_int[i]'(by clear * - hdil hi; omega) + (if i = js.val then d_start else 0) + ec_int[i]'(by clear * - hecl hi; omega) =
         (c_in[i + 1]'(by clear * - hclen hi; omega)).deg) ∧
     eb0 + eb_int.sum = c₁ ∧
     ec0 + ec_int.sum = b₁ ∧
     (0 < d_start → 0 < d_end → js ≠ je) ∧
     (0 < d_00 + d_start + d_end → ∀ i (hi : i < 2),
       eb_int[i]'(by clear * - hebl hi; omega) = 0 ∨ ec_int[i]'(by clear * - hecl hi; omega) = 0) := by
 have hfc : sr ≤ _bh b_cur c_in := by
   rcases List.length_eq_three.mp hblen with ⟨b0, b1, b2, rfl⟩
   rcases List.length_eq_three.mp hclen with ⟨c0, c1, c2, rfl⟩
   have hb1_2 : 2 ≤ b1.deg := hb2 b1 (by simp); have hb2_2 : 2 ≤ b2.deg := hb2 b2 (by simp)
   have hc1_2 : 2 ≤ c1.deg := hc2 c1 (by simp); have hc2_2 : 2 ≤ c2.deg := hc2 c2 (by simp)
   simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hsum1 hsum2
   simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hb0 hc0 hsort
   simp only [_bh, _v, List.headD_cons, List.tail_cons,
     List.zip_cons_cons, List.zip_nil_right, List.map_cons, List.map_nil,
     List.sum_cons, List.sum_nil, List.foldr_cons, List.foldr_nil, add_zero]
   set d1 := min (b1.deg - 2) (c1.deg - 2)
   set d2 := min (b2.deg - 2) (c2.deg - 2)
   set A := b0.deg - 3; set B := c0.deg - 3
   set Es := max (c1.deg - b1.deg) (max (c2.deg - b2.deg) 0)
   set Ee := max (b1.deg - c1.deg) (max (b2.deg - c2.deg) 0)
   set ds := min A Es; set de := min B Ee
   have hkey : d1 + d2 + ds + de + min (A - ds) (B - de) = d1 + d2 + min (A + de) (B + ds) := by
     have hds : ds ≤ A := Nat.min_le_left _ _; have hde : de ≤ B := Nat.min_le_left _ _
     clear * - hds hde; omega
   rw [hkey]
   have hEs1 : c1.deg - b1.deg ≤ Es := le_max_left _ _
   have hEs2 : c2.deg - b2.deg ≤ Es := le_trans (le_max_left _ _) (le_max_right _ _)
   have hEe1 : b1.deg - c1.deg ≤ Ee := le_max_left _ _
   have hEe2 : b2.deg - c2.deg ≤ Ee := le_trans (le_max_left _ _) (le_max_right _ _)
   have hds_c : ds = A ∨ ds = Es := min_choice A Es
   have hde_c : de = B ∨ de = Ee := min_choice B Ee
   have hd1_c : d1 = b1.deg - 2 ∨ d1 = c1.deg - 2 := min_choice _ _
   have hd2_c : d2 = b2.deg - 2 ∨ d2 = c2.deg - 2 := min_choice _ _
   have hA_def : A = b0.deg - 3 := rfl; have hB_def : B = c0.deg - 3 := rfl
   have h1 : sr ≤ d1 + d2 + A + de := by
     rcases hde_c with hde | hde <;> rcases hd1_c with hd1 | hd1 <;> rcases hd2_c with hd2 | hd2 <;>
       (clear * - hb0 hc0 hb1_2 hb2_2 hc1_2 hc2_2 hsum1 hsum2 hsrb hsrc hsort hA_def hB_def hde hd1 hd2 hEe1 hEe2; omega)
   have h2 : sr ≤ d1 + d2 + B + ds := by
     rcases hds_c with hds | hds <;> rcases hd1_c with hd1 | hd1 <;> rcases hd2_c with hd2 | hd2 <;>
       (clear * - hb0 hc0 hb1_2 hb2_2 hc1_2 hc2_2 hsum1 hsum2 hsrb hsrc hsort hA_def hB_def hds hd1 hd2 hEs1 hEs2; omega)
   clear * - h1 h2; omega
 rcases _aV b_cur c_in le_rfl hblen hclen hb2 hb0 hc2 hc0 hsum1 hsum2 hfc with
   ⟨d_00, ds, de, js, je, di, ebi, eci, eb0, ec0, hdil, hebl, hecl, hdt, hb0e, hc0e, hpt, hebt, hect, hne, hxor, _, _, _, _, _, _⟩
 exact ⟨d_00, ds, de, js, je, di, ebi, eci, eb0, ec0, hdil, hebl, hecl, hdt, hb0e, hc0e, hpt, hebt, hect, hne, hxor⟩

private lemma _w {M n : ℕ} (h1 : n = M) (h2 : 3 ≤ M) : 0 < n := by omega

private lemma _h {M n i : ℕ} (h1 : n = M) (hi : i < M - 1) : i + 1 < n := by omega

private def _D (it : _b) : ℕ :=
 (it.ops.filter (fun op => decide (_j op = 1))).length

private def _n (L : List _b) : ℕ :=
 (L.map _D).sum

private lemma _aR {M n : ℕ} (h1 : n = M - 1) (h2 : 4 ≤ M) : 0 < n := by omega

private lemma _bw {M n : ℕ} (h1 : n = M) (h2 : 3 ≤ M) : 1 < n := by omega

private lemma _bq {M n : ℕ} (h1 : n = M) (h2 : 3 ≤ M) : 2 < n := by omega

private abbrev _b.u1 (it : _b) : ℕ := _D it

private lemma _b6 : ∀ (caps : List ℕ) (s : ℕ), s ≤ caps.sum →
   ∃ (d : List ℕ) (hd : d.length = caps.length),
     (∀ i (hi : i < caps.length), d[i]'(hd.symm ▸ hi) ≤ caps[i]'hi) ∧ d.sum = s
 | [], s, hs => ⟨[], rfl, fun _ hi => by simp at hi, by simp at hs; exact hs.symm⟩
 | a :: r, s, hs => by
   let d0 := min a s
   rcases _b6 r (s - d0) (by simp only [List.sum_cons] at hs; dsimp only [d0]; omega) with
     ⟨dr, hdr, hle, hsum⟩
   refine ⟨d0 :: dr, by simp [hdr], fun i hi => ?_, by simp only [List.sum_cons, hsum]; dsimp only [d0]; omega⟩
   cases i with
   | zero => simp only [List.getElem_cons_zero]; dsimp only [d0]; omega
   | succ k => exact hle k (Nat.lt_of_succ_lt_succ hi)

private lemma _bu {a b c d : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b) (hc : 3 ≤ c) (hd : 2 ≤ d) :
   let A := a - 3; let B := b - 3; let C := c - 2; let D := d - 2
   let x1 := min A B; let x3 := min C D
   let x2 := min (B - x1) (C - x3); let y2 := min (A - x1) (D - x3)
   min (b - 3) (c - 3) + min (d - 2) (a - 2) ≤ x1 + x2 + y2 + x3 := by
 intro A B C D x1 x3 x2 y2
 dsimp only [x2, y2, x1, x3, A, B, C, D]
 by_cases hcd : c - 2 ≤ d - 2
 · rw [Nat.min_eq_left hcd]; omega
 · rw [Nat.min_eq_right (le_of_not_ge hcd)]; omega

private lemma _aq (L : List _b) (hL : 0 < L.length) :
   (L.map _b.deg).sum = (L[0]'hL).deg + (L.tail.map _b.deg).sum := by
 cases L with | nil => simp at hL | cons _ _ => simp

                                                                                        

private lemma _bi {α : Type*} (L : List α) {jh jp : ℕ}
   (hjh : jh < L.length) (hjp : jp < L.length) (hne : jp ≠ jh) (x' : α) :
   x' ∈ _Q (L.set jh x') jp := by
 dsimp only [_Q]
 by_cases hlt : jh < jp
 · apply List.mem_append_left
   exact List.mem_iff_getElem.mpr ⟨jh, by simp; clear * - hjh hjp hlt; omega,
     by rw [List.getElem_take, List.getElem_set_self]⟩
 · apply List.mem_append_right
   exact List.mem_iff_getElem.mpr ⟨jh - (jp + 1), by simp; clear * - hjh hjp hlt hne; omega,
     by simp only [List.getElem_drop, show jp + 1 + (jh - (jp + 1)) = jh by clear * - hlt hne; omega,
       List.getElem_set_self]⟩

private lemma _aS {α : Type*} (L : List α) {jh jp k : ℕ}
   (_hjh : jh < L.length) (hjp : jp < L.length) (hk : k < L.length)
   (hkjh : k ≠ jh) (hkjp : k ≠ jp) (x' : α) :
   L[k]'hk ∈ _Q (L.set jh x') jp := by
 dsimp only [_Q]
 by_cases hlt : k < jp
 · apply List.mem_append_left
   exact List.mem_iff_getElem.mpr ⟨k, by simp; clear * - hk hjp hlt; omega,
     by rw [List.getElem_take, List.getElem_set_ne (Ne.symm hkjh)]⟩
 · apply List.mem_append_right
   exact List.mem_iff_getElem.mpr ⟨k - (jp + 1), by simp; clear * - hk hjp hlt hkjp; omega,
     by simp only [List.getElem_drop, show jp + 1 + (k - (jp + 1)) = k by clear * - hlt hkjp; omega,
       List.getElem_set_ne (Ne.symm hkjh)]⟩

private lemma _ar {M c₁ b₁ sr jb hc jc : ℕ}
   (b_cur c_in : List _b)
   (hM4 : 4 ≤ M) (hblen : b_cur.length = M) (hclen : c_in.length = M)
   (hb_all : ∀ it ∈ b_cur, it.valid true) (hc_all : ∀ it ∈ c_in, it.valid false)
   (hjbM : jb < M) (hhcM : hc < M) (hjcM : jc < M) (hjc_ne : jc ≠ hc)
   (hb_keep3 : ∃ kb, ∃ hkbM : kb < M, kb ≠ jb ∧ 3 ≤ (b_cur[kb]'(hblen.symm ▸ hkbM)).deg)
   (hc_keep3 : 3 ≤ (c_in[hc]'(hclen.symm ▸ hhcM)).deg -
       ((b_cur[jb]'(hblen.symm ▸ hjbM)).deg - (c_in[jc]'(hclen.symm ▸ hjcM)).deg) ∨
     ∃ kc, ∃ hkcM : kc < M, kc ≠ hc ∧ kc ≠ jc ∧ 3 ≤ (c_in[kc]'(hclen.symm ▸ hkcM)).deg)
   (hlt : (c_in[jc]'(hclen.symm ▸ hjcM)).deg < (b_cur[jb]'(hblen.symm ▸ hjbM)).deg)
   (he : (b_cur[jb]'(hblen.symm ▸ hjbM)).deg - (c_in[jc]'(hclen.symm ▸ hjcM)).deg ≤
     (c_in[hc]'(hclen.symm ▸ hhcM)).deg - 2)
   (hsr_ge : (b_cur[jb]'(hblen.symm ▸ hjbM)).deg - 2 ≤ sr)
   (hsum1 : (b_cur.map _b.deg).sum = (2 * M + 1) + sr + c₁)
   (hsum2 : (b_cur.map _b.deg).sum + b₁ = (c_in.map _b.deg).sum + c₁)
   (hsrc : sr + 3 ≤ M + c₁) (hsrb : sr + 3 ≤ M + b₁) :
   let c0 := c_in[hc]'(hclen.symm ▸ hhcM)
   let cj := c_in[jc]'(hclen.symm ▸ hjcM)
   let bj := b_cur[jb]'(hblen.symm ▸ hjbM)
   let op : S5Op := S5Op.pairC bj.deg cj.deg bj.ops cj.ops
   let c0' : _b := ⟨c0.deg - (bj.deg - cj.deg), op :: c0.ops⟩
   ∃ (b_next c_next : List _b) (hbn : b_next.length = M - 1) (hcn : c_next.length = M - 1),
     List.Pairwise _o b_next ∧ (∀ it ∈ b_next, it.valid true) ∧
     (3 ≤ (b_next[0]'(_aR hbn hM4)).deg) ∧
     List.Pairwise _o c_next ∧ (∀ it ∈ c_next, it.valid false) ∧
     (3 ≤ (c_next[0]'(_aR hcn hM4)).deg) ∧
     c0' ∈ c_next ∧
     (bj ::ₘ (b_next : Multiset _b)) = (b_cur : Multiset _b) ∧
     (cj ::ₘ c0 ::ₘ (c_next : Multiset _b)) = (c0' ::ₘ (c_in : Multiset _b)) ∧
     (b_next.map _b.deg).sum = (2 * (M - 1) + 1) + (sr - (bj.deg - 2)) + c₁ ∧
     (b_next.map _b.deg).sum + b₁ = (c_next.map _b.deg).sum + c₁ ∧
     _r b_next + _d b_next + _d c_next =
       _r b_cur + _d b_cur + _d c_in ∧
     _s c_next + _e b_next + _e c_next =
       _s c_in + _e b_cur + _e c_in ∧
     (sr - (bj.deg - 2)) + _g b_next + _g c_next =
       sr + _g b_cur + _g c_in ∧
     (2 * (M - 1) + 1) + _a b_next + _a c_next =
       (2 * M + 1) + _a b_cur + _a c_in ∧
     (sr - (bj.deg - 2)) + 3 ≤ (M - 1) + c₁ ∧
     (sr - (bj.deg - 2)) + 3 ≤ (M - 1) + b₁ := by
 intro c0 cj bj op c0'
 have hy2 : 2 ≤ cj.deg := (hc_all cj (List.getElem_mem _)).1
 have hc0_2 : 2 ≤ c0.deg := (hc_all c0 (List.getElem_mem _)).1
 have hx3 : 3 ≤ bj.deg := by dsimp only [bj, cj] at hy2 ⊢; clear * - hy2 hlt; omega
 have hc0'_val : c0'.valid false :=
   ⟨by dsimp only [c0', c0, bj, cj] at hc0_2 ⊢; clear * - he hc0_2; omega, rfl,
     ⟨hy2, hlt, (hb_all bj (List.getElem_mem _)).2, (hc_all cj (List.getElem_mem _)).2⟩,
     (hc_all c0 (List.getElem_mem _)).2⟩
 rcases _aY b_cur (j := jb) (by clear * - hjbM hblen; omega) with ⟨hbpl, hbpms⟩
 let b_next := _R (_Q b_cur jb)
 rcases _aL (_Q b_cur jb) with ⟨hbnl, hbnms, hbnpw⟩
 have hbnlex := _ad (_Q b_cur jb)
 change b_next.length = _ at hbnl
 have hbn_len : b_next.length = M - 1 := by clear * - hbnl hbpl hblen; omega
 have hbn_eq : (bj ::ₘ (b_next : Multiset _b)) = (b_cur : Multiset _b) := by
   rw [hbnms]; simpa [← Multiset.cons_coe] using hbpms
 rcases _bl c_in (jh := hc) (jp := jc) (by clear * - hhcM hclen; omega)
   (by clear * - hjcM hclen; omega) hjc_ne c0' with ⟨hcpl, hcpms⟩
 let c_next := _R (_Q (c_in.set hc c0') jc)
 rcases _aL (_Q (c_in.set hc c0') jc) with ⟨hcnl, hcnms, hcnpw⟩
 have hcnlex := _ad (_Q (c_in.set hc c0') jc)
 change c_next.length = _ at hcnl
 have hcn_len : c_next.length = M - 1 := by clear * - hcnl hcpl hclen; omega
 have hcn_eq : (cj ::ₘ c0 ::ₘ (c_next : Multiset _b)) = (c0' ::ₘ (c_in : Multiset _b)) := by
   rw [hcnms]; exact hcpms
 have hc0'_in : c0' ∈ c_next := Multiset.mem_coe.mp (hcnms ▸ Multiset.mem_coe.mpr
   (_bi c_in (by clear * - hhcM hclen; omega) (by clear * - hjcM hclen; omega) hjc_ne c0'))
 have hbn_all : ∀ it ∈ b_next, it.valid true := fun it hit => by
   have hm : it ∈ (bj ::ₘ (b_next : Multiset _b)) := by simp [hit]
   rw [hbn_eq] at hm; exact hb_all it (Multiset.mem_coe.mp hm)
 have hcn_all : ∀ it ∈ c_next, it.valid false := fun it hit => by
   have hm : it ∈ (cj ::ₘ c0 ::ₘ (c_next : Multiset _b)) := by simp [hit]
   rw [hcn_eq] at hm; rcases Multiset.mem_cons.mp hm with rfl | hcur; exact hc0'_val; exact hc_all it (Multiset.mem_coe.mp hcur)
 have hbn0 : 3 ≤ (b_next[0]'(by clear * - hbn_len hM4; omega)).deg := by
   have hne : b_next ≠ [] := by intro h; rw [h] at hbn_len; simp at hbn_len; clear * - hbn_len hM4; omega
   rw [← List.head_eq_getElem_zero hne]; rcases hb_keep3 with ⟨kb, hkbM, hkb_ne, hkb3⟩
   have hbk_in : b_cur[kb]'(by clear * - hkbM hblen; omega) ∈ b_next := Multiset.mem_coe.mp (by
     rw [hbnms]; apply Multiset.mem_coe.mpr; dsimp only [_Q]
     by_cases hlt_k : kb < jb
     · apply List.mem_append_left; exact List.mem_iff_getElem.mpr ⟨kb, by simp [hblen]; clear * - hkbM hlt_k; omega, by simp⟩
     · apply List.mem_append_right; exact List.mem_iff_getElem.mpr ⟨kb - (jb + 1), by simp [hblen]; clear * - hkbM hlt_k hkb_ne; omega,
         by simp only [List.getElem_drop]; congr 1; clear * - hlt_k hkb_ne; omega⟩)
   rcases _a2 hbnpw hne hbk_in with heq | hrel
   · rw [← heq]; exact hkb3
   · exact le_trans hkb3 hrel
 have hcn0 : 3 ≤ (c_next[0]'(by clear * - hcn_len hM4; omega)).deg := by
   have hne : c_next ≠ [] := by intro h; rw [h] at hcn_len; simp at hcn_len; clear * - hcn_len hM4; omega
   rw [← List.head_eq_getElem_zero hne]
   rcases hc_keep3 with h03 | ⟨kc, hkcM, hkc_hc, hkc_jc, hkc3⟩
   · rcases _a2 hcnpw hne hc0'_in with heq | hrel
     · rw [← heq]; exact h03
     · exact le_trans h03 hrel
   · have hkc_in : c_in[kc]'(by clear * - hkcM hclen; omega) ∈ c_next := Multiset.mem_coe.mp (hcnms ▸ Multiset.mem_coe.mpr
       (_aS c_in (by clear * - hhcM hclen; omega) (by clear * - hjcM hclen; omega)
         (by clear * - hkcM hclen; omega) hkc_hc hkc_jc c0'))
     rcases _a2 hcnpw hne hkc_in with heq | hrel
     · rw [← heq]; exact hkc3
     · exact le_trans hkc3 hrel
 have hb_dsum : (b_next.map _b.deg).sum + bj.deg = (b_cur.map _b.deg).sum := by
   have h1 := congrArg (fun m => (m.map _b.deg).sum) hbn_eq
   simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at h1
   dsimp only [bj] at h1 ⊢; clear * - h1; omega
 have hc_dsum : (c_next.map _b.deg).sum + bj.deg = (c_in.map _b.deg).sum := by
   have h1 := congrArg (fun m => (m.map _b.deg).sum) hcn_eq
   simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe, c0'] at h1
   dsimp only [c0, bj, cj] at h1 ⊢; clear * - h1 he hlt; omega
 have hdF_b := congrArg (fun m => (m.map _b.dF).sum) hbn_eq
 have hdF_c := congrArg (fun m => (m.map _b.dF).sum) hcn_eq
 simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at hdF_b hdF_c
 have hc0'_dF : c0'.dF = 2 + bj.dF + cj.dF + c0.dF := by simp only [c0', op, _b.dF, _y, _j]
 have hds_b := congrArg (fun m => (m.map _b.ds).sum) hbn_eq
 have hds_c := congrArg (fun m => (m.map _b.ds).sum) hcn_eq
 simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at hds_b hds_c
 have hc0'_ds : c0'.ds = (bj.deg - 2) + bj.ds + cj.ds + c0.ds := by simp only [c0', op, _b.ds, _W, _aI]
 refine ⟨b_next, c_next, hbn_len, hcn_len, hbnlex, hbn_all, hbn0, hcnlex, hcn_all, hcn0,
   hc0'_in, hbn_eq, hcn_eq,
   by dsimp only [bj] at hb_dsum hx3 ⊢; clear * - hb_dsum hsum1 hsr_ge hx3 hM4; omega,
   by clear * - hb_dsum hc_dsum hsum2; omega, ?_, ?_,
   by dsimp only [_g, bj] at hds_b hds_c hc0'_ds ⊢; clear * - hds_b hds_c hc0'_ds hsr_ge; omega,
   by dsimp only [_a]; clear * - hdF_b hdF_c hc0'_dF hM4; omega,
   by clear * - hsrc hx3 hM4; omega, by clear * - hsrb hx3 hM4; omega⟩
 · have h1 := congrArg (fun m => m.map (fun it => it.deg + it.dbw)) hbn_eq
   have h2 := congrArg (fun m => (m.map _b.bExt).sum) hbn_eq
   have h3 := congrArg (fun m => (m.map _b.bExt).sum) hcn_eq
   simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at h1 h2 h3
   have hb'_eq : c0'.bExt = (bj.deg + bj.dbw) ::ₘ (bj.bExt + cj.bExt) + c0.bExt := by
     simp only [c0', op, _b.bExt, _b.dbw, _B, _S]
   rw [hb'_eq, ← Multiset.singleton_add] at h3
   have h23' := add_left_cancel (show (bj.bExt + cj.bExt + c0.bExt) + (_d b_next + _d c_next) =
       (bj.bExt + cj.bExt + c0.bExt) + (_d b_cur + _d c_in + {bj.deg + bj.dbw}) by
     dsimp only [_d] at *; calc _ = (bj.bExt + (b_next.map _b.bExt).sum) + (cj.bExt + (c0.bExt + (c_next.map _b.bExt).sum)) := by abel
       _ = (b_cur.map _b.bExt).sum + (({bj.deg + bj.dbw} + (bj.bExt + cj.bExt) + c0.bExt) + (c_in.map _b.bExt).sum) := by rw [h2, h3]
       _ = _ := by abel)
   have h1' : _r b_next + {bj.deg + bj.dbw} = _r b_cur := by
     dsimp only [_r]; rw [add_comm, Multiset.singleton_add]; exact h1
   calc _r b_next + _d b_next + _d c_next
       = _r b_next + (_d b_next + _d c_next) := add_assoc _ _ _
     _ = _r b_next + (_d b_cur + _d c_in + {bj.deg + bj.dbw}) := by rw [h23']
     _ = (_r b_next + {bj.deg + bj.dbw}) + _d b_cur + _d c_in := by abel
     _ = _r b_cur + _d b_cur + _d c_in := by rw [h1']
 · have h1 := congrArg (fun m => m.map (fun it => it.deg + it.dbc)) hcn_eq
   have h2 := congrArg (fun m => (m.map _b.cExt).sum) hbn_eq
   have h3 := congrArg (fun m => (m.map _b.cExt).sum) hcn_eq
   simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at h1 h2 h3
   have h0eq : c0'.deg + c0'.dbc = c0.deg + c0.dbc := by
     simp only [c0', op, _b.dbc, _L, _aa]; dsimp only [c0, bj, cj]; clear * - he hlt; omega
   rw [h0eq] at h1
   have h1' : _s c_next + {cj.deg + cj.dbc} = _s c_in := by
     have h1s := h1; rw [Multiset.cons_swap] at h1s
     simpa [_s, Multiset.singleton_add, add_comm] using (Multiset.cons_inj_right (c0.deg + c0.dbc)).mp h1s
   have hc'_eq : c0'.cExt = (cj.deg + cj.dbc) ::ₘ (bj.cExt + cj.cExt) + c0.cExt := by
     simp only [c0', op, _b.cExt, _b.dbc, _C, _T]
   rw [hc'_eq, ← Multiset.singleton_add] at h3
   have h23' := add_left_cancel (show (bj.cExt + cj.cExt + c0.cExt) + (_e b_next + _e c_next) =
       (bj.cExt + cj.cExt + c0.cExt) + (_e b_cur + _e c_in + {cj.deg + cj.dbc}) by
     dsimp only [_e] at *; calc _ = (bj.cExt + (b_next.map _b.cExt).sum) + (cj.cExt + (c0.cExt + (c_next.map _b.cExt).sum)) := by abel
       _ = (b_cur.map _b.cExt).sum + (({cj.deg + cj.dbc} + (bj.cExt + cj.cExt) + c0.cExt) + (c_in.map _b.cExt).sum) := by rw [h2, h3]
       _ = _ := by abel)
   calc _s c_next + _e b_next + _e c_next
       = _s c_next + (_e b_next + _e c_next) := add_assoc _ _ _
     _ = _s c_next + (_e b_cur + _e c_in + {cj.deg + cj.dbc}) := by rw [h23']
     _ = (_s c_next + {cj.deg + cj.dbc}) + _e b_cur + _e c_in := by abel
     _ = _s c_in + _e b_cur + _e c_in := by rw [h1']

private lemma _b2 {M sr b₁ c₁ : ℕ} (b_sw c_sw : List _b)
   (hM3 : 3 ≤ M) (hbsw_l : b_sw.length = M) (hcsw_l : c_sw.length = M)
   (hb2 : ∀ it ∈ b_sw, 2 ≤ it.deg) (hb0 : 3 ≤ (b_sw[0]'(_w hbsw_l hM3)).deg)
   (hc2 : ∀ it ∈ c_sw, 2 ≤ it.deg) (hc0 : 3 ≤ (c_sw[0]'(_w hcsw_l hM3)).deg)
   (hsum1 : (b_sw.map _b.deg).sum = (2 * M + 1) + sr + c₁)
   (hsum2 : (b_sw.map _b.deg).sum + b₁ = (c_sw.map _b.deg).sum + c₁)
   (js je : Fin (M - 1)) (s_cap e_cap z_cap : ℕ)
   (hjsne : 0 < s_cap → 0 < e_cap → js ≠ je)
   (hrem : sr ≤ (List.ofFn (fun i : Fin (M - 1) =>
     min ((b_sw[i.val + 1]'(_h hbsw_l i.isLt)).deg - 2)
         ((c_sw[i.val + 1]'(_h hcsw_l i.isLt)).deg - 2))).sum + s_cap + e_cap + z_cap)
   (hs_b0 : s_cap + z_cap ≤ (b_sw[0]'(_w hbsw_l hM3)).deg - 3)
   (he_c0 : e_cap + z_cap ≤ (c_sw[0]'(_w hcsw_l hM3)).deg - 3)
   (hs_c : s_cap ≤ (c_sw[js.val + 1]'(_h hcsw_l js.isLt)).deg - 2 -
     min ((b_sw[js.val + 1]'(_h hbsw_l js.isLt)).deg - 2)
         ((c_sw[js.val + 1]'(_h hcsw_l js.isLt)).deg - 2))
   (he_b : e_cap ≤ (b_sw[je.val + 1]'(_h hbsw_l je.isLt)).deg - 2 -
     min ((b_sw[je.val + 1]'(_h hbsw_l je.isLt)).deg - 2)
         ((c_sw[je.val + 1]'(_h hcsw_l je.isLt)).deg - 2)) :
   ∃ (d_00 d_start d_end : ℕ) (d_int eb_int ec_int : List ℕ) (eb0 ec0 : ℕ)
     (hdil : d_int.length = M - 1) (hebl : eb_int.length = M - 1) (hecl : ec_int.length = M - 1),
     d_00 + d_start + d_end + d_int.sum = sr ∧
     3 + d_00 + d_start + eb0 = (b_sw[0]'(_w hbsw_l hM3)).deg ∧
     3 + d_00 + d_end + ec0 = (c_sw[0]'(_w hcsw_l hM3)).deg ∧
     (∀ i (hi : i < M - 1),
       2 + d_int[i]'(hdil.symm ▸ hi) + (if i = je.val then d_end else 0) + eb_int[i]'(hebl.symm ▸ hi) =
         (b_sw[i + 1]'(_h hbsw_l hi)).deg ∧
       2 + d_int[i]'(hdil.symm ▸ hi) + (if i = js.val then d_start else 0) + ec_int[i]'(hecl.symm ▸ hi) =
         (c_sw[i + 1]'(_h hcsw_l hi)).deg) ∧
     eb0 + eb_int.sum = c₁ ∧ ec0 + ec_int.sum = b₁ ∧
     (0 < d_start → 0 < d_end → js ≠ je) ∧
     (0 < d_00 + d_start + d_end → ∀ i (hi : i < M - 1),
       eb_int[i]'(hebl.symm ▸ hi) = 0 ∨ ec_int[i]'(hecl.symm ▸ hi) = 0) := by
 let caps := List.ofFn (fun i : Fin (M - 1) =>
   min ((b_sw[i.val + 1]'(_h hbsw_l i.isLt)).deg - 2)
       ((c_sw[i.val + 1]'(_h hcsw_l i.isLt)).deg - 2))
 have hcapsl : caps.length = M - 1 := by simp only [caps, List.length_ofFn]
 let sr_int := min sr caps.sum
 rcases _b6 caps sr_int (Nat.min_le_right _ _) with ⟨d_int, hdil, hd_le, hd_sum⟩
 have hdil' : d_int.length = M - 1 := hdil.trans hcapsl
 let rem := sr - sr_int
 have hrem_le : rem ≤ s_cap + e_cap + z_cap := by dsimp only [rem, sr_int, caps]; clear * - hrem; omega
 let d_start := min rem s_cap
 let d_end := min (rem - d_start) e_cap
 let d_00 := rem - d_start - d_end
 let eb0 := (b_sw[0]'(_w hbsw_l hM3)).deg - 3 - d_00 - d_start
 let ec0 := (c_sw[0]'(_w hcsw_l hM3)).deg - 3 - d_00 - d_end
 let eb_int := List.ofFn (fun i : Fin (M - 1) =>
   (b_sw[i.val + 1]'(_h hbsw_l i.isLt)).deg - 2 - d_int[i.val]'(hdil'.symm ▸ i.isLt) - (if i.val = je.val then d_end else 0))
 let ec_int := List.ofFn (fun i : Fin (M - 1) =>
   (c_sw[i.val + 1]'(_h hcsw_l i.isLt)).deg - 2 - d_int[i.val]'(hdil'.symm ▸ i.isLt) - (if i.val = js.val then d_start else 0))
 have hebl' : eb_int.length = M - 1 := by simp only [eb_int, List.length_ofFn]
 have hecl' : ec_int.length = M - 1 := by simp only [ec_int, List.length_ofFn]
 have h0b : 3 + d_00 + d_start + eb0 = (b_sw[0]'(_w hbsw_l hM3)).deg := by
   dsimp only [eb0, d_00, d_end, d_start]; clear * - hrem_le hs_b0 hb0; omega
 have h0c : 3 + d_00 + d_end + ec0 = (c_sw[0]'(_w hcsw_l hM3)).deg := by
   dsimp only [ec0, d_00, d_end, d_start]; clear * - hrem_le he_c0 hc0; omega
 have hpt : ∀ i (hi : i < M - 1),
     2 + d_int[i]'(hdil'.symm ▸ hi) + (if i = je.val then d_end else 0) + eb_int[i]'(hebl'.symm ▸ hi) =
       (b_sw[i + 1]'(_h hbsw_l hi)).deg ∧
     2 + d_int[i]'(hdil'.symm ▸ hi) + (if i = js.val then d_start else 0) + ec_int[i]'(hecl'.symm ▸ hi) =
       (c_sw[i + 1]'(_h hcsw_l hi)).deg := fun i hi => by
   have hdi := hd_le i (hcapsl.symm ▸ hi)
   simp only [caps, List.getElem_ofFn] at hdi
   have hb_i := hb2 _ (List.getElem_mem (l := b_sw) (n := i + 1) (_h hbsw_l hi))
   have hc_i := hc2 _ (List.getElem_mem (l := c_sw) (n := i + 1) (_h hcsw_l hi))
   simp only [eb_int, ec_int, List.getElem_ofFn]; constructor
   · by_cases hje : i = je.val
     · subst hje; simp only [↓reduceIte]; dsimp only [d_end]; clear * - hdi he_b hb_i; omega
     · simp only [hje, ↓reduceIte]; clear * - hdi hb_i; omega
   · by_cases hjs : i = js.val
     · subst hjs; simp only [↓reduceIte]; dsimp only [d_start]; clear * - hdi hs_c hc_i; omega
     · simp only [hjs, ↓reduceIte]; clear * - hdi hc_i; omega
 have hebt : eb0 + eb_int.sum = c₁ := by
   have ht := _a3 (M - 1) b_sw.tail d_int eb_int je.val d_end
     (by simp [hbsw_l]) hdil' hebl' je.isLt (fun i hi => by simpa [List.getElem_tail] using (hpt i hi).1)
   have hsp := _aq b_sw (_w hbsw_l hM3)
   clear * - ht hsp h0b hd_sum hsum1 hM3; dsimp only [d_00, d_end, d_start, rem, sr_int] at *; omega
 have hect : ec0 + ec_int.sum = b₁ := by
   have ht := _a3 (M - 1) c_sw.tail d_int ec_int js.val d_start
     (by simp [hcsw_l]) hdil' hecl' js.isLt (fun i hi => by simpa [List.getElem_tail] using (hpt i hi).2)
   have hsp := _aq c_sw (_w hcsw_l hM3)
   clear * - ht hsp h0c hd_sum hsum1 hsum2 hM3; dsimp only [d_00, d_end, d_start, rem, sr_int] at *; omega
 refine ⟨d_00, d_start, d_end, d_int, eb_int, ec_int, eb0, ec0, hdil', hebl', hecl',
   by dsimp only [d_00, d_end, d_start, rem, sr_int]; clear * - hd_sum; omega,
   h0b, h0c, hpt, hebt, hect,
   fun h1 h2 => hjsne (by dsimp only [d_start] at h1; clear * - h1; omega) (by dsimp only [d_end] at h2; clear * - h2; omega),
   fun hpos i hi => ?_⟩
 have hfull : d_int.sum = caps.sum := by dsimp only [d_00, d_end, d_start, rem, sr_int] at hpos; clear * - hpos hd_sum; omega
 have hdi_eq : d_int[i]'(hdil'.symm ▸ hi) = caps[i]'(hcapsl.symm ▸ hi) := by
   by_contra hne
   have hlt : d_int[i]'(hdil'.symm ▸ hi) < caps[i]'(hcapsl.symm ▸ hi) :=
     Nat.lt_of_le_of_ne (hd_le i (hcapsl.symm ▸ hi)) hne
   have hsum_lt : d_int.sum < caps.sum := by
     have h1 : d_int = List.ofFn (fun k : Fin (M - 1) => d_int[k.val]'(hdil'.symm ▸ k.isLt)) := by
       apply List.ext_getElem (by simp [hdil']); intro j hj _; simp
     have h2 : caps = List.ofFn (fun k : Fin (M - 1) => caps[k.val]'(hcapsl.symm ▸ k.isLt)) := by
       apply List.ext_getElem (by simp [hcapsl]); intro j hj _; simp
     have hs1 : d_int.sum = (List.ofFn (fun k : Fin (M - 1) => d_int[k.val]'(hdil'.symm ▸ k.isLt))).sum := congrArg List.sum h1
     have hs2 : caps.sum = (List.ofFn (fun k : Fin (M - 1) => caps[k.val]'(hcapsl.symm ▸ k.isLt))).sum := congrArg List.sum h2
     rw [hs1, hs2, List.sum_ofFn, List.sum_ofFn]
     exact Finset.sum_lt_sum (fun k _ => hd_le k.val (hcapsl.symm ▸ k.isLt)) ⟨⟨i, hi⟩, Finset.mem_univ _, hlt⟩
   clear * - hfull hsum_lt; omega
 simp only [caps, List.getElem_ofFn] at hdi_eq
 simp only [eb_int, ec_int, List.getElem_ofFn]; clear * - hdi_eq; omega

private lemma _be {M sr b₁ c₁ : ℕ} (b_cur c_in : List _b)
   (hM3 : 3 ≤ M) (hblen : b_cur.length = M) (hclen : c_in.length = M)
   (hb2 : ∀ it ∈ b_cur, 2 ≤ it.deg) (hb0 : 3 ≤ (b_cur[0]'(_w hblen hM3)).deg)
   (hc2 : ∀ it ∈ c_in, 2 ≤ it.deg) (hc0 : 3 ≤ (c_in[0]'(_w hclen hM3)).deg)
   (hsum1 : (b_cur.map _b.deg).sum = (2 * M + 1) + sr + c₁)
   (hsum2 : (b_cur.map _b.deg).sum + b₁ = (c_in.map _b.deg).sum + c₁)
   (hsr : (sr ≤ _x b_cur c_in ∨ M = 3) ∧
     (M = 3 → sr ≤ b₁ ∧ sr ≤ c₁ ∧
       (b_cur[1]'(_bw hblen hM3)).deg ≤ (b_cur[0]'(_w hblen hM3)).deg ∧
       (b_cur[2]'(_bq hblen hM3)).deg ≤ (b_cur[0]'(_w hblen hM3)).deg))
   (u : Fin (M - 1)) (hcu3 : 3 ≤ (c_in[u.val + 1]'(_h hclen u.isLt)).deg) :
   let c_sw := c_in.swap 0 (u.val + 1)
   ∃ (d_00 d_start d_end : ℕ) (js je : Fin (M - 1))
     (d_int eb_int ec_int : List ℕ) (eb0 ec0 : ℕ)
     (hdil : d_int.length = M - 1) (hebl : eb_int.length = M - 1) (hecl : ec_int.length = M - 1),
     c_sw.length = M ∧ (c_sw : Multiset _b) = (c_in : Multiset _b) ∧
     c_sw[0]'(by simp [c_sw, hclen]; omega) = c_in[u.val + 1]'(_h hclen u.isLt) ∧
     c_sw[u.val + 1]'(by simp [c_sw, hclen]; omega) = c_in[0]'(_w hclen hM3) ∧
     (∀ i (hi : i < M), i ≠ 0 → i ≠ u.val + 1 → c_sw[i]'(by simp [c_sw, hclen]; omega) = c_in[i]'(hclen.symm ▸ hi)) ∧
     d_00 + d_start + d_end + d_int.sum = sr ∧
     3 + d_00 + d_start + eb0 = (b_cur[0]'(_w hblen hM3)).deg ∧
     3 + d_00 + d_end + ec0 = (c_sw[0]'(by simp [c_sw, hclen]; omega)).deg ∧
     (∀ i (hi : i < M - 1),
       2 + d_int[i]'(hdil.symm ▸ hi) + (if i = je.val then d_end else 0) + eb_int[i]'(hebl.symm ▸ hi) =
         (b_cur[i + 1]'(_h hblen hi)).deg ∧
       2 + d_int[i]'(hdil.symm ▸ hi) + (if i = js.val then d_start else 0) + ec_int[i]'(hecl.symm ▸ hi) =
         (c_sw[i + 1]'(by simp [c_sw, hclen]; omega)).deg) ∧
     eb0 + eb_int.sum = c₁ ∧ ec0 + ec_int.sum = b₁ ∧
     (0 < d_start → 0 < d_end → js ≠ je) ∧
     (0 < d_00 + d_start + d_end → ∀ i (hi : i < M - 1),
       eb_int[i]'(hebl.symm ▸ hi) = 0 ∨ ec_int[i]'(hecl.symm ▸ hi) = 0) := by
 intro c_sw
 have hcsw_l : c_sw.length = M := by simp [c_sw, hclen]
 have hcsw_ms : (c_sw : Multiset _b) = (c_in : Multiset _b) :=
   Multiset.coe_eq_coe.mpr (List.swap_perm _ _ _)
 have hcsw_0 : c_sw[0]'(by clear * - hM3 hcsw_l; omega) = c_in[u.val + 1]'(by clear * - u hclen; omega) := by
   dsimp only [c_sw]; rw [List.getElem_swap_left]; rw [dif_pos (by clear * - u hclen; omega)]
 have hcsw_u : c_sw[u.val + 1]'(by clear * - u hcsw_l; omega) = c_in[0]'(by clear * - hM3 hclen; omega) := by
   dsimp only [c_sw]; rw [List.getElem_swap_right]; rw [dif_pos (by clear * - hM3 hclen; omega)]
 have hcsw_o : ∀ i (hi : i < M), i ≠ 0 → i ≠ u.val + 1 →
     c_sw[i]'(by clear * - hi hcsw_l; omega) = c_in[i]'(by clear * - hi hclen; omega) := fun i hi h0 hu =>
   List.getElem_swap_of_ne h0 hu _
 have hcsw_sum : (c_sw.map _b.deg).sum = (c_in.map _b.deg).sum := by
   simpa using congrArg (fun m : Multiset _b => (m.map _b.deg).sum) hcsw_ms
 by_cases hM3_eq : M = 3
 · subst hM3_eq
   rcases hsr.2 rfl with ⟨hsrb, hsrc, hb10, hb20⟩
   rcases _b5 b_cur c_sw hblen hcsw_l hb2 hb0
       (fun it hit => hc2 it (Multiset.mem_coe.mp (hcsw_ms ▸ Multiset.mem_coe.mpr hit)))
       (by rw [hcsw_0]; exact hcu3) hsum1 (by rw [hcsw_sum]; exact hsum2) hsrb hsrc (Or.inr ⟨hb10, hb20⟩) with
     ⟨d00, ds, de, js, je, di, ebi, eci, eb0, ec0, hdil, hebl, hecl, hdt, hb0e, hc0e, hpt, hebt, hect, hne, hxor⟩
   exact ⟨d00, ds, de, js, je, di, ebi, eci, eb0, ec0, hdil, hebl, hecl,
     hcsw_l, hcsw_ms, hcsw_0, hcsw_u, hcsw_o, hdt, hb0e, hc0e, hpt, hebt, hect, hne, hxor⟩
 · have hall : sr ≤ _x b_cur c_in := hsr.1.resolve_right hM3_eq
   let A := (c_in[u.val + 1]'(by clear * - u hclen; omega)).deg - 3
   let B := (b_cur[0]'(by clear * - hM3 hblen; omega)).deg - 3
   let C := (c_in[0]'(by clear * - hM3 hclen; omega)).deg - 2
   let D := (b_cur[u.val + 1]'(by clear * - u hblen; omega)).deg - 2
   let x1 := min A B; let x3 := min C D; let x2 := min (B - x1) (C - x3); let y2 := min (A - x1) (D - x3)
   have hflow : min ((b_cur[0]'(by clear * - hM3 hblen; omega)).deg - 3)
       ((c_in[0]'(by clear * - hM3 hclen; omega)).deg - 3) +
       min ((b_cur[u.val + 1]'(by clear * - u hblen; omega)).deg - 2)
       ((c_in[u.val + 1]'(by clear * - u hclen; omega)).deg - 2) ≤ x1 + x2 + y2 + x3 :=
     _bu hcu3 hb0 hc0 (hb2 _ (List.getElem_mem _))
   let caps := List.ofFn (fun i : Fin (M - 1) =>
     min ((b_cur[i.val + 1]'(by clear * - i hblen; omega)).deg - 2)
         ((c_sw[i.val + 1]'(by clear * - i hcsw_l; omega)).deg - 2))
   have hcaps_sum : sr ≤ caps.sum + x2 + y2 + x1 := by
     have hold : _x b_cur c_in =
         min ((b_cur[0]'(by clear * - hM3 hblen; omega)).deg - 3)
             ((c_in[0]'(by clear * - hM3 hclen; omega)).deg - 3) +
         (List.ofFn (fun i : Fin (M - 1) =>
           min ((b_cur[i.val + 1]'(by clear * - i hblen; omega)).deg - 2)
               ((c_in[i.val + 1]'(by clear * - i hclen; omega)).deg - 2))).sum := by
       have hhd_b : b_cur.headD ⟨3, []⟩ = b_cur[0]'(by clear * - hM3 hblen; omega) := by
         cases b_cur with | nil => simp at hblen; omega | cons _ _ => rfl
       have hhd_c : c_in.headD ⟨3, []⟩ = c_in[0]'(by clear * - hM3 hclen; omega) := by
         cases c_in with | nil => simp at hclen; omega | cons _ _ => rfl
       simp only [_x, hhd_b, hhd_c, _v]
       congr 2; apply List.ext_getElem (by simp [hblen, hclen])
       intro i hi _; simp [List.getElem_tail]
     have hdiff : caps.sum + min ((b_cur[u.val + 1]'(by clear * - u hblen; omega)).deg - 2)
         ((c_in[u.val + 1]'(by clear * - u hclen; omega)).deg - 2) =
         (List.ofFn (fun i : Fin (M - 1) =>
           min ((b_cur[i.val + 1]'(by clear * - i hblen; omega)).deg - 2)
               ((c_in[i.val + 1]'(by clear * - i hclen; omega)).deg - 2))).sum + x3 := by
       dsimp only [caps]; rw [List.sum_ofFn, List.sum_ofFn]
       rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u), ← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
       have hcongr : ∑ i ∈ Finset.univ.erase u,
           min ((b_cur[i.val + 1]'(by clear * - i hblen; omega)).deg - 2)
               ((c_sw[i.val + 1]'(by clear * - i hcsw_l; omega)).deg - 2) =
           ∑ i ∈ Finset.univ.erase u,
           min ((b_cur[i.val + 1]'(by clear * - i hblen; omega)).deg - 2)
               ((c_in[i.val + 1]'(by clear * - i hclen; omega)).deg - 2) :=
         Finset.sum_congr rfl (fun i hi => by
           have hne : i.val ≠ u.val := fun h => Finset.ne_of_mem_erase hi (Fin.ext h)
           rw [hcsw_o (i.val + 1) (by clear * - i; omega) (by omega) (by clear * - hne; omega)])
       rw [hcongr, hcsw_u]; dsimp only [x3, C, D]; omega
     rw [hold] at hall; clear * - hall hflow hdiff; omega
   rcases _b2 b_cur c_sw hM3 hblen hcsw_l hb2 hb0
       (fun it hit => hc2 it (Multiset.mem_coe.mp (hcsw_ms ▸ Multiset.mem_coe.mpr hit))) (by rw [hcsw_0]; exact hcu3)
       hsum1 (by rw [hcsw_sum]; exact hsum2) u u x2 y2 x1
       (fun hx2 hy2 => by dsimp only [x2, y2, x3] at hx2 hy2; clear * - hx2 hy2; omega)
       (by dsimp only [caps] at hcaps_sum; exact hcaps_sum)
       (by dsimp only [x1, x2, B]; clear * - ; omega)
       (by rw [hcsw_0]; dsimp only [x1, y2, A]; clear * - ; omega)
       (by rw [hcsw_u]; dsimp only [x2, x3, C, D]; clear * - ; omega)
       (by rw [hcsw_u]; dsimp only [y2, x3, C, D]; clear * - ; omega) with
     ⟨d_00, d_start, d_end, d_int, eb_int, ec_int, eb0, ec0, hdil', hebl', hecl',
      hdt, h0b, h0c, hpt, hebt, hect, hne, hxor⟩
   exact ⟨d_00, d_start, d_end, u, u, d_int, eb_int, ec_int, eb0, ec0,
     hdil', hebl', hecl', hcsw_l, hcsw_ms, hcsw_0, hcsw_u, hcsw_o,
     hdt, h0b, h0c, hpt, hebt, hect, hne, hxor⟩

private def _m (it : _b) : ℕ :=
 ((it.ops.filter (fun op => decide (2 ≤ _j op))).map _j).sum

private lemma _c (it : _b) (h1 : ∀ op ∈ it.ops, 1 ≤ _j op) :
   it.dF = it.u1 + _m it := by
 rcases it with ⟨deg, ops⟩
 dsimp only [_b.dF, _b.u1, _D, _m] at h1 ⊢
 induction ops with
 | nil => simp [_y]
 | cons a r ih =>
   have ha := h1 a (by simp)
   have ihr := ih (fun q hq => h1 q (by simp [hq]))
   simp only [_y, List.filter_cons]
   by_cases h2 : 2 ≤ _j a
   · simp [h2, show ¬ _j a = 1 by clear * - h2; omega]; clear * - ihr; omega
   · have heq1 : _j a = 1 := by clear * - ha h2; omega
     simp [heq1]; clear * - ihr; omega

private lemma _G (it : _b) (h1 : ∀ op ∈ it.ops, _j op = 1) :
   _m it = 0 ∧ it.u1 = it.dF := by
 have hO : _m it = 0 := by
   dsimp only [_m]
   have hflt : it.ops.filter (fun op => decide (2 ≤ _j op)) = [] :=
     List.filter_eq_nil_iff.mpr (fun q hq => by simp [h1 q hq])
   simp [hflt]
 have hsp := _c it (fun q hq => by rw [h1 q hq])
 exact ⟨hO, by clear * - hO hsp; omega⟩

private lemma _ab {M p q t sr b₁ c₁ Dm d_00 d_start d_end eb0 ec0 : ℕ}
   (hM3 : 3 ≤ M) (_hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
   (hMt1 : M + 1 ≤ t) (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁) (hDm3 : 3 ≤ Dm)
   (b_cur c_in : List _b) (hblen : b_cur.length = M) (hclen : c_in.length = M)
   (_hCap_df : 3 * Dm - 2 ≤ b₁ + c₁ + _a b_cur + _a c_in)
   (hDm_ex : Dm ≤ _a c_in)
   (hub_b : 3 + sr + _a b_cur ≤ M + b₁)
   (d_int eb_int ec_int : List ℕ) (hdil : d_int.length = M - 1) (hebl : eb_int.length = M - 1) (hecl : ec_int.length = M - 1)
   (hd_tot : d_00 + d_start + d_end + d_int.sum = sr)
   (hds_z : d_start = 0) (hde_z : d_end = 0) (js je : Fin (M - 1))
   (hpt0 : ∀ i (hi : i < M - 1),
     2 + d_int[i]'(hdil.symm ▸ hi) + eb_int[i]'(hebl.symm ▸ hi) = (b_cur[i + 1]'(_h hblen hi)).deg ∧
     2 + d_int[i]'(hdil.symm ▸ hi) + ec_int[i]'(hecl.symm ▸ hi) = (c_in[i + 1]'(_h hclen hi)).deg)
   (heb_tot : eb0 + eb_int.sum = c₁) (hec_tot : ec0 + ec_int.sum = b₁)
   (hsum_f : p + q + t = (2 * M + 1) + _a b_cur + _a c_in + b₁ + c₁)
   (hcost_leB : ∀ u : Fin (M - 1),
     1 + ((b_cur[u.val + 1]'(_h hblen u.isLt)).dF + (c_in[u.val + 1]'(_h hclen u.isLt)).dF) +
       (eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)) ≤ (t - M) + q - 1)
   (u0 : Fin (M - 1))
   (hu0_uniq : ∀ v : Fin (M - 1), v ≠ u0 →
     eb_int[v.val]'(by clear * - v hebl; omega) + ec_int[v.val]'(by clear * - v hecl; omega) = 0)
   (heb_u0 : eb_int[u0.val]'(by clear * - u0 hebl; omega) = c₁)
   (hec_u0 : ec_int[u0.val]'(by clear * - u0 hecl; omega) = b₁)
   (hb_ge3 : ∀ it ∈ b_cur, 3 ≤ it.deg) (hE3 : 3 ≤ b₁ + c₁)
   (hCu3_dom : ∀ u : Fin (M - 1), 3 ≤ (c_in[u.val + 1]'(_h hclen u.isLt)).deg →
     (c_in[u.val + 1]'(_h hclen u.isLt)).dF ≤ (c_in[0]'(_w hclen hM3)).dF) :
   ∃ (di' ebi' eci' : List ℕ) (hdil' : di'.length = M - 1) (hebl' : ebi'.length = M - 1) (hecl' : eci'.length = M - 1),
     d_00 + d_start + d_end + di'.sum = sr ∧
     (∀ i (hi : i < M - 1),
       2 + di'[i]'(by clear * - hi hdil'; omega) + (if i = je.val then d_end else 0) + ebi'[i]'(by clear * - hi hebl'; omega) =
         (b_cur[i + 1]'(by clear * - hi hblen; omega)).deg ∧
       2 + di'[i]'(by clear * - hi hdil'; omega) + (if i = js.val then d_start else 0) + eci'[i]'(by clear * - hi hecl'; omega) =
         (c_in[i + 1]'(by clear * - hi hclen; omega)).deg) ∧
     eb0 + ebi'.sum = c₁ ∧ ec0 + eci'.sum = b₁ ∧
     (∀ w : Fin (M - 1), 1 + ((b_cur[w.val + 1]'(by clear * - w hblen; omega)).dF + (c_in[w.val + 1]'(by clear * - w hclen; omega)).dF) +
       (ebi'[w.val]'(by clear * - w hebl'; omega) + eci'[w.val]'(by clear * - w hecl'; omega)) ≤ (t - M) + q - 1) ∧
     ∃ u1 u2 : Fin (M - 1), u1 ≠ u2 ∧
       1 ≤ ebi'[u1.val]'(by clear * - u1 hebl'; omega) + eci'[u1.val]'(by clear * - u1 hecl'; omega) ∧
       1 ≤ ebi'[u2.val]'(by clear * - u2 hebl'; omega) + eci'[u2.val]'(by clear * - u2 hecl'; omega) := by
 have hsum_set : ∀ (L : List ℕ) (idx : ℕ) (hidx : idx < L.length) (val : ℕ),
     (L.set idx val).sum + L[idx]'hidx = L.sum + val := by
   intro L; induction L with
   | nil => intro _ h; simp at h
   | cons a r ih =>
     intro idx hidx val; cases idx with
     | zero => simp; clear * - ; omega
     | succ k => have h := ih k (by simp at hidx; clear * - hidx; omega) val; simp only [List.set_cons_succ, List.sum_cons, List.getElem_cons_succ]; clear * - h; omega
 have hsum0_v : ∀ (L : List _b) (hL : L.length = M) (v : Fin (M - 1)),
     (L[0]'(by clear * - hM3 hL; omega)).dF + (L[v.val + 1]'(by clear * - v hL; omega)).dF ≤ _a L := fun L hL v => by
   cases L with
   | nil => simp at hL; omega
   | cons a tl =>
     simp only [_a, List.map_cons, List.sum_cons, List.getElem_cons_zero, List.getElem_cons_succ]
     have := List.le_sum_of_mem (List.mem_map_of_mem (f := _b.dF) (List.getElem_mem (l := tl) (n := v.val) (by simp at hL; clear * - hL v; omega))); omega
 have hdi_pos : ∀ v : Fin (M - 1), v ≠ u0 → 1 ≤ d_int[v.val]'(by clear * - v hdil; omega) := fun v hv => by
   have h := hpt0 v.val v.isLt; have hz := hu0_uniq v hv
   have h3 := hb_ge3 _ (List.getElem_mem (n := v.val + 1) (by clear * - v hblen; omega))
   clear * - h hz h3; omega
 let v : Fin (M - 1) := if u0.val = 0 then ⟨1, by clear * - hM3; omega⟩ else ⟨0, by clear * - hM3; omega⟩
 have hv_ne : v ≠ u0 := fun h => by
   have := congrArg Fin.val h; dsimp only [v] at this
   split_ifs at this with h0 <;> (dsimp only at this; clear * - this h0; omega)
 have hne_val : v.val ≠ u0.val := fun h => hv_ne (Fin.ext h)
 have hv_di1 : 1 ≤ d_int[v.val]'(by clear * - v hdil; omega) := hdi_pos v hv_ne
 set di' := (d_int.set u0.val (d_int[u0.val]'(by clear * - u0 hdil; omega) + 1)).set v.val (d_int[v.val]'(by clear * - v hdil; omega) - 1)
 set ebi' := (eb_int.set u0.val (c₁ - 1)).set v.val 1
 set eci' := (ec_int.set u0.val (b₁ - 1)).set v.val 1
 have hdi'_l : di'.length = M - 1 := by simp [di', hdil]
 have hebi'_l : ebi'.length = M - 1 := by simp [ebi', hebl]
 have heci'_l : eci'.length = M - 1 := by simp [eci', hecl]
 have hdi'_s : di'.sum = d_int.sum := by
   have h1 := hsum_set d_int u0.val (by clear * - u0 hdil; omega) (d_int[u0.val]'(by clear * - u0 hdil; omega) + 1)
   have h2 := hsum_set (d_int.set u0.val (d_int[u0.val]'(by clear * - u0 hdil; omega) + 1)) v.val (by simp [hdil])
     (d_int[v.val]'(by clear * - v hdil; omega) - 1)
   have hg : (d_int.set u0.val (d_int[u0.val]'(by clear * - u0 hdil; omega) + 1))[v.val]'(by simp [hdil]) =
       d_int[v.val]'(by clear * - v hdil; omega) := by rw [List.getElem_set_ne (Ne.symm hne_val)]
   rw [hg] at h2; dsimp only [di']; clear * - h1 h2 hv_di1; omega
 have hebi'_s : eb0 + ebi'.sum = c₁ := by
   have h1 := hsum_set eb_int u0.val (by clear * - u0 hebl; omega) (c₁ - 1)
   have h2 := hsum_set (eb_int.set u0.val (c₁ - 1)) v.val (by simp [hebl]) 1
   have hg : (eb_int.set u0.val (c₁ - 1))[v.val]'(by simp [hebl]) = 0 := by
     rw [List.getElem_set_ne (Ne.symm hne_val)]; have := hu0_uniq v hv_ne; clear * - this; omega
   rw [hg] at h2; dsimp only [ebi']; clear * - h1 h2 heb_tot heb_u0 hc1; omega
 have heci'_s : ec0 + eci'.sum = b₁ := by
   have h1 := hsum_set ec_int u0.val (by clear * - u0 hecl; omega) (b₁ - 1)
   have h2 := hsum_set (ec_int.set u0.val (b₁ - 1)) v.val (by simp [hecl]) 1
   have hg : (ec_int.set u0.val (b₁ - 1))[v.val]'(by simp [hecl]) = 0 := by
     rw [List.getElem_set_ne (Ne.symm hne_val)]; have := hu0_uniq v hv_ne; clear * - this; omega
   rw [hg] at h2; dsimp only [eci']; clear * - h1 h2 hec_tot hec_u0 hb1; omega
 refine ⟨di', ebi', eci', hdi'_l, hebi'_l, heci'_l, by clear * - hd_tot hdi'_s; omega, fun i hi => ?_, hebi'_s, heci'_s, fun w => ?_,
   u0, v, hv_ne.symm, by simp only [ebi', eci', List.getElem_set_ne hne_val, List.getElem_set_self]; clear * - hE3 hb1 hc1; omega,
   by simp only [ebi', eci', List.getElem_set_self]; clear * - ; omega⟩
 · have h := hpt0 i hi; simp only [hds_z, hde_z, ite_self, add_zero]
   by_cases hiu : i = u0.val
   · subst hiu; simp only [di', ebi', eci', List.getElem_set_ne hne_val, List.getElem_set_self]
     clear * - h heb_u0 hec_u0 hb1 hc1; omega
   · by_cases hiv : i = v.val
     · subst hiv; have hvz := hu0_uniq v hv_ne
       simp only [di', ebi', eci', List.getElem_set_self]; clear * - h hvz hv_di1; omega
     · simp only [di', ebi', eci', List.getElem_set_ne (Ne.symm hiv), List.getElem_set_ne (Ne.symm hiu)]; exact h
 · by_cases hwu : w = u0
   · subst w; simp only [ebi', eci', List.getElem_set_ne hne_val, List.getElem_set_self]
     have h := hcost_leB u0; clear * - h heb_u0 hec_u0 hb1 hc1; omega
   · by_cases hwv : w = v
     · subst w; simp only [ebi', eci', List.getElem_set_self]
       have hB0_v := hsum0_v b_cur hblen v
       have hC0_v := hsum0_v c_in hclen v
       have hcv_3 : 3 ≤ (c_in[v.val + 1]'(by clear * - v hclen; omega)).deg := by
         have h := hpt0 v.val v.isLt; clear * - h hv_di1; omega
       have hC_le := hCu3_dom v hcv_3
       have hsr_ge : M - 2 ≤ sr := by
         have hdis : M - 2 ≤ d_int.sum := by
           have hof : d_int = List.ofFn (fun k : Fin (M - 1) => d_int[k.val]'(by clear * - k hdil; omega)) := by
             apply List.ext_getElem (by simp [hdil]); intro i hi _; simp
           rw [congrArg List.sum hof, List.sum_ofFn, ← Finset.add_sum_erase _ _ (Finset.mem_univ u0)]
           have hle : M - 2 ≤ ∑ k ∈ Finset.univ.erase u0, d_int[k.val]'(by clear * - k hdil; omega) := by
             calc M - 2 = ∑ _ ∈ Finset.univ.erase u0, 1 := by
                   clear * - hM3; simp [Finset.card_erase_of_mem (Finset.mem_univ u0)]; omega
               _ ≤ _ := Finset.sum_le_sum (fun k hk => hdi_pos k (Finset.ne_of_mem_erase hk))
           clear * - hle; omega
         clear * - hd_tot hdis; omega
       clear * - hM3 hpq hq3 hqt hMt1 hb1 hc1 hE3 hDm3 hsum_f hDm_ex hub_b hsr_ge hB0_v hC0_v hC_le; omega
     · have hne1 : w.val ≠ u0.val := fun h => hwu (Fin.ext h)
       have hne2 : w.val ≠ v.val := fun h => hwv (Fin.ext h)
       simp only [ebi', eci', List.getElem_set_ne (Ne.symm hne2), List.getElem_set_ne (Ne.symm hne1)]
       exact hcost_leB w

mutual
 private def _bj : S5Op → Prop
   | .pairW _ _ ws cs => _a7 ws ∧ _a7 cs
   | .attachC _ cs => _a7 cs
   | .pairC _ _ ws cs => _a7 ws ∧ _a7 cs
   | .attachW _ ws => _a7 ws

 private def _a7 : List S5Op → Prop
   | [] => True
   | op :: rest => _bj op ∧ _a7 rest
end

mutual
 private def _A : S5Op → S5Op
   | .pairW x y ws cs => .pairC y x (_E cs) (_E ws)
   | .attachC x cs => .attachW x (_E cs)
   | .pairC x y ws cs => .pairW y x (_E cs) (_E ws)
   | .attachW x ws => .attachC x (_E ws)

 private def _E : List S5Op → List S5Op
   | [] => []
   | op :: rest => _A op :: _E rest
end

private lemma _bo :
   ∀ (n : ℕ),
     (∀ op, _P op ≤ n → _bj op →
       (_A op).isW = !op.isW ∧
       (_a9 op → _a9 (_A op)) ∧
       _j (_A op) = _j op ∧
       _aI (_A op) = _aI op ∧
       _ac (_A op) = _aa op ∧
       _aa (_A op) = _ac op ∧
       _S (_A op) = _T op ∧
       _T (_A op) = _S op) ∧
     (∀ ops, _H ops ≤ n → _a7 ops →
       (∀ side, _F side ops → _F (!side) (_E ops)) ∧
       _y (_E ops) = _y ops ∧
       _W (_E ops) = _W ops ∧
       _K (_E ops) = _L ops ∧
       _L (_E ops) = _K ops ∧
       _B (_E ops) = _C ops ∧
       _C (_E ops) = _B ops ∧
       (∀ q ∈ _E ops, ∃ p ∈ ops, q = _A p ∧ _j q = _j p) ∧
       ((_E ops).filter (fun op => decide (_j op = 1))).length =
         (ops.filter (fun op => decide (_j op = 1))).length) := by
 intro n
 induction n using Nat.strong_induction_on with
 | h n ih =>
   have hop : ∀ op, _P op ≤ n → _bj op →
       (_A op).isW = !op.isW ∧
       (_a9 op → _a9 (_A op)) ∧
       _j (_A op) = _j op ∧
       _aI (_A op) = _aI op ∧
       _ac (_A op) = _aa op ∧
       _aa (_A op) = _ac op ∧
       _S (_A op) = _T op ∧
       _T (_A op) = _S op := by
     intro op hle hsym
     cases op with
     | pairW x y ws cs =>
       rcases hsym with ⟨hws, hcs⟩
       simp only [_P] at hle
       rcases (ih (_H ws) (by omega)).2 ws le_rfl hws with ⟨hw_v, hw_df, hw_ds, hw_bw, hw_bc, hw_be, hw_ce, _, _⟩
       rcases (ih (_H cs) (by omega)).2 cs le_rfl hcs with ⟨hc_v, hc_df, hc_ds, hc_bw, hc_bc, hc_be, hc_ce, _, _⟩
       refine ⟨rfl, fun ⟨hx2, hxy, hvw, hvc⟩ => ⟨hx2, hxy, hc_v false hvc, hw_v true hvw⟩,
         by simp [_A, _j, hw_df, hc_df]; omega,
         by simp [_A, _aI, hw_ds, hc_ds]; omega,
         by simp [_A, _ac, _aa],
         by simp [_A, _ac, _aa],
         by simp only [_A, _S, _T]; rw [hc_bw, hw_be, hc_be, add_comm (_C cs)],
         by simp only [_A, _S, _T]; rw [hw_bc, hw_ce, hc_ce, add_comm (_B cs)]⟩
     | attachC x cs =>
       simp only [_bj] at hsym; simp only [_P] at hle
       rcases (ih (_H cs) (by omega)).2 cs le_rfl hsym with ⟨hc_v, hc_df, hc_ds, hc_bw, hc_bc, hc_be, hc_ce, _, _⟩
       exact ⟨rfl, fun ⟨hx2, hvc⟩ => ⟨hx2, hc_v false hvc⟩,
         by simp [_A, _j, hc_df], by simp [_A, _aI, hc_ds],
         by simp [_A, _ac, _aa], by simp [_A, _ac, _aa],
         by simp only [_A, _S, _T]; rw [hc_bw, hc_be],
         by simp only [_A, _S, _T]; rw [hc_ce]⟩
     | pairC x y ws cs =>
       rcases hsym with ⟨hws, hcs⟩
       simp only [_P] at hle
       rcases (ih (_H ws) (by omega)).2 ws le_rfl hws with ⟨hw_v, hw_df, hw_ds, hw_bw, hw_bc, hw_be, hw_ce, _, _⟩
       rcases (ih (_H cs) (by omega)).2 cs le_rfl hcs with ⟨hc_v, hc_df, hc_ds, hc_bw, hc_bc, hc_be, hc_ce, _, _⟩
       refine ⟨rfl, fun ⟨hy2, hyx, hvw, hvc⟩ => ⟨hy2, hyx, hc_v false hvc, hw_v true hvw⟩,
         by simp [_A, _j, hw_df, hc_df]; omega,
         by simp [_A, _aI, hw_ds, hc_ds]; omega,
         by simp [_A, _ac, _aa],
         by simp [_A, _ac, _aa],
         by simp only [_A, _S, _T]; rw [hc_bw, hw_be, hc_be, add_comm (_C cs)],
         by simp only [_A, _S, _T]; rw [hw_bc, hw_ce, hc_ce, add_comm (_B cs)]⟩
     | attachW x ws =>
       simp only [_bj] at hsym; simp only [_P] at hle
       rcases (ih (_H ws) (by omega)).2 ws le_rfl hsym with ⟨hw_v, hw_df, hw_ds, hw_bw, hw_bc, hw_be, hw_ce, _, _⟩
       exact ⟨rfl, fun ⟨hx2, hvw⟩ => ⟨hx2, hw_v true hvw⟩,
         by simp [_A, _j, hw_df], by simp [_A, _aI, hw_ds],
         by simp [_A, _ac, _aa], by simp [_A, _ac, _aa],
         by simp only [_A, _S, _T]; rw [hw_be],
         by simp only [_A, _S, _T]; rw [hw_bc, hw_ce]⟩
   refine ⟨hop, ?_⟩
   intro ops hle hsym
   induction ops with
   | nil => simp [_E, _F, _y, _W, _K, _L, _B, _C]
   | cons a r ihr =>
     rcases hsym with ⟨ha_s, hr_s⟩
     simp only [_H] at hle
     have ha_pos : 1 ≤ _P a := by cases a <;> (simp only [_P]; omega)
     rcases hop a (by omega) ha_s with ⟨ha_w, ha_v, ha_df, ha_ds, ha_bw, ha_bc, ha_be, ha_ce⟩
     rcases ihr (by omega) hr_s with ⟨hr_v, hr_df, hr_ds, hr_bw, hr_bc, hr_be, hr_ce, hr_mem, hr_f1⟩
     refine ⟨fun side ⟨hw, hv, hvr⟩ => ⟨by rw [ha_w, hw], ha_v hv, hr_v side hvr⟩,
       by simp [_E, _y, ha_df, hr_df],
       by simp [_E, _W, ha_ds, hr_ds],
       by simp [_E, _K, _L, ha_bw, hr_bw],
       by simp [_E, _K, _L, ha_bc, hr_bc],
       by simp [_E, _B, _C, ha_be, hr_be],
       by simp [_E, _B, _C, ha_ce, hr_ce],
       fun q hq => by
         rcases List.mem_cons.mp hq with rfl | hqr
         · exact ⟨a, List.mem_cons_self, rfl, ha_df⟩
         · rcases hr_mem q hqr with ⟨p, hp, hqp, hdf⟩
           exact ⟨p, List.mem_cons_of_mem a hp, hqp, hdf⟩,
       by simp only [_E, List.filter_cons, ha_df]; split_ifs <;> simp [hr_f1]⟩

private def _t (it : _b) : _b := ⟨it.deg, _E it.ops⟩

private lemma _ae (it : _b) (hsym : _a7 it.ops) :
   (_t it).deg = it.deg ∧
   (_t it).dF = it.dF ∧
   (_t it).ds = it.ds ∧
   (_t it).dbw = it.dbc ∧
   (_t it).dbc = it.dbw ∧
   (_t it).bExt = it.cExt ∧
   (_t it).cExt = it.bExt ∧
   _D (_t it) = _D it ∧
   ((_t it).ops = [] ↔ it.ops = []) ∧
   (∀ side, it.valid side → (_t it).valid (!side)) ∧
   (∀ q ∈ (_t it).ops, ∃ p ∈ it.ops, q = _A p ∧ _j q = _j p) := by
 rcases (_bo (_H it.ops)).2 it.ops le_rfl hsym with
   ⟨hv, hdf, hds, hbw, hbc, hbe, hce, hmem, hf1⟩
 refine ⟨rfl, hdf, hds, hbw, hbc, hbe, hce, hf1,
   by cases h : it.ops <;> simp [_t, _E, h],
   fun side ⟨h2, hvo⟩ => ⟨h2, hv side hvo⟩, hmem⟩

private lemma _a6 (L : List _b) (hsym : ∀ it ∈ L, _a7 it.ops) :
   (L.map _t).length = L.length ∧
   ((L.map _t).map _b.deg) = L.map _b.deg ∧
   _a (L.map _t) = _a L ∧
   _g (L.map _t) = _g L ∧
   _n (L.map _t) = _n L ∧
   _r (L.map _t) = _s L ∧
   _s (L.map _t) = _r L ∧
   _d (L.map _t) = _e L ∧
   _e (L.map _t) = _d L := by
 induction L with
 | nil => simp [_a, _g, _n, _r, _s, _d, _e]
 | cons a r ih =>
   rcases _ae a (hsym a (by simp)) with ⟨hdeg, hdf, hds, hbw, hbc, hbe, hce, hu1, _, _, _⟩
   rcases ih (fun x hx => hsym x (by simp [hx])) with ⟨hl, hdg, h1, h2, h3, h4, h5, h6, h7⟩
   refine ⟨by simp [hl], by simp [hdeg, hdg],
     by simp only [_a, List.map_cons, List.sum_cons] at h1 ⊢; rw [hdf, h1],
     by simp only [_g, List.map_cons, List.sum_cons] at h2 ⊢; rw [hds, h2],
     by simp only [_n, List.map_cons, List.sum_cons] at h3 ⊢; rw [hu1, h3],
     by simp only [_r, _s, List.map_cons, ← Multiset.cons_coe] at h4 ⊢; rw [hdeg, hbw, h4],
     by simp only [_r, _s, List.map_cons, ← Multiset.cons_coe] at h5 ⊢; rw [hdeg, hbc, h5],
     by simp only [_d, _e, List.map_cons, List.sum_cons, hbe] at h6 ⊢; rw [h6],
     by simp only [_d, _e, List.map_cons, List.sum_cons, hce] at h7 ⊢; rw [h7]⟩

private lemma _bm {d p q t sr b₁ c₁ : ℕ} (b_cur c_in : List _b)
   (hb_sym : ∀ it ∈ b_cur, _a7 it.ops) (hc_sym : ∀ it ∈ c_in, _a7 it.ops)
   (hsol : ∃ x y z : Perm (Fin d),
     fullCycleType x = t ::ₘ p ::ₘ q ::ₘ
       Multiset.replicate (sr + _g (c_in.map _t) + _g (b_cur.map _t)) 1 ∧
     fullCycleType y = _r (c_in.map _t) + _d (c_in.map _t) +
       _d (b_cur.map _t) + Multiset.replicate c₁ 1 ∧
     fullCycleType z = _s (b_cur.map _t) + _e (c_in.map _t) +
       _e (b_cur.map _t) + Multiset.replicate b₁ 1 ∧
     x * y * z = 1 ∧ Transitive x y z) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x = t ::ₘ p ::ₘ q ::ₘ
       Multiset.replicate (sr + _g b_cur + _g c_in) 1 ∧
     fullCycleType y = _r b_cur + _d b_cur + _d c_in +
       Multiset.replicate b₁ 1 ∧
     fullCycleType z = _s c_in + _e b_cur + _e c_in +
       Multiset.replicate c₁ 1 ∧
     x * y * z = 1 ∧ Transitive x y z := by
 rcases _a6 b_cur hb_sym with ⟨_, _, _, hb_ds, _, _, hb_cm, hb_be, hb_ce⟩
 rcases _a6 c_in hc_sym with ⟨_, _, _, hc_ds, _, hc_wm, _, hc_be, hc_ce⟩
 rcases hsol with ⟨x, y, z, hx, hy, hz, hxyz, htr⟩
 have hxyz' : x⁻¹ * z⁻¹ * y⁻¹ = 1 := by
   have h1 : y * z * x = 1 := by
     calc y * z * x = x⁻¹ * (x * y * z) * x := by group
       _ = 1 := by rw [hxyz]; group
   calc x⁻¹ * z⁻¹ * y⁻¹ = (y * z * x)⁻¹ := by group
     _ = 1 := by rw [h1]; simp
 have htr' : Transitive x⁻¹ z⁻¹ y⁻¹ := by
   have hsub : Subgroup.closure ({x, y, z} : Set (Perm (Fin d))) ≤
       Subgroup.closure ({x⁻¹, z⁻¹, y⁻¹} : Set (Perm (Fin d))) := by
     rw [Subgroup.closure_le]
     intro g hg; rcases hg with rfl | rfl | rfl
     · simpa using Subgroup.inv_mem _ (Subgroup.subset_closure (by simp : g⁻¹ ∈ ({g⁻¹, z⁻¹, y⁻¹} : Set (Perm (Fin d)))))
     · simpa using Subgroup.inv_mem _ (Subgroup.subset_closure (by simp : g⁻¹ ∈ ({x⁻¹, z⁻¹, g⁻¹} : Set (Perm (Fin d)))))
     · simpa using Subgroup.inv_mem _ (Subgroup.subset_closure (by simp : g⁻¹ ∈ ({x⁻¹, g⁻¹, y⁻¹} : Set (Perm (Fin d)))))
   intro i j; rcases htr i j with ⟨g, hg, hij⟩; exact ⟨g, hsub hg, hij⟩
 refine ⟨x⁻¹, z⁻¹, y⁻¹, ?_, ?_, ?_, hxyz', htr'⟩
 · rw [_an, hx, hb_ds, hc_ds, add_right_comm]
 · rw [_an, hz, hb_cm, hb_ce, hc_ce]; abel
 · rw [_an, hy, hc_wm, hc_be, hb_be]; abel

                                                                              

private lemma _a8 {ops : List S5Op}
   (hatt : ∀ op ∈ ops, (∃ x, op = S5Op.attachC x []) ∨ (∃ x, op = S5Op.attachW x [])) :
   _a7 ops ∧ (∀ op ∈ ops, _j op = 1) ∧
   _y ops = ops.length ∧
   (ops.filter (fun op => decide (_j op = 1))).length = ops.length := by
 induction ops with
 | nil => simp [_a7, _y]
 | cons a r ih =>
   have ha := hatt a (by simp)
   rcases ih (fun q hq => hatt q (by simp [hq])) with ⟨hsr, hdf1r, hdfr, hfr⟩
   have ha_sym : _bj a := by rcases ha with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;> simp [_bj, _a7]
   have ha_df : _j a = 1 := by rcases ha with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;> rfl
   refine ⟨⟨ha_sym, hsr⟩, fun op hop => by
       rcases List.mem_cons.mp hop with rfl | hr; exact ha_df; exact hdf1r op hr,
     by simp [_y, ha_df, hdfr]; omega,
     by simp [ha_df, hfr]⟩

private lemma _O (L : List _b)
   (hatt : ∀ it ∈ L, ∀ op ∈ it.ops, (∃ x, op = S5Op.attachC x []) ∨ (∃ x, op = S5Op.attachW x [])) :
   (∀ it ∈ L, _a7 it.ops) ∧
   (∀ it ∈ L, ∀ op ∈ it.ops, _j op = 1) ∧
   (∀ it ∈ L, it.dF = it.ops.length) ∧
   (∀ it ∈ L, _D it = it.dF) ∧
   _n L = _a L := by
 refine ⟨fun it hit => (_a8 (hatt it hit)).1,
   fun it hit => (_a8 (hatt it hit)).2.1,
   fun it hit => (_a8 (hatt it hit)).2.2.1,
   fun it hit => by
     have h := _a8 (hatt it hit)
     dsimp only [_D, _b.dF]; rw [h.2.2.1, h.2.2.2], ?_⟩
 induction L with
 | nil => simp [_n, _a]
 | cons a r ih =>
   have ha := _a8 (hatt a (by simp))
   have hr := ih (fun it hit => hatt it (by simp [hit]))
   simp only [_n, _a, List.map_cons, List.sum_cons, _D, _b.dF, ha.2.2.1, ha.2.2.2]
   dsimp only [_n, _a] at hr; omega

private lemma _b7 (L : List _b) (hlex : List.Pairwise _o L)
   (hsym : ∀ it ∈ L, _a7 it.ops) :
   List.Pairwise _o (L.map _t) := by
 induction L with
 | nil => simp
 | cons a r ih =>
   rcases List.pairwise_cons.mp hlex with ⟨ha, hr⟩
   rw [List.map_cons, List.pairwise_cons]
   refine ⟨fun x hx => ?_, ih hr (fun z hz => hsym z (by simp [hz]))⟩
   rcases List.mem_map.mp hx with ⟨b, hb, rfl⟩
   have hpa := _ae a (hsym a (by simp))
   have hpb := _ae b (hsym b (by simp [hb]))
   have hab := ha b hb
   dsimp only [_o] at hab ⊢
   rw [hpa.1, hpa.2.1, hpb.1, hpb.2.1]; exact hab

private lemma _X {L : List _b} {D : ℕ}
   (hpw : List.Pairwise (fun a b => a.deg ≥ b.deg) L)
   (hub : ∀ z ∈ L, z.deg ≤ D) :
   L.filter (fun z => decide (z.deg = D)) = L.take (L.filter (fun z => decide (z.deg = D))).length := by
 induction L with
 | nil => simp
 | cons a tl ih =>
   rcases List.pairwise_cons.mp hpw with ⟨ha, htl⟩
   by_cases h : a.deg = D
   · rw [List.filter_cons_of_pos (by simpa using h), List.length_cons, List.take_succ_cons]
     congr 1; exact ih htl (fun z hz => hub z (by simp [hz]))
   · have hn : tl.filter (fun z => decide (z.deg = D)) = [] :=
       List.filter_eq_nil_iff.mpr (fun z hz => by
         have h1 := ha z hz; have h2 := hub a (by simp); simp; clear * - h1 h2 h; omega)
     rw [List.filter_cons_of_neg (by simpa using h), hn, List.length_nil, List.take_zero]

private lemma _bn (L : List _b) (h1 : ∀ it ∈ L, ∀ op ∈ it.ops, 1 ≤ _j op) :
   _n L ≤ _a L := by
 dsimp only [_n, _a]
 induction L with
 | nil => simp
 | cons a tl ih =>
   have ha := _c a (h1 a (by simp))
   have htl := ih (fun it hit => h1 it (by simp [hit]))
   simp only [List.map_cons, List.sum_cons]
   change a.u1 + (tl.map _D).sum ≤ a.dF + (tl.map _b.dF).sum
   omega

private lemma _aT (it : _b) (side : Bool) (hv : it.valid side) (hsym : _a7 it.ops) :
   (_t it).valid (!side) :=
 (_ae it hsym).2.2.2.2.2.2.2.2.2.1 side hv

private lemma _z {L : List _b} (h : List.Pairwise _o L) :
   List.Pairwise (fun a b => a.deg ≥ b.deg) L :=
 h.imp (fun hab => by dsimp only [_o] at hab; omega)

private lemma _b8 (d : ℕ) (op : S5Op) (ops : List S5Op) (h2 : 2 ≤ _j op) :
   _m ⟨d, op :: ops⟩ = _j op + _m ⟨d, ops⟩ := by
 simp [_m, h2]

private lemma _Y {M : ℕ} (L : List _b) (hM : 1 ≤ M) (hL : L.length = M) :
   L.headD ⟨3, []⟩ = L[0]'(by omega) := by
 rcases List.exists_cons_of_ne_nil (l := L) (by intro h; subst h; simp at hL; omega) with ⟨a, tl, rfl⟩
 rfl

private lemma _as {M b₁ sr Dm jb hc jc : ℕ}
   (b c bn cn : List _b) (hM4 : 4 ≤ M)
   (hbl : b.length = M) (hcl : c.length = M)
   (hbnl : bn.length = M - 1) (hcnl : cn.length = M - 1)
   (hblex : List.Pairwise _o b) (hclex : List.Pairwise _o c)
   (hbnlex : List.Pairwise _o bn) (hcnlex : List.Pairwise _o cn)
   (hjbM : jb < M) (hhcM : hc < M) (hjcM : jc < M)
   (hjb3 : 3 ≤ (b[jb]'(by clear * - hjbM hbl; omega)).deg)
   (hsr_ge : (b[jb]'(by clear * - hjbM hbl; omega)).deg - 2 ≤ sr)
   (hDm1 : 1 ≤ Dm)
   (hb1op : ∀ it ∈ b, ∀ op ∈ it.ops, _j op = 1)
   (hcops : ∀ it ∈ c, ∀ op ∈ it.ops, 1 ≤ _j op ∧ _j op ≤ Dm)
   (hcj_op1 : ∀ op ∈ ((c)[jc]'(by clear * - hjcM hcl; omega)).ops, _j op = 1)
   (hbd2 : ∀ z ∈ b, z.deg = 2 → z.dF = 0 ∨ ∃ w ∈ b.erase z, z.dF ≤ w.dF + 1)
   (hb_rep : ∃ w ∈ bn, 3 ≤ w.deg ∧ (b[jb]'(by clear * - hjbM hbl; omega)).dF ≤ w.dF)
   (hubb : 3 + sr + _a b ≤ M + b₁)
   (hDm3_in : 3 ≤ Dm → ∃ y ∈ c, Dm ≤ _m y)
   (hbn_eq : ((b[jb]'(by clear * - hjbM hbl; omega)) ::ₘ (bn : Multiset _b)) = (b : Multiset _b))
   (hcn_eq : (((c)[jc]'(by clear * - hjcM hcl; omega)) ::ₘ ((c)[hc]'(by clear * - hhcM hcl; omega)) ::ₘ (cn : Multiset _b)) =
     (⟨((c)[hc]'(by clear * - hhcM hcl; omega)).deg - ((b[jb]'(by clear * - hjbM hbl; omega)).deg - ((c)[jc]'(by clear * - hjcM hcl; omega)).deg),
       S5Op.pairC (b[jb]'(by clear * - hjbM hbl; omega)).deg ((c)[jc]'(by clear * - hjcM hcl; omega)).deg
         (b[jb]'(by clear * - hjbM hbl; omega)).ops ((c)[jc]'(by clear * - hjcM hcl; omega)).ops ::
         ((c)[hc]'(by clear * - hhcM hcl; omega)).ops⟩ ::ₘ (c : Multiset _b)))
   (hc0'_in : ⟨((c)[hc]'(by clear * - hhcM hcl; omega)).deg - ((b[jb]'(by clear * - hjbM hbl; omega)).deg - ((c)[jc]'(by clear * - hjcM hcl; omega)).deg),
       S5Op.pairC (b[jb]'(by clear * - hjbM hbl; omega)).deg ((c)[jc]'(by clear * - hjcM hcl; omega)).deg
         (b[jb]'(by clear * - hjbM hbl; omega)).ops ((c)[jc]'(by clear * - hjcM hcl; omega)).ops ::
         ((c)[hc]'(by clear * - hhcM hcl; omega)).ops⟩ ∈ cn) :
   let bj := b[jb]'(by clear * - hjbM hbl; omega)
   let cj := (c)[jc]'(by clear * - hjcM hcl; omega)
   let c0 := (c)[hc]'(by clear * - hhcM hcl; omega)
   let op := S5Op.pairC bj.deg cj.deg bj.ops cj.ops
   let c0' : _b := ⟨c0.deg - (bj.deg - cj.deg), op :: c0.ops⟩
   let Dm1 := max Dm (2 + bj.u1 + cj.u1)
   (∀ it ∈ bn, it ∈ b) ∧
   (∀ it ∈ cn, it = c0' ∨ it ∈ c) ∧
   _j op = 2 + bj.u1 + cj.u1 ∧
   _m c0' = 2 + bj.u1 + cj.u1 + _m c0 ∧
   c0'.u1 = c0.u1 ∧
   (∀ it ∈ bn, ∀ q ∈ it.ops, _j q = 1) ∧
   (∀ it ∈ cn, ∀ q ∈ it.ops, 1 ≤ _j q ∧ _j q ≤ Dm1) ∧
   (∀ z ∈ bn, z.deg = 2 → z.dF = 0 ∨ ∃ w ∈ bn.erase z, z.dF ≤ w.dF + 1) ∧
   3 + (sr - (bj.deg - 2)) + _a bn ≤ M - 1 + b₁ ∧
   (b[M - 1]'(by clear * - hM4 hbl; omega)).deg ≤ (bn[M - 1 - 1]'(by clear * - hM4 hbnl; omega)).deg ∧
   (cn[0]'(by clear * - hM4 hcnl; omega)).deg ≤ ((c)[0]'(by clear * - hM4 hcl; omega)).deg ∧
   (3 ≤ Dm1 → ∃ y ∈ cn, Dm1 ≤ _m y) := by
 intro bj cj c0 op c0' Dm1
 have _ := hbnlex; have _ := hcnlex; have _ := hDm1
 have hbpw := _z hblex
 have hcpw := _z hclex
 have hbj_u1 : bj.dF = bj.u1 :=
   (_G bj (hb1op _ (List.getElem_mem _))).2.symm
 have hcj_u1 : cj.dF = cj.u1 :=
   (_G cj hcj_op1).2.symm
 have hop_df : _j op = 2 + bj.u1 + cj.u1 := by
   simp only [op, _j]; change 2 + bj.dF + cj.dF = 2 + bj.u1 + cj.u1; rw [hbj_u1, hcj_u1]
 have hc0'_O : _m c0' = 2 + bj.u1 + cj.u1 + _m c0 := by
   have hge2 : 2 ≤ _j op := by clear * - hop_df; omega
   have h1 := _b8 (c0.deg - (bj.deg - cj.deg)) op c0.ops hge2
   change _m ⟨c0.deg - (bj.deg - cj.deg), op :: c0.ops⟩ = 2 + bj.u1 + cj.u1 + _m c0
   rw [h1, hop_df]; rfl
 have hc0'_u1 : c0'.u1 = c0.u1 := by
   have h1 : _j op ≠ 1 := by clear * - hop_df; omega
   simp [c0', _b.u1, _D, h1]
 have hbn_sub : ∀ it ∈ bn, it ∈ b := fun it hit => by
   have hm : it ∈ (bj ::ₘ (bn : Multiset _b)) := by simp [hit]
   rw [hbn_eq] at hm; exact Multiset.mem_coe.mp hm
 have hcn_mem : ∀ it ∈ cn, it = c0' ∨ it ∈ c := fun it hit => by
   have hm : it ∈ (cj ::ₘ c0 ::ₘ (cn : Multiset _b)) := by simp [hit]
   rw [hcn_eq] at hm; rcases Multiset.mem_cons.mp hm with rfl | hc_in
   · exact Or.inl rfl
   · exact Or.inr (Multiset.mem_coe.mp hc_in)
 refine ⟨hbn_sub, hcn_mem, hop_df, hc0'_O, hc0'_u1,
   fun it hit => hb1op it (hbn_sub it hit),
   fun it hit q hq => by
     rcases hcn_mem it hit with rfl | hin
     · rcases List.mem_cons.mp hq with rfl | hrest
       · exact ⟨by clear * - hop_df; omega, le_trans (by clear * - hop_df; omega) (le_max_right _ _)⟩
       · have := hcops c0 (List.getElem_mem _) q hrest; exact ⟨this.1, le_trans this.2 (le_max_left _ _)⟩
     · have := hcops it hin q hq; exact ⟨this.1, le_trans this.2 (le_max_left _ _)⟩,
   fun z hz hzd2 => by
     rcases hbd2 z (hbn_sub z hz) hzd2 with h0 | ⟨w, hwer, hzw⟩
     · exact Or.inl h0
     · by_cases hwbj : w = bj
       · right; subst hwbj; rcases hb_rep with ⟨w', hw'_in, hw'3, hw'df⟩
         change bj.dF ≤ w'.dF at hw'df
         have hne : w' ≠ z := fun h => by rw [h] at hw'3; clear * - hw'3 hzd2; omega
         exact ⟨w', (List.mem_erase_of_ne hne).mpr hw'_in, by clear * - hzw hw'df; omega⟩
       · right; refine ⟨w, ?_, hzw⟩
         change 3 ≤ bj.deg at hjb3
         have hne_bz : bj ≠ z := fun h => by rw [← h] at hzd2; clear * - hzd2 hjb3; omega
         have hms : (bj ::ₘ ((bn.erase z : List _b) : Multiset _b)) = ((b.erase z : List _b) : Multiset _b) := by
           have h1 := congrArg (fun ms : Multiset _b => ms.erase z) hbn_eq
           rw [Multiset.erase_cons_tail _ hne_bz, Multiset.coe_erase, Multiset.coe_erase] at h1; exact h1
         have hwm : w ∈ (bj ::ₘ ((bn.erase z : List _b) : Multiset _b)) := by rw [hms]; exact Multiset.mem_coe.mpr hwer
         rcases Multiset.mem_cons.mp hwm with rfl | hw'; exact absurd rfl hwbj; exact Multiset.mem_coe.mp hw',
   by
     change (bj ::ₘ (bn : Multiset _b)) = (b : Multiset _b) at hbn_eq
     change 3 ≤ bj.deg at hjb3; change bj.deg - 2 ≤ sr at hsr_ge
     have hdf_b := congrArg (fun ms : Multiset _b => (ms.map _b.dF).sum) hbn_eq
     simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at hdf_b
     dsimp only [_a] at hubb ⊢; clear * - hubb hdf_b hjb3 hsr_ge; omega,
   by
     rcases List.getElem_of_mem (hbn_sub _ (List.getElem_mem (l := bn) (n := M - 1 - 1) (by clear * - hM4 hbnl; omega))) with ⟨i, hi, heq⟩
     rw [← heq]; by_cases he : i = M - 1; subst he; exact le_rfl
     exact _l hbpw (i := i) (j := M - 1) (by clear * - hi he hbl; omega) (by clear * - hM4 hbl; omega),
   by
     rcases hcn_mem _ (List.getElem_mem (l := cn) (n := 0) (by clear * - hM4 hcnl; omega)) with h | hin
     · rw [h]; dsimp only [c0']
       have hle : c0.deg ≤ ((c)[0]'(by clear * - hM4 hcl; omega)).deg := by
         cases hc with | zero => exact le_rfl | succ j => exact _l hcpw (i := 0) (j := j + 1) (by omega) (by clear * - hhcM hcl; omega)
       clear * - hle; omega
     · rcases List.getElem_of_mem hin with ⟨i, hi, heq⟩
       rw [← heq]; cases i with | zero => exact le_rfl | succ j => exact _l hcpw (i := 0) (j := j + 1) (by omega) hi,
   fun h3 => by
     dsimp only [Dm1] at h3 ⊢
     by_cases hle : Dm ≤ 2 + bj.u1 + cj.u1
     · exact ⟨c0', hc0'_in, by rw [hc0'_O, max_eq_right hle]; omega⟩
     · have hmax : max Dm (2 + bj.u1 + cj.u1) = Dm := max_eq_left (by clear * - hle; omega)
       rcases hDm3_in (by clear * - h3 hmax; omega) with ⟨y, hy_in, hy_O⟩
       by_cases hyc0 : y = c0
       · subst hyc0; exact ⟨c0', hc0'_in, by rw [hc0'_O, hmax]; clear * - hy_O; omega⟩
       · have hne_cj : y ≠ cj := fun h => by
           rw [h] at hy_O; have := (_G cj hcj_op1).1; clear * - this hy_O h3 hmax; omega
         have hy_cn : y ∈ cn := by
           have hcnt := congrArg (fun ms : Multiset _b => ms.count y) hcn_eq
           change (cj ::ₘ c0 ::ₘ (cn : Multiset _b)).count y =
             (c0' ::ₘ (c : Multiset _b)).count y at hcnt
           simp only [Multiset.count_cons, Multiset.coe_count] at hcnt
           rw [if_neg hne_cj, if_neg hyc0] at hcnt
           have hpos : 0 < c.count y := List.count_pos_iff.mpr hy_in
           exact List.count_pos_iff.mp (by split_ifs at hcnt <;> clear * - hcnt hpos <;> omega)
         exact ⟨y, hy_cn, by rw [hmax]; exact hy_O⟩⟩

private lemma _af {L : List _b} {Dm : ℕ}
   (h1 : ∀ it ∈ L, ∀ op ∈ it.ops, 1 ≤ _j op)
   (hex : ∃ y ∈ L, Dm ≤ _m y) :
   _n L + Dm ≤ _a L := by
 have hsum_O : _a L = _n L + (L.map _m).sum := by
   dsimp only [_a, _n]; clear hex; induction L with
   | nil => simp
   | cons a tl ih =>
     have ha := _c a (h1 a (by simp))
     dsimp only [_b.u1] at ha
     have htl := ih (fun it hit => h1 it (by simp [hit]))
     simp only [List.map_cons, List.sum_cons]; clear * - ha htl; omega
 rcases hex with ⟨y, hy_in, hy_O⟩
 have hle := List.le_sum_of_mem (List.mem_map_of_mem (f := _m) hy_in)
 clear * - hsum_O hle hy_O; omega

private def _a4 : List ℕ → ℕ → List ℕ
 | [], _ => []
 | c :: cs, r => min c r :: _a4 cs (r - min c r)

private lemma _b9 : ∀ (cs : List ℕ) (r : ℕ), (_a4 cs r).length = cs.length := by
 intro cs; induction cs with
 | nil => intro _; rfl
 | cons _ cs ih => intro r; simp only [_a4, List.length_cons, ih]

private lemma _bk : ∀ (cs : List ℕ) (r : ℕ),
   (_a4 cs r).sum = min cs.sum r ∧
   (∀ i (hi : i < cs.length), (_a4 cs r)[i]'(by rw [_b9]; exact hi) ≤ cs[i]'hi) ∧
   (cs.sum ≤ r → _a4 cs r = cs) := by
 intro cs; induction cs with
 | nil => intro r; exact ⟨by simp [_a4], fun i hi => by simp at hi, fun _ => rfl⟩
 | cons c cs ih =>
   intro r
   rcases ih (r - min c r) with ⟨hsum, hle, hfull⟩
   refine ⟨by simp only [_a4, List.sum_cons, hsum]; clear * -; omega, ?_, ?_⟩
   · intro i hi; cases i with
     | zero => simp only [_a4, List.getElem_cons_zero]; clear * -; omega
     | succ j => simp only [_a4, List.getElem_cons_succ]; exact hle j (by simp at hi; exact hi)
   · intro hle_r
     simp only [List.sum_cons] at hle_r
     have hmin : min c r = c := by clear * - hle_r; omega
     have hrec : _a4 cs (r - c) = cs := by rw [← hmin]; exact hfull (by clear * - hle_r hmin; omega)
     simp only [_a4, hmin, hrec]

private lemma _aF {M : ℕ} (bf cf : List _b)
   (hM3 : 3 ≤ M) (hbfl : bf.length = M) (hcfl : cf.length = M)
   (hb4 : ∀ it ∈ bf, it.deg = 4) (hc_rng : ∀ it ∈ cf, 2 ≤ it.deg ∧ it.deg ≤ 6)
   (hc0 : 3 ≤ (cf[0]'(by clear * - hM3 hcfl; omega)).deg) :
   _x bf cf + 2 * (cf.filter (fun z => decide (z.deg = 6))).length +
     (cf.filter (fun z => decide (z.deg = 5))).length + (2 * M + 1) =
   (cf.map _b.deg).sum := by
 have h1 : ∀ (L : List _b), (∀ it ∈ L, 2 ≤ it.deg ∧ it.deg ≤ 6) →
     (L.map (fun it => min 2 (it.deg - 2))).sum +
     2 * (L.filter (fun z => decide (z.deg = 6))).length +
     (L.filter (fun z => decide (z.deg = 5))).length + 2 * L.length =
     (L.map _b.deg).sum := by
   intro L; induction L with
   | nil => intro _; simp
   | cons a tl ihL =>
     intro hr; have ha := hr a (by simp); have ihr := ihL (fun x hx => hr x (List.mem_cons_of_mem a hx))
     simp only [List.map_cons, List.sum_cons, List.filter_cons, List.length_cons, decide_eq_true_eq]
     by_cases h6 : a.deg = 6
     · simp [h6]; clear * - ihr; omega
     · by_cases h5 : a.deg = 5
       · simp [h5]; clear * - ihr; omega
       · simp [h6, h5]; clear * - ihr ha h6 h5; omega
 dsimp only [_x, _v]
 cases hb : bf with | nil => simp [hb] at hbfl; omega | cons b0 btl =>
 cases hc : cf with | nil => simp [hc] at hcfl; omega | cons c0 ctl =>
   have hb0_4 : b0.deg = 4 := hb4 b0 (by simp [hb])
   have hc0_3 : 3 ≤ c0.deg := by simpa [hc] using hc0
   have hc0_6 : c0.deg ≤ 6 := (hc_rng c0 (by simp [hc])).2
   have htl_eq : ((btl.zip ctl).map (fun x : _b × _b => min (x.1.deg - 2) (x.2.deg - 2))) =
       ctl.map (fun it => min 2 (it.deg - 2)) := by
     apply List.ext_getElem (by simp [hb, hc] at hbfl hcfl ⊢; clear * - hbfl hcfl; omega)
     intro i hi _
     have hbi4 : (btl[i]'(by simp [hb, hc] at hbfl hcfl hi ⊢; clear * - hbfl hcfl hi; omega)).deg = 4 := by
       have hmem : ∀ z ∈ btl, z ∈ bf := fun z hz => hb.symm ▸ List.mem_cons_of_mem b0 hz
       exact hb4 _ (hmem _ (List.getElem_mem _))
     simp [hbi4]
   simp only [List.headD_cons, List.tail_cons, hb0_4, htl_eq, List.filter_cons, List.map_cons, List.sum_cons]
   have htl_r := h1 ctl (fun x hx => hc_rng x (by rw [hc]; exact List.mem_cons_of_mem c0 hx))
   have hcl_eq : ctl.length = M - 1 := by simp [hc] at hcfl; clear * - hcfl hM3; omega
   by_cases h6 : c0.deg = 6
   · simp [h6]; clear * - htl_r hcl_eq hM3; omega
   · by_cases h5 : c0.deg = 5
     · simp [h5]; clear * - htl_r hcl_eq hM3; omega
     · simp [h6, h5]; clear * - htl_r hcl_eq hM3 hc0_3 hc0_6 h6 h5; omega

private lemma _aW :
   ∀ (k_steps : ℕ) {M b₁ c₁ sr Dm u0_init : ℕ} (bf cf : List _b),
     M ≤ k_steps → (hM3 : 3 ≤ M) → 1 ≤ b₁ → 1 ≤ c₁ → 1 ≤ Dm →
     (hbfl : bf.length = M) → (hcfl : cf.length = M) →
     List.Pairwise _o bf → List.Pairwise _o cf →
     (∀ it ∈ bf, it.valid true) → (∀ it ∈ cf, it.valid false) →
     (∀ it ∈ bf, it.deg = 4 ∧ it.ops = []) →
     (∀ it ∈ cf, 2 ≤ it.deg ∧ it.deg ≤ 6) →
     ((cf[0]'(by clear * - hM3 hcfl; omega)).deg = 6 ∨ (cf[0]'(by clear * - hM3 hcfl; omega)).deg = 4) →
     (∀ it ∈ cf, ∀ op ∈ it.ops, 1 ≤ _j op ∧ _j op ≤ Dm) →
     (∀ it ∈ cf, _m it ≤ Dm) →
     (∀ it ∈ cf, 0 < _m it → (3 ≤ it.deg ∧ it.deg ≤ 4) ∨ (it.deg = 5 ∧ _m it = 2 ∧ it.u1 ≤ u0_init)) →
     (∀ it ∈ cf, it.deg = 6 → _m it = 0) →
     ((cf.filter (fun z => decide (z.deg = 2))).length > 0 → ∀ it ∈ cf, it.deg = 5 → _m it = 0) →
     (∀ z ∈ cf, z.deg = 2 → z.u1 ≤ u0_init + 1) →
     (∀ z ∈ cf, z.deg = 2 → _m z = 0) →
     (∀ z ∈ cf, z.deg = 2 → Dm ≤ 2 + z.u1) →
     ((cf[0]'(by clear * - hM3 hcfl; omega)).deg = 6 → (cf[0]'(by clear * - hM3 hcfl; omega)).u1 = u0_init) →
     ((cf[0]'(by clear * - hM3 hcfl; omega)).deg = 4 → Dm ≤ (cf[0]'(by clear * - hM3 hcfl; omega)).dF ∧ u0_init ≤ (cf[0]'(by clear * - hM3 hcfl; omega)).u1) →
     (Dm ≤ 2 ∨ (Dm ≤ 3 + u0_init ∧ Dm + 1 ≤ c₁ ∧ (∃ y ∈ cf, Dm ≤ _m y))) →
     (∃ w ∈ cf, 3 ≤ w.deg ∧ u0_init ≤ w.u1) →
     (3 + sr + (cf.filter (fun z => decide (z.deg = 3 ∧ 0 < _m z))).length + _n cf ≤ M + c₁) →
     (bf.map _b.deg).sum = (2 * M + 1) + sr + c₁ →
     (bf.map _b.deg).sum + b₁ = (cf.map _b.deg).sum + c₁ →
     sr + 3 ≤ M + c₁ → sr + 3 ≤ M + b₁ →
     ∃ (bf' cf' : List _b) (M' srf Dmf : ℕ)
       (hM3' : 3 ≤ M') (_ : M' ≤ M) (_ : bf'.length = M') (hcfl' : cf'.length = M'), 1 ≤ Dmf ∧
       List.Pairwise _o bf' ∧ List.Pairwise _o cf' ∧
       (∀ it ∈ bf', it.valid true) ∧ (∀ it ∈ cf', it.valid false) ∧
       (∀ it ∈ bf', it.deg = 4 ∧ it.ops = []) ∧
       (∀ it ∈ cf', 2 ≤ it.deg ∧ it.deg ≤ 6) ∧
       ((cf'[0]'(by clear * - hM3' hcfl'; omega)).deg = 6 ∨ (cf'[0]'(by clear * - hM3' hcfl'; omega)).deg = 4) ∧
       (∀ it ∈ cf', ∀ op ∈ it.ops, 1 ≤ _j op ∧ _j op ≤ Dmf) ∧
       (∀ it ∈ cf', _m it ≤ Dmf) ∧
       (∀ it ∈ cf', 0 < _m it → (3 ≤ it.deg ∧ it.deg ≤ 4) ∨ (it.deg = 5 ∧ _m it = 2 ∧ it.u1 ≤ u0_init)) ∧
       (∀ z ∈ cf', z.deg = 2 → _m z = 0 ∧ z.u1 ≤ u0_init + 1) ∧
       ((cf'[0]'(by clear * - hM3' hcfl'; omega)).deg = 6 → (cf'[0]'(by clear * - hM3' hcfl'; omega)).u1 = u0_init) ∧
       ((cf'[0]'(by clear * - hM3' hcfl'; omega)).deg = 4 → Dmf ≤ (cf'[0]'(by clear * - hM3' hcfl'; omega)).dF ∧ u0_init ≤ (cf'[0]'(by clear * - hM3' hcfl'; omega)).u1) ∧
       (Dmf ≤ 2 ∨ (Dmf ≤ 3 + u0_init ∧ Dmf + 1 ≤ c₁ ∧ (∃ y ∈ cf', Dmf ≤ _m y))) ∧
       (∃ w ∈ cf', 3 ≤ w.deg ∧ u0_init ≤ w.u1) ∧
       (bf'.map _b.deg).sum = (2 * M' + 1) + srf + c₁ ∧
       (bf'.map _b.deg).sum + b₁ = (cf'.map _b.deg).sum + c₁ ∧
       _r bf' + _d bf' + _d cf' =
         _r bf + _d bf + _d cf ∧
       _s cf' + _e bf' + _e cf' =
         _s cf + _e bf + _e cf ∧
       srf + _g bf' + _g cf' = sr + _g bf + _g cf ∧
       (2 * M' + 1) + _a bf' + _a cf' = (2 * M + 1) + _a bf + _a cf ∧
       srf + 3 ≤ M' + c₁ ∧ srf + 3 ≤ M' + b₁ ∧
       (srf ≤ _x bf' cf' ∨ M' = 3) := by
 intro k_steps
 induction k_steps with
 | zero => intro M _ _ _ _ _ _ _ hM0 hM3; exfalso; clear * - hM0 hM3; omega
 | succ k ih =>
   intro M b₁ c₁ sr Dm u0_init bf cf hMk hM3 hb1 hc1 hDm1 hbfl hcfl hbflex hcflex hbfall hcfall
     hbfeq4 hcfrng hc0_64 hcfops hcfOle hcfOdeg hcf6O0 hno5O_k2 hcfd2u hcfd2O0 hDm_le_d2 hc6u0 hc4inv
     hDm_inv hw_u0 hub_c3 hs1 hs2 hsrc hsrb
   by_cases hdone : sr ≤ _x bf cf ∨ M = 3
   · exact ⟨bf, cf, M, sr, Dm, hM3, le_rfl, hbfl, hcfl, hDm1, hbflex, hcflex, hbfall, hcfall,
       hbfeq4, hcfrng, hc0_64, hcfops, hcfOle, hcfOdeg, fun z hz h2 => ⟨hcfd2O0 z hz h2, hcfd2u z hz h2⟩,
       hc6u0, hc4inv, hDm_inv, hw_u0, hs1, hs2, rfl, rfl, rfl, rfl, hsrc, hsrb, hdone⟩
   · push Not at hdone; rcases hdone with ⟨hover, hMne3⟩
     have hM4 : 4 ≤ M := by clear * - hM3 hMne3; omega
     have hcpw := _z hcflex
     have hb4_only : ∀ it ∈ bf, it.deg = 4 := fun it hit => (hbfeq4 it hit).1
     have hbf_op1 : ∀ it ∈ bf, ∀ op ∈ it.ops, _j op = 1 := fun it hit op hop => by
       rw [(hbfeq4 it hit).2] at hop; simp at hop
     have hdcap_id := _aF bf cf (by clear * - hM4; omega) hbfl hcfl hb4_only hcfrng
       (by rcases hc0_64 with h | h <;> omega)
     have hc0_6 : (cf[0]'(by clear * - hM4 hcfl; omega)).deg = 6 := by
       rcases hc0_64 with h6 | h4
       · exact h6
       · exfalso
         have hle4 : ∀ it ∈ cf, it.deg ≤ 4 := fun it hit => by
           rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
           cases i with
           | zero => clear * - h4; omega
           | succ j => have := _l hcpw (i := 0) (j := j + 1) (by omega) hi; clear * - this h4; omega
         have hk60 : (cf.filter (fun z => decide (z.deg = 6))).length = 0 :=
           List.length_eq_zero_iff.mpr (List.filter_eq_nil_iff.mpr (fun z hz => by have := hle4 z hz; simp; omega))
         have hk50 : (cf.filter (fun z => decide (z.deg = 5))).length = 0 :=
           List.length_eq_zero_iff.mpr (List.filter_eq_nil_iff.mpr (fun z hz => by have := hle4 z hz; simp; omega))
         clear * - hdcap_id hk60 hk50 hs1 hs2 hb1 hover; omega
     have hu0_c0 : (cf[0]'(by clear * - hM4 hcfl; omega)).u1 = u0_init := hc6u0 hc0_6
     have hsr_ge2 : 2 ≤ sr := by
       have hd1 : 1 ≤ _x bf cf := by
         dsimp only [_x, _v]
         cases hb : bf with | nil => simp [hb] at hbfl; omega | cons b0 _ =>
         cases hc : cf with | nil => simp [hc] at hcfl; omega | cons c0 _ =>
           have hb0 := hb4_only b0 (by simp [hb]); have hc0' : c0.deg = 6 := by simpa [hc] using hc0_6
           simp [hb0, hc0']
       clear * - hd1 hover; omega
     have hsr_c1 : sr + c₁ = 2 * M - 1 := by
       have hsb : (bf.map _b.deg).sum = 4 * M := by
         have h1 : bf.map _b.deg = List.replicate M 4 := by
           apply List.ext_getElem (by simp [hbfl]); intro i hi _; simp; exact hb4_only _ (List.getElem_mem _)
         rw [h1, List.sum_replicate, smul_eq_mul]; omega
       clear * - hsb hs1; omega
     have hk2_or_clean3 : (cf[M - 1]'(by clear * - hM4 hcfl; omega)).deg = 2 ∨
         (cf[M - 1]'(by clear * - hM4 hcfl; omega)).deg ≠ 2 ∧
         (∃ i, ∃ hi : i < M, (cf[i]'(by clear * - hi hcfl; omega)).deg = 3 ∧
           (cf[i]'(by clear * - hi hcfl; omega)).ops = []) ∧
         4 ≤ (cf.filter (fun z => decide (z.deg = 6))).length := by
       by_cases hl2 : (cf[M - 1]'(by clear * - hM4 hcfl; omega)).deg = 2
       · exact Or.inl hl2
       · right
         have hge3 : ∀ it ∈ cf, 3 ≤ it.deg := fun it hit => by
           rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
           have hl3 : 3 ≤ (cf[M - 1]'(by clear * - hM4 hcfl; omega)).deg := by
             have := (hcfrng _ (List.getElem_mem (l := cf) (n := M - 1) (by clear * - hM4 hcfl; omega))).1; clear * - this hl2; omega
           by_cases he : i = M - 1; subst he; exact hl3
           exact le_trans hl3 (_l hcpw (i := i) (j := M - 1) (by clear * - hi he hcfl; omega) (by clear * - hM4 hcfl; omega))
         let k3 := (cf.filter (fun z => decide (z.deg = 3))).length
         let k3O := (cf.filter (fun z => decide (z.deg = 3 ∧ 0 < _m z))).length
         let k6 := (cf.filter (fun z => decide (z.deg = 6))).length
         let k5 := (cf.filter (fun z => decide (z.deg = 5))).length
         let k4 := (cf.filter (fun z => decide (z.deg = 4))).length
         have hpart : k6 + k5 + k4 + k3 = M ∧
             _x bf cf + k3 = 2 * M - 1 := by
           have h1 : ∀ (L : List _b), (∀ it ∈ L, 3 ≤ it.deg ∧ it.deg ≤ 6) →
               (L.filter (fun z => decide (z.deg = 6))).length + (L.filter (fun z => decide (z.deg = 5))).length +
               (L.filter (fun z => decide (z.deg = 4))).length + (L.filter (fun z => decide (z.deg = 3))).length = L.length ∧
               (L.map (fun it => min 2 (it.deg - 2))).sum + (L.filter (fun z => decide (z.deg = 3))).length = 2 * L.length := by
             intro L; induction L with
             | nil => intro _; simp
             | cons a tl ihL =>
               intro hr; have ha := hr a (by simp); have ihr := ihL (fun x hx => hr x (List.mem_cons_of_mem a hx))
               simp only [List.filter_cons, List.length_cons, List.map_cons, List.sum_cons, decide_eq_true_eq]
               by_cases h6 : a.deg = 6; · simp [h6]; clear * - ihr; omega
               · by_cases h5 : a.deg = 5; · simp [h5]; clear * - ihr; omega
                 · by_cases h4 : a.deg = 4; · simp [h4]; clear * - ihr; omega
                   · have h3 : a.deg = 3 := by clear * - ha h6 h5 h4; omega
                     simp [h3]; clear * - ihr; omega
           have hr36 : ∀ it ∈ cf, 3 ≤ it.deg ∧ it.deg ≤ 6 := fun it hit => ⟨hge3 it hit, (hcfrng it hit).2⟩
           have hcfp := h1 cf hr36
           refine ⟨by rw [← hcfl]; exact hcfp.1, ?_⟩
           dsimp only [_x, _v]
           cases hb : bf with | nil => simp [hb] at hbfl; omega | cons b0 btl =>
           cases hc : cf with | nil => simp [hc] at hcfl; omega | cons c0 ctl =>
             have hb0_4 : b0.deg = 4 := hb4_only b0 (by simp [hb])
             have hc0_eq : c0.deg = 6 := by simpa [hc] using hc0_6
             have htl_eq : ((btl.zip ctl).map (fun x : _b × _b => min (x.1.deg - 2) (x.2.deg - 2))) =
                 ctl.map (fun it => min 2 (it.deg - 2)) := by
               apply List.ext_getElem (by simp [hb, hc] at hbfl hcfl ⊢; clear * - hbfl hcfl; omega)
               intro i hi _
               have hbi4 : (btl[i]'(by simp [hb, hc] at hbfl hcfl hi ⊢; clear * - hbfl hcfl hi; omega)).deg = 4 := by
                 have hmem : ∀ z ∈ btl, z ∈ bf := fun z hz => hb.symm ▸ List.mem_cons_of_mem b0 hz
                 exact hb4_only _ (hmem _ (List.getElem_mem _))
               simp [hbi4]
             simp only [List.headD_cons, List.tail_cons, hb0_4, hc0_eq, htl_eq]
             have htlp := h1 ctl (fun x hx => hr36 x (by rw [hc]; exact List.mem_cons_of_mem c0 hx))
             have hk3_eq : k3 = (ctl.filter (fun z => decide (z.deg = 3))).length := by
               dsimp only [k3]; simp [hc, hc0_eq]
             have hcl_eq : ctl.length = M - 1 := by simp [hc] at hcfl; clear * - hcfl hM4; omega
             clear * - htlp hk3_eq hcl_eq hM4; omega
         have hsr_lb : 2 * M - k3 ≤ sr := by clear * - hpart hover; omega
         have hb1_lb : k6 + k5 + k4 + 3 ≤ b₁ := by clear * - hsr_lb hsrb hpart; omega
         have hk6_ge4 : 4 ≤ k6 := by clear * - hdcap_id hs1 hs2 hover hb1_lb; omega
         have hk3_clean_pos : 1 ≤ (cf.filter (fun z => decide (z.deg = 3 ∧ z.ops = []))).length := by
           have hsp : (cf.filter (fun z => decide (z.deg = 3))).length ≤
               (cf.filter (fun z => decide (z.deg = 3 ∧ z.ops = []))).length +
               (cf.filter (fun z => decide (z.deg = 3 ∧ 0 < _m z))).length + _n cf := by
             have h1 : ∀ L : List _b, (∀ it ∈ L, ∀ op ∈ it.ops, 1 ≤ _j op) →
                 (L.filter (fun z => decide (z.deg = 3))).length ≤
                 (L.filter (fun z => decide (z.deg = 3 ∧ z.ops = []))).length +
                 (L.filter (fun z => decide (z.deg = 3 ∧ 0 < _m z))).length + _n L := by
               intro L; induction L with
               | nil => intro _; simp [_n]
               | cons a tl ihL =>
                 intro h1op; have ihr := ihL (fun x hx => h1op x (List.mem_cons_of_mem a hx))
                 dsimp only [_n] at ihr
                 simp only [List.filter_cons, _n, List.map_cons, List.sum_cons, decide_eq_true_eq]
                 by_cases h3 : a.deg = 3
                 · by_cases hnil : a.ops = []
                   · have hO0 : ¬ (0 < _m a) := by simp [_m, hnil]
                     simp only [h3, hnil, hO0, and_self, and_false, ↓reduceIte, List.length_cons]; clear * - ihr; omega
                   · by_cases hO : 0 < _m a
                     · simp only [h3, hnil, hO, and_false, and_true, ↓reduceIte, List.length_cons]; clear * - ihr; omega
                     · have hu1_pos : 1 ≤ _D a := by
                         have hsp_a := _c a (h1op a (by simp))
                         dsimp only [_b.u1] at hsp_a
                         have hdF_pos : 1 ≤ a.dF := by
                           cases hops : a.ops with
                           | nil => exact absurd hops hnil
                           | cons p r => simp only [_b.dF, hops, _y]; have := h1op a (by simp) p (by simp [hops]); clear * - this; omega
                         clear * - hsp_a hO hdF_pos; omega
                       simp only [h3, hnil, hO, and_false, ↓reduceIte, List.length_cons]; clear * - ihr hu1_pos; omega
                 · simp only [h3, false_and, ↓reduceIte]; clear * - ihr; omega
             exact h1 cf (fun it hit op hop => (hcfops it hit op hop).1)
           clear * - hsp hub_c3 hsr_c1 hsr_lb hpart hk6_ge4; omega
         have hmem_c3 : (cf.filter (fun z => decide (z.deg = 3 ∧ z.ops = []))) ≠ [] :=
           List.ne_nil_of_length_pos (by clear * - hk3_clean_pos; omega)
         rcases List.exists_mem_of_ne_nil _ hmem_c3 with ⟨z3, hz3_f⟩
         rcases List.mem_filter.mp hz3_f with ⟨hz3_in, hz3_p⟩
         simp only [decide_eq_true_eq] at hz3_p
         rcases List.getElem_of_mem hz3_in with ⟨i3, hi3, rfl⟩
         exact ⟨hl2, ⟨i3, by clear * - hi3 hcfl; omega, hz3_p.1, hz3_p.2⟩, hk6_ge4⟩
                                                                                                                                                                    
     have hstep_choice : ∃ (hc jc : ℕ) (hhcM : hc < M) (hjcM : jc < M), jc ≠ hc ∧
         _m (cf[hc]'(by clear * - hhcM hcfl; omega)) = 0 ∧
         _m (cf[jc]'(by clear * - hjcM hcfl; omega)) = 0 ∧
         (((cf[hc]'(by clear * - hhcM hcfl; omega)).deg = 5 ∧ (cf[jc]'(by clear * - hjcM hcfl; omega)).deg = 3 ∧
             (cf[jc]'(by clear * - hjcM hcfl; omega)).ops = []) ∨
          ((cf[hc]'(by clear * - hhcM hcfl; omega)).deg = 5 ∧ jc = M - 1 ∧
             (cf[jc]'(by clear * - hjcM hcfl; omega)).deg = 2) ∨
          ((cf[hc]'(by clear * - hhcM hcfl; omega)).deg = 6 ∧
             (∀ it ∈ cf, it.deg = 5 → 0 < _m it) ∧
             (∀ i (hi : i < M), (cf[i]'(by clear * - hi hcfl; omega)).deg = 6 → i ≤ hc) ∧
             ((jc = M - 1 ∧ (cf[jc]'(by clear * - hjcM hcfl; omega)).deg = 2) ∨
              ((cf[jc]'(by clear * - hjcM hcfl; omega)).deg = 3 ∧ (cf[jc]'(by clear * - hjcM hcfl; omega)).ops = [] ∧
                (cf[M - 1]'(by clear * - hM4 hcfl; omega)).deg ≠ 2 ∧
                4 ≤ (cf.filter (fun z => decide (z.deg = 6))).length)))) := by
       by_cases hex5 : ∃ i : Fin M, (cf[i.val]'(by clear * - i hcfl; omega)).deg = 5 ∧
           _m (cf[i.val]'(by clear * - i hcfl; omega)) = 0
       · rcases hex5 with ⟨i5, hi5_d, hi5_O⟩
         by_cases hex3 : ∃ j : Fin M, (cf[j.val]'(by clear * - j hcfl; omega)).deg = 3 ∧
             (cf[j.val]'(by clear * - j hcfl; omega)).ops = []
         · rcases hex3 with ⟨j3, hj3_d, hj3_nil⟩
           exact ⟨i5.val, j3.val, i5.isLt, j3.isLt,
             fun he => by
               have h53 : (cf[j3.val]'(by clear * - j3 hcfl; omega)).deg = 5 := by simpa [he] using hi5_d
               clear * - h53 hj3_d; omega,
             hi5_O, by simp [_m, hj3_nil], Or.inl ⟨hi5_d, hj3_d, hj3_nil⟩⟩
         · push Not at hex3
           rcases hk2_or_clean3 with hl2 | ⟨_, ⟨j3, hj3M, hj3d, hj3nil⟩, _⟩
           · exact ⟨i5.val, M - 1, i5.isLt, by clear * - hM4; omega,
               fun he => by
                 have h52 : (cf[M - 1]'(by clear * - hM4 hcfl; omega)).deg = 5 := by simpa [he] using hi5_d
                 clear * - h52 hl2; omega,
               hi5_O, hcfd2O0 _ (List.getElem_mem _) hl2, Or.inr (Or.inl ⟨hi5_d, rfl, hl2⟩)⟩
           · exfalso; exact hex3 ⟨j3, hj3M⟩ hj3d hj3nil
       · push Not at hex5
         have hno5_0 : ∀ it ∈ cf, it.deg = 5 → 0 < _m it := fun it hit h5 => by
           rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
           have hne := hex5 ⟨i, by clear * - hi hcfl; omega⟩ h5; dsimp only at hne; clear * - hne; omega
         have hS6_ne : (Finset.univ.filter (fun i : Fin M => (cf[i.val]'(by clear * - i hcfl; omega)).deg = 6)).Nonempty :=
           ⟨⟨0, by clear * - hM4; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc0_6⟩⟩
         rcases Finset.exists_max_image _ (fun i : Fin M => i.val) hS6_ne with ⟨i6, hi6_mem, hi6_max⟩
         have hi6_d : (cf[i6.val]'(by clear * - i6 hcfl; omega)).deg = 6 := (Finset.mem_filter.mp hi6_mem).2
         have hi6_O : _m (cf[i6.val]'(by clear * - i6 hcfl; omega)) = 0 := hcf6O0 _ (List.getElem_mem _) hi6_d
         have hi6_last : ∀ i (hi : i < M), (cf[i]'(by clear * - hi hcfl; omega)).deg = 6 → i ≤ i6.val := fun i hi h6 =>
           hi6_max ⟨i, hi⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h6⟩)
         rcases hk2_or_clean3 with hl2 | ⟨hnl2, ⟨j3, hj3M, hj3d, hj3nil⟩, hk6_4⟩
         · exact ⟨i6.val, M - 1, i6.isLt, by clear * - hM4; omega,
             fun he => by
               have h62 : (cf[M - 1]'(by clear * - hM4 hcfl; omega)).deg = 6 := by simpa [he] using hi6_d
               clear * - h62 hl2; omega,
             hi6_O, hcfd2O0 _ (List.getElem_mem _) hl2, Or.inr (Or.inr ⟨hi6_d, hno5_0, hi6_last, Or.inl ⟨rfl, hl2⟩⟩)⟩
         · exact ⟨i6.val, j3, i6.isLt, hj3M,
             fun he => by
               have h63 : (cf[j3]'(by clear * - hj3M hcfl; omega)).deg = 6 := by simpa [he] using hi6_d
               clear * - h63 hj3d; omega,
             hi6_O, by simp [_m, hj3nil], Or.inr (Or.inr ⟨hi6_d, hno5_0, hi6_last, Or.inr ⟨hj3d, hj3nil, hnl2, hk6_4⟩⟩)⟩
     rcases hstep_choice with ⟨hc, jc, hhcM, hjcM, hjc_ne, hhc_O0, hjc_O0, hcase⟩
     let bj := bf[M - 1]'(by clear * - hM4 hbfl; omega)
     let cj := cf[jc]'(by clear * - hjcM hcfl; omega)
     let c0 := cf[hc]'(by clear * - hhcM hcfl; omega)
     have hbj_eq : bj.deg = 4 ∧ bj.ops = [] := hbfeq4 bj (List.getElem_mem _)
     have hbj_u1 : bj.u1 = 0 := by simp [_b.u1, _D, hbj_eq.2]
     have hcj_op1 : ∀ op ∈ cj.ops, _j op = 1 := fun op hop => by
       have h1 := (hcfops cj (List.getElem_mem _) op hop).1
       have hno2 : ¬ 2 ≤ _j op := fun h2 => by
         have hmem : _j op ∈ (cj.ops.filter (fun q => decide (2 ≤ _j q))).map _j :=
           List.mem_map_of_mem (List.mem_filter.mpr ⟨hop, decide_eq_true h2⟩)
         have hle := List.le_sum_of_mem hmem
         dsimp only [_m] at hjc_O0; dsimp only [cj] at hle; clear * - hle h2 hjc_O0; omega
       clear * - h1 hno2; omega
     have hcj_lt : cj.deg < bj.deg := by
       rw [hbj_eq.1]; dsimp only [cj]
       rcases hcase with ⟨_, h3, _⟩ | ⟨_, _, h2⟩ | ⟨_, _, _, ⟨_, h2⟩ | ⟨h3, _⟩⟩ <;> omega
     have hdiff_le : bj.deg - cj.deg + 3 ≤ c0.deg := by
       rw [hbj_eq.1]; dsimp only [cj, c0]
       rcases hcase with ⟨h5, h3, _⟩ | ⟨h5, _, h2⟩ | ⟨h6, _, _, ⟨_, h2⟩ | ⟨h3, _⟩⟩ <;> omega
     have hsr_ge_b : bj.deg - 2 ≤ sr := by rw [hbj_eq.1]; exact hsr_ge2
     rcases _ar bf cf hM4 hbfl hcfl hbfall hcfall
         (by clear * - hM4; omega) hhcM hjcM hjc_ne
         ⟨0, by clear * - hM4; omega, by clear * - hM4; omega,
           by have := hb4_only _ (List.getElem_mem (l := bf) (n := 0) (by clear * - hM4 hbfl; omega)); clear * - this; omega⟩
         (Or.inl (by change 3 ≤ c0.deg - (bj.deg - cj.deg); clear * - hcj_lt hdiff_le; omega))
         hcj_lt (by change bj.deg - cj.deg ≤ c0.deg - 2; clear * - hcj_lt hdiff_le; omega)
         hsr_ge_b hs1 hs2 hsrc hsrb with
       ⟨bn, cn, hbnl, hcnl, hbnlex, hbnall, _, hcnlex, hcnall, _, hc0'_in, hbneq, hcneq,
        hs1n, hs2n, hwmn, hcmn, hdsn, hdf_n, hsrcn, hsrbn⟩
     let op := S5Op.pairC bj.deg cj.deg bj.ops cj.ops
     let c0' : _b := ⟨c0.deg - (bj.deg - cj.deg), op :: c0.ops⟩
     let Dm1 := max Dm (2 + bj.u1 + cj.u1)
     have hDm1_pos : 1 ≤ Dm1 := by dsimp only [Dm1]; clear * - hDm1; omega
     have hbn_eq4 : ∀ it ∈ bn, it.deg = 4 ∧ it.ops = [] := fun it hit => by
       have hm : it ∈ (bj ::ₘ (bn : Multiset _b)) := by simp [hit]
       rw [hbneq] at hm; exact hbfeq4 it (Multiset.mem_coe.mp hm)
     have hbd2_vac : ∀ z ∈ bf, z.deg = 2 → z.dF = 0 ∨ ∃ w ∈ bf.erase z, z.dF ≤ w.dF + 1 := fun z hz h2 => by
       exfalso; have := (hbfeq4 z hz).1; clear * - this h2; omega
     have hrep_b : ∃ w ∈ bn, 3 ≤ w.deg ∧ bj.dF ≤ w.dF := by
       refine ⟨bn[0]'(by clear * - hM4 hbnl; omega), List.getElem_mem _, ?_, ?_⟩
       · have := (hbn_eq4 _ (List.getElem_mem (l := bn) (n := 0) (by clear * - hM4 hbnl; omega))).1; clear * - this; omega
       · simp [_b.dF, hbj_eq.2, _y]
     have hubb_vac : 3 + sr + _a bf ≤ M + b₁ := by
       have h0 : _a bf = 0 := by
         dsimp only [_a]; apply List.sum_eq_zero; intro x hx
         rcases List.mem_map.mp hx with ⟨a, ha, rfl⟩; simp [_b.dF, (hbfeq4 a ha).2, _y]
       rw [h0]; clear * - hsrb; omega
     have hDm3_in : 3 ≤ Dm → ∃ y ∈ cf, Dm ≤ _m y := fun h3 => by
       rcases hDm_inv with h2 | ⟨_, _, hex⟩
       · exfalso; clear * - h2 h3; omega
       · exact hex
     rcases _as bf cf bn cn hM4 hbfl hcfl hbnl hcnl hbflex hcflex hbnlex hcnlex
         (by clear * - hM4; omega) hhcM hjcM (by change 3 ≤ bj.deg; rw [hbj_eq.1]; omega) hsr_ge_b hDm1 hbf_op1 hcfops hcj_op1
         hbd2_vac hrep_b hubb_vac hDm3_in hbneq hcneq hc0'_in with
       ⟨_, hcn_sub, _, hc0'_O_raw, hc0'_u1, _, hcnops, _, _, _, _, hDm1_ex⟩
     change ∀ it ∈ cn, it = c0' ∨ it ∈ cf at hcn_sub
     change _m c0' = 2 + bj.u1 + cj.u1 + _m c0 at hc0'_O_raw
     change c0'.u1 = c0.u1 at hc0'_u1
     change ∀ it ∈ cn, ∀ q ∈ it.ops, 1 ≤ _j q ∧ _j q ≤ Dm1 at hcnops
     change 3 ≤ Dm1 → ∃ y ∈ cn, Dm1 ≤ _m y at hDm1_ex
     change c0' ∈ cn at hc0'_in
     change (bj ::ₘ (bn : Multiset _b)) = (bf : Multiset _b) at hbneq
     change (cj ::ₘ c0 ::ₘ (cn : Multiset _b)) = (c0' ::ₘ (cf : Multiset _b)) at hcneq
     change (bn.map _b.deg).sum = (2 * (M - 1) + 1) + (sr - (bj.deg - 2)) + c₁ at hs1n
     change (sr - (bj.deg - 2)) + _g bn + _g cn = sr + _g bf + _g cf at hdsn
     change (sr - (bj.deg - 2)) + 3 ≤ (M - 1) + c₁ at hsrcn
     change (sr - (bj.deg - 2)) + 3 ≤ (M - 1) + b₁ at hsrbn
     have hc0'_O_eq : _m c0' = 2 + cj.u1 := by
       dsimp only [c0', op]; rw [hc0'_O_raw, hbj_u1, hhc_O0]; omega
     have hc0'_ge3 : 3 ≤ c0'.deg := by dsimp only [c0']; clear * - hdiff_le; omega
     have hcn_rng : ∀ it ∈ cn, 2 ≤ it.deg ∧ it.deg ≤ 6 := fun it hit => by
       rcases hcn_sub it hit with rfl | hm
       · refine ⟨by clear * - hc0'_ge3; omega, ?_⟩
         have := (hcfrng c0 (List.getElem_mem _)).2; dsimp only [c0']; clear * - this; omega
       · exact hcfrng it hm
     have hcn_Ole : ∀ it ∈ cn, _m it ≤ Dm1 := fun it hit => by
       rcases hcn_sub it hit with rfl | hm
       · rw [hc0'_O_eq]; dsimp only [Dm1]; clear * - hbj_u1; omega
       · have := hcfOle it hm; dsimp only [Dm1]; clear * - this; omega
     have hcn_Odeg : ∀ it ∈ cn, 0 < _m it → (3 ≤ it.deg ∧ it.deg ≤ 4) ∨ (it.deg = 5 ∧ _m it = 2 ∧ it.u1 ≤ u0_init) := fun it hit hOp => by
       rcases hcn_sub it hit with rfl | hm
       · rcases hcase with ⟨h5, h3, _⟩ | ⟨h5, _, h2⟩ | ⟨h6, _, hi6_last, ⟨_, h2⟩ | ⟨h3, hnil, _, hk6_4⟩⟩
         · left; dsimp only [c0', c0, cj]; rw [hbj_eq.1, h5, h3]; omega
         · left; dsimp only [c0', c0, cj]; rw [hbj_eq.1, h5, h2]; omega
         · left; dsimp only [c0', c0, cj]; rw [hbj_eq.1, h6, h2]; omega
         · right
           have hcj_u1_0 : cj.u1 = 0 := by simp [_b.u1, _D, cj, hnil]
           have h5_eq : c0'.deg = 5 := by dsimp only [c0', c0, cj]; rw [hbj_eq.1, h6, h3]
           have hc0_le0 : c0.u1 ≤ (cf[0]'(by clear * - hM4 hcfl; omega)).u1 := by
             by_cases hhc0 : hc = 0
             · subst hhc0; exact le_rfl
             · have hrel := List.pairwise_iff_getElem.mp hcflex 0 hc (by clear * - hM4 hcfl; omega) (by clear * - hhcM hcfl; omega) (by clear * - hhc0; omega)
               have hO0_0 := hcf6O0 _ (List.getElem_mem (l := cf) (n := 0) (by clear * - hM4 hcfl; omega)) hc0_6
               have hsp0 := _c (cf[0]'(by clear * - hM4 hcfl; omega)) (fun q hq => (hcfops _ (List.getElem_mem _) q hq).1)
               have hsph := _c c0 (fun q hq => (hcfops _ (List.getElem_mem _) q hq).1)
               dsimp only [_o] at hrel; dsimp only [c0] at hsph ⊢; clear * - hrel hc0_6 h6 hO0_0 hhc_O0 hsp0 hsph; omega
           exact ⟨h5_eq, by rw [hc0'_O_eq, hcj_u1_0], by rw [hc0'_u1]; exact le_trans hc0_le0 (le_of_eq hu0_c0)⟩
       · exact hcfOdeg it hm hOp
     have hcn_6O0 : ∀ it ∈ cn, it.deg = 6 → _m it = 0 := fun it hit h6 => by
       rcases hcn_sub it hit with rfl | hm
       · exfalso; dsimp only [c0', c0, cj] at h6; rw [hbj_eq.1] at h6
         rcases hcase with ⟨h5, h3, _⟩ | ⟨h5, _, h2⟩ | ⟨h6', _, _, ⟨_, h2⟩ | ⟨h3, _⟩⟩ <;> omega
       · exact hcf6O0 it hm h6
     have hcn_no5O_k2 : (cn.filter (fun z => decide (z.deg = 2))).length > 0 → ∀ it ∈ cn, it.deg = 5 → _m it = 0 := fun hk2p it hit h5 => by
       rcases hcn_sub it hit with rfl | hm
       · exfalso
         rcases hcase with ⟨h5', h3, _⟩ | ⟨h5', _, h2⟩ | ⟨h6', _, _, ⟨_, h2⟩ | ⟨_, _, hnl2, _⟩⟩
         · dsimp only [c0', c0, cj] at h5; rw [hbj_eq.1, h5', h3] at h5; omega
         · dsimp only [c0', c0, cj] at h5; rw [hbj_eq.1, h5', h2] at h5; omega
         · dsimp only [c0', c0, cj] at h5; rw [hbj_eq.1, h6', h2] at h5; omega
         · have hk2_cf0 : (cf.filter (fun z => decide (z.deg = 2))).length = 0 := by
             rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
             intro z hz; simp only [decide_eq_true_eq]; intro hz2
             rcases List.getElem_of_mem hz with ⟨i, hi, rfl⟩
             have hle2 : (cf[M - 1]'(by clear * - hM4 hcfl; omega)).deg ≤ 2 := by
               by_cases he : i = M - 1; subst he; clear * - hz2; omega
               have := _l hcpw (i := i) (j := M - 1) (by clear * - hi he hcfl; omega) (by clear * - hM4 hcfl; omega)
               clear * - this hz2; omega
             have hge2 := (hcfrng _ (List.getElem_mem (l := cf) (n := M - 1) (by clear * - hM4 hcfl; omega))).1
             exact hnl2 (by clear * - hle2 hge2; omega)
           have h1 := congrArg (fun m : Multiset _b => (m.filter (fun z => z.deg = 2)).card) hcneq
           have hc0'_n2 : ¬ (c0'.deg = 2) := by clear * - h5; omega
           simp only [Multiset.filter_cons, Multiset.filter_coe, Multiset.coe_card,
             hc0'_n2, ↓reduceIte, hk2_cf0, Multiset.card_add, Multiset.card_zero] at h1
           split_ifs at h1 <;> (simp only [Multiset.card_singleton, Multiset.card_zero] at h1; clear * - h1 hk2p; omega)
       · have hk2_cfp : (cf.filter (fun z => decide (z.deg = 2))).length > 0 := by
           have h1 := congrArg (fun m : Multiset _b => (m.filter (fun z => z.deg = 2)).card) hcneq
           have hc0'_n2 : ¬ (c0'.deg = 2) := by clear * - hc0'_ge3; omega
           simp only [Multiset.filter_cons, Multiset.filter_coe, Multiset.coe_card,
             hc0'_n2, ↓reduceIte, Multiset.card_add, Multiset.card_zero] at h1
           split_ifs at h1 <;> (simp only [Multiset.card_singleton, Multiset.card_zero] at h1; clear * - h1 hk2p; omega)
         exact hno5O_k2 hk2_cfp it hm h5
     have hcn_d2u : ∀ z ∈ cn, z.deg = 2 → z.u1 ≤ u0_init + 1 := fun z hz h2 => by
       rcases hcn_sub z hz with rfl | hm
       · exfalso; clear * - hc0'_ge3 h2; omega
       · exact hcfd2u z hm h2
     have hcn_d2O0 : ∀ z ∈ cn, z.deg = 2 → _m z = 0 := fun z hz h2 => by
       rcases hcn_sub z hz with rfl | hm
       · exfalso; clear * - hc0'_ge3 h2; omega
       · exact hcfd2O0 z hm h2
     have hcn_Dm_le_d2 : ∀ z ∈ cn, z.deg = 2 → Dm1 ≤ 2 + z.u1 := fun z hz h2 => by
       rcases hcn_sub z hz with rfl | hm
       · exfalso; clear * - hc0'_ge3 h2; omega
       · have hprev := hDm_le_d2 z hm h2
         have hstep_le : cj.u1 ≤ z.u1 := by
           rcases hcase with ⟨_, _, hnil⟩ | ⟨_, hjeq, h2j⟩ | ⟨_, _, _, ⟨hjeq, h2j⟩ | ⟨_, hnil, _, _⟩⟩
           · simp [_b.u1, _D, cj, hnil]
           · rcases List.getElem_of_mem hm with ⟨iz, hiz, rfl⟩
             by_cases he : iz = M - 1
             · dsimp only [cj]; simp [hjeq, he]
             · have hrel := List.pairwise_iff_getElem.mp hcflex iz (M - 1) hiz (by clear * - hM4 hcfl; omega) (by clear * - hiz he hcfl; omega)
               have hOz := hcfd2O0 _ (List.getElem_mem _) h2
               have hspz := _c (cf[iz]'hiz) (fun q hq => (hcfops _ (List.getElem_mem _) q hq).1)
               have hspj := _c cj (fun q hq => (hcfops _ (List.getElem_mem _) q hq).1)
               dsimp only [_o, cj] at hrel hspj h2j hjc_O0 ⊢; simp only [hjeq] at hspj h2j hjc_O0 ⊢
               clear * - hrel h2 h2j hOz hjc_O0 hspz hspj; omega
           · rcases List.getElem_of_mem hm with ⟨iz, hiz, rfl⟩
             by_cases he : iz = M - 1
             · dsimp only [cj]; simp [hjeq, he]
             · have hrel := List.pairwise_iff_getElem.mp hcflex iz (M - 1) hiz (by clear * - hM4 hcfl; omega) (by clear * - hiz he hcfl; omega)
               have hOz := hcfd2O0 _ (List.getElem_mem _) h2
               have hspz := _c (cf[iz]'hiz) (fun q hq => (hcfops _ (List.getElem_mem _) q hq).1)
               have hspj := _c cj (fun q hq => (hcfops _ (List.getElem_mem _) q hq).1)
               dsimp only [_o, cj] at hrel hspj h2j hjc_O0 ⊢; simp only [hjeq] at hspj h2j hjc_O0 ⊢
               clear * - hrel h2 h2j hOz hjc_O0 hspz hspj; omega
           · simp [_b.u1, _D, cj, hnil]
         dsimp only [Dm1]; clear * - hprev hstep_le hbj_u1; omega
     have hc0_in_cn_if_ne : hc ≠ 0 → cf[0]'(by clear * - hM4 hcfl; omega) ∈ cn := fun hhc_ne0 => by
       have hm : (cf[0]'(by clear * - hM4 hcfl; omega)) ∈ (cf : Multiset _b) := Multiset.mem_coe.mpr (List.getElem_mem _)
       have hne_cj : cf[0]'(by clear * - hM4 hcfl; omega) ≠ cj := fun he => by
         have h1 := congrArg _b.deg he; rw [hc0_6] at h1
         have := hcj_lt; rw [hbj_eq.1] at this; clear * - h1 this; omega
       by_cases heq_c0 : cf[0]'(by clear * - hM4 hcfl; omega) = c0
       · have hcnt2 : 2 ≤ (cf : Multiset _b).count c0 := by
           rw [Multiset.coe_count, List.count_eq_length_filter]
           have hsub : ({⟨0, by clear * - hM4; omega⟩, ⟨hc, hhcM⟩} : Finset (Fin M)) ⊆
               Finset.univ.filter (fun i : Fin M => cf[i.val]'(by clear * - i hcfl; omega) = c0) := by
             intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
             simp only [Finset.mem_filter, Finset.mem_univ, true_and]
             rcases hx with rfl | rfl; exact heq_c0; rfl
           have hcard := Finset.card_le_card hsub
           rw [Finset.card_pair (by intro h; have := congrArg Fin.val h; simp at this; exact hhc_ne0 this.symm)] at hcard
           have hlen : (cf.filter (· == c0)).length = (Finset.univ.filter (fun i : Fin M => cf[i.val]'(by clear * - i hcfl; omega) = c0)).card := by
             have hof : cf = List.ofFn (fun i : Fin M => cf[i.val]'(by clear * - i hcfl; omega)) := by
               apply List.ext_getElem (by simp [hcfl]); intro i hi _; simp
             conv_lhs => rw [hof]
             rw [List.ofFn_eq_map, List.filter_map, List.length_map, ← List.toFinset_card_of_nodup ((List.nodup_finRange M).filter _)]
             congr 1; ext i; simp [Function.comp]
           clear * - hcard hlen; omega
         have hne_c0_cj : c0 ≠ cj := by rw [heq_c0] at hne_cj; exact hne_cj
         have h1 := congrArg (Multiset.count c0) hcneq
         rw [Multiset.count_cons_of_ne hne_c0_cj, Multiset.count_cons_self,
           Multiset.count_cons_of_ne (by intro he; have := congrArg _b.deg he; dsimp only [c0'] at this; clear * - this hcj_lt hdiff_le hbj_eq; omega)] at h1
         rw [heq_c0]; exact Multiset.mem_coe.mp (Multiset.count_pos.mp (by clear * - h1 hcnt2; omega))
       · have h1 := congrArg (Multiset.count (cf[0]'(by clear * - hM4 hcfl; omega))) hcneq
         rw [Multiset.count_cons_of_ne hne_cj, Multiset.count_cons_of_ne heq_c0] at h1
         have hpos : 1 ≤ (cf : Multiset _b).count (cf[0]'(by clear * - hM4 hcfl; omega)) := Multiset.count_pos.mpr hm
         have hpos' : 1 ≤ (cn : Multiset _b).count (cf[0]'(by clear * - hM4 hcfl; omega)) := by
           by_cases he' : cf[0]'(by clear * - hM4 hcfl; omega) = c0'
           · rw [he']; exact Multiset.count_pos.mpr (Multiset.mem_coe.mpr hc0'_in)
           · rw [Multiset.count_cons_of_ne he'] at h1; clear * - h1 hpos; omega
         exact Multiset.mem_coe.mp (Multiset.count_pos.mp hpos')
     have hcn_w_u0 : ∃ w ∈ cn, 3 ≤ w.deg ∧ u0_init ≤ w.u1 := by
       by_cases hhc0 : hc = 0
       · refine ⟨c0', hc0'_in, hc0'_ge3, ?_⟩
         rw [hc0'_u1]; dsimp only [c0]; simp only [hhc0]; exact le_of_eq (hc6u0 hc0_6).symm
       · exact ⟨cf[0]'(by clear * - hM4 hcfl; omega), hc0_in_cn_if_ne hhc0, by clear * - hc0_6; omega, le_of_eq (hc6u0 hc0_6).symm⟩
     have hcn_0_64 : (cn[0]'(by clear * - hM4 hcnl; omega)).deg = 6 ∨ (cn[0]'(by clear * - hM4 hcnl; omega)).deg = 4 := by
       by_cases hhc0 : hc = 0
       · right
         rcases hcase with ⟨h5, _, _⟩ | ⟨h5, _, _⟩ | ⟨h6, hno5_0, hi6_last, ⟨_, h2⟩ | ⟨_, _, _, hk6_4⟩⟩
         · exfalso; simp only [hhc0] at h5; clear * - h5 hc0_6; omega
         · exfalso; simp only [hhc0] at h5; clear * - h5 hc0_6; omega
         · have hno6_gt0 : ∀ i (hi : i < M), (cf[i]'(by clear * - hi hcfl; omega)).deg = 6 → i = 0 := fun i hi h6i => by
             have := hi6_last i hi h6i; clear * - this hhc0; omega
           have hno5_all : ∀ it ∈ cf, it.deg ≠ 5 := fun it hit h5 => by
             have hO := hno5_0 it hit h5
             have hk2p : (cf.filter (fun z => decide (z.deg = 2))).length > 0 :=
               List.length_pos_of_mem (List.mem_filter.mpr ⟨List.getElem_mem (l := cf) (n := jc) (by clear * - hjcM hcfl; omega), by simp [h2]⟩)
             have h0 := hno5O_k2 hk2p it hit h5; clear * - hO h0; omega
           have hcn_le4 : ∀ it ∈ cn, it.deg ≤ 4 := fun it hit => by
             rcases hcn_sub it hit with rfl | hm
             · dsimp only [c0', c0, cj]; rw [hbj_eq.1, h6, h2]
             · by_contra hgt4
               have h56 : it.deg = 5 ∨ it.deg = 6 := by have := (hcfrng it hm).2; clear * - this hgt4; omega
               rcases h56 with h5 | h6i
               · exact hno5_all it hm h5
               · have heq0 : it = c0 := by
                   rcases List.getElem_of_mem hm with ⟨i, hi, rfl⟩
                   have hi0 := hno6_gt0 i (by clear * - hi hcfl; omega) h6i
                   dsimp only [c0]; simp [hhc0, hi0]
                 have hcnt1 : (cf : Multiset _b).count c0 = 1 := by
                   rw [Multiset.coe_count, List.count_eq_length_filter]
                   have hlen : (cf.filter (· == c0)).length = (Finset.univ.filter (fun i : Fin M => cf[i.val]'(by clear * - i hcfl; omega) = c0)).card := by
                     have hof : cf = List.ofFn (fun i : Fin M => cf[i.val]'(by clear * - i hcfl; omega)) := by
                       apply List.ext_getElem (by simp [hcfl]); intro i hi _; simp
                     conv_lhs => rw [hof]
                     rw [List.ofFn_eq_map, List.filter_map, List.length_map, ← List.toFinset_card_of_nodup ((List.nodup_finRange M).filter _)]
                     congr 1; ext i; simp [Function.comp]
                   rw [hlen]
                   have hsub : Finset.univ.filter (fun i : Fin M => cf[i.val]'(by clear * - i hcfl; omega) = c0) = {⟨0, by clear * - hM4; omega⟩} := by
                     ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
                     constructor
                     · intro he; exact Fin.ext (hno6_gt0 i.val i.isLt (by rw [he]; exact h6))
                     · rintro rfl; dsimp only [c0]; simp [hhc0]
                   rw [hsub, Finset.card_singleton]
                 have h1 := congrArg (Multiset.count c0) hcneq
                 rw [Multiset.count_cons_of_ne (by intro he; have := congrArg _b.deg he; dsimp only [c0, cj] at this; clear * - this h2 h6; omega),
                   Multiset.count_cons_self, Multiset.count_cons_of_ne (by intro he; have := congrArg _b.deg he; dsimp only [c0', c0, cj] at this; rw [hbj_eq.1, h6, h2] at this; omega),
                   hcnt1] at h1
                 have hpos : 1 ≤ (cn : Multiset _b).count c0 := Multiset.count_pos.mpr (Multiset.mem_coe.mpr (by rw [← heq0]; exact hit))
                 clear * - h1 hpos; omega
           have hcn0_le4 := hcn_le4 _ (List.getElem_mem (l := cn) (n := 0) (by clear * - hM4 hcnl; omega))
           have hcn0_ge4 : 4 ≤ (cn[0]'(by clear * - hM4 hcnl; omega)).deg := by
             rcases List.getElem_of_mem hc0'_in with ⟨i, hi, hi_eq⟩
             have hc0'_4 : c0'.deg = 4 := by dsimp only [c0', c0, cj]; rw [hbj_eq.1, h6, h2]
             cases i with
             | zero => rw [hi_eq, hc0'_4]
             | succ j =>
               have hrel := List.pairwise_iff_getElem.mp hcnlex 0 (j + 1) (by clear * - hM4 hcnl; omega) hi (by omega)
               dsimp only [_o] at hrel; rw [hi_eq, hc0'_4] at hrel; clear * - hrel; omega
           clear * - hcn0_le4 hcn0_ge4; omega
         · exfalso
           have htake := _X (D := 6) hcpw (fun x hx => (hcfrng x hx).2)
           have h1_6 : (cf[1]'(by clear * - hM4 hcfl; omega)).deg = 6 := by
             have hm : cf[1]'(by clear * - hM4 hcfl; omega) ∈ cf.take (cf.filter (fun z => decide (z.deg = 6))).length :=
               List.mem_iff_getElem.mpr ⟨1, by simp [List.length_take]; exact ⟨by clear * - hk6_4; omega, by clear * - hM4 hcfl; omega⟩, by simp⟩
             rw [← htake] at hm; simpa using (List.mem_filter.mp hm).2
           have := hi6_last 1 (by clear * - hM4; omega) h1_6; clear * - this hhc0; omega
       · left
         have hle6 := (hcn_rng _ (List.getElem_mem (l := cn) (n := 0) (by clear * - hM4 hcnl; omega))).2
         rcases List.getElem_of_mem (hc0_in_cn_if_ne hhc0) with ⟨i, hi, hi_eq⟩
         have hge6 : 6 ≤ (cn[0]'(by clear * - hM4 hcnl; omega)).deg := by
           cases i with
           | zero => rw [hi_eq, hc0_6]
           | succ j =>
             have hrel := List.pairwise_iff_getElem.mp hcnlex 0 (j + 1) (by clear * - hM4 hcnl; omega) hi (by omega)
             dsimp only [_o] at hrel; rw [hi_eq, hc0_6] at hrel; clear * - hrel; omega
         clear * - hle6 hge6; omega
     have hcn_c6u0 : (cn[0]'(by clear * - hM4 hcnl; omega)).deg = 6 → (cn[0]'(by clear * - hM4 hcnl; omega)).u1 = u0_init := fun hcn0_6 => by
       have hcn0_cf : cn[0]'(by clear * - hM4 hcnl; omega) ∈ cf := by
         rcases hcn_sub _ (List.getElem_mem (l := cn) (n := 0) (by clear * - hM4 hcnl; omega)) with h | hm
         · exfalso; have := congrArg _b.deg h; rw [hcn0_6] at this; dsimp only [c0', c0, cj] at this; rw [hbj_eq.1] at this
           rcases hcase with ⟨h5, h3, _⟩ | ⟨h5, _, h2⟩ | ⟨h6, _, _, ⟨_, h2⟩ | ⟨h3, _⟩⟩ <;> omega
         · exact hm
       have hle_u0 : (cn[0]'(by clear * - hM4 hcnl; omega)).u1 ≤ u0_init := by
         rcases List.getElem_of_mem hcn0_cf with ⟨i, hi, hi_eq⟩
         have hO0_i := hcf6O0 _ (List.getElem_mem (l := cf) (n := i) hi) (by rw [hi_eq]; exact hcn0_6)
         have hO0_0 := hcf6O0 _ (List.getElem_mem (l := cf) (n := 0) (by clear * - hM4 hcfl; omega)) hc0_6
         have hsp_i := _c (cf[i]'hi) (fun q hq => (hcfops _ (List.getElem_mem _) q hq).1)
         have hsp_0 := _c (cf[0]'(by clear * - hM4 hcfl; omega)) (fun q hq => (hcfops _ (List.getElem_mem _) q hq).1)
         have hle : (cn[0]'(by clear * - hM4 hcnl; omega)).dF ≤ (cf[0]'(by clear * - hM4 hcfl; omega)).dF := by
           cases i with
           | zero => rw [← hi_eq]
           | succ j =>
             have hrel := List.pairwise_iff_getElem.mp hcflex 0 (j + 1) (by clear * - hM4 hcfl; omega) hi (by omega)
             dsimp only [_o] at hrel; rw [hi_eq] at hrel; clear * - hrel hc0_6 hcn0_6; omega
         rw [hi_eq] at hO0_i hsp_i; have h0eq := hc6u0 hc0_6; clear * - hle hO0_i hO0_0 hsp_i hsp_0 h0eq; omega
       have hge_u0 : u0_init ≤ (cn[0]'(by clear * - hM4 hcnl; omega)).u1 := by
         have hhc_ne0 : hc ≠ 0 := fun hhc0 => by
           rcases hcase with ⟨h5, _, _⟩ | ⟨h5, _, _⟩ | ⟨h6, hno5_0, hi6_last, ⟨_, h2⟩ | ⟨_, _, _, hk6_4⟩⟩
           · simp only [hhc0] at h5; clear * - h5 hc0_6; omega
           · simp only [hhc0] at h5; clear * - h5 hc0_6; omega
           · have hno6_gt0 : ∀ i (hi : i < M), (cf[i]'(by clear * - hi hcfl; omega)).deg = 6 → i = 0 := fun i hi h6i => by
               have := hi6_last i hi h6i; clear * - this hhc0; omega
             have hcn0_eq0 : cn[0]'(by clear * - hM4 hcnl; omega) = c0 := by
               rcases List.getElem_of_mem hcn0_cf with ⟨i, hi, hi_eq⟩
               have hi0 := hno6_gt0 i (by clear * - hi hcfl; omega) (by rw [hi_eq]; exact hcn0_6)
               rw [← hi_eq]; dsimp only [c0]; simp [hhc0, hi0]
             have hcnt1 : (cf : Multiset _b).count c0 = 1 := by
               rw [Multiset.coe_count, List.count_eq_length_filter]
               have hlen : (cf.filter (· == c0)).length = (Finset.univ.filter (fun i : Fin M => cf[i.val]'(by clear * - i hcfl; omega) = c0)).card := by
                 have hof : cf = List.ofFn (fun i : Fin M => cf[i.val]'(by clear * - i hcfl; omega)) := by
                   apply List.ext_getElem (by simp [hcfl]); intro i hi _; simp
                 conv_lhs => rw [hof]
                 rw [List.ofFn_eq_map, List.filter_map, List.length_map, ← List.toFinset_card_of_nodup ((List.nodup_finRange M).filter _)]
                 congr 1; ext i; simp [Function.comp]
               rw [hlen]
               have hsub : Finset.univ.filter (fun i : Fin M => cf[i.val]'(by clear * - i hcfl; omega) = c0) = {⟨0, by clear * - hM4; omega⟩} := by
                 ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
                 constructor
                 · intro he; exact Fin.ext (hno6_gt0 i.val i.isLt (by rw [he]; exact h6))
                 · rintro rfl; dsimp only [c0]; simp [hhc0]
               rw [hsub, Finset.card_singleton]
             have h1 := congrArg (Multiset.count c0) hcneq
             rw [Multiset.count_cons_of_ne (by intro he; have := congrArg _b.deg he; dsimp only [c0, cj] at this; clear * - this h2 h6; omega),
               Multiset.count_cons_self, Multiset.count_cons_of_ne (by intro he; have := congrArg _b.deg he; dsimp only [c0', c0, cj] at this; rw [hbj_eq.1, h6, h2] at this; omega),
               hcnt1] at h1
             have hpos : 1 ≤ (cn : Multiset _b).count c0 := Multiset.count_pos.mpr (Multiset.mem_coe.mpr (by rw [← hcn0_eq0]; exact List.getElem_mem _))
             clear * - h1 hpos; omega
           · have htake := _X (D := 6) hcpw (fun x hx => (hcfrng x hx).2)
             have h1_6 : (cf[1]'(by clear * - hM4 hcfl; omega)).deg = 6 := by
               have hm : cf[1]'(by clear * - hM4 hcfl; omega) ∈ cf.take (cf.filter (fun z => decide (z.deg = 6))).length :=
                 List.mem_iff_getElem.mpr ⟨1, by simp [List.length_take]; exact ⟨by clear * - hk6_4; omega, by clear * - hM4 hcfl; omega⟩, by simp⟩
               rw [← htake] at hm; simpa using (List.mem_filter.mp hm).2
             have := hi6_last 1 (by clear * - hM4; omega) h1_6; clear * - this hhc0; omega
         rcases List.getElem_of_mem (hc0_in_cn_if_ne hhc_ne0) with ⟨i, hi, hi_eq⟩
         have hO0_0 := hcn_6O0 _ (List.getElem_mem (l := cn) (n := 0) (by clear * - hM4 hcnl; omega)) hcn0_6
         have hO0_i := hcf6O0 _ (List.getElem_mem (l := cf) (n := 0) (by clear * - hM4 hcfl; omega)) hc0_6
         have hsp_0 := _c (cn[0]'(by clear * - hM4 hcnl; omega)) (fun q hq => (hcnops _ (List.getElem_mem _) q hq).1)
         have hsp_i := _c (cf[0]'(by clear * - hM4 hcfl; omega)) (fun q hq => (hcfops _ (List.getElem_mem _) q hq).1)
         have hge : (cf[0]'(by clear * - hM4 hcfl; omega)).dF ≤ (cn[0]'(by clear * - hM4 hcnl; omega)).dF := by
           cases i with
           | zero => rw [hi_eq]
           | succ j =>
             have hrel := List.pairwise_iff_getElem.mp hcnlex 0 (j + 1) (by clear * - hM4 hcnl; omega) hi (by omega)
             dsimp only [_o] at hrel; rw [hi_eq] at hrel; clear * - hrel hc0_6 hcn0_6; omega
         have h0eq := hc6u0 hc0_6; clear * - hge hO0_0 hO0_i hsp_0 hsp_i h0eq; omega
       clear * - hle_u0 hge_u0; omega
     have hcn_c4inv : (cn[0]'(by clear * - hM4 hcnl; omega)).deg = 4 →
         Dm1 ≤ (cn[0]'(by clear * - hM4 hcnl; omega)).dF ∧ u0_init ≤ (cn[0]'(by clear * - hM4 hcnl; omega)).u1 := fun hcn0_4 => by
       have hhc0 : hc = 0 := by
         by_contra hne0
         rcases List.getElem_of_mem (hc0_in_cn_if_ne hne0) with ⟨i, hi, hi_eq⟩
         have hge6 : 6 ≤ (cn[0]'(by clear * - hM4 hcnl; omega)).deg := by
           cases i with
           | zero => rw [hi_eq, hc0_6]
           | succ j =>
             have hrel := List.pairwise_iff_getElem.mp hcnlex 0 (j + 1) (by clear * - hM4 hcnl; omega) hi (by omega)
             dsimp only [_o] at hrel; rw [hi_eq, hc0_6] at hrel; clear * - hrel; omega
         clear * - hge6 hcn0_4; omega
       have hc0'_4_and_d2 : c0'.deg = 4 ∧ cj.deg = 2 := by
         rcases hcase with ⟨h5, _, _⟩ | ⟨h5, _, _⟩ | ⟨h6, _, hi6_last, ⟨_, h2⟩ | ⟨_, _, _, hk6_4⟩⟩
         · exfalso; simp only [hhc0] at h5; clear * - h5 hc0_6; omega
         · exfalso; simp only [hhc0] at h5; clear * - h5 hc0_6; omega
         · exact ⟨by dsimp only [c0', c0, cj]; rw [hbj_eq.1, h6, h2], h2⟩
         · exfalso; have htake := _X (D := 6) hcpw (fun x hx => (hcfrng x hx).2)
           have h1_6 : (cf[1]'(by clear * - hM4 hcfl; omega)).deg = 6 := by
             have hm : cf[1]'(by clear * - hM4 hcfl; omega) ∈ cf.take (cf.filter (fun z => decide (z.deg = 6))).length :=
               List.mem_iff_getElem.mpr ⟨1, by simp [List.length_take]; exact ⟨by clear * - hk6_4; omega, by clear * - hM4 hcfl; omega⟩, by simp⟩
             rw [← htake] at hm; simpa using (List.mem_filter.mp hm).2
           have := hi6_last 1 (by clear * - hM4; omega) h1_6; clear * - this hhc0; omega
       have hc0'_u1_eq : c0'.u1 = u0_init := by rw [hc0'_u1]; dsimp only [c0]; simp only [hhc0]; exact hc6u0 hc0_6
       have hcn0_ge_c0' : c0'.dF ≤ (cn[0]'(by clear * - hM4 hcnl; omega)).dF := by
         rcases List.getElem_of_mem hc0'_in with ⟨i, hi, hi_eq⟩
         cases i with
         | zero => rw [hi_eq]
         | succ j =>
           have hrel := List.pairwise_iff_getElem.mp hcnlex 0 (j + 1) (by clear * - hM4 hcnl; omega) hi (by omega)
           dsimp only [_o] at hrel; rw [hi_eq] at hrel; clear * - hrel hcn0_4 hc0'_4_and_d2; omega
       have hsp_c0' := _c c0' (fun q hq => (hcnops c0' hc0'_in q hq).1)
       have hsp_cn0 := _c (cn[0]'(by clear * - hM4 hcnl; omega)) (fun q hq => (hcnops _ (List.getElem_mem _) q hq).1)
       have hO_cn0 := hcn_Ole _ (List.getElem_mem (l := cn) (n := 0) (by clear * - hM4 hcnl; omega))
       have hDm1_eq : Dm1 = 2 + cj.u1 := by
         have hle := hDm_le_d2 cj (List.getElem_mem _) hc0'_4_and_d2.2
         dsimp only [Dm1]; clear * - hle hbj_u1; omega
       exact ⟨by clear * - hcn0_ge_c0' hsp_c0' hc0'_u1_eq hc0'_O_eq hDm1_eq; omega,
         by clear * - hcn0_ge_c0' hsp_c0' hsp_cn0 hc0'_u1_eq hc0'_O_eq hO_cn0 hDm1_eq; omega⟩
     have hDm1_inv : Dm1 ≤ 2 ∨ (Dm1 ≤ 3 + u0_init ∧ Dm1 + 1 ≤ c₁ ∧ (∃ y ∈ cn, Dm1 ≤ _m y)) := by
       by_cases h2 : Dm1 ≤ 2
       · exact Or.inl h2
       · right
         have hDm1_3 : 3 ≤ Dm1 := by clear * - h2; omega
         have hcj_le : cj.u1 ≤ u0_init + 1 := by
           rcases hcase with ⟨_, _, hnil⟩ | ⟨_, _, h2'⟩ | ⟨_, _, _, ⟨_, h2'⟩ | ⟨_, hnil, _, _⟩⟩
           · simp [_b.u1, _D, cj, hnil]
           · exact hcfd2u cj (List.getElem_mem _) h2'
           · exact hcfd2u cj (List.getElem_mem _) h2'
           · simp [_b.u1, _D, cj, hnil]
         have hle_3u : Dm1 ≤ 3 + u0_init := by
           dsimp only [Dm1]; rcases hDm_inv with h2' | ⟨h3u, _, _⟩
           · clear * - h2' hbj_u1 hcj_le; omega
           · clear * - h3u hbj_u1 hcj_le; omega
         have hle_c1 : Dm1 + 1 ≤ c₁ := by
           by_cases hnew : Dm < 2 + bj.u1 + cj.u1
           · have hDm1_eq : Dm1 = 2 + cj.u1 := by dsimp only [Dm1]; clear * - hnew hbj_u1; omega
             have hcj_ge1 : 1 ≤ cj.u1 := by clear * - hDm1_eq hDm1_3; omega
             have hcj_d2 : cj.deg = 2 := by
               rcases hcase with ⟨_, _, hnil⟩ | ⟨_, _, h2'⟩ | ⟨_, _, _, ⟨_, h2'⟩ | ⟨_, hnil, _, _⟩⟩
               · exfalso; simp [_b.u1, _D, cj, hnil] at hcj_ge1
               · exact h2'
               · exact h2'
               · exfalso; simp [_b.u1, _D, cj, hnil] at hcj_ge1
             rcases hw_u0 with ⟨w, hw_in, hw3, hwu0⟩
             rcases List.getElem_of_mem hw_in with ⟨kw, hkw, rfl⟩
             have hne_kw : kw ≠ jc := fun he => by subst he; dsimp only [cj] at hcj_d2; clear * - hw3 hcj_d2; omega
             have h2u : (cf[kw]'hkw).u1 + cj.u1 ≤ _n cf := by
               have h1 : (cf.map _D).sum = ∑ k : Fin M, (cf[k.val]'(by clear * - k hcfl; omega)).u1 := by
                 rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by clear * - hcfl; simp [hcfl]); intro k hk _; simp [_b.u1]
               dsimp only [_n]; rw [h1]
               have hle := Finset.sum_le_sum_of_subset (f := fun k : Fin M => (cf[k.val]'(by clear * - k hcfl; omega)).u1)
                 (Finset.subset_univ ({⟨kw, by clear * - hkw hcfl; omega⟩, ⟨jc, hjcM⟩} : Finset (Fin M)))
               rw [Finset.sum_pair (fun h => hne_kw (congrArg Fin.val h))] at hle; exact hle
             clear * - hDm1_eq hcj_le hwu0 h2u hub_c3 hsr_c1 hM4; omega
           · have hDm1_eq : Dm1 = Dm := by dsimp only [Dm1]; clear * - hnew; omega
             rw [hDm1_eq]; rcases hDm_inv with h2' | ⟨_, hc1', _⟩
             · exfalso; clear * - h2' hDm1_eq hDm1_3; omega
             · exact hc1'
         exact ⟨hle_3u, hle_c1, hDm1_ex hDm1_3⟩
     have hub_c3n : 3 + (sr - (bj.deg - 2)) + (cn.filter (fun z => decide (z.deg = 3 ∧ 0 < _m z))).length +
         _n cn ≤ M - 1 + c₁ := by
       have hu1_eq : _n cn + cj.u1 = _n cf := by
         have h1 := congrArg (fun m : Multiset _b => (m.map _D).sum) hcneq
         simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at h1
         dsimp only [_n, _b.u1] at hc0'_u1 ⊢; rw [hc0'_u1] at h1; clear * - h1; omega
       have hk3O_eq : (cn.filter (fun z => decide (z.deg = 3 ∧ 0 < _m z))).length =
           (cf.filter (fun z => decide (z.deg = 3 ∧ 0 < _m z))).length + (if c0'.deg = 3 then 1 else 0) := by
         have h1 := congrArg (fun m : Multiset _b => (m.filter (fun z => z.deg = 3 ∧ 0 < _m z)).card) hcneq
         have hcj_n : ¬ (cj.deg = 3 ∧ 0 < _m cj) := fun ⟨_, h⟩ => by dsimp only [cj] at h; clear * - h hjc_O0; omega
         have hc0_n : ¬ (c0.deg = 3 ∧ 0 < _m c0) := fun ⟨_, h⟩ => by dsimp only [c0] at h; clear * - h hhc_O0; omega
         have hc0'_Opos : 0 < _m c0' := by rw [hc0'_O_eq]; omega
         simp only [Multiset.filter_cons, Multiset.filter_coe, Multiset.coe_card,
           hcj_n, hc0_n, ↓reduceIte, Multiset.card_add, Multiset.card_zero] at h1
         by_cases h3 : c0'.deg = 3
         · simp only [h3, hc0'_Opos, and_self, ↓reduceIte, Multiset.card_singleton] at h1 ⊢; clear * - h1; omega
         · simp only [h3, false_and, ↓reduceIte, Multiset.card_zero] at h1 ⊢; clear * - h1; omega
       rw [hk3O_eq, hbj_eq.1]
       by_cases h3 : c0'.deg = 3
       · simp only [h3, ↓reduceIte]; clear * - hub_c3 hu1_eq hsr_ge2 hM4; omega
       · simp only [h3, ↓reduceIte]; clear * - hub_c3 hu1_eq hsr_ge2 hM4; omega
     rcases ih bn cn (by clear * - hMk hM4; omega) (by clear * - hM4; omega) hb1 hc1 hDm1_pos
         hbnl hcnl hbnlex hcnlex hbnall hcnall hbn_eq4 hcn_rng hcn_0_64 hcnops hcn_Ole hcn_Odeg hcn_6O0
         hcn_no5O_k2 hcn_d2u hcn_d2O0 hcn_Dm_le_d2 hcn_c6u0 hcn_c4inv hDm1_inv hcn_w_u0 hub_c3n
         (by simpa [hbj_eq.1] using hs1n) (by simpa [hbj_eq.1] using hs2n)
         (by simpa [hbj_eq.1] using hsrcn) (by simpa [hbj_eq.1] using hsrbn) with
       ⟨bf', cf', M', srf, Dmf, hM3', hM'le, hbfl', hcfl', hDm'1, hbflex', hcflex', hbfall', hcfall',
        hbfeq4', hcfrng', hc0_64', hcfops', hcfOle', hcfOdeg', hcfd2', hc6u0', hc4inv', hDm'inv,
        hw_u0', hs1', hs2', hwm', hcm', hds', hdf', hsrc', hsrb', hdone'⟩
     exact ⟨bf', cf', M', srf, Dmf, hM3', by clear * - hM'le hM4; omega, hbfl', hcfl', hDm'1, hbflex', hcflex',
       hbfall', hcfall', hbfeq4', hcfrng', hc0_64', hcfops', hcfOle', hcfOdeg', hcfd2', hc6u0', hc4inv',
       hDm'inv, hw_u0', hs1', hs2', hwm'.trans hwmn, hcm'.trans hcmn,
       by clear * - hds' hdsn hbj_eq; omega, by clear * - hdf' hdf_n hM4; omega, hsrc', hsrb', hdone'⟩

private lemma _aB :
   ∀ (k_steps : ℕ) {M b₁ c₁ sr Dm u0c u3_max u2_max : ℕ} (B C : List _b),
     M ≤ k_steps → (hM4 : 4 ≤ M) → 1 ≤ b₁ → 1 ≤ c₁ → 1 ≤ Dm →
     (hBl : B.length = M) → (hCl : C.length = M) →
     List.Pairwise _o B → List.Pairwise _o C →
     (∀ it ∈ B, it.valid true) → (∀ it ∈ C, it.valid false) →
     (∀ it ∈ B, 2 ≤ it.deg ∧ it.deg ≤ 5) →
     (B[0]'(by clear * - hM4 hBl; omega)).deg = 5 →
     (B[M - 1]'(by clear * - hM4 hBl; omega)).deg = 2 →
     (∀ z ∈ B, z.deg = 2 → z.ops = []) →
     (∀ it ∈ B, ∀ op ∈ it.ops, _j op = 1) →
     (∀ it ∈ C, 2 ≤ it.deg ∧ it.deg ≤ 4) →
     (C[0]'(by clear * - hM4 hCl; omega)).deg = 4 →
     (C[0]'(by clear * - hM4 hCl; omega)).u1 = u0c →
     _m (C[0]'(by clear * - hM4 hCl; omega)) = 0 →
     (∀ it ∈ C, it.deg = 4 → _m it = 0) →
     (∀ it ∈ C, ∀ op ∈ it.ops, 1 ≤ _j op ∧ _j op ≤ Dm) →
     (∀ it ∈ C, 0 < _m it → it.deg = 3 ∧ it.u1 ≤ u0c ∧ _m it ≤ Dm) →
     (∀ z ∈ C, z.deg = 2 → _m z = 0 ∧ 1 ≤ z.u1 ∧ z.u1 ≤ u0c + 1) →
     (∀ it ∈ B, it.deg = 3 → u3_max ≤ it.u1) →
     (∀ z ∈ C, z.deg = 2 → u2_max ≤ z.u1) →
     (Dm ≤ 2 ∨ (Dm ≤ 2 + u3_max + u2_max ∧ (∃ y ∈ C, Dm ≤ _m y))) →
     (C.filter (fun z => decide (3 ≤ z.deg))).length ≤ (B.filter (fun z => decide (3 ≤ z.deg))).length →
     (B.filter (fun z => decide (4 ≤ z.deg))).length ≤ (C.filter (fun z => decide (z.deg = 4))).length →
     (3 + sr + (C.filter (fun z => decide (z.deg = 2))).length ≤ M + c₁) →
     (3 + sr + _a B ≤ M + b₁) →
     (B.map _b.deg).sum = (2 * M + 1) + sr + c₁ →
     (B.map _b.deg).sum + b₁ = (C.map _b.deg).sum + c₁ →
     sr + 3 ≤ M + c₁ → sr + 3 ≤ M + b₁ →
     _v B C ≤ sr →
     (sr = _v B C → 2 ≤ (B.filter (fun z => decide (z.deg = 3))).length) →
     ∃ (Bf Cf : List _b) (Mf srf Dmf u3f u2f : ℕ)
       (hMf4 : 4 ≤ Mf) (_ : Mf ≤ M) (hBfl : Bf.length = Mf) (hCfl : Cf.length = Mf), 1 ≤ Dmf ∧
       List.Pairwise _o Bf ∧ List.Pairwise _o Cf ∧
       (∀ it ∈ Bf, it.valid true) ∧ (∀ it ∈ Cf, it.valid false) ∧
       (∀ it ∈ Bf, 2 ≤ it.deg ∧ it.deg ≤ 5) ∧ (Bf[0]'(by clear * - hMf4 hBfl; omega)).deg = 5 ∧
       (Bf[Mf - 1]'(by clear * - hMf4 hBfl; omega)).deg = 2 ∧ (∀ z ∈ Bf, z.deg = 2 → z.ops = []) ∧
       (∀ it ∈ Bf, ∀ op ∈ it.ops, _j op = 1) ∧
       (∀ it ∈ Cf, 2 ≤ it.deg ∧ it.deg ≤ 4) ∧ (Cf[0]'(by clear * - hMf4 hCfl; omega)).deg = 4 ∧
       (Cf[0]'(by clear * - hMf4 hCfl; omega)).u1 = u0c ∧ _m (Cf[0]'(by clear * - hMf4 hCfl; omega)) = 0 ∧
       (∀ it ∈ Cf, ∀ op ∈ it.ops, 1 ≤ _j op ∧ _j op ≤ Dmf) ∧
       (∀ it ∈ Cf, 0 < _m it → it.deg = 3 ∧ it.u1 ≤ u0c ∧ _m it ≤ Dmf) ∧
       (∀ z ∈ Cf, z.deg = 2 → _m z = 0 ∧ 1 ≤ z.u1 ∧ z.u1 ≤ u0c + 1) ∧
       (Cf[Mf - 1]'(by clear * - hMf4 hCfl; omega)).deg = 2 ∧
       2 ≤ (Bf.filter (fun z => decide (z.deg = 3))).length ∧
       (∀ it ∈ Bf, it.deg = 3 → u3f ≤ it.u1) ∧
       (∀ z ∈ Cf, z.deg = 2 → u2f ≤ z.u1) ∧
       (Dmf ≤ 2 ∨ (Dmf ≤ 2 + u3f + u2f ∧ u2f ≤ u0c + 1 ∧ (∃ y ∈ Cf, Dmf ≤ _m y))) ∧
       (3 + srf + _a Bf ≤ Mf + b₁) ∧
       (Bf.map _b.deg).sum = (2 * Mf + 1) + srf + c₁ ∧
       (Bf.map _b.deg).sum + b₁ = (Cf.map _b.deg).sum + c₁ ∧
       _r Bf + _d Bf + _d Cf =
         _r B + _d B + _d C ∧
       _s Cf + _e Bf + _e Cf =
         _s C + _e B + _e C ∧
       srf + _g Bf + _g Cf = sr + _g B + _g C ∧
       (2 * Mf + 1) + _a Bf + _a Cf = (2 * M + 1) + _a B + _a C ∧
       srf + 3 ≤ Mf + c₁ ∧ srf + 3 ≤ Mf + b₁ ∧
       2 ≤ c₁ ∧ srf = _v Bf Cf := by
 intro k_steps
 induction k_steps with
 | zero => intro M _ _ _ _ _ _ _ _ _ hM0 hM4; exfalso; clear * - hM0 hM4; omega
 | succ k ih =>
   intro M b₁ c₁ sr Dm u0c u3_max u2_max B C hMk hM4 hb1 hc1 hDm1 hBl hCl hBlex hClex hBall hCall
     hBrng hB0 hBl2 hB2cl hBop1 hCrng hC0 hC0u hC0O hC4O hCops hCO hCd2 hu3le hu2le hDm_inv
     h3le h4le hca2_ub hubB hs1 hs2 hsrc hsrb hsr_ge_int hk3_if
   have hBpw := _z hBlex
   have hCpw := _z hClex
   let k5 := (B.filter (fun z => decide (z.deg = 5))).length
   let k4 := (B.filter (fun z => decide (z.deg = 4))).length
   let k3 := (B.filter (fun z => decide (z.deg = 3))).length
   let k2 := (B.filter (fun z => decide (z.deg = 2))).length
   let a4 := (C.filter (fun z => decide (z.deg = 4))).length
   let a3 := (C.filter (fun z => decide (z.deg = 3))).length
   let a2 := (C.filter (fun z => decide (z.deg = 2))).length
   have hB_sums : (B.map _b.deg).sum = 2 * M + 3 * k5 + 2 * k4 + k3 ∧ k5 + k4 + k3 + k2 = M ∧
       (B.filter (fun z => decide (4 ≤ z.deg))).length = k5 + k4 ∧
       (B.filter (fun z => decide (3 ≤ z.deg))).length = k5 + k4 + k3 := by
     have h1 : ∀ L : List _b, (∀ it ∈ L, 2 ≤ it.deg ∧ it.deg ≤ 5) →
         (L.map _b.deg).sum = 2 * L.length + 3 * (L.filter (fun z => decide (z.deg = 5))).length +
           2 * (L.filter (fun z => decide (z.deg = 4))).length + (L.filter (fun z => decide (z.deg = 3))).length ∧
         (L.filter (fun z => decide (z.deg = 5))).length + (L.filter (fun z => decide (z.deg = 4))).length +
           (L.filter (fun z => decide (z.deg = 3))).length + (L.filter (fun z => decide (z.deg = 2))).length = L.length ∧
         (L.filter (fun z => decide (4 ≤ z.deg))).length =
           (L.filter (fun z => decide (z.deg = 5))).length + (L.filter (fun z => decide (z.deg = 4))).length ∧
         (L.filter (fun z => decide (3 ≤ z.deg))).length =
           (L.filter (fun z => decide (z.deg = 5))).length + (L.filter (fun z => decide (z.deg = 4))).length +
           (L.filter (fun z => decide (z.deg = 3))).length := by
       intro L; induction L with | nil => intro _; simp | cons a tl ihL =>
         intro hr; have ha := hr a (by simp); have ihr := ihL (fun x hx => hr x (List.mem_cons_of_mem a hx))
         simp only [List.map_cons, List.sum_cons, List.length_cons, List.filter_cons, decide_eq_true_eq]
         by_cases h5 : a.deg = 5
         · simp [h5]; clear * - ihr; omega
         · by_cases h4 : a.deg = 4
           · simp [h4]; clear * - ihr; omega
           · by_cases h3 : a.deg = 3
             · simp [h3]; clear * - ihr; omega
             · have h2 : a.deg = 2 := by clear * - ha h5 h4 h3; omega
               simp [h2]; clear * - ihr; omega
     have r := h1 B hBrng; rw [hBl] at r; exact r
   have hC_sums : (C.map _b.deg).sum = 2 * M + 2 * a4 + a3 ∧ a4 + a3 + a2 = M ∧
       (C.filter (fun z => decide (3 ≤ z.deg))).length = a4 + a3 := by
     have h1 : ∀ L : List _b, (∀ it ∈ L, 2 ≤ it.deg ∧ it.deg ≤ 4) →
         (L.map _b.deg).sum = 2 * L.length + 2 * (L.filter (fun z => decide (z.deg = 4))).length +
           (L.filter (fun z => decide (z.deg = 3))).length ∧
         (L.filter (fun z => decide (z.deg = 4))).length + (L.filter (fun z => decide (z.deg = 3))).length +
           (L.filter (fun z => decide (z.deg = 2))).length = L.length ∧
         (L.filter (fun z => decide (3 ≤ z.deg))).length =
           (L.filter (fun z => decide (z.deg = 4))).length + (L.filter (fun z => decide (z.deg = 3))).length := by
       intro L; induction L with | nil => intro _; simp | cons a tl ihL =>
         intro hr; have ha := hr a (by simp); have ihr := ihL (fun x hx => hr x (List.mem_cons_of_mem a hx))
         simp only [List.map_cons, List.sum_cons, List.length_cons, List.filter_cons, decide_eq_true_eq]
         by_cases h4 : a.deg = 4
         · simp [h4]; clear * - ihr; omega
         · by_cases h3 : a.deg = 3
           · simp [h3]; clear * - ihr; omega
           · have h2 : a.deg = 2 := by clear * - ha h4 h3; omega
             simp [h2]; clear * - ihr; omega
     have r := h1 C hCrng; rw [hCl] at r; exact r
   have hk2_pos : 1 ≤ k2 := List.length_pos_of_mem (List.mem_filter.mpr ⟨List.getElem_mem (l := B) (n := M - 1) (by clear * - hM4 hBl; omega), by simp [hBl2]⟩)
   have hk5_pos : 1 ≤ k5 := List.length_pos_of_mem (List.mem_filter.mpr ⟨List.getElem_mem (l := B) (n := 0) (by clear * - hM4 hBl; omega), by simp [hB0]⟩)
   have ha2_pos : 1 ≤ a2 := by clear * - h3le hB_sums hC_sums hk2_pos; omega
   have hCl2 : (C[M - 1]'(by clear * - hM4 hCl; omega)).deg = 2 := by
     rcases List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos (by show 0 < a2; clear * - ha2_pos; omega)) with ⟨z2, hz2_f⟩
     rcases List.mem_filter.mp hz2_f with ⟨hz2_in, hz2_p⟩; simp only [decide_eq_true_eq] at hz2_p
     rcases List.getElem_of_mem hz2_in with ⟨i2, hi2, rfl⟩
     have hle2 : (C[M - 1]'(by clear * - hM4 hCl; omega)).deg ≤ 2 := by
       by_cases he : i2 = M - 1; subst he; omega
       have := _l hCpw (i := i2) (j := M - 1) (by clear * - hi2 he hCl; omega) (by clear * - hM4 hCl; omega)
       clear * - this hz2_p; omega
     have hge2 := (hCrng _ (List.getElem_mem (l := C) (n := M - 1) (by clear * - hM4 hCl; omega))).1
     clear * - hle2 hge2; omega
   have hdcap_int_eq : _v B C = (k5 + k4) + (a4 + a3) - 2 := by
     have hge_iff : ∀ (L : List _b) (hL : L.length = M) (hpw : List.Pairwise (fun a b : _b => b.deg ≤ a.deg) L)
         (t_d cnt : ℕ), (L.filter (fun z => decide (t_d ≤ z.deg))).length = cnt →
         ∀ i (hi : i < M), t_d ≤ (L[i]'(by clear * - hi hL; omega)).deg ↔ i < cnt := fun L hL hpw t_d cnt hcnt_eq i hi => by
       have hcnt : (Finset.univ.filter (fun k : Fin M => t_d ≤ (L[k.val]'(by clear * - k hL; omega)).deg)).card = cnt := by
         have hof : L = List.ofFn (fun k : Fin M => L[k.val]'(by clear * - k hL; omega)) := by
           apply List.ext_getElem (by simp [hL]); intro k hk _; simp
         rw [← hcnt_eq]; conv_rhs => rw [hof]
         rw [List.ofFn_eq_map, List.filter_map, List.length_map, ← List.toFinset_card_of_nodup ((List.nodup_finRange M).filter _)]
         congr 1; ext k; simp [Function.comp]
       constructor
       · intro ht
         have hsub : Finset.range (i + 1) ⊆ (Finset.univ.filter (fun k : Fin M => t_d ≤ (L[k.val]'(by clear * - k hL; omega)).deg)).map ⟨Fin.val, Fin.val_injective⟩ := by
           intro x hx; simp only [Finset.mem_range] at hx
           simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
           refine ⟨⟨x, by clear * - hx hi; omega⟩, ?_, rfl⟩
           by_cases he : x = i; subst he; exact ht
           exact le_trans ht (_l hpw (i := x) (j := i) (by clear * - hx he; omega) (by clear * - hi hL; omega))
         have hcard := Finset.card_le_card hsub; simp only [Finset.card_range, Finset.card_map, hcnt] at hcard; clear * - hcard; omega
       · intro hlt; by_contra hlt_d
         have hsub : (Finset.univ.filter (fun k : Fin M => t_d ≤ (L[k.val]'(by clear * - k hL; omega)).deg)).map ⟨Fin.val, Fin.val_injective⟩ ⊆ Finset.range i := by
           intro x hx; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk] at hx
           rcases hx with ⟨k, hkd, rfl⟩; simp only [Finset.mem_range]
           by_contra hge
           have hle : i ≤ k.val := by clear * - hge; omega
           by_cases he : i = k.val; subst he; exact hlt_d hkd
           exact hlt_d (le_trans hkd (_l hpw (i := i) (j := k.val) (by clear * - hle he; omega) (by clear * - k hL; omega)))
         have hcard := Finset.card_le_card hsub; simp only [Finset.card_map, Finset.card_range, hcnt] at hcard; clear * - hcard hlt; omega
     have hB4 := hge_iff B hBl hBpw 4 (k5 + k4) hB_sums.2.2.1
     have hB3 := hge_iff B hBl hBpw 3 (k5 + k4 + k3) hB_sums.2.2.2
     have hC4 := hge_iff C hCl hCpw 4 a4 (by congr 1; apply List.filter_congr; intro z hz; have := (hCrng z hz).2; simp; omega)
     have hC3 := hge_iff C hCl hCpw 3 (a4 + a3) hC_sums.2.2
     have hsum_all : ((B.zip C).map (fun x : _b × _b => min (x.1.deg - 2) (x.2.deg - 2))).sum = (k5 + k4) + (a4 + a3) := by
       have hfn : ((B.zip C).map (fun x : _b × _b => min (x.1.deg - 2) (x.2.deg - 2))).sum =
           ∑ m : Fin M, ((if m.val < k5 + k4 then 1 else 0) + (if m.val < a4 + a3 then 1 else 0)) := by
         rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hBl, hCl]); intro i hi _
         simp only [List.length_map, List.length_zip, hBl, hCl, min_self] at hi
         simp only [List.getElem_map, List.getElem_zip, List.getElem_ofFn]
         have hbi := hBrng _ (List.getElem_mem (l := B) (n := i) (by clear * - hi hBl hCl; omega))
         have hci := hCrng _ (List.getElem_mem (l := C) (n := i) (by clear * - hi hBl hCl; omega))
         have hb4 := hB4 i (by clear * - hi hBl hCl; omega); have hb3 := hB3 i (by clear * - hi hBl hCl; omega)
         have hc4 := hC4 i (by clear * - hi hBl hCl; omega); have hc3 := hC3 i (by clear * - hi hBl hCl; omega)
         by_cases h1 : i < k5 + k4
         · have h1c : i < a4 := by clear * - h1 h4le hB_sums; omega
           have h2c : i < a4 + a3 := by clear * - h1c; omega
           have hbi4 := hb4.mpr h1; have hci4 := hc4.mpr h1c
           simp [h1, h2c]; clear * - hbi4 hci4 hci; omega
         · by_cases h2 : i < a4 + a3
           · have h2b : i < k5 + k4 + k3 := by clear * - h2 h3le hB_sums hC_sums; omega
             have hbi3 := hb3.mpr h2b; have hci3 := hc3.mpr h2
             have hbi_lt4 : (B[i]'(by clear * - hi hBl hCl; omega)).deg < 4 := by have := mt hb4.mp h1; clear * - this; omega
             simp [h1, h2]; clear * - hbi3 hbi_lt4 hci3 hci; omega
           · have hci2 : (C[i]'(by clear * - hi hBl hCl; omega)).deg = 2 := by have := mt hc3.mp h2; clear * - hci this; omega
             simp [h1, h2, hci2]
       rw [hfn, Finset.sum_add_distrib]
       have hcnt_lt : ∀ m, m ≤ M → (∑ k : Fin M, if k.val < m then 1 else 0) = m := fun m hm => by
         rw [← Finset.card_filter]
         have heq : (Finset.univ.filter (fun k : Fin M => k.val < m)).map ⟨Fin.val, Fin.val_injective⟩ = Finset.range m := by
           ext x; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk, Finset.mem_range]
           constructor; · rintro ⟨k, hk, rfl⟩; exact hk
           · intro hx; exact ⟨⟨x, by clear * - hx hm; omega⟩, hx, rfl⟩
         have := congrArg Finset.card heq; simpa using this
       rw [hcnt_lt (k5 + k4) (by clear * - hB_sums; omega), hcnt_lt (a4 + a3) (by clear * - hC_sums; omega)]
     dsimp only [_v]
     cases hB : B with | nil => simp [hB] at hBl; omega | cons b0 btl =>
     cases hC : C with | nil => simp [hC] at hCl; omega | cons c0 ctl =>
       have hb0' : b0.deg = 5 := by simpa [hB] using hB0
       have hc0' : c0.deg = 4 := by simpa [hC] using hC0
       simp only [List.tail_cons]
       simp only [hB, hC, List.zip_cons_cons, List.map_cons, List.sum_cons, hb0', hc0'] at hsum_all
       clear * - hsum_all; omega
   by_cases hdone : sr = _v B C
   · have hc1_ge2 : 2 ≤ c₁ := by
       have ha4_ge : k5 + k4 ≤ a4 := by clear * - h4le hB_sums; omega
       dsimp only [a2] at hC_sums; clear * - hca2_ub hC_sums hdcap_int_eq hdone hk5_pos ha4_ge; omega
     exact ⟨B, C, M, sr, Dm, u3_max, u2_max, hM4, le_rfl, hBl, hCl, hDm1, hBlex, hClex, hBall, hCall,
       hBrng, hB0, hBl2, hB2cl, hBop1, hCrng, hC0, hC0u, hC0O, hCops, hCO, hCd2, hCl2, hk3_if hdone, hu3le, hu2le,
       by
         rcases hDm_inv with h2 | ⟨hbd, hex⟩
         · exact Or.inl h2
         · right; refine ⟨hbd, ?_, hex⟩
           have h1 := hu2le _ (List.getElem_mem (l := C) (n := M - 1) (by clear * - hM4 hCl; omega)) hCl2
           have h2' := (hCd2 _ (List.getElem_mem (l := C) (n := M - 1) (by clear * - hM4 hCl; omega)) hCl2).2.2
           clear * - h1 h2'; omega,
       hubB, hs1, hs2, rfl, rfl, rfl, rfl, hsrc, hsrb, hc1_ge2, hdone⟩
   · have hsr_gt : _v B C < sr := by clear * - hsr_ge_int hdone; omega
     have hsr_c1 : sr + c₁ = 3 * k5 + 2 * k4 + k3 - 1 := by clear * - hB_sums hs1; omega
     have hsr_b1 : sr + b₁ = 2 * a4 + a3 - 1 := by clear * - hC_sums hs1 hs2; omega
     have ha4_ge2 : k5 + k4 + b₁ ≤ a4 := by clear * - hsr_b1 hsr_gt hdcap_int_eq; omega
     have hk3_ge3 : 3 ≤ k3 := by clear * - hca2_ub hC_sums hsr_c1 hsr_gt hdcap_int_eq ha4_ge2 hk5_pos hb1; omega
     have hM5 : 5 ≤ M := by clear * - hB_sums hk5_pos hk3_ge3 hk2_pos; omega
     have hSb3_ne : (Finset.univ.filter (fun i : Fin M => (B[i.val]'(by clear * - i hBl; omega)).deg = 3)).Nonempty := by
       rcases List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos (by show 0 < k3; clear * - hk3_ge3; omega)) with ⟨z, hzf⟩
       rcases List.mem_filter.mp hzf with ⟨hz, hzp⟩; rcases List.getElem_of_mem hz with ⟨i, hi, rfl⟩
       exact ⟨⟨i, by clear * - hi hBl; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hzp⟩⟩
     rcases Finset.exists_max_image _ (fun i : Fin M => i.val) hSb3_ne with ⟨ib3, hib3_mem, hib3_max⟩
     have hib3_d : (B[ib3.val]'(by clear * - ib3 hBl; omega)).deg = 3 := (Finset.mem_filter.mp hib3_mem).2
     have hib3_last : ∀ i (hi : i < M), (B[i]'(by clear * - hi hBl; omega)).deg = 3 → i ≤ ib3.val := fun i hi h3 =>
       hib3_max ⟨i, hi⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3⟩)
     have hSc4_ne : (Finset.univ.filter (fun i : Fin M => (C[i.val]'(by clear * - i hCl; omega)).deg = 4)).Nonempty :=
       ⟨⟨0, by clear * - hM4; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC0⟩⟩
     rcases Finset.exists_max_image _ (fun i : Fin M => i.val) hSc4_ne with ⟨ic4, hic4_mem, hic4_max⟩
     have hic4_d : (C[ic4.val]'(by clear * - ic4 hCl; omega)).deg = 4 := (Finset.mem_filter.mp hic4_mem).2
     have hic4_ge1 : 1 ≤ ic4.val := by
       have ht := _X (D := 4) hCpw (fun x hx => (hCrng x hx).2)
       have h1_4 : (C[1]'(by clear * - hM4 hCl; omega)).deg = 4 := by
         have hm : C[1]'(by clear * - hM4 hCl; omega) ∈ C.take a4 :=
           List.mem_iff_getElem.mpr ⟨1, by simp [List.length_take]; exact ⟨by clear * - ha4_ge2 hk5_pos hb1; omega, by clear * - hM4 hCl; omega⟩, by simp⟩
         rw [← ht] at hm; simpa using (List.mem_filter.mp hm).2
       exact hic4_max ⟨1, by clear * - hM4; omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1_4⟩)
     let bj := B[ib3.val]'(by clear * - ib3 hBl; omega)
     let cj := C[M - 1]'(by clear * - hM4 hCl; omega)
     let c0 := C[ic4.val]'(by clear * - ic4 hCl; omega)
     have hcj_O0 : _m cj = 0 := (hCd2 cj (List.getElem_mem _) hCl2).1
     have hcj_op1 : ∀ op ∈ cj.ops, _j op = 1 := fun op hop => by
       have h1 := (hCops cj (List.getElem_mem _) op hop).1
       have hno2 : ¬ 2 ≤ _j op := fun h2 => by
         have hmem : _j op ∈ (cj.ops.filter (fun q => decide (2 ≤ _j q))).map _j :=
           List.mem_map_of_mem ((List.mem_filter (p := fun q => decide (2 ≤ _j q))).mpr ⟨hop, decide_eq_true h2⟩)
         have hle := List.le_sum_of_mem hmem
         dsimp only [_m] at hcj_O0; clear * - hle h2 hcj_O0; omega
       clear * - h1 hno2; omega
     have hsr_ge1 : 1 ≤ sr := by clear * - hsr_gt; omega
     have hib3_ne0 : 0 ≠ ib3.val := fun he => by
       have h53 : (B[0]'(by clear * - hM4 hBl; omega)).deg = 3 := by simpa [← he] using hib3_d
       clear * - h53 hB0; omega
     rcases _ar (jc := M - 1) B C hM4 hBl hCl hBall hCall ib3.isLt ic4.isLt
         (by clear * - hM4; omega)
         (fun he => by
           have h42 : (C[M - 1]'(by clear * - hM4 hCl; omega)).deg = 4 := by simpa [← he] using hic4_d
           clear * - h42 hCl2; omega)
         ⟨0, by clear * - hM4; omega, hib3_ne0, by clear * - hB0; omega⟩
         (Or.inl (by rw [hib3_d, hCl2, hic4_d]))
         (by rw [hib3_d, hCl2]; decide)
         (by rw [hib3_d, hCl2, hic4_d]; decide)
         (by rw [hib3_d]; exact hsr_ge1) hs1 hs2 hsrc hsrb with
       ⟨Bn, Cn, hBnl, hCnl, hBnlex, hBnall, _, hCnlex, hCnall, _, hc0'_in, hBneq, hCneq,
        hs1n, hs2n, hwmn, hcmn, hdsn, hdf_n, hsrcn, hsrbn⟩
     let op := S5Op.pairC bj.deg cj.deg bj.ops cj.ops
     let c0' : _b := ⟨c0.deg - (bj.deg - cj.deg), op :: c0.ops⟩
     let Dm1 := max Dm (2 + bj.u1 + cj.u1)
     let u3_1 := max u3_max bj.u1
     let u2_1 := max u2_max cj.u1
     have hDm1_pos : 1 ≤ Dm1 := by dsimp only [Dm1]; clear * - hDm1; omega
     change c0' ∈ Cn at hc0'_in
     change (bj ::ₘ (Bn : Multiset _b)) = (B : Multiset _b) at hBneq
     change (cj ::ₘ c0 ::ₘ (Cn : Multiset _b)) = (c0' ::ₘ (C : Multiset _b)) at hCneq
     change (Bn.map _b.deg).sum = (2 * (M - 1) + 1) + (sr - (bj.deg - 2)) + c₁ at hs1n
     change (sr - (bj.deg - 2)) + _g Bn + _g Cn = sr + _g B + _g C at hdsn
     change (sr - (bj.deg - 2)) + 3 ≤ (M - 1) + c₁ at hsrcn
     change (sr - (bj.deg - 2)) + 3 ≤ (M - 1) + b₁ at hsrbn
     have hBn_sub : ∀ it ∈ Bn, it ∈ B := fun it hit => by
       have hm : it ∈ (bj ::ₘ (Bn : Multiset _b)) := by simp [hit]
       rw [hBneq] at hm; exact Multiset.mem_coe.mp hm
     have hk3n : (Bn.filter (fun z => decide (z.deg = 3))).length + 1 = k3 := by
       have h1 := congrArg (fun m : Multiset _b => (m.filter (fun z => z.deg = 3)).card) hBneq
       have hbj3 : bj.deg = 3 := hib3_d
       simp only [Multiset.filter_cons, Multiset.filter_coe, Multiset.coe_card, hbj3, ↓reduceIte,
         Multiset.card_add, Multiset.card_singleton] at h1
       dsimp only [k3]; clear * - h1; omega
     have hB_other3 : ∃ w ∈ Bn, w.deg = 3 ∧ bj.dF ≤ w.dF := by
       have hexw := List.exists_mem_of_ne_nil (Bn.filter (fun z => decide (z.deg = 3))) (List.ne_nil_of_length_pos (by clear * - hk3n hk3_ge3; omega))
       rcases hexw with ⟨w, hwf⟩
       rcases List.mem_filter.mp hwf with ⟨hw_in, hwp⟩; simp only [decide_eq_true_eq] at hwp
       refine ⟨w, hw_in, hwp, ?_⟩
       rcases List.getElem_of_mem (hBn_sub w hw_in) with ⟨iw, hiw, rfl⟩
       have hle := hib3_last iw (by clear * - hiw hBl; omega) hwp
       by_cases he : iw = ib3.val
       · dsimp only [bj]; simp [he]
       · have hrel := List.pairwise_iff_getElem.mp hBlex iw ib3.val hiw (by clear * - ib3 hBl; omega) (by clear * - hle he; omega)
         dsimp only [_o] at hrel; dsimp only [bj]; clear * - hrel hwp hib3_d; omega
     have hBd2_vac : ∀ z ∈ B, z.deg = 2 → z.dF = 0 ∨ ∃ w ∈ B.erase z, z.dF ≤ w.dF + 1 := fun z hz h2 =>
       Or.inl (by simp [_b.dF, hB2cl z hz h2, _y])
     have hDm3_in : 3 ≤ Dm → ∃ y ∈ C, Dm ≤ _m y := fun h3 => by
       rcases hDm_inv with h2 | ⟨_, hex⟩
       · exfalso; clear * - h2 h3; omega
       · exact hex
     rcases _as B C Bn Cn hM4 hBl hCl hBnl hCnl hBlex hClex hBnlex hCnlex
         ib3.isLt ic4.isLt (by clear * - hM4; omega) (by rw [hib3_d]) (by rw [hib3_d]; exact hsr_ge1)
         hDm1 hBop1 hCops hcj_op1 hBd2_vac (by rcases hB_other3 with ⟨w, hw, h3, hd⟩; exact ⟨w, hw, by omega, hd⟩)
         hubB hDm3_in hBneq hCneq hc0'_in with
       ⟨_, hCn_sub, _, hc0'_O_raw, hc0'_u1, hBnop1, hCnops, _, hubBn, _, _, hDm1_ex⟩
     change ∀ it ∈ Cn, it = c0' ∨ it ∈ C at hCn_sub
     change _m c0' = 2 + bj.u1 + cj.u1 + _m c0 at hc0'_O_raw
     change c0'.u1 = c0.u1 at hc0'_u1
     change ∀ it ∈ Cn, ∀ q ∈ it.ops, 1 ≤ _j q ∧ _j q ≤ Dm1 at hCnops
     change 3 + (sr - (bj.deg - 2)) + _a Bn ≤ M - 1 + b₁ at hubBn
     change 3 ≤ Dm1 → ∃ y ∈ Cn, Dm1 ≤ _m y at hDm1_ex
     have hB0_in_Bn : B[0]'(by clear * - hM4 hBl; omega) ∈ Bn := by
       have hne : B[0]'(by clear * - hM4 hBl; omega) ≠ bj := fun he => by
         have h := congrArg _b.deg he; dsimp only [bj] at h; rw [hB0] at h; clear * - h hib3_d; omega
       have h1 := congrArg (Multiset.count (B[0]'(by clear * - hM4 hBl; omega))) hBneq
       rw [Multiset.count_cons_of_ne hne] at h1
       have hpos : 1 ≤ (B : Multiset _b).count (B[0]'(by clear * - hM4 hBl; omega)) := Multiset.count_pos.mpr (Multiset.mem_coe.mpr (List.getElem_mem _))
       exact Multiset.mem_coe.mp (Multiset.count_pos.mp (by clear * - h1 hpos; omega))
     have hBn0_5 : (Bn[0]'(by clear * - hM5 hBnl; omega)).deg = 5 := by
       have hle5 := (hBrng _ (hBn_sub _ (List.getElem_mem (l := Bn) (n := 0) (by clear * - hM5 hBnl; omega)))).2
       rcases List.getElem_of_mem hB0_in_Bn with ⟨i, hi, hi_eq⟩
       have hge5 : 5 ≤ (Bn[0]'(by clear * - hM5 hBnl; omega)).deg := by
         cases i with
         | zero => rw [hi_eq, hB0]
         | succ j =>
           have hrel := List.pairwise_iff_getElem.mp hBnlex 0 (j + 1) (by clear * - hM5 hBnl; omega) hi (by omega)
           dsimp only [_o] at hrel; rw [hi_eq, hB0] at hrel; clear * - hrel; omega
       clear * - hle5 hge5; omega
     have hBnl2 : (Bn[M - 1 - 1]'(by clear * - hM5 hBnl; omega)).deg = 2 := by
       have hne : B[M - 1]'(by clear * - hM4 hBl; omega) ≠ bj := fun he => by
         have h := congrArg _b.deg he; dsimp only [bj] at h; rw [hBl2] at h; clear * - h hib3_d; omega
       have h1 := congrArg (Multiset.count (B[M - 1]'(by clear * - hM4 hBl; omega))) hBneq
       rw [Multiset.count_cons_of_ne hne] at h1
       have hpos : 1 ≤ (B : Multiset _b).count (B[M - 1]'(by clear * - hM4 hBl; omega)) := Multiset.count_pos.mpr (Multiset.mem_coe.mpr (List.getElem_mem _))
       have hm : B[M - 1]'(by clear * - hM4 hBl; omega) ∈ Bn := Multiset.mem_coe.mp (Multiset.count_pos.mp (by clear * - h1 hpos; omega))
       rcases List.getElem_of_mem hm with ⟨i, hi, hi_eq⟩
       have hle2 : (Bn[M - 1 - 1]'(by clear * - hM5 hBnl; omega)).deg ≤ 2 := by
         by_cases he : i = M - 1 - 1; · subst he; rw [hi_eq, hBl2]
         · have hrel := List.pairwise_iff_getElem.mp hBnlex i (M - 1 - 1) hi (by clear * - hM5 hBnl; omega) (by clear * - hi he hBnl; omega)
           dsimp only [_o] at hrel; rw [hi_eq, hBl2] at hrel; clear * - hrel; omega
       have hge2 := (hBrng _ (hBn_sub _ (List.getElem_mem (l := Bn) (n := M - 1 - 1) (by clear * - hM5 hBnl; omega)))).1
       clear * - hle2 hge2; omega
     have hc0'_3 : c0'.deg = 3 := by dsimp only [c0', bj, cj, c0]; rw [hib3_d, hCl2, hic4_d]
     have hCn_rng : ∀ it ∈ Cn, 2 ≤ it.deg ∧ it.deg ≤ 4 := fun it hit => by
       rcases hCn_sub it hit with rfl | hm
       · rw [hc0'_3]; omega
       · exact hCrng it hm
     have hC0_in_Cn : C[0]'(by clear * - hM4 hCl; omega) ∈ Cn := by
       have hne_cj : C[0]'(by clear * - hM4 hCl; omega) ≠ cj := fun he => by
         have := congrArg _b.deg he; rw [hC0] at this; dsimp only [cj] at this; clear * - this hCl2; omega
       by_cases heq : C[0]'(by clear * - hM4 hCl; omega) = c0
       · have hcnt2 : 2 ≤ (C : Multiset _b).count c0 := by
           rw [Multiset.coe_count, List.count_eq_length_filter]
           have hsub : ({⟨0, by clear * - hM4; omega⟩, ⟨ic4.val, ic4.isLt⟩} : Finset (Fin M)) ⊆
               Finset.univ.filter (fun i : Fin M => C[i.val]'(by clear * - i hCl; omega) = c0) := by
             intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
             simp only [Finset.mem_filter, Finset.mem_univ, true_and]
             rcases hx with rfl | rfl; exact heq; rfl
           have hcard := Finset.card_le_card hsub
           rw [Finset.card_pair (by intro h; have := congrArg Fin.val h; simp at this; clear * - this hic4_ge1; omega)] at hcard
           have hlen : (C.filter (· == c0)).length = (Finset.univ.filter (fun i : Fin M => C[i.val]'(by clear * - i hCl; omega) = c0)).card := by
             have hof : C = List.ofFn (fun i : Fin M => C[i.val]'(by clear * - i hCl; omega)) := by
               apply List.ext_getElem (by simp [hCl]); intro i hi _; simp
             conv_lhs => rw [hof]
             rw [List.ofFn_eq_map, List.filter_map, List.length_map, ← List.toFinset_card_of_nodup ((List.nodup_finRange M).filter _)]
             congr 1; ext i; simp [Function.comp]
           clear * - hcard hlen; omega
         have hne_c0_cj : c0 ≠ cj := by rw [heq] at hne_cj; exact hne_cj
         have h1 := congrArg (Multiset.count c0) hCneq
         rw [Multiset.count_cons_of_ne hne_c0_cj, Multiset.count_cons_self,
           Multiset.count_cons_of_ne (by intro he; have := congrArg _b.deg he; dsimp only [c0] at this; clear * - this hc0'_3 hic4_d; omega)] at h1
         rw [heq]; exact Multiset.mem_coe.mp (Multiset.count_pos.mp (by clear * - h1 hcnt2; omega))
       · have h1 := congrArg (Multiset.count (C[0]'(by clear * - hM4 hCl; omega))) hCneq
         rw [Multiset.count_cons_of_ne hne_cj, Multiset.count_cons_of_ne heq,
           Multiset.count_cons_of_ne (by intro he; have := congrArg _b.deg he; rw [hC0] at this; clear * - this hc0'_3; omega)] at h1
         have hpos : 1 ≤ (C : Multiset _b).count (C[0]'(by clear * - hM4 hCl; omega)) := Multiset.count_pos.mpr (Multiset.mem_coe.mpr (List.getElem_mem _))
         exact Multiset.mem_coe.mp (Multiset.count_pos.mp (by clear * - h1 hpos; omega))
     have hCn0_4 : (Cn[0]'(by clear * - hM5 hCnl; omega)).deg = 4 := by
       have hle4 := (hCn_rng _ (List.getElem_mem (l := Cn) (n := 0) (by clear * - hM5 hCnl; omega))).2
       rcases List.getElem_of_mem hC0_in_Cn with ⟨i, hi, hi_eq⟩
       have hge4 : 4 ≤ (Cn[0]'(by clear * - hM5 hCnl; omega)).deg := by
         cases i with
         | zero => rw [hi_eq, hC0]
         | succ j =>
           have hrel := List.pairwise_iff_getElem.mp hCnlex 0 (j + 1) (by clear * - hM5 hCnl; omega) hi (by omega)
           dsimp only [_o] at hrel; rw [hi_eq, hC0] at hrel; clear * - hrel; omega
       clear * - hle4 hge4; omega
     have hCn_4O : ∀ it ∈ Cn, it.deg = 4 → _m it = 0 := fun it hit h4 => by
       rcases hCn_sub it hit with rfl | hm
       · exfalso; clear * - hc0'_3 h4; omega
       · exact hC4O it hm h4
     have hCn0_u : (Cn[0]'(by clear * - hM5 hCnl; omega)).u1 = u0c := by
       have hCn0_C : Cn[0]'(by clear * - hM5 hCnl; omega) ∈ C := by
         rcases hCn_sub _ (List.getElem_mem (l := Cn) (n := 0) (by clear * - hM5 hCnl; omega)) with he | hm
         · exfalso; have := congrArg _b.deg he; rw [hCn0_4] at this; clear * - this hc0'_3; omega
         · exact hm
       have hO0_n := hCn_4O _ (List.getElem_mem (l := Cn) (n := 0) (by clear * - hM5 hCnl; omega)) hCn0_4
       have hsp_n := _c (Cn[0]'(by clear * - hM5 hCnl; omega)) (fun q hq => (hCnops _ (List.getElem_mem _) q hq).1)
       have hsp_0 := _c (C[0]'(by clear * - hM4 hCl; omega)) (fun q hq => (hCops _ (List.getElem_mem _) q hq).1)
       have hle : (Cn[0]'(by clear * - hM5 hCnl; omega)).dF ≤ (C[0]'(by clear * - hM4 hCl; omega)).dF := by
         rcases List.getElem_of_mem hCn0_C with ⟨i, hi, hi_eq⟩
         cases i with
         | zero => rw [← hi_eq]
         | succ j =>
           have hrel := List.pairwise_iff_getElem.mp hClex 0 (j + 1) (by clear * - hM4 hCl; omega) hi (by omega)
           dsimp only [_o] at hrel; rw [hi_eq] at hrel; clear * - hrel hC0 hCn0_4; omega
       have hge : (C[0]'(by clear * - hM4 hCl; omega)).dF ≤ (Cn[0]'(by clear * - hM5 hCnl; omega)).dF := by
         rcases List.getElem_of_mem hC0_in_Cn with ⟨i, hi, hi_eq⟩
         cases i with
         | zero => rw [hi_eq]
         | succ j =>
           have hrel := List.pairwise_iff_getElem.mp hCnlex 0 (j + 1) (by clear * - hM5 hCnl; omega) hi (by omega)
           dsimp only [_o] at hrel; rw [hi_eq] at hrel; clear * - hrel hC0 hCn0_4; omega
       clear * - hle hge hsp_n hsp_0 hO0_n hC0O hC0u; omega
     have hCn_O : ∀ it ∈ Cn, 0 < _m it → it.deg = 3 ∧ it.u1 ≤ u0c ∧ _m it ≤ Dm1 := fun it hit hOp => by
       rcases hCn_sub it hit with rfl | hm
       · have hc0_O0 := hC4O c0 (List.getElem_mem _) hic4_d
         have hc0_le0 : c0.u1 ≤ u0c := by
           have hrel := List.pairwise_iff_getElem.mp hClex 0 ic4.val (by clear * - hM4 hCl; omega) (by clear * - ic4 hCl; omega) (by clear * - hic4_ge1; omega)
           have hsp0 := _c (C[0]'(by clear * - hM4 hCl; omega)) (fun q hq => (hCops _ (List.getElem_mem _) q hq).1)
           have hsph := _c c0 (fun q hq => (hCops _ (List.getElem_mem _) q hq).1)
           dsimp only [_o] at hrel; dsimp only [c0] at hc0_O0 hsph ⊢; clear * - hrel hC0 hic4_d hC0O hc0_O0 hsp0 hsph hC0u; omega
         exact ⟨hc0'_3, by rw [hc0'_u1]; exact hc0_le0, by dsimp only [Dm1, _b.u1] at *; rw [hc0'_O_raw, hc0_O0]; clear * - ; omega⟩
       · have h := hCO it hm hOp; exact ⟨h.1, h.2.1, by dsimp only [Dm1]; clear * - h; omega⟩
     have hCn_d2 : ∀ z ∈ Cn, z.deg = 2 → _m z = 0 ∧ 1 ≤ z.u1 ∧ z.u1 ≤ u0c + 1 := fun z hz h2 => by
       rcases hCn_sub z hz with rfl | hm
       · exfalso; clear * - hc0'_3 h2; omega
       · exact hCd2 z hm h2
     have hu3_n : ∀ it ∈ Bn, it.deg = 3 → u3_1 ≤ it.u1 := fun it hit h3 => by
       dsimp only [u3_1]; apply max_le
       · exact hu3le it (hBn_sub it hit) h3
       · rcases List.getElem_of_mem (hBn_sub it hit) with ⟨i, hi, rfl⟩
         have hle := hib3_last i (by clear * - hi hBl; omega) h3
         have hspi := _c (B[i]'hi) (fun q hq => by rw [hBop1 _ (List.getElem_mem _) q hq])
         have hspj := _c bj (fun q hq => by rw [hBop1 _ (List.getElem_mem _) q hq])
         have hOi := (_G (B[i]'hi) (hBop1 _ (List.getElem_mem _))).1
         have hOj := (_G bj (hBop1 _ (List.getElem_mem _))).1
         by_cases he : i = ib3.val
         · dsimp only [bj]; simp [he]
         · have hrel := List.pairwise_iff_getElem.mp hBlex i ib3.val hi (by clear * - ib3 hBl; omega) (by clear * - hle he; omega)
           dsimp only [_o] at hrel; dsimp only [bj] at hspj hOj ⊢; clear * - hrel h3 hib3_d hspi hspj hOi hOj; omega
     have hu2_n : ∀ z ∈ Cn, z.deg = 2 → u2_1 ≤ z.u1 := fun z hz h2 => by
       rcases hCn_sub z hz with rfl | hm
       · exfalso; clear * - hc0'_3 h2; omega
       · dsimp only [u2_1]; apply max_le
         · exact hu2le z hm h2
         · rcases List.getElem_of_mem hm with ⟨i, hi, rfl⟩
           by_cases he : i = M - 1
           · dsimp only [cj]; simp [he]
           · have hrel := List.pairwise_iff_getElem.mp hClex i (M - 1) hi (by clear * - hM4 hCl; omega) (by clear * - hi he hCl; omega)
             have hOi := (hCd2 _ (List.getElem_mem _) h2).1
             have hspi := _c (C[i]'hi) (fun q hq => (hCops _ (List.getElem_mem _) q hq).1)
             have hspj := _c cj (fun q hq => (hCops _ (List.getElem_mem _) q hq).1)
             dsimp only [_o] at hrel; dsimp only [cj] at hcj_O0 hspj ⊢; clear * - hrel h2 hCl2 hOi hcj_O0 hspi hspj; omega
     have hDm1_inv : Dm1 ≤ 2 ∨ (Dm1 ≤ 2 + u3_1 + u2_1 ∧ (∃ y ∈ Cn, Dm1 ≤ _m y)) := by
       by_cases h2 : Dm1 ≤ 2
       · exact Or.inl h2
       · right; refine ⟨?_, hDm1_ex (by clear * - h2; omega)⟩
         dsimp only [Dm1, u3_1, u2_1]
         rcases hDm_inv with h2' | ⟨hbd, _⟩
         · clear * - h2'; omega
         · clear * - hbd; omega
     have hBn_4 : (Bn.filter (fun z => decide (4 ≤ z.deg))).length = k5 + k4 := by
       have h1 := congrArg (fun m : Multiset _b => (m.filter (fun z => 4 ≤ z.deg)).card) hBneq
       have hbj_n4 : ¬ (4 ≤ bj.deg) := by dsimp only [bj]; clear * - hib3_d; omega
       simp only [Multiset.filter_cons, Multiset.filter_coe, Multiset.coe_card,
         hbj_n4, ↓reduceIte, Multiset.card_add, Multiset.card_zero] at h1
       rw [← hB_sums.2.2.1]; clear * - h1; omega
     have hBn_3 : (Bn.filter (fun z => decide (3 ≤ z.deg))).length + 1 = k5 + k4 + k3 := by
       have h1 := congrArg (fun m : Multiset _b => (m.filter (fun z => 3 ≤ z.deg)).card) hBneq
       have hbj_3 : 3 ≤ bj.deg := by dsimp only [bj]; clear * - hib3_d; omega
       simp only [Multiset.filter_cons, Multiset.filter_coe, Multiset.coe_card,
         hbj_3, ↓reduceIte, Multiset.card_add, Multiset.card_singleton] at h1
       rw [← hB_sums.2.2.2]; clear * - h1; omega
     have hCn_4 : (Cn.filter (fun z => decide (z.deg = 4))).length + 1 = a4 := by
       have h1 := congrArg (fun m : Multiset _b => (m.filter (fun z => z.deg = 4)).card) hCneq
       have hcj_n4 : ¬ (cj.deg = 4) := by dsimp only [cj]; clear * - hCl2; omega
       have hc0_4' : c0.deg = 4 := hic4_d
       have hc0'_n4 : ¬ (c0'.deg = 4) := by clear * - hc0'_3; omega
       simp only [Multiset.filter_cons, Multiset.filter_coe, Multiset.coe_card,
         hcj_n4, hc0_4', hc0'_n4, ↓reduceIte, Multiset.card_add, Multiset.card_singleton, Multiset.card_zero] at h1
       dsimp only [a4]; clear * - h1; omega
     have hCn_3 : (Cn.filter (fun z => decide (3 ≤ z.deg))).length = a4 + a3 := by
       have h1 := congrArg (fun m : Multiset _b => (m.filter (fun z => 3 ≤ z.deg)).card) hCneq
       have hcj_n3 : ¬ (3 ≤ cj.deg) := by dsimp only [cj]; clear * - hCl2; omega
       have hc0_3 : 3 ≤ c0.deg := by dsimp only [c0]; clear * - hic4_d; omega
       have hc0'_3' : 3 ≤ c0'.deg := by clear * - hc0'_3; omega
       simp only [Multiset.filter_cons, Multiset.filter_coe, Multiset.coe_card,
         hcj_n3, hc0_3, hc0'_3', ↓reduceIte, Multiset.card_add, Multiset.card_singleton, Multiset.card_zero] at h1
       rw [← hC_sums.2.2]; clear * - h1; omega
     have hCn_2 : (Cn.filter (fun z => decide (z.deg = 2))).length + 1 = a2 := by
       have h1 := congrArg (fun m : Multiset _b => (m.filter (fun z => z.deg = 2)).card) hCneq
       have hcj_2 : cj.deg = 2 := hCl2
       have hc0_n2 : ¬ (c0.deg = 2) := by dsimp only [c0]; clear * - hic4_d; omega
       have hc0'_n2 : ¬ (c0'.deg = 2) := by clear * - hc0'_3; omega
       simp only [Multiset.filter_cons, Multiset.filter_coe, Multiset.coe_card,
         hcj_2, hc0_n2, hc0'_n2, ↓reduceIte, Multiset.card_add, Multiset.card_singleton, Multiset.card_zero] at h1
       dsimp only [a2]; clear * - h1; omega
     have h3le_n : (Cn.filter (fun z => decide (3 ≤ z.deg))).length ≤ (Bn.filter (fun z => decide (3 ≤ z.deg))).length := by
       clear * - hCn_3 hBn_3 hsr_c1 hca2_ub hC_sums hsr_gt hdcap_int_eq ha4_ge2 hk5_pos hb1; omega
     have h4le_n : (Bn.filter (fun z => decide (4 ≤ z.deg))).length ≤ (Cn.filter (fun z => decide (z.deg = 4))).length := by
       clear * - hBn_4 hCn_4 ha4_ge2 hb1; omega
     have hca2_n : 3 + (sr - (bj.deg - 2)) + (Cn.filter (fun z => decide (z.deg = 2))).length ≤ M - 1 + c₁ := by
       dsimp only [bj]; rw [hib3_d]; clear * - hca2_ub hCn_2 hsr_ge1 ha2_pos hM4; omega
     have hsr_ge_int_n : _v Bn Cn ≤ sr - (bj.deg - 2) := by
       have hBnpw := _z hBnlex
       have hCnpw := _z hCnlex
       have hcap_le : _v Bn Cn ≤ (k5 + k4) + (a4 + a3) - 2 := by
         have h1 : ∀ (L1 L2 : List _b), L1.length = L2.length → (∀ it ∈ L2, it.deg ≤ 4) →
             ((L1.zip L2).map (fun x : _b × _b => min (x.1.deg - 2) (x.2.deg - 2))).sum ≤
             (L1.filter (fun z => decide (4 ≤ z.deg))).length + (L2.filter (fun z => decide (3 ≤ z.deg))).length := by
           intro L1 L2 hlen hL2; induction L1 generalizing L2 with
           | nil => cases L2 with | nil => simp | cons _ _ => simp at hlen
           | cons a t1 ih1 =>
             cases L2 with | nil => simp at hlen | cons b t2 =>
               have ihr := ih1 t2 (by simp at hlen; omega) (fun x hx => hL2 x (List.mem_cons_of_mem b hx))
               have hb4 : b.deg ≤ 4 := hL2 b (by simp)
               simp only [List.zip_cons_cons, List.map_cons, List.sum_cons, List.filter_cons]
               by_cases h4a : 4 ≤ a.deg <;> by_cases h3b : 3 ≤ b.deg <;> (simp [h4a, h3b]; clear * - ihr h4a h3b hb4; omega)
         have hall := h1 Bn Cn (by rw [hBnl, hCnl]) (fun it hit => (hCn_rng it hit).2)
         rw [hBn_4, hCn_3] at hall
         have hcap_sub : ∀ (L1 L2 : List _b), (hL1 : L1.length = M - 1) → (hL2 : L2.length = M - 1) →
             (L1[0]'(by clear * - hM5 hL1; omega)).deg = 5 → (L2[0]'(by clear * - hM5 hL2; omega)).deg = 4 →
             _v L1 L2 + 2 = ((L1.zip L2).map (fun x : _b × _b => min (x.1.deg - 2) (x.2.deg - 2))).sum := by
           intro L1 L2 hL1 hL2 h10 h20
           cases L1 with
           | nil => simp at hL1; clear * - hM5 hL1; omega
           | cons b0 btl =>
             cases L2 with
             | nil => simp at hL2; clear * - hM5 hL2; omega
             | cons c0 ctl =>
               simp only [List.getElem_cons_zero] at h10 h20
               dsimp only [_v]; simp only [List.tail_cons, List.zip_cons_cons, List.map_cons, List.sum_cons, h10, h20]
               omega
         have hcap_eq := hcap_sub Bn Cn hBnl hCnl hBn0_5 hCn0_4
         clear * - hall hcap_eq; omega
       dsimp only [bj]; rw [hib3_d]; clear * - hcap_le hdcap_int_eq hsr_gt; omega
     rcases ih Bn Cn (by clear * - hMk hM4; omega) (by clear * - hM5; omega) hb1 hc1 hDm1_pos hBnl hCnl
         hBnlex hCnlex hBnall hCnall (fun it hit => hBrng it (hBn_sub it hit)) hBn0_5 hBnl2
         (fun z hz h2 => hB2cl z (hBn_sub z hz) h2) hBnop1 hCn_rng hCn0_4 hCn0_u
         (hCn_4O _ (List.getElem_mem _) hCn0_4) hCn_4O hCnops hCn_O hCn_d2 hu3_n hu2_n hDm1_inv
         h3le_n h4le_n hca2_n hubBn hs1n hs2n hsrcn hsrbn hsr_ge_int_n
         (fun _ => by clear * - hk3n hk3_ge3; omega) with
       ⟨Bf, Cf, Mf, srf, Dmf, u3f, u2f, hMf4, hMfle, hBfl, hCfl, hDmf1, hBflex, hCflex, hBfall, hCfall,
        hBfrng, hBf0, hBfl2, hBf2cl, hBfop1, hCfrng, hCf0, hCf0u, hCf0O, hCfops, hCfO, hCfd2, hCfl2,
        hk3f, hu3f, hu2f, hDmf_inv, hubBf, hs1f, hs2f, hwmf, hcmf, hdsf, hdff, hsrcf, hsrbf, hc1_ge2, hdonef⟩
     exact ⟨Bf, Cf, Mf, srf, Dmf, u3f, u2f, hMf4, by clear * - hMfle hM4; omega, hBfl, hCfl, hDmf1,
       hBflex, hCflex, hBfall, hCfall, hBfrng, hBf0, hBfl2, hBf2cl, hBfop1, hCfrng, hCf0, hCf0u, hCf0O,
       hCfops, hCfO, hCfd2, hCfl2, hk3f, hu3f, hu2f, hDmf_inv, hubBf, hs1f, hs2f, hwmf.trans hwmn,
       hcmf.trans hcmn, by clear * - hdsf hdsn; omega, by clear * - hdff hdf_n hM4; omega, hsrcf, hsrbf, hc1_ge2, hdonef⟩

private lemma _aU {Mf p q t b₁ c₁ Dmf u0c u3f u2f eb0 ec0 : ℕ}
   (hMf4 : 4 ≤ Mf) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
   (hMt1' : Mf + 1 ≤ t) (_hb1 : 1 ≤ b₁) (hb1_ge2 : 2 ≤ b₁) (hc1 : 1 ≤ c₁) (hDm3 : 3 ≤ Dmf)
   (Bf Cf : List _b) (hBfl : Bf.length = Mf) (hCfl : Cf.length = Mf)
   (hCflex : List.Pairwise _o Cf)
   (hBfrng : ∀ it ∈ Bf, 2 ≤ it.deg ∧ it.deg ≤ 5)
   (hBf2cl : ∀ z ∈ Bf, z.deg = 2 → z.ops = [])
   (hBfop1 : ∀ it ∈ Bf, ∀ op ∈ it.ops, _j op = 1)
   (hCfrng : ∀ it ∈ Cf, 2 ≤ it.deg ∧ it.deg ≤ 4)
   (hCf0 : (Cf[0]'(by clear * - hMf4 hCfl; omega)).deg = 4)
   (hCf0u : (Cf[0]'(by clear * - hMf4 hCfl; omega)).u1 = u0c)
   (hCf0O : _m (Cf[0]'(by clear * - hMf4 hCfl; omega)) = 0)
   (hCfops : ∀ it ∈ Cf, ∀ op ∈ it.ops, 1 ≤ _j op ∧ _j op ≤ Dmf)
   (hCfd2 : ∀ z ∈ Cf, z.deg = 2 → _m z = 0 ∧ 1 ≤ z.u1 ∧ z.u1 ≤ u0c + 1)
   (hCfl2 : (Cf[Mf - 1]'(by clear * - hMf4 hCfl; omega)).deg = 2)
   (hk3f : 2 ≤ (Bf.filter (fun z => decide (z.deg = 3))).length)
   (hu3f : ∀ it ∈ Bf, it.deg = 3 → u3f ≤ it.u1)
   (hu2f : ∀ z ∈ Cf, z.deg = 2 → u2f ≤ z.u1)
   (hDm_le : Dmf ≤ 2 + u3f + u2f)
   (hsum_f' : p + q + t = (2 * Mf + 1) + _a Bf + _a Cf + c₁ + b₁)
   (hDc_ge : _n Cf + Dmf ≤ _a Cf)
   (h2u3_Db : 2 * u3f ≤ _a Bf)
   (_hCap_df : 3 * Dmf - 2 ≤ c₁ + b₁ + _a Bf + _a Cf)
   (ib : Fin Mf) (hib_deg3 : 3 ≤ (Bf[ib.val]'(by clear * - ib hBfl; omega)).deg)
   (hib_max : ∀ i ∈ Finset.univ.filter (fun i : Fin Mf => 3 ≤ (Bf[i.val]'(by clear * - i hBfl; omega)).deg),
     (Bf[i.val]'(by clear * - i hBfl; omega)).dF ≤ (Bf[ib.val]'(by clear * - ib hBfl; omega)).dF)
   (ic_max : Fin Mf) (hicm_mem : ic_max ∈ Finset.univ.filter (fun i : Fin Mf => 3 ≤ (Cf[i.val]'(by clear * - i hCfl; omega)).deg))
   (hicm_max : ∀ i ∈ Finset.univ.filter (fun i : Fin Mf => 3 ≤ (Cf[i.val]'(by clear * - i hCfl; omega)).deg),
     (Cf[i.val]'(by clear * - i hCfl; omega)).dF ≤ (Cf[ic_max.val]'(by clear * - ic_max hCfl; omega)).dF)
   (di ebi eci : List ℕ) (hdil : di.length = Mf - 1) (hebl : ebi.length = Mf - 1) (hecl : eci.length = Mf - 1)
   (hdi_at : ∀ i (hi : i < Mf - 1), di[i]'(by clear * - hi hdil; omega) =
     min ((Bf[i + 1]'(by clear * - hi hBfl; omega)).deg - 2) ((Cf[i + 1]'(by clear * - hi hCfl; omega)).deg - 2))
   (hebt : eb0 + ebi.sum = b₁) (hect : ec0 + eci.sum = c₁) :
   let B_sw := Bf.swap 0 ib.val
   let ic : Fin Mf := if (Cf[0]'(by clear * - hMf4 hCfl; omega)).dF + Dmf < (Cf[ic_max.val]'(by clear * - ic_max hCfl; omega)).dF then ic_max else ⟨0, by clear * - hMf4; omega⟩
   let C_sw := Cf.swap 0 ic.val
   ∀ (hBswl : B_sw.length = Mf) (hCswl : C_sw.length = Mf),
   (B_sw : Multiset _b) = (Bf : Multiset _b) →
   (C_sw : Multiset _b) = (Cf : Multiset _b) →
   B_sw[0]'(by clear * - hMf4 hBswl; omega) = Bf[ib.val]'(by clear * - ib hBfl; omega) →
   C_sw[0]'(by clear * - hMf4 hCswl; omega) = Cf[ic.val]'(by clear * - ic hCfl; omega) →
   _a B_sw = _a Bf → _a C_sw = _a Cf →
   (∀ i (hi : i < Mf - 1),
     2 + di[i]'(by clear * - hi hdil; omega) + (if i = (⟨0, by clear * - hMf4; omega⟩ : Fin (Mf - 1)).val then 0 else 0) +
       ebi[i]'(by clear * - hi hebl; omega) = (B_sw[i + 1]'(by clear * - hi hBswl; omega)).deg ∧
     2 + di[i]'(by clear * - hi hdil; omega) + (if i = (⟨0, by clear * - hMf4; omega⟩ : Fin (Mf - 1)).val then 0 else 0) +
       eci[i]'(by clear * - hi hecl; omega) = (C_sw[i + 1]'(by clear * - hi hCswl; omega)).deg) →
   ∀ u : Fin (Mf - 1), 1 + ((B_sw[u.val + 1]'(by clear * - u hBswl; omega)).dF +
     (C_sw[u.val + 1]'(by clear * - u hCswl; omega)).dF) +
     (ebi[u.val]'(by clear * - u hebl; omega) + eci[u.val]'(by clear * - u hecl; omega)) ≤ (t - Mf) + q - 1 := by
 intro B_sw ic C_sw hBswl hCswl hBswms hCswms hBsw0 hCsw0 hBsw_df hCsw_df hpt u
 have hBsw_sub : ∀ it ∈ B_sw, it ∈ Bf := fun it hit => Multiset.mem_coe.mp (hBswms ▸ Multiset.mem_coe.mpr hit)
 have hCsw_sub : ∀ it ∈ C_sw, it ∈ Cf := fun it hit => Multiset.mem_coe.mp (hCswms ▸ Multiset.mem_coe.mpr hit)
 have h3pq : 3 * ((t - p) + q) ≥ p + q + t := by clear * - hpq hqt; omega
 have hsum_dF2 : ∀ (L : List _b) (hL : L.length = Mf) (i j : Fin Mf), i ≠ j →
     (L[i.val]'(by clear * - i hL; omega)).dF + (L[j.val]'(by clear * - j hL; omega)).dF ≤ _a L := fun L hL i j hij => by
   have h1 : (L.map _b.dF).sum = ∑ k : Fin Mf, (L[k.val]'(by clear * - k hL; omega)).dF := by
     rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hL]); intro k hk _; simp
   dsimp only [_a]; rw [h1]
   have hle := Finset.sum_le_sum_of_subset (f := fun k : Fin Mf => (L[k.val]'(by clear * - k hL; omega)).dF)
     (Finset.subset_univ ({i, j} : Finset (Fin Mf)))
   rw [Finset.sum_pair hij] at hle; exact hle
 have h2Bu : 2 * (B_sw[u.val + 1]'(by clear * - u hBswl; omega)).dF ≤ _a Bf := by
   by_cases h3 : 3 ≤ (B_sw[u.val + 1]'(by clear * - u hBswl; omega)).deg
   · have hle0 : (B_sw[u.val + 1]'(by clear * - u hBswl; omega)).dF ≤ (B_sw[0]'(by clear * - hMf4 hBswl; omega)).dF := by
       rcases List.getElem_of_mem (hBsw_sub _ (List.getElem_mem (l := B_sw) (n := u.val + 1) (by clear * - u hBswl; omega))) with ⟨j, hj, hj_eq⟩
       rw [hBsw0, ← hj_eq]; exact hib_max ⟨j, by clear * - hj hBfl; omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; rw [hj_eq]; exact h3⟩)
     have h2s := hsum_dF2 B_sw hBswl ⟨0, by clear * - hMf4; omega⟩ ⟨u.val + 1, by clear * - u; omega⟩ (by intro h; simp at h)
     dsimp only at h2s; rw [hBsw_df] at h2s; clear * - hle0 h2s; omega
   · have h2 : (B_sw[u.val + 1]'(by clear * - u hBswl; omega)).deg = 2 := by
       have := (hBfrng _ (hBsw_sub _ (List.getElem_mem (l := B_sw) (n := u.val + 1) (by clear * - u hBswl; omega)))).1; clear * - this h3; omega
     simp [_b.dF, hBf2cl _ (hBsw_sub _ (List.getElem_mem (l := B_sw) (n := u.val + 1) (by clear * - u hBswl; omega))) h2, _y]
 have hebu_le := List.le_sum_of_mem (List.getElem_mem (l := ebi) (n := u.val) (by clear * - u hebl; omega))
 have hecu_le := List.le_sum_of_mem (List.getElem_mem (l := eci) (n := u.val) (by clear * - u hecl; omega))
 have hptu := hpt u.val u.isLt; simp only [ite_self, add_zero] at hptu
 have hW3 : ebi[u.val]'(by clear * - u hebl; omega) + eci[u.val]'(by clear * - u hecl; omega) ≤ 3 := by
   have hdi_def : di[u.val]'(by clear * - u hdil; omega) = min ((Bf[u.val + 1]'(by clear * - u hBfl; omega)).deg - 2) ((Cf[u.val + 1]'(by clear * - u hCfl; omega)).deg - 2) := by
     exact hdi_at u.val u.isLt
   have hbu_le5 := (hBfrng _ (hBsw_sub _ (List.getElem_mem (l := B_sw) (n := u.val + 1) (by clear * - u hBswl; omega)))).2
   have hcu_le4 := (hCfrng _ (hCsw_sub _ (List.getElem_mem (l := C_sw) (n := u.val + 1) (by clear * - u hCswl; omega)))).2
   have hb_orig_2 := (hBfrng _ (List.getElem_mem (l := Bf) (n := u.val + 1) (by clear * - u hBfl; omega))).1
   have hc_orig_2 := (hCfrng _ (List.getElem_mem (l := Cf) (n := u.val + 1) (by clear * - u hCfl; omega))).1
   by_cases h1 : 3 ≤ (Bf[u.val + 1]'(by clear * - u hBfl; omega)).deg ∧ 3 ≤ (Cf[u.val + 1]'(by clear * - u hCfl; omega)).deg
   · rw [hdi_def] at hptu; clear * - hptu h1 hbu_le5 hcu_le4; omega
   · rcases not_and_or.mp h1 with hb2 | hc2
     · have hbo2 : (Bf[u.val + 1]'(by clear * - u hBfl; omega)).deg = 2 := by clear * - hb2 hb_orig_2; omega
       have hne_ib : u.val + 1 ≠ ib.val := fun he => by
         have hEq : Bf[u.val + 1]'(by clear * - u hBfl; omega) = Bf[ib.val]'(by clear * - ib hBfl; omega) := by congr 1
         rw [hEq] at hbo2; clear * - hbo2 hib_deg3; omega
       have hBsw_2 : (B_sw[u.val + 1]'(by clear * - u hBswl; omega)).deg = 2 := by
         dsimp only [B_sw]; rw [List.getElem_swap_of_ne (by omega) hne_ib]; exact hbo2
       clear * - hptu hBsw_2 hcu_le4; omega
     · have hco2 : (Cf[u.val + 1]'(by clear * - u hCfl; omega)).deg = 2 := by clear * - hc2 hc_orig_2; omega
       have hne_ic : u.val + 1 ≠ ic.val := fun he => by
         have hic3 : 3 ≤ (Cf[ic.val]'(by clear * - ic hCfl; omega)).deg := by
           dsimp only [ic]; split_ifs
           · exact (Finset.mem_filter.mp hicm_mem).2
           · dsimp only; clear * - hCf0; omega
         have hEq : Cf[u.val + 1]'(by clear * - u hCfl; omega) = Cf[ic.val]'(by clear * - ic hCfl; omega) := by congr 1
         rw [hEq] at hco2; clear * - hco2 hic3; omega
       have hCsw_2 : (C_sw[u.val + 1]'(by clear * - u hCswl; omega)).deg = 2 := by
         dsimp only [C_sw]; rw [List.getElem_swap_of_ne (by omega) hne_ic]; exact hco2
       clear * - hptu hCsw_2 hbu_le5; omega
 have hC0u := hsum_dF2 C_sw hCswl ⟨0, by clear * - hMf4; omega⟩ ⟨u.val + 1, by clear * - u; omega⟩ (by intro h; simp at h)
 dsimp only at hC0u; rw [hCsw_df] at hC0u
 by_cases hcu3 : 3 ≤ (C_sw[u.val + 1]'(by clear * - u hCswl; omega)).deg
 · by_cases hbig : (Cf[0]'(by clear * - hMf4 hCfl; omega)).dF + Dmf < (Cf[ic_max.val]'(by clear * - ic_max hCfl; omega)).dF
   · have hCu_le0 : (C_sw[u.val + 1]'(by clear * - u hCswl; omega)).dF ≤ (C_sw[0]'(by clear * - hMf4 hCswl; omega)).dF := by
       rcases List.getElem_of_mem (hCsw_sub _ (List.getElem_mem (l := C_sw) (n := u.val + 1) (by clear * - u hCswl; omega))) with ⟨j, hj, hj_eq⟩
       rw [hCsw0, ← hj_eq]; simp only [ic, hbig, ↓reduceIte]
       exact hicm_max ⟨j, by clear * - hj hCfl; omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; rw [hj_eq]; exact hcu3⟩)
     clear * - hMf4 hp2 hpq hq3 hqt hMt1' hb1_ge2 hc1 hDm3 hsum_f' h3pq hDc_ge h2Bu hC0u hCu_le0 hebu_le hecu_le hebt hect hW3; omega
   · have hic0 : ic.val = 0 := by simp [ic, hbig]
     have hCsw_eq : C_sw = Cf := by simp [C_sw, hic0]
     have hCu_le : (C_sw[u.val + 1]'(by clear * - u hCswl; omega)).dF ≤ (C_sw[0]'(by clear * - hMf4 hCswl; omega)).dF + Dmf := by
       rcases List.getElem_of_mem (hCsw_sub _ (List.getElem_mem (l := C_sw) (n := u.val + 1) (by clear * - u hCswl; omega))) with ⟨j, hj, hj_eq⟩
       have h1 := hicm_max ⟨j, by clear * - hj hCfl; omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; rw [hj_eq]; exact hcu3⟩)
       dsimp only at h1; rw [hCsw0, ← hj_eq]; simp only [hic0]; clear * - h1 hbig; omega
     by_cases hcu3_eq : (C_sw[u.val + 1]'(by clear * - u hCswl; omega)).deg = 3
     · have hu_ne_last : u.val + 1 ≠ Mf - 1 := fun he => by
         have hEq : Cf[u.val + 1]'(by clear * - u hCfl; omega) = Cf[Mf - 1]'(by clear * - hMf4 hCfl; omega) := by congr 1
         have h3 : (Cf[u.val + 1]'(by clear * - u hCfl; omega)).deg = 3 := by simpa [hCsw_eq] using hcu3_eq
         rw [hEq] at h3; clear * - h3 hCfl2; omega
       have hC0u_last : (C_sw[0]'(by clear * - hMf4 hCswl; omega)).dF +
           (C_sw[u.val + 1]'(by clear * - u hCswl; omega)).dF + (Cf[Mf - 1]'(by clear * - hMf4 hCfl; omega)).dF ≤ _a Cf := by
         have h1 : (Cf.map _b.dF).sum = ∑ k : Fin Mf, (Cf[k.val]'(by clear * - k hCfl; omega)).dF := by
           rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hCfl]); intro k hk _; simp
         let s3 : Finset (Fin Mf) := {⟨0, by clear * - hMf4; omega⟩, ⟨u.val + 1, by clear * - u; omega⟩, ⟨Mf - 1, by clear * - hMf4; omega⟩}
         have hle := Finset.sum_le_sum_of_subset (f := fun k : Fin Mf => (Cf[k.val]'(by clear * - k hCfl; omega)).dF) (Finset.subset_univ s3)
         have hs3 : ∑ k ∈ s3, (Cf[k.val]'(by clear * - k hCfl; omega)).dF =
             (Cf[0]'(by clear * - hMf4 hCfl; omega)).dF + (Cf[u.val + 1]'(by clear * - u hCfl; omega)).dF +
             (Cf[Mf - 1]'(by clear * - hMf4 hCfl; omega)).dF := by
           dsimp only [s3]
           rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨fun h => by have := congrArg Fin.val h; simp at this, fun h => by have := congrArg Fin.val h; simp at this; clear * - this hMf4; omega⟩),
             Finset.sum_pair (fun h => hu_ne_last (congrArg Fin.val h))]
           dsimp only; omega
         dsimp only [_a]; rw [h1]; rw [hs3] at hle
         simpa [hCsw_eq] using hle
       have hlast_u : 1 ≤ (Cf[Mf - 1]'(by clear * - hMf4 hCfl; omega)).dF ∧ u2f ≤ (Cf[Mf - 1]'(by clear * - hMf4 hCfl; omega)).dF := by
         have h1 := (hCfd2 _ (List.getElem_mem (l := Cf) (n := Mf - 1) (by clear * - hMf4 hCfl; omega)) hCfl2).2.1
         have h2 := hu2f _ (List.getElem_mem (l := Cf) (n := Mf - 1) (by clear * - hMf4 hCfl; omega)) hCfl2
         have hsp := _c (Cf[Mf - 1]'(by clear * - hMf4 hCfl; omega)) (fun q hq => (hCfops _ (List.getElem_mem _) q hq).1)
         dsimp only [_b.u1] at h1 h2 hsp; exact ⟨by clear * - h1 hsp; omega, by clear * - h2 hsp; omega⟩
       have hsp0 := _c (Cf[0]'(by clear * - hMf4 hCfl; omega)) (fun q hq => (hCfops _ (List.getElem_mem _) q hq).1)
       have hCsw0_dF : (C_sw[0]'(by clear * - hMf4 hCswl; omega)).dF = u0c := by
         have h0 : (Cf[0]'(by clear * - hMf4 hCfl; omega)).dF = u0c := by
           dsimp only [_b.u1] at hsp0 hCf0u; clear * - hsp0 hCf0u hCf0O; omega
         simpa [hCsw_eq] using h0
       have hDc_u0_u2 : u0c + 1 + Dmf ≤ _a Cf ∧ u0c + u2f + Dmf ≤ _a Cf := by
         have h2s : (Cf[0]'(by clear * - hMf4 hCfl; omega)).u1 + (Cf[Mf - 1]'(by clear * - hMf4 hCfl; omega)).u1 ≤ _n Cf := by
           have h1 : (Cf.map _D).sum = ∑ k : Fin Mf, (Cf[k.val]'(by clear * - k hCfl; omega)).u1 := by
             rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by clear * - hCfl; simp [hCfl]); intro k hk _; simp [_b.u1]
           dsimp only [_n]; rw [h1]
           have hle := Finset.sum_le_sum_of_subset (f := fun k : Fin Mf => (Cf[k.val]'(by clear * - k hCfl; omega)).u1)
             (Finset.subset_univ ({⟨0, by clear * - hMf4; omega⟩, ⟨Mf - 1, by clear * - hMf4; omega⟩} : Finset (Fin Mf)))
           rw [Finset.sum_pair (by intro h; have := congrArg Fin.val h; simp at this; clear * - this hMf4; omega)] at hle; exact hle
         have h1 := (hCfd2 _ (List.getElem_mem (l := Cf) (n := Mf - 1) (by clear * - hMf4 hCfl; omega)) hCfl2).2.1
         have h2 := hu2f _ (List.getElem_mem (l := Cf) (n := Mf - 1) (by clear * - hMf4 hCfl; omega)) hCfl2
         exact ⟨by clear * - h2s hCf0u h1 hDc_ge; omega, by clear * - h2s hCf0u h2 hDc_ge; omega⟩
       have hdi_def : di[u.val]'(by clear * - u hdil; omega) = min ((Bf[u.val + 1]'(by clear * - u hBfl; omega)).deg - 2) ((Cf[u.val + 1]'(by clear * - u hCfl; omega)).deg - 2) := by
         exact hdi_at u.val u.isLt
       have hcf_u3 : (Cf[u.val + 1]'(by clear * - u hCfl; omega)).deg = 3 := by simpa [hCsw_eq] using hcu3_eq
       by_cases hbf_u3 : 3 ≤ (Bf[u.val + 1]'(by clear * - u hBfl; omega)).deg
       · have hdi_1 : di[u.val]'(by clear * - u hdil; omega) = 1 := by rw [hdi_def, hcf_u3]; clear * - hbf_u3; omega
         have hecu_0 : eci[u.val]'(by clear * - u hecl; omega) = 0 := by clear * - hptu hcu3_eq hdi_1; omega
         have hbu_le5 := (hBfrng _ (hBsw_sub _ (List.getElem_mem (l := B_sw) (n := u.val + 1) (by clear * - u hBswl; omega)))).2
         have hebu_le2 : ebi[u.val]'(by clear * - u hebl; omega) ≤ 2 := by clear * - hptu hdi_1 hbu_le5; omega
         have hBu_u3 : ebi[u.val]'(by clear * - u hebl; omega) = 2 →
             (B_sw[u.val + 1]'(by clear * - u hBswl; omega)).dF + 2 * u3f ≤ _a Bf := fun heb2 => by
           have hBsw_5 : (B_sw[u.val + 1]'(by clear * - u hBswl; omega)).deg = 5 := by clear * - hptu hdi_1 heb2; omega
           have hS3_sw : 1 < (Finset.univ.filter (fun k : Fin Mf => (B_sw[k.val]'(by clear * - k hBswl; omega)).deg = 3)).card := by
             have hlen_eq : (B_sw.filter (fun z => decide (z.deg = 3))).length = (Bf.filter (fun z => decide (z.deg = 3))).length := by
               have h := congrArg (fun m : Multiset _b => (m.filter (fun z => z.deg = 3)).card) hBswms
               simpa only [Multiset.filter_coe, Multiset.coe_card] using h
             have hof : B_sw = List.ofFn (fun k : Fin Mf => B_sw[k.val]'(by clear * - k hBswl; omega)) := by
               apply List.ext_getElem (by simp [hBswl]); intro k hk _; simp
             have hlen : (B_sw.filter (fun z => decide (z.deg = 3))).length =
                 (Finset.univ.filter (fun k : Fin Mf => (B_sw[k.val]'(by clear * - k hBswl; omega)).deg = 3)).card := by
               conv_lhs => rw [hof]
               rw [List.ofFn_eq_map, List.filter_map, List.length_map, ← List.toFinset_card_of_nodup ((List.nodup_finRange Mf).filter _)]
               congr 1; ext k; simp [Function.comp]
             clear * - hk3f hlen_eq hlen; omega
           rcases Finset.one_lt_card.mp hS3_sw with ⟨i1, hi1, i2, hi2, hne12⟩
           have h1d := (Finset.mem_filter.mp hi1).2; have h2d := (Finset.mem_filter.mp hi2).2
           have hu_ne1 : (⟨u.val + 1, by clear * - u; omega⟩ : Fin Mf) ≠ i1 := fun he => by
             have hEq : B_sw[u.val + 1]'(by clear * - u hBswl; omega) = B_sw[i1.val]'(by clear * - i1 hBswl; omega) := by congr 1; exact congrArg Fin.val he
             rw [hEq] at hBsw_5; clear * - hBsw_5 h1d; omega
           have hu_ne2 : (⟨u.val + 1, by clear * - u; omega⟩ : Fin Mf) ≠ i2 := fun he => by
             have hEq : B_sw[u.val + 1]'(by clear * - u hBswl; omega) = B_sw[i2.val]'(by clear * - i2 hBswl; omega) := by congr 1; exact congrArg Fin.val he
             rw [hEq] at hBsw_5; clear * - hBsw_5 h2d; omega
           have h1u := hu3f _ (hBsw_sub _ (List.getElem_mem _)) h1d
           have h2u := hu3f _ (hBsw_sub _ (List.getElem_mem _)) h2d
           have hsp1 := _c (B_sw[i1.val]'(by clear * - i1 hBswl; omega)) (fun q hq => by rw [hBfop1 _ (hBsw_sub _ (List.getElem_mem _)) q hq])
           have hsp2 := _c (B_sw[i2.val]'(by clear * - i2 hBswl; omega)) (fun q hq => by rw [hBfop1 _ (hBsw_sub _ (List.getElem_mem _)) q hq])
           have h1sum : (B_sw.map _b.dF).sum = ∑ k : Fin Mf, (B_sw[k.val]'(by clear * - k hBswl; omega)).dF := by
             rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hBswl]); intro k hk _; simp
           let s3 : Finset (Fin Mf) := {⟨u.val + 1, by clear * - u; omega⟩, i1, i2}
           have hle := Finset.sum_le_sum_of_subset (f := fun k : Fin Mf => (B_sw[k.val]'(by clear * - k hBswl; omega)).dF) (Finset.subset_univ s3)
           have hs3 : ∑ k ∈ s3, (B_sw[k.val]'(by clear * - k hBswl; omega)).dF =
               (B_sw[u.val + 1]'(by clear * - u hBswl; omega)).dF + (B_sw[i1.val]'(by clear * - i1 hBswl; omega)).dF +
               (B_sw[i2.val]'(by clear * - i2 hBswl; omega)).dF := by
             dsimp only [s3]
             rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hu_ne1, hu_ne2⟩),
               Finset.sum_pair hne12]; dsimp only; omega
           rw [← hBsw_df]; dsimp only [_a]; rw [h1sum]; rw [hs3] at hle
           dsimp only [_b.u1] at h1u h2u hsp1 hsp2; clear * - hle h1u h2u hsp1 hsp2; omega
         by_cases heb2 : ebi[u.val]'(by clear * - u hebl; omega) = 2
         · have hBu3 := hBu_u3 heb2
           clear * - hMf4 hp2 hpq hq3 hqt hMt1' hb1_ge2 hc1 hDm3 hsum_f' hDm_le h2u3_Db h2Bu hBu3 hC0u_last hCu_le hlast_u hDc_u0_u2 hCsw0_dF heb2 hecu_0; omega
         · clear * - hMf4 hp2 hpq hq3 hqt hMt1' hb1_ge2 hc1 hDm3 hsum_f' hDm_le h2u3_Db h2Bu hC0u_last hCu_le hlast_u hDc_u0_u2 hCsw0_dF hebu_le2 heb2 hecu_0; omega
       · have hbo2 : (Bf[u.val + 1]'(by clear * - u hBfl; omega)).deg = 2 := by
           have := (hBfrng _ (List.getElem_mem (l := Bf) (n := u.val + 1) (by clear * - u hBfl; omega))).1; clear * - this hbf_u3; omega
         have hne_ib : u.val + 1 ≠ ib.val := fun he => by
           have hEq : Bf[u.val + 1]'(by clear * - u hBfl; omega) = Bf[ib.val]'(by clear * - ib hBfl; omega) := by congr 1
           rw [hEq] at hbo2; clear * - hbo2 hib_deg3; omega
         have hBsw_2 : (B_sw[u.val + 1]'(by clear * - u hBswl; omega)).deg = 2 := by
           dsimp only [B_sw]; rw [List.getElem_swap_of_ne (by omega) hne_ib]; exact hbo2
         have hebu_0 : ebi[u.val]'(by clear * - u hebl; omega) = 0 := by clear * - hptu hBsw_2; omega
         have hecu_1 : eci[u.val]'(by clear * - u hecl; omega) ≤ 1 := by clear * - hptu hcu3_eq; omega
         clear * - hMf4 hp2 hpq hq3 hqt hMt1' hb1_ge2 hc1 hDm3 hsum_f' hDm_le h2u3_Db h2Bu hC0u_last hCu_le hlast_u hDc_u0_u2 hCsw0_dF hebu_0 hecu_1; omega
     · have hcu4 : (Cf[u.val + 1]'(by clear * - u hCfl; omega)).deg = 4 := by
         have hle4 := (hCfrng _ (List.getElem_mem (l := Cf) (n := u.val + 1) (by clear * - u hCfl; omega))).2
         have hge3 : 3 ≤ (Cf[u.val + 1]'(by clear * - u hCfl; omega)).deg := by simpa [hCsw_eq] using hcu3
         have hne3 : (Cf[u.val + 1]'(by clear * - u hCfl; omega)).deg ≠ 3 := by simpa [hCsw_eq] using hcu3_eq
         clear * - hle4 hge3 hne3; omega
       have hCu_le0 : (C_sw[u.val + 1]'(by clear * - u hCswl; omega)).dF ≤ (C_sw[0]'(by clear * - hMf4 hCswl; omega)).dF := by
         have hrel := List.pairwise_iff_getElem.mp hCflex 0 (u.val + 1) (by clear * - hMf4 hCfl; omega) (by clear * - u hCfl; omega) (by omega)
         dsimp only [_o] at hrel; simpa [hCsw_eq] using (show (Cf[u.val + 1]'(by clear * - u hCfl; omega)).dF ≤ (Cf[0]'(by clear * - hMf4 hCfl; omega)).dF by clear * - hrel hCf0 hcu4; omega)
       clear * - hMf4 hp2 hpq hq3 hqt hMt1' hb1_ge2 hc1 hDm3 hsum_f' h3pq hDc_ge h2Bu hC0u hCu_le0 hebu_le hecu_le hebt hect hW3; omega
 · have hcu2 : (C_sw[u.val + 1]'(by clear * - u hCswl; omega)).deg = 2 := by
     have := (hCfrng _ (hCsw_sub _ (List.getElem_mem (l := C_sw) (n := u.val + 1) (by clear * - u hCswl; omega)))).1; clear * - this hcu3; omega
   have hecu0 : eci[u.val]'(by clear * - u hecl; omega) = 0 := by clear * - hptu hcu2; omega
   have h2Cu : 2 * (C_sw[u.val + 1]'(by clear * - u hCswl; omega)).dF ≤ _a Cf + 1 := by
     have hle := (hCfd2 _ (hCsw_sub _ (List.getElem_mem (l := C_sw) (n := u.val + 1) (by clear * - u hCswl; omega))) hcu2).2.2
     have hO0 := (hCfd2 _ (hCsw_sub _ (List.getElem_mem (l := C_sw) (n := u.val + 1) (by clear * - u hCswl; omega))) hcu2).1
     have hsp := _c (C_sw[u.val + 1]'(by clear * - u hCswl; omega)) (fun q hq => (hCfops _ (hCsw_sub _ (List.getElem_mem _)) q hq).1)
     have hsp0 := _c (Cf[0]'(by clear * - hMf4 hCfl; omega)) (fun q hq => (hCfops _ (List.getElem_mem _) q hq).1)
     have hCsw0_ge : (Cf[0]'(by clear * - hMf4 hCfl; omega)).dF ≤ (C_sw[0]'(by clear * - hMf4 hCswl; omega)).dF := by
       rw [hCsw0]; dsimp only [ic]; split_ifs with hbig
       · clear * - hbig; omega
       · exact le_rfl
     clear * - hC0u hle hO0 hsp hsp0 hCf0u hCf0O hCsw0_ge; omega
   clear * - hMf4 hp2 hpq hq3 hqt hMt1' hb1_ge2 hc1 hDm3 hsum_f' h3pq hDc_ge h2Bu h2Cu hebu_le hebt hW3 hecu0; omega

private def _q (w : Bool) (r : ℕ × List ℕ) : _b :=
 ⟨r.1, r.2.map (fun x => if w then S5Op.attachC x [] else S5Op.attachW x [])⟩

private lemma _p (w : Bool) (r : ℕ × List ℕ) :
   let it := _q w r
   it.deg = r.1 ∧
   (it.ops = [] ↔ r.2 = []) ∧
   it.dF = r.2.length ∧
   it.u1 = r.2.length ∧
   it.ds = (r.2.map (· - 1)).sum ∧
   (w = true → it.deg + it.dbw = r.1 + r.2.sum ∧ it.bExt = 0 ∧ it.cExt = (r.2 : Multiset ℕ)) ∧
   (w = false → it.deg + it.dbc = r.1 + r.2.sum ∧ it.bExt = (r.2 : Multiset ℕ) ∧ it.cExt = 0) ∧
   (2 ≤ r.1 → (∀ x ∈ r.2, 2 ≤ x) → it.valid w) ∧
   (∀ op ∈ it.ops, if w then ∃ x, op = S5Op.attachC x [] else ∃ x, op = S5Op.attachW x []) := by
 have hops : ∀ (xs : List ℕ),
     let ops := xs.map (fun x => if w then S5Op.attachC x [] else S5Op.attachW x [])
     (ops = [] ↔ xs = []) ∧
     _y ops = xs.length ∧
     (ops.filter (fun op => decide (_j op = 1))).length = xs.length ∧
     _W ops = (xs.map (· - 1)).sum ∧
     (w = true → _K ops = xs.sum ∧ _B ops = 0 ∧ _C ops = (xs : Multiset ℕ)) ∧
     (w = false → _L ops = xs.sum ∧ _B ops = (xs : Multiset ℕ) ∧ _C ops = 0) ∧
     ((∀ x ∈ xs, 2 ≤ x) → _F w ops) ∧
     (∀ op ∈ ops, if w then ∃ x, op = S5Op.attachC x [] else ∃ x, op = S5Op.attachW x []) := by
   intro xs
   cases w
   · induction xs with
     | nil =>
       refine ⟨by simp, rfl, rfl, rfl, (fun h => by cases h), (fun _ => ⟨rfl, rfl, rfl⟩), fun _ => trivial, fun _ h => by simp at h⟩
     | cons x tl ih =>
       rcases ih with ⟨_, h1, h2, h3, _, h5, h6, h7⟩
       refine ⟨by simp,
         by simp only [List.map_cons, Bool.false_eq_true, ↓reduceIte, _y, _j, add_zero, List.length_cons] at h1 ⊢; omega,
         by simp only [List.map_cons, Bool.false_eq_true, ↓reduceIte, List.filter_cons, _j, _y, add_zero, decide_true, List.length_cons] at h2 ⊢; exact congrArg (· + 1) h2,
         by simp only [List.map_cons, Bool.false_eq_true, ↓reduceIte, _W, _aI, add_zero, List.sum_cons] at h3 ⊢; exact congrArg ((x - 1) + ·) h3,
         (fun h => by cases h),
         (fun _ => by
           rcases h5 rfl with ⟨a, b, c⟩
           simp only [Bool.false_eq_true, ↓reduceIte] at a b c
           exact ⟨by simp only [List.map_cons, Bool.false_eq_true, ↓reduceIte, _L, _aa, List.sum_cons, a],
             by simp only [List.map_cons, Bool.false_eq_true, ↓reduceIte, _B, _S, _K, add_zero, b]; simp,
             by simp only [List.map_cons, Bool.false_eq_true, ↓reduceIte, _C, _T, zero_add, c]⟩),
         (fun hall => by
           simp only [List.map_cons, Bool.false_eq_true, ↓reduceIte, _F, S5Op.isW, _a9, true_and]
           exact ⟨⟨hall x (by simp), trivial⟩, h6 (fun y hy => hall y (by simp [hy]))⟩),
         (fun op hop => by
           simp only [List.map_cons, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hop
           rcases hop with rfl | htl
           · exact ⟨x, rfl⟩
           · exact h7 op htl)⟩
   · induction xs with
     | nil =>
       refine ⟨by simp, rfl, rfl, rfl, (fun _ => ⟨rfl, rfl, rfl⟩), (fun h => by cases h), fun _ => trivial, fun _ h => by simp at h⟩
     | cons x tl ih =>
       rcases ih with ⟨_, h1, h2, h3, h4, _, h6, h7⟩
       refine ⟨by simp,
         by simp only [List.map_cons, ↓reduceIte, _y, _j, add_zero, List.length_cons] at h1 ⊢; omega,
         by simp only [List.map_cons, ↓reduceIte, List.filter_cons, _j, _y, add_zero, decide_true, List.length_cons] at h2 ⊢; exact congrArg (· + 1) h2,
         by simp only [List.map_cons, ↓reduceIte, _W, _aI, add_zero, List.sum_cons] at h3 ⊢; exact congrArg ((x - 1) + ·) h3,
         (fun _ => by
           rcases h4 rfl with ⟨a, b, c⟩
           simp only [↓reduceIte] at a b c
           exact ⟨by simp only [List.map_cons, ↓reduceIte, _K, _ac, List.sum_cons, a],
             by simp only [List.map_cons, ↓reduceIte, _B, _S, zero_add, b],
             by simp only [List.map_cons, ↓reduceIte, _C, _T, _L, add_zero, c]; simp⟩),
         (fun h => by cases h),
         (fun hall => by
           simp only [List.map_cons, ↓reduceIte, _F, S5Op.isW, _a9, true_and]
           exact ⟨⟨hall x (by simp), trivial⟩, h6 (fun y hy => hall y (by simp [hy]))⟩),
         (fun op hop => by
           simp only [List.map_cons, ↓reduceIte, List.mem_cons] at hop
           rcases hop with rfl | htl
           · exact ⟨x, rfl⟩
           · exact h7 op htl)⟩
 rcases hops r.2 with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
 exact ⟨rfl, h0, h1, h2, h3, fun hw => by rcases h4 hw with ⟨a, b, c⟩; exact ⟨by simp [_q, _b.dbw, a], b, c⟩,
   fun hw => by rcases h5 hw with ⟨a, b, c⟩; exact ⟨by simp [_q, _b.dbc, a], b, c⟩,
   fun h2r hall => ⟨h2r, h6 hall⟩, h7⟩

private lemma _aG (w : Bool) (L : List (ℕ × List ℕ)) :
   let I := L.map (_q w)
   I.length = L.length ∧
   I.map _b.deg = L.map (·.1) ∧
   _a I = (L.map (·.2.length)).sum ∧
   _n I = (L.map (·.2.length)).sum ∧
   _g I = (L.map (fun r => (r.2.map (· - 1)).sum)).sum ∧
   (w = true → _r I = (L.map (fun r => r.1 + r.2.sum) : Multiset ℕ) ∧ _d I = 0 ∧
     _e I = (L.map (fun r => (r.2 : Multiset ℕ))).sum) ∧
   (w = false → _s I = (L.map (fun r => r.1 + r.2.sum) : Multiset ℕ) ∧
     _d I = (L.map (fun r => (r.2 : Multiset ℕ))).sum ∧ _e I = 0) := by
 induction L with
 | nil =>
   refine ⟨rfl, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl, rfl⟩, fun _ => ⟨rfl, rfl, rfl⟩⟩
 | cons a r ih =>
   rcases ih with ⟨h1, h2, h3, hu, h4, h5, h6⟩
   rcases _p w a with ⟨pa1, _, pa2, pau, pa4, pa5, pa6, _, _⟩
   refine ⟨by simp only [List.length_map],
     by simp only [List.map_cons, pa1]; exact congrArg (a.1 :: ·) h2,
     by simp only [List.map_cons, _a, List.sum_cons, pa2]; exact congrArg (a.2.length + ·) h3,
     by simp only [List.map_cons, _n, List.sum_cons, pau]; exact congrArg (a.2.length + ·) hu,
     by simp only [List.map_cons, _g, List.sum_cons, pa4]; exact congrArg ((a.2.map (· - 1)).sum + ·) h4,
     fun hw => by
       rcases h5 hw with ⟨a1, a2, a3⟩; rcases pa5 hw with ⟨b1, b2, b3⟩
       exact ⟨by simp only [List.map_cons, _r, b1]; exact congrArg ((a.1 + a.2.sum) ::ₘ ·) a1,
         by simp only [List.map_cons, _d, List.sum_cons, b2, zero_add]; exact a2,
         by simp only [List.map_cons, _e, List.sum_cons, b3]; exact congrArg ((a.2 : Multiset ℕ) + ·) a3⟩,
     fun hw => by
       rcases h6 hw with ⟨a1, a2, a3⟩; rcases pa6 hw with ⟨b1, b2, b3⟩
       exact ⟨by simp only [List.map_cons, _s, b1]; exact congrArg ((a.1 + a.2.sum) ::ₘ ·) a1,
         by simp only [List.map_cons, _d, List.sum_cons, b2]; exact congrArg ((a.2 : Multiset ℕ) + ·) a2,
         by simp only [List.map_cons, _e, List.sum_cons, b3, zero_add]; exact a3⟩⟩

private lemma _bc {α : Type*} (L : List α) (d : α) (h : 0 < L.length) :
   L.headD d = L[0]'h := by cases L with | nil => simp at h | cons _ _ => rfl

private lemma _aZ {α : Type*} (L : List α) (d : α) (h : 0 < L.length) :
   L.getLastD d = L[L.length - 1]'(by omega) := by
 induction L with
 | nil => simp at h
 | cons a tl ih => cases tl with | nil => rfl | cons b tl2 => simpa using ih (by simp)

private lemma _br {α : Type*} (L : List α) (d : α) (h : 1 < L.length) :
   L.tail.headD d = L[1]'h := by
 cases L with | nil => simp at h | cons _ tl => cases tl with | nil => simp at h | cons _ _ => rfl

private lemma _bs (w : Bool) (L : List (ℕ × List ℕ)) :
   ((L.map (_q w)).filter (fun z => decide (z.deg = 2 ∧ z.ops ≠ []))).length =
   L.countP (fun z => z.1 == 2 && !z.2.isEmpty) := by
 induction L with
 | nil => rfl
 | cons a r ih =>
   have hp := (_p w a).2.1
   have heq : decide ((_q w a).deg = 2 ∧ (_q w a).ops ≠ []) = (a.1 == 2 && !a.2.isEmpty) := by
     cases ha2 : a.2 with
     | nil => have h0 : (_q w a).ops = [] := hp.mpr ha2; simp [h0]
     | cons x xs =>
       by_cases h2 : a.1 = 2
       · simp [_q, h2, ha2]
       · simp [_q, h2]
   simp only [List.map_cons, List.filter_cons, List.countP_cons, heq]
   cases (a.1 == 2 && !a.2.isEmpty)
   · simp only [Bool.false_eq_true, ↓reduceIte, add_zero, ih]
   · simp only [↓reduceIte, List.length_cons, ih]

private lemma _ba {α β γ δ ε ζ : Type*} {a₁ a₂ : α} {b₁ b₂ : β} {c₁ c₂ : γ}
   {d₁ d₂ : δ} {e₁ e₂ : ε} {f₁ f₂ : ζ}
   (h1 : a₁ = a₂) (h2 : b₁ = b₂) (h3 : c₁ = c₂) (h4 : d₁ = d₂) (h5 : e₁ = e₂) (h6 : f₁ = f₂) :
   (a₁, b₁, c₁, d₁, e₁, f₁) = (a₂, b₂, c₂, d₂, e₂, f₂) := by
 subst h1 h2 h3 h4 h5 h6; rfl

private def _Z (st : List (Bool × ℕ × ℕ × ℕ × Multiset ℕ × Multiset ℕ)) (c : Bool × ℕ × ℕ) : List (Bool × ℕ × ℕ × ℕ × Multiset ℕ × Multiset ℕ) :=
 match c, st with
 | (b, 0, 0), _ => (b, 0, 0, 0, 0, 0) :: st
 | (b, x, y), (sc, f2, s2, w2, b2, e2) :: (sw, f1, s1, w1, b1, e1) :: (s, f, d, w, be, ce) :: tl =>
   let (u, v, f0) := if b then (x, y, f1) else (y, x, f2); let a := if u = 0 then 1 else 2
   if s = b ∧ sw = true ∧ sc = false ∧ (u = 0 ∧ 2 ≤ v ∧ f0 = 0 ∨ 2 ≤ u ∧ u < v) then
     (s, f + a + f1 + f2, d + (v - a) + s1 + s2, w + (v - u),
      be + (if x = 0 then 0 else {x + w1}) + b1 + b2, ce + (if y = 0 then 0 else {y + w2}) + e1 + e2) :: tl else []
 | _, _ => []

private lemma _ay (b : Bool) (x y : ℕ) (hxy : ¬(x = 0 ∧ y = 0))
   (sc sw s : Bool) (f2 s2 w2 f1 s1 w1 f d w : ℕ) (b2 e2 b1 e1 be ce : Multiset ℕ)
   (tl : List (Bool × ℕ × ℕ × ℕ × Multiset ℕ × Multiset ℕ)) :
   _Z ((sc, f2, s2, w2, b2, e2) :: (sw, f1, s1, w1, b1, e1) :: (s, f, d, w, be, ce) :: tl) (b, x, y) =
     let (u, v, f0) := if b then (x, y, f1) else (y, x, f2); let a := if u = 0 then 1 else 2
     if s = b ∧ sw = true ∧ sc = false ∧ (u = 0 ∧ 2 ≤ v ∧ f0 = 0 ∨ 2 ≤ u ∧ u < v) then
       (s, f + a + f1 + f2, d + (v - a) + s1 + s2, w + (v - u),
        be + (if x = 0 then 0 else {x + w1}) + b1 + b2, ce + (if y = 0 then 0 else {y + w2}) + e1 + e2) :: tl else [] := by
 cases x <;> cases y
 · exact (hxy ⟨rfl, rfl⟩).elim
 · rfl
 · rfl
 · rfl

private lemma _az (op : S5Op) : 1 ≤ _j op := by
 cases op <;> simp [_j] <;> omega

private lemma _aA {α : Type*} {m : ℕ} (σ : Perm (Fin m)) (f : Fin m → α) :
   (List.ofFn (fun i => f (σ i)) : Multiset α) = (List.ofFn f : Multiset α) := by
 rw [List.ofFn_eq_map, List.ofFn_eq_map, ← Multiset.map_coe, ← Multiset.map_coe,
   ← Function.comp_def f σ, ← Multiset.map_map]
 congr 1
 have hnd1 : ((List.finRange m : Multiset (Fin m)).map σ).Nodup :=
   (Multiset.coe_nodup.mpr (List.nodup_finRange m)).map σ.injective
 have hnd2 : (List.finRange m : Multiset (Fin m)).Nodup :=
   Multiset.coe_nodup.mpr (List.nodup_finRange m)
 refine Multiset.ext.mpr (fun x => ?_)
 have h1 : x ∈ (List.finRange m : Multiset (Fin m)).map σ :=
   Multiset.mem_map.mpr ⟨σ.symm x, Multiset.mem_coe.mpr (List.mem_finRange _), σ.apply_symm_apply x⟩
 have h2 : x ∈ (List.finRange m : Multiset (Fin m)) := Multiset.mem_coe.mpr (List.mem_finRange x)
 rw [Multiset.count_eq_one_of_mem hnd1 h1, Multiset.count_eq_one_of_mem hnd2 h2]

private lemma _b0 {α : Type*} {m : ℕ} (L : List α) (hL : L.length = m) (p : α → Bool) :
   (univ.filter (fun i : Fin m => p (L[i.val]'(hL.symm ▸ i.isLt)) = true)).card =
   (L.filter p).length := by
 induction L generalizing m with
 | nil => subst hL; simp
 | cons a tl ih =>
   cases m with
   | zero => simp at hL
   | succ m' =>
     simp only [List.length_cons, Nat.add_right_cancel_iff] at hL
     rw [Finset.card_filter, Fin.sum_univ_succ, List.filter_cons]
     have htail : (∑ i : Fin m', if p ((a :: tl)[i.succ.val]'(by simp [hL])) = true then 1 else 0) =
         (univ.filter (fun i : Fin m' => p (tl[i.val]'(hL.symm ▸ i.isLt)) = true)).card := by
       rw [Finset.card_filter]; rfl
     rw [htail, ih hL]
     cases hp : p a <;> simp [hp, Nat.add_comm]

mutual
 private def _ak : S5Op → List (Bool × ℕ × ℕ)
   | .attachC x cs => [(true, 0, 0)] ++ _ao false cs ++ [(true, 0, x)]
   | .attachW x ws => _ao true ws ++ [(false, 0, 0)] ++ [(false, x, 0)]
   | .pairW x y ws cs => _ao true ws ++ _ao false cs ++ [(true, x, y)]
   | .pairC x y ws cs => _ao true ws ++ _ao false cs ++ [(false, x, y)]

 private def _al : List S5Op → List (Bool × ℕ × ℕ)
   | [] => []
   | op :: rest => _al rest ++ _ak op

 private def _ao (sd : Bool) (ops : List S5Op) : List (Bool × ℕ × ℕ) :=
   (sd, 0, 0) :: _al ops
end

private lemma _bf :
   ∀ (k : ℕ),
     (∀ op, _P op ≤ k → _a9 op →
       ∀ (st : List (Bool × ℕ × ℕ × ℕ × Multiset ℕ × Multiset ℕ)) (f d w : ℕ) (be ce : Multiset ℕ),
         (_ak op).foldl _Z ((op.isW, f, d, w, be, ce) :: st) =
           (op.isW, f + _j op, d + _aI op,
            w + (if op.isW then _ac op else _aa op),
            be + _S op, ce + _T op) :: st) ∧
     (∀ ops, _H ops ≤ k → ∀ sd, _F sd ops →
       ∀ (st : List (Bool × ℕ × ℕ × ℕ × Multiset ℕ × Multiset ℕ)) (f d w : ℕ) (be ce : Multiset ℕ),
         (_al ops).foldl _Z ((sd, f, d, w, be, ce) :: st) =
           (sd, f + _y ops, d + _W ops,
            w + (if sd then _K ops else _L ops),
            be + _B ops, ce + _C ops) :: st) := by
 intro k
 induction k with
 | zero =>
   refine ⟨fun op hn => by cases op <;> simp [_P] at hn,
     fun ops hn sd _ st f d w be ce => by
       cases ops with
       | nil => simp [_al, _y, _W, _K, _L, _B, _C]
       | cons op tl => simp [_H] at hn; cases op <;> simp [_P] at hn⟩
 | succ k ih =>
   rcases ih with ⟨_, ihs⟩
   have h_enc : ∀ ops, _H ops ≤ k → ∀ sd, _F sd ops →
       ∀ st, (_ao sd ops).foldl _Z st =
         (sd, _y ops, _W ops, if sd then _K ops else _L ops,
          _B ops, _C ops) :: st := fun ops hn sd hv st => by
     simp only [_ao, List.foldl_cons, _Z]
     simpa using ihs ops hn sd hv st 0 0 0 0 0
   have hop : ∀ op, _P op ≤ k + 1 → _a9 op →
       ∀ (st : List (Bool × ℕ × ℕ × ℕ × Multiset ℕ × Multiset ℕ)) (f d w : ℕ) (be ce : Multiset ℕ),
         (_ak op).foldl _Z ((op.isW, f, d, w, be, ce) :: st) =
           (op.isW, f + _j op, d + _aI op,
            w + (if op.isW then _ac op else _aa op),
            be + _S op, ce + _T op) :: st := by
     intro op hn hv st f d w be ce
     cases op with
     | attachC x cs =>
       simp only [_P] at hn; simp only [_a9] at hv
       simp only [_ak, List.foldl_append, List.foldl_cons, List.foldl_nil, S5Op.isW]
       have hpush : _Z ((true, f, d, w, be, ce) :: st) (true, 0, 0) = (true, 0, 0, 0, 0, 0) :: (true, f, d, w, be, ce) :: st := rfl
       rw [hpush, h_enc cs (by omega) false hv.2, _ay _ _ _ (by omega)]
       have hx0 : x ≠ 0 := by omega
       simp only [↓reduceIte, Bool.false_eq_true, Nat.sub_zero, if_neg hx0, add_zero, _j, _aI, _ac, _S, _T]
       rw [if_pos ⟨trivial, trivial, trivial, Or.inl ⟨trivial, hv.1, trivial⟩⟩]
       refine congrArg (· :: st) ?_
       refine _ba rfl (by omega) (by omega) (by omega) rfl ?_
       rw [add_assoc, Multiset.singleton_add]
     | attachW x ws =>
       simp only [_P] at hn; simp only [_a9] at hv
       simp only [_ak, List.foldl_append, List.foldl_cons, List.foldl_nil, S5Op.isW]
       rw [h_enc ws (by omega) true hv.2]
       have hpush : _Z ((true, _y ws, _W ws, if true = true then _K ws else _L ws, _B ws, _C ws) :: (false, f, d, w, be, ce) :: st) (false, 0, 0) =
           (false, 0, 0, 0, 0, 0) :: (true, _y ws, _W ws, _K ws, _B ws, _C ws) :: (false, f, d, w, be, ce) :: st := rfl
       rw [hpush, _ay _ _ _ (by omega)]
       have hx0 : x ≠ 0 := by omega
       simp only [↓reduceIte, Bool.false_eq_true, Nat.sub_zero, if_neg hx0, add_zero, _j, _aI, _aa, _S, _T]
       rw [if_pos ⟨trivial, trivial, trivial, Or.inl ⟨trivial, hv.1, trivial⟩⟩]
       refine congrArg (· :: st) ?_
       refine _ba rfl (by omega) (by omega) (by omega) ?_ rfl
       rw [add_assoc, Multiset.singleton_add]
     | pairW x y ws cs =>
       simp only [_P] at hn; simp only [_a9] at hv
       simp only [_ak, List.foldl_append, List.foldl_cons, List.foldl_nil, S5Op.isW]
       rw [h_enc ws (by omega) true hv.2.2.1, h_enc cs (by omega) false hv.2.2.2, _ay _ _ _ (by omega)]
       have hx0 : x ≠ 0 := by omega
       have hy0 : y ≠ 0 := by omega
       simp only [↓reduceIte, Bool.false_eq_true, if_neg hx0, if_neg hy0, _j, _aI, _ac, _S, _T]
       rw [if_pos ⟨trivial, trivial, trivial, Or.inr ⟨hv.1, hv.2.1⟩⟩]
       refine congrArg (· :: st) ?_
       refine _ba rfl (by omega) (by omega) (by omega) ?_ ?_
       · rw [add_assoc, add_assoc, Multiset.singleton_add]
       · rw [add_assoc, add_assoc, Multiset.singleton_add]
     | pairC x y ws cs =>
       simp only [_P] at hn; simp only [_a9] at hv
       simp only [_ak, List.foldl_append, List.foldl_cons, List.foldl_nil, S5Op.isW]
       rw [h_enc ws (by omega) true hv.2.2.1, h_enc cs (by omega) false hv.2.2.2, _ay _ _ _ (by omega)]
       have hx0 : x ≠ 0 := by omega
       have hy0 : y ≠ 0 := by omega
       simp only [↓reduceIte, Bool.false_eq_true, if_neg hx0, if_neg hy0, _j, _aI, _aa, _S, _T]
       rw [if_pos ⟨trivial, trivial, trivial, Or.inr ⟨hv.1, hv.2.1⟩⟩]
       refine congrArg (· :: st) ?_
       refine _ba rfl (by omega) (by omega) (by omega) ?_ ?_
       · rw [add_assoc, add_assoc, Multiset.singleton_add]
       · rw [add_assoc, add_assoc, Multiset.singleton_add]
   refine ⟨hop, fun ops hn sd hv st f d w be ce => ?_⟩
   cases ops with
   | nil => simp [_al, _y, _W, _K, _L, _B, _C]
   | cons op tl =>
     simp only [_H] at hn; simp only [_F] at hv
     rcases hv with ⟨hw, hvop, hvtl⟩
     have hop_ge : 1 ≤ _P op := by cases op <;> simp [_P] <;> omega
     simp only [_al, List.foldl_append]
     rw [ihs tl (by omega) sd hvtl st f d w be ce]
     rw [← hw]
     rw [hop op (by omega) hvop st]
     rw [hw]
     simp only [_y, _W, _K, _L, _B, _C]
     refine congrArg (· :: st) ?_
     refine _ba rfl (by omega) (by omega) ?_ ?_ ?_
     · cases sd <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
     · ac_rfl
     · ac_rfl

private lemma _bd (sd : Bool) (ops : List S5Op) (hv : _F sd ops) :
   (_ao sd ops).foldl _Z [] =
     [(sd, _y ops, _W ops, if sd then _K ops else _L ops,
       _B ops, _C ops)] := by
 simp only [_ao, List.foldl_cons, _Z]
 simpa using (_bf (_H ops)).2 ops le_rfl sd hv [] 0 0 0 0 0

private lemma _aM (sd : Bool) (L : List (S5Op × Fin 3)) (hv : _F sd (L.map Prod.fst)) :
   let part (k : Fin 3) := (L.filter (fun z => decide (z.2 = k))).map Prod.fst
   (∀ k, _F sd (part k)) ∧
   (∀ k, _y (part k) = (L.map (fun z => if z.2 = k then _j z.1 else 0)).sum) ∧
   (∑ k : Fin 3, _W (part k)) = _W (L.map Prod.fst) ∧
   (∑ k : Fin 3, _K (part k)) = _K (L.map Prod.fst) ∧
   (∑ k : Fin 3, _L (part k)) = _L (L.map Prod.fst) ∧
   (∑ k : Fin 3, _B (part k)) = _B (L.map Prod.fst) ∧
   (∑ k : Fin 3, _C (part k)) = _C (L.map Prod.fst) := by
 have hsum_gen : ∀ {β : Type} [AddCommMonoid β] (L' : List (S5Op × Fin 3)) (g : S5Op → β) (G : List S5Op → β),
     G [] = 0 → (∀ a r, G (a :: r) = g a + G r) →
     (∑ k : Fin 3, G ((L'.filter (fun z => decide (z.2 = k))).map Prod.fst)) = G (L'.map Prod.fst) := by
   intro β _ L' g G h0 hc
   induction L' with
   | nil => simp [h0]
   | cons a tl ih =>
     rcases a with ⟨op, c⟩
     simp only [List.filter_cons, List.map_cons, hc]
     have hstep : ∀ k : Fin 3,
         G ((if decide (c = k) = true then (op, c) :: tl.filter (fun z => decide (z.2 = k)) else tl.filter (fun z => decide (z.2 = k))).map Prod.fst) =
         (if c = k then g op else 0) + G ((tl.filter (fun z => decide (z.2 = k))).map Prod.fst) := fun k => by
       by_cases hck : c = k <;> simp [hck, hc]
     simp_rw [hstep]
     rw [Finset.sum_add_distrib, Finset.sum_ite_eq, if_pos (Finset.mem_univ c), ih]
 have hv_df : ∀ (L' : List (S5Op × Fin 3)), _F sd (L'.map Prod.fst) →
     (∀ k, _F sd ((L'.filter (fun z => decide (z.2 = k))).map Prod.fst)) ∧
     (∀ k, _y ((L'.filter (fun z => decide (z.2 = k))).map Prod.fst) =
       (L'.map (fun z => if z.2 = k then _j z.1 else 0)).sum) := by
   intro L' hv'
   induction L' with
   | nil => simp [_F, _y]
   | cons a tl ih =>
     rcases a with ⟨op, c⟩
     simp only [List.map_cons, _F] at hv'
     rcases ih hv'.2.2 with ⟨h1, h2⟩
     refine ⟨fun k => ?_, fun k => ?_⟩
     · simp only [List.filter_cons]
       by_cases hk : c = k
       · simp only [hk, decide_true, ↓reduceIte, List.map_cons, _F]; exact ⟨hv'.1, hv'.2.1, h1 k⟩
       · simp only [hk, decide_false, Bool.false_eq_true, ↓reduceIte]; exact h1 k
     · simp only [List.filter_cons, List.map_cons, List.sum_cons]
       by_cases hk : c = k
       · simp only [hk, decide_true, ↓reduceIte, List.map_cons, _y, h2 k]
       · simp only [hk, decide_false, Bool.false_eq_true, ↓reduceIte, zero_add, h2 k]
 exact ⟨(hv_df L hv).1, (hv_df L hv).2,
   hsum_gen L _aI _W rfl (fun _ _ => rfl),
   hsum_gen L _ac _K rfl (fun _ _ => rfl),
   hsum_gen L _aa _L rfl (fun _ _ => rfl),
   hsum_gen L _S _B rfl (fun _ _ => rfl),
   hsum_gen L _T _C rfl (fun _ _ => rfl)⟩

private lemma _f {α β : Type*} [AddCommMonoid β] (L : List α) {M : ℕ}
   (hL : L.length = M) (f : α → β) :
   (L.map f).sum = ∑ i : Fin M, f (L[i.val]'(hL.symm ▸ i.isLt)) := by
 rw [← List.sum_ofFn]; congr 1
 apply List.ext_getElem (by simp [hL]); intro i hi _; simp only [List.getElem_map, List.getElem_ofFn]

private lemma _J {α : Type*} (L : List α) {M : ℕ} (hL : L.length = M) (f : α → ℕ) :
   (L.map f : Multiset ℕ) = (List.ofFn (fun i : Fin M => f (L[i.val]'(hL.symm ▸ i.isLt))) : Multiset ℕ) := by
 congr 1; apply List.ext_getElem (by simp [hL]); intro i hi _; simp only [List.getElem_map, List.getElem_ofFn]

                                                                           
def H1 : Prop :=
 ∀ (n p q t sr b₁ c₁ : ℕ) (D : Bool → Fin (n + 3) → ℕ) (E : Bool → Fin (n + 3) → List (Bool × ℕ × ℕ)),
 let M := n + 3; let S := Multiset ℕ; let T := Bool × ℕ × ℕ × ℕ × S × S
 let ev := List.foldl (fun (st : List T) (c : Bool × ℕ × ℕ) => match c, st with
   | (b, 0, 0), _ => (b, 0, 0, 0, 0, 0) :: st
   | (b, x, y), (sc, f2, s2, w2, b2, e2) :: (sw, f1, s1, w1, b1, e1) :: (s, f, d, w, be, ce) :: tl =>
     let (u, v, f0) := if b then (x, y, f1) else (y, x, f2); let a := if u = 0 then 1 else 2
     if s = b ∧ sw = true ∧ sc = false ∧ (u = 0 ∧ 2 ≤ v ∧ f0 = 0 ∨ 2 ≤ u ∧ u < v) then
       (s, f + a + f1 + f2, d + (v - a) + s1 + s2, w + (v - u),
        be + (if x = 0 then 0 else {x + w1}) + b1 + b2, ce + (if y = 0 then 0 else {y + w2}) + e1 + e2) :: tl else []
   | _, _ => []) []
 let g s i := (ev (E s i)).headD (false, 0, 0, 0, 0, 0)
 let ds := ∑ s, ∑ i, (g s i).2.2.1; let df := ∑ s, ∑ i, (g s i).2.1
 2 ≤ p → p ≤ q → 3 ≤ q → q ≤ t → ¬(M + 1 ≤ t ∧ M ≤ p + q - 2) → 1 ≤ b₁ → 1 ≤ c₁ →
 (∀ s i, 2 ≤ D s i ∧ (ev (E s i)).length = 1 ∧ (g s i).1 = s) →
 (∀ s (i j : Fin M), i < j → D s i > D s j ∨ D s i = D s j ∧ (g s i).2.1 ≥ (g s j).2.1) →
 (∀ s, 3 ≤ D s 0) → (df = 0 → ¬(D true 0 = 3 ∧ D false 0 = 3)) →
 (∑ i, D true i) = 2 * M + 1 + sr + c₁ → (∑ i, D true i) + b₁ = (∑ i, D false i) + c₁ →
 p + q + t = 2 * M + 1 + df + b₁ + c₁ → sr + 3 ≤ M + c₁ → sr + 3 ≤ M + b₁ →
 (sr ≤ (∑ i, min (D true i - 2) (D false i - 2)) - 1 ∨ M = 3) →
 ∃ x y z : Perm (Fin (p + q + t + sr + ds)),
   fullCycleType x = t ::ₘ p ::ₘ q ::ₘ replicate (sr + ds) 1 ∧
   fullCycleType y = (List.ofFn (fun i => D true i + (g true i).2.2.2.1) : S) + (∑ s, ∑ i, (g s i).2.2.2.2.1) + replicate b₁ 1 ∧
   fullCycleType z = (List.ofFn (fun i => D false i + (g false i).2.2.2.1) : S) + (∑ s, ∑ i, (g s i).2.2.2.2.2) + replicate c₁ 1 ∧
   x * y * z = 1 ∧ Transitive x y z

                                                                   
def H2 : Prop :=
 ∀ (n p q t sr b₁ c₁ : ℕ) (D : Bool → Fin (n + 3) → ℕ) (O : Bool → Fin (n + 3) → List ℕ),
 let M := n + 3; let df s := ∑ i, (O s i).sum
 2 ≤ p → p ≤ q → 3 ≤ q → q ≤ t → M + 1 ≤ t → M ≤ p + q - 2 → 1 ≤ b₁ → 1 ≤ c₁ →
 (∀ s i, 2 ≤ D s i ∧ ∀ x ∈ O s i, 1 ≤ x ∧ x ≤ 2) →
 (∀ s (i j : Fin M), i < j → D s i > D s j ∨ D s i = D s j ∧ (O s i).sum ≥ (O s j).sum) →
 (∀ s, 3 ≤ D s 0) → (∑ i, D true i) = 2 * M + 1 + sr + c₁ → (∑ i, D true i) + b₁ = (∑ i, D false i) + c₁ →
 p + q + t = 2 * M + 1 + df true + df false + b₁ + c₁ → sr + 3 ≤ M + c₁ → sr + 3 ≤ M + b₁ →
 (∀ s i, D s i = 2 → 2 * (O s i).sum ≤ df s + 2) →
 ((∃ s, ∀ i, D s i = 2 → (O s i).count 1 = 0 → O s i = []) ∨ D true 0 ≤ 4 ∨ D false 0 ≤ 4) →
 (df true + df false = 0 → ¬(D true 0 = 3 ∧ D false 0 = 3)) →
 ¬((∀ s i, D s i = 3) ∧ sr = M - 2 ∧ b₁ = 1 ∧ c₁ = 1) →
 (sr ≤ (∑ i, min (D true i - 2) (D false i - 2)) - 1 ∨ M = 3) →
 ∃ (π : Bool → Perm (Fin M)) (d0 : ℕ) (e0 k0 : Bool → ℕ) (m : Fin 3 → ℕ)
   (j : Bool → Fin (n + 2)) (di : Fin (n + 2) → ℕ) (ek : Bool → Fin (n + 2) → ℕ)
   (P : Fin (n + 2) → Fin 3) (tg : Bool → Fin M → List (Fin 3)),
   let U k := univ.filter (P · = k); let o s i := O s (π s i); let d s i := D s (π s i)
   let F k := (U k).card + (U (k + 2)).card + 1 + (∑ s, ∑ i, (((o s i).zip (tg s i)).map (fun z => if z.2 = k then z.1 else 0)).sum) + m k
   (∀ s i, (tg s i).length = (o s i).length) ∧ ((U 0).card = 0 ∨ (U 1).card = 0 ∨ (U 2).card = 0 ∨ d0 = 0) ∧
   (0 < e0 true → 0 < e0 false → j true ≠ j false) ∧ d0 + e0 true + e0 false + (∑ u, di u) = sr ∧
   k0 true + (∑ u, ek true u) = c₁ ∧ k0 false + (∑ u, ek false u) = b₁ ∧ (∀ s, 3 + d0 + e0 s + k0 s = d s 0) ∧
   (∀ s u, 2 + di u + (if u = j !s then e0 !s else 0) + ek s u = d s u.succ) ∧
   (∀ s u, ∀ f ∈ tg s u.succ, f ≠ P u + 2) ∧ (∑ k, m k) = b₁ + c₁ ∧ F 0 = t ∧ F 1 = p ∧ F 2 = q ∧
   ∀ k, (∑ u ∈ U k, (ek true u + ek false u)) ≤ m k + m (k + 1)

                                                                       
def H3 : Prop :=
 ∀ (n p q t sr b₁ c₁ Dm d0 : ℕ) (e0 k0 : Bool → ℕ) (j : Bool → Fin (n + 2))
   (di : Fin (n + 2) → ℕ) (ek : Bool → Fin (n + 2) → ℕ) (O : Bool → Fin (n + 3) → List ℕ),
 let M := n + 3
 let u1 i := (O true i).count 1 + (O false i).count 1
 let w i := Fin.cases (k0 true + k0 false) (fun u => ek true u + ek false u) i + u1 i
 let o2 i := ((O true i ++ O false i).filter (fun x => decide (2 ≤ x))).sum
 let has2 i := 2 ∈ O true i ∨ 2 ∈ O false i
 2 ≤ p → p ≤ q → 3 ≤ q → q ≤ t → M + 1 ≤ t → M ≤ p + q - 2 → 3 ≤ Dm →
 (∀ s i, ∀ x ∈ O s i, 1 ≤ x ∧ x ≤ Dm) →
 d0 + e0 true + e0 false + (∑ u, di u) = sr →
 k0 true + (∑ u, ek true u) = c₁ → k0 false + (∑ u, ek false u) = b₁ →
 (0 < e0 true → 0 < e0 false → j true ≠ j false) →
 p + q + t = 2 * M + 1 + (∑ s, ∑ i, (O s i).sum) + b₁ + c₁ →
 (∀ u : Fin (n + 2), 1 + (O true u.succ).sum + (O false u.succ).sum + ek true u + ek false u ≤ (t - M) + q - 1) →
 ((Dm - 2 ≤ w 0 ∧ Dm + max (Dm - 2) (u1 0) ≤ ∑ i, w i ∧
   (∀ u : Fin (n + 2), o2 u.succ ≤ o2 0 + (max (Dm - 2) (u1 0) - (Dm - 2)) + Dm ∨
     o2 u.succ ≤ o2 0 + (max (Dm - 2) (u1 0) - (Dm - 2)) + Dm + 2 ∧ has2 u.succ) ∧
   (w 0 ≤ max (Dm - 2) (u1 0) → 2 ≤ (univ.filter (fun u : Fin (n + 2) => 1 ≤ w u.succ)).card)) ∨
  ∃ u0, Dm - 2 ≤ u0 ∧ u0 < w 0 ∧ Dm + u0 ≤ ∑ i, w i ∧
   ∀ u : Fin (n + 2), o2 u.succ ≤ o2 0 + (u0 - (Dm - 2)) + Dm ∨
     o2 u.succ ≤ o2 0 + (u0 - (Dm - 2)) + Dm + 2 ∧ has2 u.succ) →
 ∃ (m : Fin 3 → ℕ) (P : Fin (n + 2) → Fin 3) (tg : Bool → Fin M → List (Fin 3)),
   let U k := univ.filter (P · = k)
   let F k := (U k).card + (U (k + 2)).card + 1 + (∑ s, ∑ i, (((O s i).zip (tg s i)).map (fun z => if z.2 = k then z.1 else 0)).sum) + m k
   (∀ s i, (tg s i).length = (O s i).length) ∧ ((U 0).card = 0 ∨ (U 1).card = 0 ∨ (U 2).card = 0 ∨ d0 = 0) ∧
   (∀ s u, ∀ f ∈ tg s u.succ, f ≠ P u + 2) ∧ (∑ k, m k) = b₁ + c₁ ∧ F 0 = t ∧ F 1 = p ∧ F 2 = q ∧
   ∀ k, (∑ u ∈ U k, (ek true u + ek false u)) ≤ m k + m (k + 1)

                                                                                      
def H4 : Prop :=
 ∀ (n d0 : ℕ) (e0 k0 : Bool → ℕ) (m : Fin 3 → ℕ) (j : Bool → Fin (n + 2))
   (di : Fin (n + 2) → ℕ) (ek : Bool → Fin (n + 2) → ℕ) (P : Fin (n + 2) → Fin 3)
   (E : Bool × Fin (n + 3) × Fin 3 → List (Bool × ℕ × ℕ)),
 let S := Multiset ℕ; let T := Bool × ℕ × ℕ × ℕ × S × S
 let ev := List.foldl (fun (st : List T) (c : Bool × ℕ × ℕ) => match c, st with
   | (b, 0, 0), _ => (b, 0, 0, 0, 0, 0) :: st
   | (b, x, y), (sc, f2, s2, w2, b2, e2) :: (sw, f1, s1, w1, b1, e1) :: (s, f, d, w, be, ce) :: tl =>
     let (u, v, f0) := if b then (x, y, f1) else (y, x, f2); let a := if u = 0 then 1 else 2
     if s = b ∧ sw = true ∧ sc = false ∧ (u = 0 ∧ 2 ≤ v ∧ f0 = 0 ∨ 2 ≤ u ∧ u < v) then
       (s, f + a + f1 + f2, d + (v - a) + s1 + s2, w + (v - u),
        be + (if x = 0 then 0 else {x + w1}) + b1 + b2, ce + (if y = 0 then 0 else {y + w2}) + e1 + e2) :: tl else []
   | _, _ => []) []
 let g q := (ev (E q)).headD (false, 0, 0, 0, 0, 0); let U k := univ.filter (P · = k)
 let F k := (U k).card + (U (k + 2)).card + 1 + (∑ s, ∑ i, (g (s, i, k)).2.1) + m k
 let sr := d0 + (∑ s, e0 s) + ∑ u, di u; let K s := k0 s + ∑ u, ek s u
 let D s (i : Fin (n + 3)) : ℕ := Fin.cases (3 + d0 + e0 s + k0 s) (fun u => 2 + di u + (if u = j !s then e0 !s else 0) + ek s u) i
 let W s := (List.ofFn (fun i => D s i + ∑ k, (g (s, i, k)).2.2.2.1) : S)
 let dS := ∑ q, (g q).2.2.1
 (∀ q, (ev (E q)).length = 1 ∧ (g q).1 = q.1) →
 ((U 0).card = 0 ∨ (U 1).card = 0 ∨ (U 2).card = 0 ∨ d0 = 0) → (0 < e0 true → 0 < e0 false → j true ≠ j false) →
 (∀ s u, (g (s, u.succ, P u + 2)).2.1 = 0) → (∑ k, m k) = ∑ s, K s →
 (∀ k, (∑ u ∈ U k, ∑ s, ek s u) ≤ m k + m (k + 1)) →
 ∃ x y z : Perm (Fin ((∑ k, F k) + sr + dS)),
   fullCycleType x = F 0 ::ₘ F 1 ::ₘ F 2 ::ₘ replicate (sr + dS) 1 ∧
   fullCycleType y = W true + (∑ q, (g q).2.2.2.2.1) + replicate (K false) 1 ∧
   fullCycleType z = W false + (∑ q, (g q).2.2.2.2.2) + replicate (K true) 1 ∧
   x * y * z = 1 ∧ Transitive x y z

section

private lemma _bg (ops : List S5Op) (tg : List (Fin 3)) (hlen : tg.length = ops.length) (k : Fin 3) :
   (((ops.map _j).zip tg).map (fun z => if z.2 = k then z.1 else 0)).sum =
   ((ops.zip tg).map (fun z => if z.2 = k then _j z.1 else 0)).sum := by
 induction ops generalizing tg with
 | nil => simp
 | cons op tl ih =>
   cases tg with
   | nil => simp at hlen
   | cons f ftl =>
     simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
     simp only [List.map_cons, List.zip_cons_cons, List.sum_cons, ih ftl hlen]

private lemma _aN (ops : List S5Op) (tg : List (Fin 3)) (k : Fin 3)
   (hne : ∀ f ∈ tg, f ≠ k) :
   ((ops.zip tg).filter (fun z => decide (z.2 = k))).map Prod.fst = [] := by
 rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
 intro z hz
 have h2 : z.2 ∈ tg := List.of_mem_zip hz |>.2
 simp [hne z.2 h2]

private lemma _aH [Fact H4] {n d p q t sr b₁ c₁ d0 : ℕ}
   (e0 k0 : Bool → ℕ) (m : Fin 3 → ℕ) (j : Bool → Fin (n + 2))
   (di : Fin (n + 2) → ℕ) (ek : Bool → Fin (n + 2) → ℕ) (P : Fin (n + 2) → Fin 3)
   (B C : Fin (n + 3) → _b)
   (hB_v : ∀ i, (B i).valid true) (hC_v : ∀ i, (C i).valid false)
   (tg : Bool → Fin (n + 3) → List (Fin 3))
   (htg_len : ∀ s i, (tg s i).length = ((if s then B i else C i).ops).length)
   (hd0 : (univ.filter (P · = 0)).card = 0 ∨ (univ.filter (P · = 1)).card = 0 ∨
     (univ.filter (P · = 2)).card = 0 ∨ d0 = 0)
   (hj : 0 < e0 true → 0 < e0 false → j true ≠ j false)
   (hsr : d0 + e0 true + e0 false + ∑ u, di u = sr)
   (hk_t : k0 true + ∑ u, ek true u = c₁) (hk_f : k0 false + ∑ u, ek false u = b₁)
   (hdeg0 : ∀ s, 3 + d0 + e0 s + k0 s = (if s then B 0 else C 0).deg)
   (hdegI : ∀ s (u : Fin (n + 2)),
     2 + di u + (if u = j !s then e0 !s else 0) + ek s u = (if s then B u.succ else C u.succ).deg)
   (hforb : ∀ s (u : Fin (n + 2)), ∀ f ∈ tg s u.succ, f ≠ P u + 2)
   (hm : ∑ k, m k = b₁ + c₁)
   (hF0 : (univ.filter (P · = 0)).card + (univ.filter (P · = 2)).card + 1 +
     (∑ s : Bool, ∑ i, ((((if s then B i else C i).ops.map _j).zip (tg s i)).map (fun z => if z.2 = 0 then z.1 else 0)).sum) + m 0 = t)
   (hF1 : (univ.filter (P · = 1)).card + (univ.filter (P · = 0)).card + 1 +
     (∑ s : Bool, ∑ i, ((((if s then B i else C i).ops.map _j).zip (tg s i)).map (fun z => if z.2 = 1 then z.1 else 0)).sum) + m 1 = p)
   (hF2 : (univ.filter (P · = 2)).card + (univ.filter (P · = 1)).card + 1 +
     (∑ s : Bool, ∑ i, ((((if s then B i else C i).ops.map _j).zip (tg s i)).map (fun z => if z.2 = 2 then z.1 else 0)).sum) + m 2 = q)
   (hW : ∀ k, (∑ u ∈ univ.filter (P · = k), (ek true u + ek false u)) ≤ m k + m (k + 1))
   (hd : d = p + q + t + sr + (∑ i, (B i).ds) + (∑ i, (C i).ds)) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x = t ::ₘ p ::ₘ q ::ₘ replicate (sr + (∑ i, (B i).ds) + (∑ i, (C i).ds)) 1 ∧
     fullCycleType y = (List.ofFn (fun i => (B i).deg + (B i).dbw) : Multiset ℕ) +
       (∑ i, (B i).bExt) + (∑ i, (C i).bExt) + replicate b₁ 1 ∧
     fullCycleType z = (List.ofFn (fun i => (C i).deg + (C i).dbc) : Multiset ℕ) +
       (∑ i, (B i).cExt) + (∑ i, (C i).cExt) + replicate c₁ 1 ∧
     x * y * z = 1 ∧ Transitive x y z := by
 have hH4 : H4 := Fact.out
 dsimp only [H4] at hH4
 let it (s : Bool) (i : Fin (n + 3)) : _b := if s then B i else C i
 let tagged (s : Bool) (i : Fin (n + 3)) : List (S5Op × Fin 3) := (it s i).ops.zip (tg s i)
 let part (s : Bool) (i : Fin (n + 3)) (k : Fin 3) : List S5Op :=
   ((tagged s i).filter (fun z => decide (z.2 = k))).map Prod.fst
 let E : Bool × Fin (n + 3) × Fin 3 → List (Bool × ℕ × ℕ) := fun q => _ao q.1 (part q.1 q.2.1 q.2.2)
 have hit_v : ∀ s i, _F s (tagged s i |>.map Prod.fst) := fun s i => by
   have hmap : (tagged s i).map Prod.fst = (it s i).ops :=
     List.map_fst_zip (le_of_eq (htg_len s i).symm)
   rw [hmap]; cases s
   · exact (hC_v i).2
   · exact (hB_v i).2
 have hpart_props : ∀ s i,
     (∀ k, _F s (part s i k)) ∧
     (∀ k, _y (part s i k) = (((it s i).ops.map _j).zip (tg s i) |>.map (fun z => if z.2 = k then z.1 else 0)).sum) ∧
     (∑ k : Fin 3, _W (part s i k)) = (it s i).ds ∧
     (∑ k : Fin 3, _K (part s i k)) = (it s i).dbw ∧
     (∑ k : Fin 3, _L (part s i k)) = (it s i).dbc ∧
     (∑ k : Fin 3, _B (part s i k)) = (it s i).bExt ∧
     (∑ k : Fin 3, _C (part s i k)) = (it s i).cExt := fun s i => by
   have hp := _aM s (tagged s i) (hit_v s i)
   have hmap : (tagged s i).map Prod.fst = (it s i).ops :=
     List.map_fst_zip (le_of_eq (htg_len s i).symm)
   refine ⟨hp.1, fun k => ?_, by simpa [_b.ds, hmap] using hp.2.2.1,
     by simpa [_b.dbw, hmap] using hp.2.2.2.1,
     by simpa [_b.dbc, hmap] using hp.2.2.2.2.1,
     by simpa [_b.bExt, hmap] using hp.2.2.2.2.2.1,
     by simpa [_b.cExt, hmap] using hp.2.2.2.2.2.2⟩
   rw [hp.2.1 k, _bg (it s i).ops (tg s i) (htg_len s i) k]
 have hev : ∀ q : Bool × Fin (n + 3) × Fin 3,
     (E q).foldl _Z [] =
       [(q.1, _y (part q.1 q.2.1 q.2.2), _W (part q.1 q.2.1 q.2.2),
         if q.1 then _K (part q.1 q.2.1 q.2.2) else _L (part q.1 q.2.1 q.2.2),
         _B (part q.1 q.2.1 q.2.2), _C (part q.1 q.2.1 q.2.2))] := fun q =>
   _bd q.1 (part q.1 q.2.1 q.2.2) ((hpart_props q.1 q.2.1).1 q.2.2)
 let P_H4 (f : List (Bool × ℕ × ℕ × ℕ × Multiset ℕ × Multiset ℕ) → Bool × ℕ × ℕ → List (Bool × ℕ × ℕ × ℕ × Multiset ℕ × Multiset ℕ)) : Prop :=
   (∀ q, ((E q).foldl f []).length = 1 ∧ ((E q).foldl f [] |>.headD (false, 0, 0, 0, 0, 0)).1 = q.1) →
   ((univ.filter (P · = 0)).card = 0 ∨ (univ.filter (P · = 1)).card = 0 ∨ (univ.filter (P · = 2)).card = 0 ∨ d0 = 0) →
   (0 < e0 true → 0 < e0 false → j true ≠ j false) →
   (∀ s u, ((E (s, u.succ, P u + 2)).foldl f [] |>.headD (false, 0, 0, 0, 0, 0)).2.1 = 0) →
   (∑ k, m k) = ∑ s, (k0 s + ∑ u, ek s u) →
   (∀ k, (∑ u ∈ univ.filter (P · = k), ∑ s, ek s u) ≤ m k + m (k + 1)) →
   ∃ x y z : Perm (Fin ((∑ k, ((univ.filter (P · = k)).card + (univ.filter (P · = k + 2)).card + 1 +
       (∑ s, ∑ i, ((E (s, i, k)).foldl f [] |>.headD (false, 0, 0, 0, 0, 0)).2.1) + m k)) +
       (d0 + (∑ s, e0 s) + ∑ u, di u) +
       (∑ q, ((E q).foldl f [] |>.headD (false, 0, 0, 0, 0, 0)).2.2.1))),
     fullCycleType x =
       ((univ.filter (P · = 0)).card + (univ.filter (P · = (0 : Fin 3) + 2)).card + 1 +
         (∑ s, ∑ i, ((E (s, i, 0)).foldl f [] |>.headD (false, 0, 0, 0, 0, 0)).2.1) + m 0) ::ₘ
       ((univ.filter (P · = 1)).card + (univ.filter (P · = (1 : Fin 3) + 2)).card + 1 +
         (∑ s, ∑ i, ((E (s, i, 1)).foldl f [] |>.headD (false, 0, 0, 0, 0, 0)).2.1) + m 1) ::ₘ
       ((univ.filter (P · = 2)).card + (univ.filter (P · = (2 : Fin 3) + 2)).card + 1 +
         (∑ s, ∑ i, ((E (s, i, 2)).foldl f [] |>.headD (false, 0, 0, 0, 0, 0)).2.1) + m 2) ::ₘ
       replicate ((d0 + (∑ s, e0 s) + ∑ u, di u) + ∑ q, ((E q).foldl f [] |>.headD (false, 0, 0, 0, 0, 0)).2.2.1) 1 ∧
     fullCycleType y =
       (List.ofFn (fun i => Fin.cases (motive := fun _ => ℕ) (3 + d0 + e0 true + k0 true)
           (fun u => 2 + di u + (if u = j !true then e0 !true else 0) + ek true u) i +
           ∑ k, ((E (true, i, k)).foldl f [] |>.headD (false, 0, 0, 0, 0, 0)).2.2.2.1) : Multiset ℕ) +
         (∑ q, ((E q).foldl f [] |>.headD (false, 0, 0, 0, 0, 0)).2.2.2.2.1) + replicate (k0 false + ∑ u, ek false u) 1 ∧
     fullCycleType z =
       (List.ofFn (fun i => Fin.cases (motive := fun _ => ℕ) (3 + d0 + e0 false + k0 false)
           (fun u => 2 + di u + (if u = j !false then e0 !false else 0) + ek false u) i +
           ∑ k, ((E (false, i, k)).foldl f [] |>.headD (false, 0, 0, 0, 0, 0)).2.2.2.1) : Multiset ℕ) +
         (∑ q, ((E q).foldl f [] |>.headD (false, 0, 0, 0, 0, 0)).2.2.2.2.2) + replicate (k0 true + ∑ u, ek true u) 1 ∧
     x * y * z = 1 ∧ Transitive x y z
 have hH4' : P_H4 _Z := by
   have htr : ∀ f, f = _Z → P_H4 f → P_H4 _Z := fun f hf => by subst hf; exact id
   refine htr _ ?_ (hH4 n d0 e0 k0 m j di ek P E)
   funext st c
   rcases c with ⟨b, _ | x, _ | y⟩ <;>
   rcases st with _ | ⟨⟨_, _, _, _, _, _⟩, _ | ⟨⟨_, _, _, _, _, _⟩, _ | ⟨⟨_, _, _, _, _, _⟩, tl⟩⟩⟩ <;>
   rfl
 dsimp only [P_H4] at hH4'
 simp only [hev, List.length_singleton, List.headD_cons, true_and] at hH4'
 have hsr_eq : d0 + (∑ s : Bool, e0 s) + ∑ u, di u = sr := by
   rw [Fintype.sum_bool]; clear * - hsr; omega
 have hsum_K : (∑ s : Bool, (k0 s + ∑ u, ek s u)) = b₁ + c₁ := by
   rw [Fintype.sum_bool, hk_t, hk_f]; omega
 have hforb' : ∀ s (u : Fin (n + 2)), _y (part s u.succ (P u + 2)) = 0 := fun s u => by
   have hnil := _aN (it s u.succ).ops (tg s u.succ) (P u + 2) (hforb s u)
   change _y (((tagged s u.succ).filter (fun z => decide (z.2 = P u + 2))).map Prod.fst) = 0
   rw [hnil]; rfl
 have hW' : ∀ k, (∑ u ∈ univ.filter (P · = k), ∑ s : Bool, ek s u) ≤ m k + m (k + 1) := fun k => by
   have h1 : ∀ u, (∑ s : Bool, ek s u) = ek true u + ek false u := fun u => Fintype.sum_bool _
   simpa [h1] using hW k
 rcases hH4' (fun _ => trivial) hd0 hj hforb' (by rw [hm, hsum_K]) hW' with ⟨x, y, z, hx, hy, hz, hxyz, htr⟩
 have hFk : ∀ k : Fin 3, (∑ s : Bool, ∑ i : Fin (n + 3), _y (part s i k)) =
     ∑ s : Bool, ∑ i : Fin (n + 3), ((((if s then B i else C i).ops.map _j).zip (tg s i)).map (fun z => if z.2 = k then z.1 else 0)).sum :=
   fun k => Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun i _ => (hpart_props s i).2.1 k))
 have hF0' : (univ.filter (P · = 0)).card + (univ.filter (P · = (0 : Fin 3) + 2)).card + 1 +
     (∑ s, ∑ i, _y (part s i 0)) + m 0 = t := by
   rw [hFk 0]; exact hF0
 have hF1' : (univ.filter (P · = 1)).card + (univ.filter (P · = (1 : Fin 3) + 2)).card + 1 +
     (∑ s, ∑ i, _y (part s i 1)) + m 1 = p := by
   rw [hFk 1]; simpa using hF1
 have hF2' : (univ.filter (P · = 2)).card + (univ.filter (P · = (2 : Fin 3) + 2)).card + 1 +
     (∑ s, ∑ i, _y (part s i 2)) + m 2 = q := by
   rw [hFk 2]; simpa using hF2
 have hdS_eq : (∑ q : Bool × Fin (n + 3) × Fin 3, _W (part q.1 q.2.1 q.2.2)) =
     (∑ i, (B i).ds) + (∑ i, (C i).ds) := by
   rw [Fintype.sum_prod_type, Fintype.sum_bool]
   simp only [Fintype.sum_prod_type]
   congr 1
   · exact Finset.sum_congr rfl (fun i _ => (hpart_props true i).2.2.1)
   · exact Finset.sum_congr rfl (fun i _ => (hpart_props false i).2.2.1)
 have hD_eq : ∀ s (i : Fin (n + 3)),
     Fin.cases (motive := fun _ => ℕ) (3 + d0 + e0 s + k0 s)
       (fun u => 2 + di u + (if u = j !s then e0 !s else 0) + ek s u) i = (it s i).deg := fun s i => by
   refine Fin.cases ?_ ?_ i
   · simpa using hdeg0 s
   · intro u; simpa using hdegI s u
 have hbExt_eq : (∑ q : Bool × Fin (n + 3) × Fin 3, _B (part q.1 q.2.1 q.2.2)) =
     (∑ i, (B i).bExt) + (∑ i, (C i).bExt) := by
   rw [Fintype.sum_prod_type, Fintype.sum_bool]
   simp only [Fintype.sum_prod_type]
   congr 1
   · exact Finset.sum_congr rfl (fun i _ => (hpart_props true i).2.2.2.2.2.1)
   · exact Finset.sum_congr rfl (fun i _ => (hpart_props false i).2.2.2.2.2.1)
 have hcExt_eq : (∑ q : Bool × Fin (n + 3) × Fin 3, _C (part q.1 q.2.1 q.2.2)) =
     (∑ i, (B i).cExt) + (∑ i, (C i).cExt) := by
   rw [Fintype.sum_prod_type, Fintype.sum_bool]
   simp only [Fintype.sum_prod_type]
   congr 1
   · exact Finset.sum_congr rfl (fun i _ => (hpart_props true i).2.2.2.2.2.2)
   · exact Finset.sum_congr rfl (fun i _ => (hpart_props false i).2.2.2.2.2.2)
 have hdim : (∑ k : Fin 3, ((univ.filter (P · = k)).card + (univ.filter (P · = k + 2)).card + 1 +
     (∑ s : Bool, ∑ i : Fin (n + 3), ((E (s, i, k)).foldl _Z [] |>.headD (false, 0, 0, 0, 0, 0)).2.1) + m k)) +
     (d0 + (∑ s : Bool, e0 s) + ∑ u : Fin (n + 2), di u) +
     (∑ q : Bool × Fin (n + 3) × Fin 3, ((E q).foldl _Z [] |>.headD (false, 0, 0, 0, 0, 0)).2.2.1) = d := by
   simp only [hev, List.headD_cons]
   rw [Fin.sum_univ_three, hF0', hF1', hF2', hsr_eq, hdS_eq]; clear * - hd; omega
 subst hdim
 refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
 · rw [hx, hF0', hF1', hF2', hsr_eq, hdS_eq, add_assoc]
 · rw [hy, hbExt_eq, hk_f, add_assoc _ (∑ i, (B i).bExt)]
   congr 3; congr 1; funext i
   rw [hD_eq true i]; simp only [↓reduceIte]
   exact congrArg ((B i).deg + ·) (hpart_props true i).2.2.2.1
 · rw [hz, hcExt_eq, hk_t, add_assoc _ (∑ i, (B i).cExt)]
   congr 3; congr 1; funext i
   rw [hD_eq false i]; simp only [Bool.false_eq_true, ↓reduceIte]
   exact congrArg ((C i).deg + ·) (hpart_props false i).2.2.2.2.1

variable [Fact H1] [Fact H2] [Fact H3] [Fact H4]

omit [Fact H2] [Fact H3] [Fact H4] in
private lemma _a0 {d M p q t sr b₁ c₁ : ℕ}
   (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
   (hhi : ¬ (M + 1 ≤ t ∧ M ≤ p + q - 2)) (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁)
   (bf cf : List _b) (hbfl : bf.length = M) (hcfl : cf.length = M)
   (hbflex : List.Pairwise _o bf) (hcflex : List.Pairwise _o cf)
   (hbf_all : ∀ it ∈ bf, it.valid true) (hbf0 : 3 ≤ (bf[0]'(_w hbfl hM3)).deg)
   (hcf_all : ∀ it ∈ cf, it.valid false) (hcf0 : 3 ≤ (cf[0]'(_w hcfl hM3)).deg)
   (hnot33_D0 : _a bf + _a cf = 0 →
     ¬ ((bf[0]'(_w hbfl hM3)).deg = 3 ∧ (cf[0]'(_w hcfl hM3)).deg = 3))
   (hsum1 : (bf.map _b.deg).sum = (2 * M + 1) + sr + c₁)
   (hsum2 : (bf.map _b.deg).sum + b₁ = (cf.map _b.deg).sum + c₁)
   (hsum_f : p + q + t = (2 * M + 1) + _a bf + _a cf + b₁ + c₁)
   (hsrc : sr + 3 ≤ M + c₁) (hsrb : sr + 3 ≤ M + b₁)
   (hsr : sr ≤ _x bf cf ∨ M = 3)
   (hd : d = p + q + t + sr + _g bf + _g cf) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x = t ::ₘ p ::ₘ q ::ₘ
       Multiset.replicate (sr + _g bf + _g cf) 1 ∧
     fullCycleType y = _r bf + _d bf + _d cf +
       Multiset.replicate b₁ 1 ∧
     fullCycleType z = _s cf + _e bf + _e cf +
       Multiset.replicate c₁ 1 ∧
     x * y * z = 1 ∧ Transitive x y z := by
 have hH1 : H1 := Fact.out
 dsimp only [H1] at hH1
 set n := M - 3
 have hn3 : n + 3 = M := by clear * - hM3; omega
 let it (s : Bool) (i : Fin (n + 3)) : _b :=
   if s then bf[i.val]'(by clear * - hbfl hn3 i; omega) else cf[i.val]'(by clear * - hcfl hn3 i; omega)
 let D (s : Bool) (i : Fin (n + 3)) : ℕ := (it s i).deg
 let E (s : Bool) (i : Fin (n + 3)) : List (Bool × ℕ × ℕ) := _ao s (it s i).ops
 have hit_v : ∀ s i, (it s i).valid s := fun s i => by
   cases s
   · exact hcf_all _ (List.getElem_mem _)
   · exact hbf_all _ (List.getElem_mem _)
 have hev : ∀ s i, (E s i).foldl _Z [] =
     [(s, (it s i).dF, (it s i).ds, if s then (it s i).dbw else (it s i).dbc, (it s i).bExt, (it s i).cExt)] :=
   fun s i => _bd s (it s i).ops (hit_v s i).2
 let P_H1 (f : List (Bool × ℕ × ℕ × ℕ × Multiset ℕ × Multiset ℕ) → Bool × ℕ × ℕ → List (Bool × ℕ × ℕ × ℕ × Multiset ℕ × Multiset ℕ)) : Prop :=
   2 ≤ p → p ≤ q → 3 ≤ q → q ≤ t → ¬(n + 3 + 1 ≤ t ∧ n + 3 ≤ p + q - 2) → 1 ≤ b₁ → 1 ≤ c₁ →
   (∀ s i, 2 ≤ D s i ∧ ((E s i).foldl f []).length = 1 ∧ ((E s i).foldl f [] |>.headD (false, 0, 0, 0, 0, 0)).1 = s) →
   (∀ s (i j : Fin (n + 3)), i < j → D s i > D s j ∨ D s i = D s j ∧ ((E s i).foldl f [] |>.headD (false, 0, 0, 0, 0, 0)).2.1 ≥ ((E s j).foldl f [] |>.headD (false, 0, 0, 0, 0, 0)).2.1) →
   (∀ s, 3 ≤ D s 0) →
   ((∑ s, ∑ i, ((E s i).foldl f [] |>.headD (false, 0, 0, 0, 0, 0)).2.1) = 0 → ¬(D true 0 = 3 ∧ D false 0 = 3)) →
   (∑ i, D true i) = 2 * (n + 3) + 1 + sr + c₁ → (∑ i, D true i) + b₁ = (∑ i, D false i) + c₁ →
   p + q + t = 2 * (n + 3) + 1 + (∑ s, ∑ i, ((E s i).foldl f [] |>.headD (false, 0, 0, 0, 0, 0)).2.1) + b₁ + c₁ →
   sr + 3 ≤ n + 3 + c₁ → sr + 3 ≤ n + 3 + b₁ →
   (sr ≤ (∑ i, min (D true i - 2) (D false i - 2)) - 1 ∨ n + 3 = 3) →
   ∃ x y z : Perm (Fin (p + q + t + sr + ∑ s, ∑ i, ((E s i).foldl f [] |>.headD (false, 0, 0, 0, 0, 0)).2.2.1)),
     fullCycleType x = t ::ₘ p ::ₘ q ::ₘ replicate (sr + ∑ s, ∑ i, ((E s i).foldl f [] |>.headD (false, 0, 0, 0, 0, 0)).2.2.1) 1 ∧
     fullCycleType y = (List.ofFn (fun i => D true i + ((E true i).foldl f [] |>.headD (false, 0, 0, 0, 0, 0)).2.2.2.1) : Multiset ℕ) +
       (∑ s, ∑ i, ((E s i).foldl f [] |>.headD (false, 0, 0, 0, 0, 0)).2.2.2.2.1) + replicate b₁ 1 ∧
     fullCycleType z = (List.ofFn (fun i => D false i + ((E false i).foldl f [] |>.headD (false, 0, 0, 0, 0, 0)).2.2.2.1) : Multiset ℕ) +
       (∑ s, ∑ i, ((E s i).foldl f [] |>.headD (false, 0, 0, 0, 0, 0)).2.2.2.2.2) + replicate c₁ 1 ∧
     x * y * z = 1 ∧ Transitive x y z
 have hH1' : P_H1 _Z := by
   have htr : ∀ f, f = _Z → P_H1 f → P_H1 _Z := fun f hf => by subst hf; exact id
   refine htr _ ?_ (hH1 n p q t sr b₁ c₁ D E)
   funext st c
   rcases c with ⟨b, _ | x, _ | y⟩ <;>
   rcases st with _ | ⟨⟨_, _, _, _, _, _⟩, _ | ⟨⟨_, _, _, _, _, _⟩, _ | ⟨⟨_, _, _, _, _, _⟩, tl⟩⟩⟩ <;>
   rfl
 dsimp only [P_H1] at hH1'
 simp only [hev, List.length_singleton, List.headD_cons, true_and] at hH1'
 have hds_eq : (∑ s : Bool, ∑ i : Fin (n + 3), (it s i).ds) = _g bf + _g cf := by
   rw [Fintype.sum_bool, _g, _g, _f bf (hbfl.trans hn3.symm),
     _f cf (hcfl.trans hn3.symm)]; rfl
 have hdf_eq : (∑ s : Bool, ∑ i : Fin (n + 3), (it s i).dF) = _a bf + _a cf := by
   rw [Fintype.sum_bool, _a, _a, _f bf (hbfl.trans hn3.symm),
     _f cf (hcfl.trans hn3.symm)]; rfl
 have hsb_eq : (∑ i : Fin (n + 3), D true i) = (bf.map _b.deg).sum := by
   rw [_f bf (hbfl.trans hn3.symm)]; rfl
 have hsc_eq : (∑ i : Fin (n + 3), D false i) = (cf.map _b.deg).sum := by
   rw [_f cf (hcfl.trans hn3.symm)]; rfl
 have hdc_eq : (∑ i : Fin (n + 3), min (D true i - 2) (D false i - 2)) - 1 = _x bf cf := by
   have h1 := _U bf cf (by clear * - hM3; omega) hbfl hcfl hbf0 hcf0
   have h2 : (((bf.map (fun it => it.deg - 2)).zip (cf.map (fun it => it.deg - 2))).map (fun p => min p.1 p.2)).sum =
       ∑ i : Fin (n + 3), min (D true i - 2) (D false i - 2) := by
     rw [← List.sum_ofFn]; congr 1
     apply List.ext_getElem (by simp [hbfl, hcfl, hn3]); intro i hi _
     simp only [List.getElem_map, List.getElem_zip, List.getElem_ofFn, D, it, ite_true, Bool.false_eq_true, ite_false]
   rw [h2] at h1; clear * - h1; omega
 rcases hH1' hp2 hpq hq3 hqt (by rw [hn3]; exact hhi) hb1 hc1
     (fun s i => ⟨(hit_v s i).1, trivial⟩)
     (fun s i j hij => by
       cases s
       · exact List.pairwise_iff_getElem.mp hcflex i.val j.val (by clear * - hcfl hn3 i; omega) (by clear * - hcfl hn3 j; omega) hij
       · exact List.pairwise_iff_getElem.mp hbflex i.val j.val (by clear * - hbfl hn3 i; omega) (by clear * - hbfl hn3 j; omega) hij)
     (fun s => by cases s; exact hcf0; exact hbf0)
     (by rw [hdf_eq]; exact hnot33_D0)
     (by rw [hsb_eq, hn3]; exact hsum1) (by rw [hsb_eq, hsc_eq]; exact hsum2)
     (by rw [hdf_eq, hn3]; clear * - hsum_f; omega) (by rw [hn3]; exact hsrc) (by rw [hn3]; exact hsrb) (by rw [hdc_eq, hn3]; exact hsr) with
   ⟨x, y, z, hx, hy, hz, hxyz, htr⟩
 have hdim : p + q + t + sr + (∑ s : Bool, ∑ i : Fin (n + 3), ((E s i).foldl _Z [] |>.headD (false, 0, 0, 0, 0, 0)).2.2.1) = d := by
   simp only [hev, List.headD_cons]; rw [hds_eq]; clear * - hd; omega
 subst hdim
 refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
 · rw [hx, hds_eq, add_assoc]
 · rw [hy, Fintype.sum_bool]
   have h1 : (List.ofFn (fun i : Fin (n + 3) => D true i + (if True then (it true i).dbw else (it true i).dbc)) : Multiset ℕ) = _r bf := by
     simp only [↓reduceIte]; rw [_r, _J bf (hbfl.trans hn3.symm)]; rfl
   have h2 : (∑ i : Fin (n + 3), (it true i).bExt) = _d bf := by
     rw [_d, _f bf (hbfl.trans hn3.symm)]; rfl
   have h3 : (∑ i : Fin (n + 3), (it false i).bExt) = _d cf := by
     rw [_d, _f cf (hcfl.trans hn3.symm)]; rfl
   rw [h1, h2, h3, ← add_assoc]
 · rw [hz, Fintype.sum_bool]
   have h1 : (List.ofFn (fun i : Fin (n + 3) => D false i + (if false = true then (it false i).dbw else (it false i).dbc)) : Multiset ℕ) = _s cf := by
     simp only [Bool.false_eq_true, ↓reduceIte]; rw [_s, _J cf (hcfl.trans hn3.symm)]; rfl
   have h2 : (∑ i : Fin (n + 3), (it true i).cExt) = _e bf := by
     rw [_e, _f bf (hbfl.trans hn3.symm)]; rfl
   have h3 : (∑ i : Fin (n + 3), (it false i).cExt) = _e cf := by
     rw [_e, _f cf (hcfl.trans hn3.symm)]; rfl
   rw [h1, h2, h3, ← add_assoc]

omit [Fact H3] in
private lemma _V {d M p q t sr b₁ c₁ : ℕ}
   (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
   (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁)
   (bf cf : List _b) (hbfl : bf.length = M) (hcfl : cf.length = M)
   (hbflex : List.Pairwise _o bf) (hcflex : List.Pairwise _o cf)
   (hbf_all : ∀ it ∈ bf, it.valid true) (hbf0 : 3 ≤ (bf[0]'(_w hbfl hM3)).deg)
   (hcf_all : ∀ it ∈ cf, it.valid false) (hcf0 : 3 ≤ (cf[0]'(_w hcfl hM3)).deg)
   (h2_b : ∀ it ∈ bf, ∀ op ∈ it.ops, _j op ≤ 2)
   (h2_c : ∀ it ∈ cf, ∀ op ∈ it.ops, _j op ≤ 2)
   (hsum1 : (bf.map _b.deg).sum = (2 * M + 1) + sr + c₁)
   (hsum2 : (bf.map _b.deg).sum + b₁ = (cf.map _b.deg).sum + c₁)
   (hsum_f : p + q + t = (2 * M + 1) + _a bf + _a cf + b₁ + c₁)
   (hsrc : sr + 3 ≤ M + c₁) (hsrb : sr + 3 ≤ M + b₁)
   (h2D_b2 : ∀ i (hi : i < M), (bf[i]'(hbfl.symm ▸ hi)).deg = 2 →
     2 * (bf[i]'(hbfl.symm ▸ hi)).dF ≤ _a bf + 2)
   (h2D_c2 : ∀ i (hi : i < M), (cf[i]'(hcfl.symm ▸ hi)).deg = 2 →
     2 * (cf[i]'(hcfl.symm ▸ hi)).dF ≤ _a cf + 2)
   (hdeg2_u1z :
     (∀ it ∈ bf, it.deg = 2 → it.u1 = 0 → it.dF = 0) ∨
     (∀ it ∈ cf, it.deg = 2 → it.u1 = 0 → it.dF = 0) ∨
     (bf[0]'(_w hbfl hM3)).deg ≤ 4 ∨
     (cf[0]'(_w hcfl hM3)).deg ≤ 4)
   (hnot33_D0 : _a bf + _a cf = 0 →
     ¬ ((bf[0]'(_w hbfl hM3)).deg = 3 ∧ (cf[0]'(_w hcfl hM3)).deg = 3))
   (hna3 : ¬ ((∀ it ∈ bf, it.deg = 3) ∧ (∀ it ∈ cf, it.deg = 3) ∧ sr = M - 2 ∧ b₁ = 1 ∧ c₁ = 1))
   (hsr : sr ≤ _x bf cf ∨ M = 3)
   (hd : d = p + q + t + sr + _g bf + _g cf) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x = t ::ₘ p ::ₘ q ::ₘ
       Multiset.replicate (sr + _g bf + _g cf) 1 ∧
     fullCycleType y = _r bf + _d bf + _d cf +
       Multiset.replicate b₁ 1 ∧
     fullCycleType z = _s cf + _e bf + _e cf +
       Multiset.replicate c₁ 1 ∧
     x * y * z = 1 ∧ Transitive x y z := by
 by_cases hlow : M + 1 ≤ t ∧ M ≤ p + q - 2
 · have hH2 : H2 := Fact.out
   dsimp only [H2] at hH2
   set n := M - 3
   have hn3 : n + 3 = M := by clear * - hM3; omega
   let it (s : Bool) (i : Fin (n + 3)) : _b :=
     if s then bf[i.val]'(by clear * - hbfl hn3 i; omega) else cf[i.val]'(by clear * - hcfl hn3 i; omega)
   let D (s : Bool) (i : Fin (n + 3)) : ℕ := (it s i).deg
   let O (s : Bool) (i : Fin (n + 3)) : List ℕ := (it s i).ops.map _j
   have hO_sum : ∀ s i, (O s i).sum = (it s i).dF := fun s i => by
     have aux : ∀ ops : List S5Op, (ops.map _j).sum = _y ops := fun ops => by
       induction ops with | nil => rfl | cons a r ih => simp [_y, ih]
     exact aux (it s i).ops
   have hO_cnt1 : ∀ s i, (O s i).count 1 = (it s i).u1 := fun s i => by
     have aux : ∀ ops : List S5Op, (ops.map _j).count 1 = (ops.filter (fun op => decide (_j op = 1))).length := fun ops => by
       induction ops with
       | nil => rfl
       | cons a r ih =>
         simp only [List.map_cons, List.count_cons, List.filter_cons]
         by_cases h1 : _j a = 1 <;> simp [h1, ih]
     exact aux (it s i).ops
   have hdf_s : ∀ s, (∑ i : Fin (n + 3), (O s i).sum) = if s then _a bf else _a cf := fun s => by
     simp_rw [hO_sum]; cases s <;> simp only [ite_true, Bool.false_eq_true, ite_false]
     · rw [_a, _f cf (hcfl.trans hn3.symm)]; rfl
     · rw [_a, _f bf (hbfl.trans hn3.symm)]; rfl
   have hsb_eq : (∑ i : Fin (n + 3), D true i) = (bf.map _b.deg).sum := by
     rw [_f bf (hbfl.trans hn3.symm)]; rfl
   have hsc_eq : (∑ i : Fin (n + 3), D false i) = (cf.map _b.deg).sum := by
     rw [_f cf (hcfl.trans hn3.symm)]; rfl
   have hdc_eq : (∑ i : Fin (n + 3), min (D true i - 2) (D false i - 2)) - 1 = _x bf cf := by
     have h1 := _U bf cf (by clear * - hM3; omega) hbfl hcfl hbf0 hcf0
     have h2 : (((bf.map (fun it => it.deg - 2)).zip (cf.map (fun it => it.deg - 2))).map (fun p => min p.1 p.2)).sum =
         ∑ i : Fin (n + 3), min (D true i - 2) (D false i - 2) := by
       rw [← List.sum_ofFn]; congr 1
       apply List.ext_getElem (by simp [hbfl, hcfl, hn3]); intro i hi _
       simp only [List.getElem_map, List.getElem_zip, List.getElem_ofFn, D, it, ite_true, Bool.false_eq_true, ite_false]
     rw [h2] at h1; clear * - h1; omega
   have hu1z : (∃ s, ∀ i, D s i = 2 → (O s i).count 1 = 0 → O s i = []) ∨ D true 0 ≤ 4 ∨ D false 0 ≤ 4 := by
     rcases hdeg2_u1z with hb | hc | hb4 | hc4
     · left; exact ⟨true, fun i h2 hc0 => by
         have h0 := hb _ (List.getElem_mem _) h2 (by change (it true i).u1 = 0; rw [← hO_cnt1 true i]; exact hc0)
         change (it true i).dF = 0 at h0
         rw [← hO_sum true i] at h0
         cases hops : (it true i).ops with
         | nil => simp [O, hops]
         | cons op tl =>
           have hge := _az op
           simp [O, hops] at h0; omega⟩
     · left; exact ⟨false, fun i h2 hc0 => by
         have h0 := hc _ (List.getElem_mem _) h2 (by change (it false i).u1 = 0; rw [← hO_cnt1 false i]; exact hc0)
         change (it false i).dF = 0 at h0
         rw [← hO_sum false i] at h0
         cases hops : (it false i).ops with
         | nil => simp [O, hops]
         | cons op tl =>
           have hge := _az op
           simp [O, hops] at h0; omega⟩
     · exact Or.inr (Or.inl hb4)
     · exact Or.inr (Or.inr hc4)
   have hna3' : ¬((∀ s i, D s i = 3) ∧ sr = M - 2 ∧ b₁ = 1 ∧ c₁ = 1) := by
     rintro ⟨hall, hsr', hb1', hc1'⟩
     refine hna3 ⟨fun x hx => ?_, fun x hx => ?_, hsr', hb1', hc1'⟩
     · rcases List.getElem_of_mem hx with ⟨i, hi, rfl⟩
       exact hall true ⟨i, by clear * - hi hbfl hn3; omega⟩
     · rcases List.getElem_of_mem hx with ⟨i, hi, rfl⟩
       exact hall false ⟨i, by clear * - hi hcfl hn3; omega⟩
   specialize hH2 n p q t sr b₁ c₁ D O
   simp only [hn3] at hH2
   rcases hH2 hp2 hpq hq3 hqt hlow.1 hlow.2 hb1 hc1
       (fun s i => by
         cases s
         · refine ⟨(hcf_all _ (List.getElem_mem _)).1, fun x hx => ?_⟩
           rcases List.mem_map.mp hx with ⟨op, hop, rfl⟩
           exact ⟨_az op, h2_c _ (List.getElem_mem _) op hop⟩
         · refine ⟨(hbf_all _ (List.getElem_mem _)).1, fun x hx => ?_⟩
           rcases List.mem_map.mp hx with ⟨op, hop, rfl⟩
           exact ⟨_az op, h2_b _ (List.getElem_mem _) op hop⟩)
       (fun s i j hij => by
         simp_rw [hO_sum]; cases s
         · exact List.pairwise_iff_getElem.mp hcflex i.val j.val (by clear * - hcfl hn3 i; omega) (by clear * - hcfl hn3 j; omega) hij
         · exact List.pairwise_iff_getElem.mp hbflex i.val j.val (by clear * - hbfl hn3 i; omega) (by clear * - hbfl hn3 j; omega) hij)
       (fun s => by cases s; exact hcf0; exact hbf0)
       (by rw [hsb_eq]; exact hsum1) (by rw [hsb_eq, hsc_eq]; exact hsum2)
       (by rw [hdf_s true, hdf_s false]; exact hsum_f) hsrc hsrb
       (fun s i h2 => by
         rw [hO_sum, hdf_s s]; cases s
         · exact h2D_c2 i.val (by clear * - hn3 i; omega) h2
         · exact h2D_b2 i.val (by clear * - hn3 i; omega) h2)
       hu1z (by rw [hdf_s true, hdf_s false]; exact hnot33_D0) hna3' (by rw [hdc_eq]; exact hsr) with
     ⟨π, d0, e0, k0, m, j, di, ek, P, tg,
      htg_len, hd0, hj, hsr_eq, hk_t, hk_f, hdeg0, hdegI, hforb, hm, hF0, hF1, hF2, hW⟩
   let B : Fin (n + 3) → _b := fun i => it true (π true i)
   let C : Fin (n + 3) → _b := fun i => it false (π false i)
   have hB_ds : (∑ i, (B i).ds) = _g bf := by
     dsimp only [B]; rw [Equiv.sum_comp (π true) (fun i => (it true i).ds), _g, _f bf (hbfl.trans hn3.symm)]; rfl
   have hC_ds : (∑ i, (C i).ds) = _g cf := by
     dsimp only [C]; rw [Equiv.sum_comp (π false) (fun i => (it false i).ds), _g, _f cf (hcfl.trans hn3.symm)]; rfl
   have hres := _aH (n := n) (d := d) (p := p) (q := q) (t := t) (sr := sr)
     (b₁ := b₁) (c₁ := c₁) (d0 := d0) e0 k0 m j di ek P B C
     (fun i => hbf_all _ (List.getElem_mem _)) (fun i => hcf_all _ (List.getElem_mem _)) tg
     (fun s i => by have h := htg_len s i; cases s <;> simpa [B, C, O] using h)
     hd0 hj hsr_eq hk_t hk_f
     (fun s => by have h := hdeg0 s; cases s <;> simpa [B, C, D] using h)
     (fun s u => by have h := hdegI s u; cases s <;> simpa [B, C, D] using h)
     hforb hm (by simpa [B, C, O] using hF0) (by simpa [B, C, O] using hF1) (by simpa [B, C, O] using hF2)
     hW (by rw [hB_ds, hC_ds]; exact hd)
   have hBy : (List.ofFn (fun i => (B i).deg + (B i).dbw) : Multiset ℕ) = _r bf := by
     dsimp only [B]; rw [_aA (π true) (fun i => (it true i).deg + (it true i).dbw), _r, _J bf (hbfl.trans hn3.symm)]; rfl
   have hCz : (List.ofFn (fun i => (C i).deg + (C i).dbc) : Multiset ℕ) = _s cf := by
     dsimp only [C]; rw [_aA (π false) (fun i => (it false i).deg + (it false i).dbc), _s, _J cf (hcfl.trans hn3.symm)]; rfl
   have hBbe : (∑ i, (B i).bExt) = _d bf := by
     dsimp only [B]; rw [Equiv.sum_comp (π true) (fun i => (it true i).bExt), _d, _f bf (hbfl.trans hn3.symm)]; rfl
   have hCbe : (∑ i, (C i).bExt) = _d cf := by
     dsimp only [C]; rw [Equiv.sum_comp (π false) (fun i => (it false i).bExt), _d, _f cf (hcfl.trans hn3.symm)]; rfl
   have hBce : (∑ i, (B i).cExt) = _e bf := by
     dsimp only [B]; rw [Equiv.sum_comp (π true) (fun i => (it true i).cExt), _e, _f bf (hbfl.trans hn3.symm)]; rfl
   have hCce : (∑ i, (C i).cExt) = _e cf := by
     dsimp only [C]; rw [Equiv.sum_comp (π false) (fun i => (it false i).cExt), _e, _f cf (hcfl.trans hn3.symm)]; rfl
   rw [hB_ds, hC_ds, hBy, hCz, hBbe, hCbe, hBce, hCce] at hres
   exact hres
 · exact _a0 hM3 hp2 hpq hq3 hqt hlow hb1 hc1 bf cf hbfl hcfl hbflex hcflex
     hbf_all hbf0 hcf_all hcf0 hnot33_D0 hsum1 hsum2 hsum_f hsrc hsrb hsr hd

omit [Fact H3] in
private lemma _bp {d M p q t sr b₁ c₁ : ℕ}
   (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
   (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁)
   (bf cf : List _b) (hbfl : bf.length = M) (hcfl : cf.length = M)
   (hbflex : List.Pairwise _o bf) (hcflex : List.Pairwise _o cf)
   (hbf_all : ∀ it ∈ bf, it.valid true) (hbf0 : 3 ≤ (bf[0]'(_w hbfl hM3)).deg)
   (hcf_all : ∀ it ∈ cf, it.valid false) (hcf0 : 3 ≤ (cf[0]'(_w hcfl hM3)).deg)
   (h2_b : ∀ it ∈ bf, ∀ op ∈ it.ops, _j op ≤ 2)
   (h2_c : ∀ it ∈ cf, ∀ op ∈ it.ops, _j op ≤ 2)
   (hsum1 : (bf.map _b.deg).sum = (2 * M + 1) + sr + c₁)
   (hsum2 : (bf.map _b.deg).sum + b₁ = (cf.map _b.deg).sum + c₁)
   (hsum_f : p + q + t = (2 * M + 1) + _a bf + _a cf + b₁ + c₁)
   (hsrc : sr + 3 ≤ M + c₁) (hsrb : sr + 3 ≤ M + b₁)
   (hdeg2_side :
     ((∀ i (hi : i < M), (bf[i]'(hbfl.symm ▸ hi)).deg = 2 →
         2 * (bf[i]'(hbfl.symm ▸ hi)).dF ≤ _a bf + 2) ∧
       (∀ it ∈ cf, it.deg = 2 → it.dF = 0)) ∨
     ((∀ i (hi : i < M), (cf[i]'(hcfl.symm ▸ hi)).deg = 2 →
         2 * (cf[i]'(hcfl.symm ▸ hi)).dF ≤ _a cf + 2) ∧
       (∀ it ∈ bf, it.deg = 2 → it.dF = 0)))
   (hnot33_D0 : _a bf + _a cf = 0 →
     ¬ ((bf[0]'(_w hbfl hM3)).deg = 3 ∧ (cf[0]'(_w hcfl hM3)).deg = 3))
   (hna3 : ¬ ((∀ it ∈ bf, it.deg = 3) ∧ (∀ it ∈ cf, it.deg = 3) ∧ sr = M - 2 ∧ b₁ = 1 ∧ c₁ = 1))
   (hsr : sr ≤ _x bf cf ∨ M = 3)
   (hd : d = p + q + t + sr + _g bf + _g cf) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x = t ::ₘ p ::ₘ q ::ₘ
       Multiset.replicate (sr + _g bf + _g cf) 1 ∧
     fullCycleType y = _r bf + _d bf + _d cf +
       Multiset.replicate b₁ 1 ∧
     fullCycleType z = _s cf + _e bf + _e cf +
       Multiset.replicate c₁ 1 ∧
     x * y * z = 1 ∧ Transitive x y z := by
 rcases hdeg2_side with ⟨hb2, hc0⟩ | ⟨hc2, hb0⟩
 · exact _V hM3 hp2 hpq hq3 hqt hb1 hc1 bf cf hbfl hcfl hbflex hcflex
     hbf_all hbf0 hcf_all hcf0 h2_b h2_c hsum1 hsum2 hsum_f hsrc hsrb hb2
     (fun i hi h2 => by rw [hc0 _ (List.getElem_mem _) h2]; omega)
     (Or.inr (Or.inl (fun it hit h2 _ => hc0 it hit h2))) hnot33_D0 hna3 hsr hd
 · exact _V hM3 hp2 hpq hq3 hqt hb1 hc1 bf cf hbfl hcfl hbflex hcflex
     hbf_all hbf0 hcf_all hcf0 h2_b h2_c hsum1 hsum2 hsum_f hsrc hsrb
     (fun i hi h2 => by rw [hb0 _ (List.getElem_mem _) h2]; omega) hc2
     (Or.inl (fun it hit h2 _ => hb0 it hit h2)) hnot33_D0 hna3 hsr hd

omit [Fact H1] [Fact H2] in
private lemma _au {d M p q t sr b₁ c₁ Dm d_00 d_start d_end eb0 ec0 : ℕ}
   (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
   (hMt1 : M + 1 ≤ t) (hMpq : M ≤ p + q - 2) (hDm3 : 3 ≤ Dm)
   (b_cur c_in : List _b) (hblen : b_cur.length = M) (hclen : c_in.length = M)
   (hb_all : ∀ it ∈ b_cur, it.valid true) (hc_all : ∀ it ∈ c_in, it.valid false)
   (hbd_b : ∀ it ∈ b_cur, ∀ op ∈ it.ops, 1 ≤ _j op ∧ _j op ≤ Dm)
   (hbd_c : ∀ it ∈ c_in, ∀ op ∈ it.ops, 1 ≤ _j op ∧ _j op ≤ Dm)
   (js je : Fin (M - 1)) (d_int eb_int ec_int : List ℕ)
   (hdil : d_int.length = M - 1) (hebl : eb_int.length = M - 1) (hecl : ec_int.length = M - 1)
   (hd_tot : d_00 + d_start + d_end + d_int.sum = sr)
   (hb0_eq : 3 + d_00 + d_start + eb0 = (b_cur[0]'(_w hblen hM3)).deg)
   (hc0_eq : 3 + d_00 + d_end + ec0 = (c_in[0]'(_w hclen hM3)).deg)
   (hpt : ∀ i (hi : i < M - 1),
     2 + d_int[i]'(hdil.symm ▸ hi) + (if i = je.val then d_end else 0) + eb_int[i]'(hebl.symm ▸ hi) =
       (b_cur[i + 1]'(_h hblen hi)).deg ∧
     2 + d_int[i]'(hdil.symm ▸ hi) + (if i = js.val then d_start else 0) + ec_int[i]'(hecl.symm ▸ hi) =
       (c_in[i + 1]'(_h hclen hi)).deg)
   (heb_tot : eb0 + eb_int.sum = c₁) (hec_tot : ec0 + ec_int.sum = b₁)
   (hjs_ne : 0 < d_start → 0 < d_end → js ≠ je)
   (hsum_f : p + q + t = (2 * M + 1) + _a b_cur + _a c_in + b₁ + c₁)
   (hcost_leB : ∀ u : Fin (M - 1),
     1 + ((b_cur[u.val + 1]'(_h hblen u.isLt)).dF + (c_in[u.val + 1]'(_h hclen u.isLt)).dF) +
       (eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)) ≤ (t - M) + q - 1)
   (hcond :
     let n := M - 3
     let O (s : Bool) (i : Fin (n + 3)) :=
       ((if s then b_cur[i.val]'(by clear * - hblen hM3 i; omega) else c_in[i.val]'(by clear * - hclen hM3 i; omega)).ops).map _j
     let u1 i := (O true i).count 1 + (O false i).count 1
     let ek (s : Bool) (u : Fin (n + 2)) :=
       if s then eb_int[u.val]'(by clear * - hebl hM3 u; omega) else ec_int[u.val]'(by clear * - hecl hM3 u; omega)
     let w i := Fin.cases (eb0 + ec0) (fun u => ek true u + ek false u) i + u1 i
     let o2 i := ((O true i ++ O false i).filter (fun x => decide (2 ≤ x))).sum
     let has2 i := 2 ∈ O true i ∨ 2 ∈ O false i
     (Dm - 2 ≤ w 0 ∧ Dm + max (Dm - 2) (u1 0) ≤ ∑ i, w i ∧
       (∀ u : Fin (n + 2), o2 u.succ ≤ o2 0 + (max (Dm - 2) (u1 0) - (Dm - 2)) + Dm ∨
         o2 u.succ ≤ o2 0 + (max (Dm - 2) (u1 0) - (Dm - 2)) + Dm + 2 ∧ has2 u.succ) ∧
       (w 0 ≤ max (Dm - 2) (u1 0) → 2 ≤ (univ.filter (fun u : Fin (n + 2) => 1 ≤ w u.succ)).card)) ∨
     ∃ u0, Dm - 2 ≤ u0 ∧ u0 < w 0 ∧ Dm + u0 ≤ ∑ i, w i ∧
       ∀ u : Fin (n + 2), o2 u.succ ≤ o2 0 + (u0 - (Dm - 2)) + Dm ∨
         o2 u.succ ≤ o2 0 + (u0 - (Dm - 2)) + Dm + 2 ∧ has2 u.succ)
   (hd : d = p + q + t + sr + _g b_cur + _g c_in) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x = t ::ₘ p ::ₘ q ::ₘ
       Multiset.replicate (sr + _g b_cur + _g c_in) 1 ∧
     fullCycleType y = _r b_cur + _d b_cur + _d c_in +
       Multiset.replicate b₁ 1 ∧
     fullCycleType z = _s c_in + _e b_cur + _e c_in +
       Multiset.replicate c₁ 1 ∧
     x * y * z = 1 ∧ Transitive x y z := by
 have hH3 : H3 := Fact.out
 dsimp only [H3] at hH3
 set n := M - 3
 have hn3 : n + 3 = M := by clear * - hM3; omega
 have hn2 : n + 2 = M - 1 := by clear * - hM3; omega
 let eN : Fin (n + 2) ≃ Fin (M - 1) := finCongr hn2
 have heN : ∀ u : Fin (n + 2), (eN u).val = u.val := fun _ => rfl
 let B : Fin (n + 3) → _b := fun i => b_cur[i.val]'(by clear * - hblen hn3 i; omega)
 let C : Fin (n + 3) → _b := fun i => c_in[i.val]'(by clear * - hclen hn3 i; omega)
 let O (s : Bool) (i : Fin (n + 3)) : List ℕ := ((if s then B i else C i).ops).map _j
 let e0 : Bool → ℕ := fun s => if s then d_start else d_end
 let k0 : Bool → ℕ := fun s => if s then eb0 else ec0
 let j : Bool → Fin (n + 2) := fun s => eN.symm (if s then js else je)
 let di : Fin (n + 2) → ℕ := fun u => d_int[u.val]'(by clear * - hdil hn2 u; omega)
 let ek : Bool → Fin (n + 2) → ℕ := fun s u =>
   if s then eb_int[u.val]'(by clear * - hebl hn2 u; omega) else ec_int[u.val]'(by clear * - hecl hn2 u; omega)
 have hO_sum : ∀ s i, (O s i).sum = (if s then B i else C i).dF := fun s i => by
   have aux : ∀ ops, (ops.map _j).sum = _y ops := fun ops => by
     induction ops with | nil => rfl | cons a r ih => simp [_y, ih]
   exact aux _
 have hdf_tot : (∑ s : Bool, ∑ i : Fin (n + 3), (O s i).sum) = _a b_cur + _a c_in := by
   rw [Fintype.sum_bool]; simp_rw [hO_sum]
   rw [_a, _a, _f b_cur (hblen.trans hn3.symm),
     _f c_in (hclen.trans hn3.symm)]; rfl
 specialize hH3 n p q t sr b₁ c₁ Dm d_00 e0 k0 j di ek O
 simp only [hn3] at hH3
 rcases hH3 hp2 hpq hq3 hqt hMt1 hMpq hDm3
     (fun s i x hx => by
       rcases List.mem_map.mp hx with ⟨op, hop, rfl⟩
       cases s
       · exact hbd_c _ (List.getElem_mem _) op hop
       · exact hbd_b _ (List.getElem_mem _) op hop)
     (by
       have h1 : (∑ u : Fin (n + 2), di u) = d_int.sum := by
         simpa [di] using (_f d_int (hdil.trans hn2.symm) id).symm
       simpa [e0, h1] using hd_tot)
     (by
       have h1 : (∑ u : Fin (n + 2), ek true u) = eb_int.sum := by
         simpa [ek] using (_f eb_int (hebl.trans hn2.symm) id).symm
       simpa [k0, h1] using heb_tot)
     (by
       have h1 : (∑ u : Fin (n + 2), ek false u) = ec_int.sum := by
         simpa [ek] using (_f ec_int (hecl.trans hn2.symm) id).symm
       simpa [k0, h1] using hec_tot)
     (fun hs he hje => hjs_ne hs he (by simpa [j] using congrArg eN hje))
     (by rw [hdf_tot]; clear * - hsum_f; omega)
     (fun u => by
       rw [hO_sum true u.succ, hO_sum false u.succ]
       have hu := hcost_leB (eN u)
       simp only [heN] at hu
       simp only [B, C, ek, Fin.val_succ, ite_true, Bool.false_eq_true, ite_false]
       clear * - hu; omega)
     hcond with
   ⟨m, P, tg, htg_len, hd0, hforb, hm, hF0, hF1, hF2, hW⟩
 have hB_ds : (∑ i, (B i).ds) = _g b_cur := by
   rw [_g, _f b_cur (hblen.trans hn3.symm) _b.ds]
 have hC_ds : (∑ i, (C i).ds) = _g c_in := by
   rw [_g, _f c_in (hclen.trans hn3.symm) _b.ds]
 have hB_wms : (List.ofFn (fun i => (B i).deg + (B i).dbw) : Multiset ℕ) = _r b_cur := by
   rw [_r, _J b_cur (hblen.trans hn3.symm)]
 have hC_cms : (List.ofFn (fun i => (C i).deg + (C i).dbc) : Multiset ℕ) = _s c_in := by
   rw [_s, _J c_in (hclen.trans hn3.symm)]
 have hB_be : (∑ i, (B i).bExt) = _d b_cur := by
   rw [_d, _f b_cur (hblen.trans hn3.symm) _b.bExt]
 have hC_be : (∑ i, (C i).bExt) = _d c_in := by
   rw [_d, _f c_in (hclen.trans hn3.symm) _b.bExt]
 have hB_ce : (∑ i, (B i).cExt) = _e b_cur := by
   rw [_e, _f b_cur (hblen.trans hn3.symm) _b.cExt]
 have hC_ce : (∑ i, (C i).cExt) = _e c_in := by
   rw [_e, _f c_in (hclen.trans hn3.symm) _b.cExt]
 have hres := _aH (n := n) (d := d) (p := p) (q := q) (t := t) (sr := sr) (b₁ := b₁) (c₁ := c₁) (d0 := d_00)
   e0 k0 m j di ek P B C (fun i => hb_all _ (List.getElem_mem _)) (fun i => hc_all _ (List.getElem_mem _)) tg
   (fun s i => by simpa [O] using htg_len s i) hd0
   (fun hs he hje => hjs_ne hs he (by simpa [j] using congrArg eN hje))
   (by
     have h1 : (∑ u : Fin (n + 2), di u) = d_int.sum := by
       simpa [di] using (_f d_int (hdil.trans hn2.symm) id).symm
     simpa [e0, h1] using hd_tot)
   (by
     have h1 : (∑ u : Fin (n + 2), ek true u) = eb_int.sum := by
       simpa [ek] using (_f eb_int (hebl.trans hn2.symm) id).symm
     simpa [k0, h1] using heb_tot)
   (by
     have h1 : (∑ u : Fin (n + 2), ek false u) = ec_int.sum := by
       simpa [ek] using (_f ec_int (hecl.trans hn2.symm) id).symm
     simpa [k0, h1] using hec_tot)
   (fun s => by cases s; simpa [e0, k0, C] using hc0_eq; simpa [e0, k0, B] using hb0_eq)
   (fun s u => by
     have hpu := hpt u.val (by clear * - hn2 u; omega)
     have hj_iff : ∀ s', (u = j s') ↔ (u.val = (if s' then js else je).val) := fun s' => by
       simp [j, Fin.ext_iff, eN]
     cases s
     · simpa [e0, di, ek, C, hj_iff true] using hpu.2
     · simpa [e0, di, ek, B, hj_iff false] using hpu.1)
   hforb hm hF0 hF1 hF2 hW (by rw [hB_ds, hC_ds]; exact hd)
 rw [hB_ds, hC_ds, hB_wms, hC_cms, hB_be, hC_be, hB_ce, hC_ce] at hres
 exact hres

omit [Fact H1] [Fact H2] [Fact H3] [Fact H4] in
private lemma _a1 (ops1 ops2 : List S5Op) :
   ((ops1 ++ ops2).filter (fun op => decide (_j op = 1))).length =
   (ops1.map _j).count 1 + (ops2.map _j).count 1 := by
 have aux : ∀ (ops : List S5Op), (ops.filter (fun op => decide (_j op = 1))).length = (ops.map _j).count 1 := fun ops => by
   induction ops with
   | nil => rfl
   | cons a r ih =>
     simp only [List.filter_cons, List.map_cons, List.count_cons]
     by_cases h1 : _j a = 1 <;> simp [h1, ih]
 rw [List.filter_append, List.length_append, aux ops1, aux ops2]

omit [Fact H1] [Fact H2] [Fact H3] [Fact H4] in
private lemma _aJ (ops1 ops2 : List S5Op) :
   (((ops1 ++ ops2).filter (fun op => decide (2 ≤ _j op))).map _j).sum =
   ((ops1.map _j ++ ops2.map _j).filter (fun x => decide (2 ≤ x))).sum := by
 rw [← List.map_append, List.filter_map]; simp [Function.comp_def]

omit [Fact H1] [Fact H2] [Fact H3] [Fact H4] in
private lemma _b1 (ops1 ops2 : List S5Op) :
   (∃ op ∈ (ops1 ++ ops2).filter (fun op => decide (2 ≤ _j op)), _j op = 2) ↔
   (2 ∈ ops1.map _j ∨ 2 ∈ ops2.map _j) := by
 constructor
 · rintro ⟨op, hop, h2⟩
   rcases List.mem_append.mp (List.mem_filter.mp hop).1 with h | h
   · exact Or.inl (List.mem_map.mpr ⟨op, h, h2⟩)
   · exact Or.inr (List.mem_map.mpr ⟨op, h, h2⟩)
 · rintro (h | h) <;> rcases List.mem_map.mp h with ⟨op, hop, h2⟩
   · exact ⟨op, List.mem_filter.mpr ⟨List.mem_append_left _ hop, by simp [h2]⟩, h2⟩
   · exact ⟨op, List.mem_filter.mpr ⟨List.mem_append_right _ hop, by simp [h2]⟩, h2⟩

omit [Fact H1] [Fact H2] in
private lemma _aO {d M p q t sr b₁ c₁ Dm d_00 d_start d_end eb0 ec0 : ℕ}
   (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
   (hMt1 : M + 1 ≤ t) (hMpq : M ≤ p + q - 2) (hDm3 : 3 ≤ Dm)
   (b_cur c_in : List _b) (hblen : b_cur.length = M) (hclen : c_in.length = M)
   (hb_all : ∀ it ∈ b_cur, it.valid true) (hc_all : ∀ it ∈ c_in, it.valid false)
   (hbd_b : ∀ it ∈ b_cur, ∀ op ∈ it.ops, 1 ≤ _j op ∧ _j op ≤ Dm)
   (hbd_c : ∀ it ∈ c_in, ∀ op ∈ it.ops, 1 ≤ _j op ∧ _j op ≤ Dm)
   (js je : Fin (M - 1)) (d_int eb_int ec_int : List ℕ)
   (hdil : d_int.length = M - 1) (hebl : eb_int.length = M - 1) (hecl : ec_int.length = M - 1)
   (hd_tot : d_00 + d_start + d_end + d_int.sum = sr)
   (hb0_eq : 3 + d_00 + d_start + eb0 = (b_cur[0]'(_w hblen hM3)).deg)
   (hc0_eq : 3 + d_00 + d_end + ec0 = (c_in[0]'(_w hclen hM3)).deg)
   (hpt : ∀ i (hi : i < M - 1),
     2 + d_int[i]'(hdil.symm ▸ hi) + (if i = je.val then d_end else 0) + eb_int[i]'(hebl.symm ▸ hi) =
       (b_cur[i + 1]'(_h hblen hi)).deg ∧
     2 + d_int[i]'(hdil.symm ▸ hi) + (if i = js.val then d_start else 0) + ec_int[i]'(hecl.symm ▸ hi) =
       (c_in[i + 1]'(_h hclen hi)).deg)
   (heb_tot : eb0 + eb_int.sum = c₁) (hec_tot : ec0 + ec_int.sum = b₁)
   (hjs_ne : 0 < d_start → 0 < d_end → js ≠ je)
   (hsum_f : p + q + t = (2 * M + 1) + _a b_cur + _a c_in + b₁ + c₁)
   (hW0u0_ge : Dm - 2 ≤ (eb0 + ec0) +
     (((b_cur[0]'(_w hblen hM3)).ops ++ (c_in[0]'(_w hclen hM3)).ops).filter (fun op => decide (_j op = 1))).length)
   (hCap0_ge : Dm + max (Dm - 2)
     (((b_cur[0]'(_w hblen hM3)).ops ++ (c_in[0]'(_w hclen hM3)).ops).filter (fun op => decide (_j op = 1))).length ≤
     (eb0 + ec0) +
     (((b_cur[0]'(_w hblen hM3)).ops ++ (c_in[0]'(_w hclen hM3)).ops).filter (fun op => decide (_j op = 1))).length +
     ((List.finRange (M - 1)).map (fun u : Fin (M - 1) =>
       (eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)) +
       (((b_cur[u.val + 1]'(_h hblen u.isLt)).ops ++ (c_in[u.val + 1]'(_h hclen u.isLt)).ops).filter
         (fun op => decide (_j op = 1))).length)).sum)
   (hO_ub : ∀ u : Fin (M - 1),
     let ops0 := ((b_cur[0]'(_w hblen hM3)).ops ++ (c_in[0]'(_w hclen hM3)).ops).filter (fun op => decide (2 ≤ _j op))
     let u0_raw := (((b_cur[0]'(_w hblen hM3)).ops ++ (c_in[0]'(_w hclen hM3)).ops).filter (fun op => decide (_j op = 1))).length
     let O0_eff := (ops0.map _j).sum + (max (Dm - 2) u0_raw - (Dm - 2))
     let opsu := ((b_cur[u.val + 1]'(_h hblen u.isLt)).ops ++ (c_in[u.val + 1]'(_h hclen u.isLt)).ops).filter (fun op => decide (2 ≤ _j op))
     (opsu.map _j).sum ≤ O0_eff + Dm ∨
     ((opsu.map _j).sum ≤ O0_eff + Dm + 2 ∧ ∃ op ∈ opsu, _j op = 2))
   (hcost_leB : ∀ u : Fin (M - 1),
     1 + ((b_cur[u.val + 1]'(_h hblen u.isLt)).dF + (c_in[u.val + 1]'(_h hclen u.isLt)).dF) +
       (eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)) ≤ (t - M) + q - 1)
   (h2wu_if_tight : (eb0 + ec0) +
       (((b_cur[0]'(_w hblen hM3)).ops ++ (c_in[0]'(_w hclen hM3)).ops).filter (fun op => decide (_j op = 1))).length ≤
       max (Dm - 2) (((b_cur[0]'(_w hblen hM3)).ops ++ (c_in[0]'(_w hclen hM3)).ops).filter (fun op => decide (_j op = 1))).length →
     2 ≤ ((List.finRange (M - 1)).filter (fun u : Fin (M - 1) =>
       decide (1 ≤ (eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)) +
         (((b_cur[u.val + 1]'(_h hblen u.isLt)).ops ++ (c_in[u.val + 1]'(_h hclen u.isLt)).ops).filter
           (fun op => decide (_j op = 1))).length))).length)
   (hd : d = p + q + t + sr + _g b_cur + _g c_in) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x = t ::ₘ p ::ₘ q ::ₘ
       Multiset.replicate (sr + _g b_cur + _g c_in) 1 ∧
     fullCycleType y = _r b_cur + _d b_cur + _d c_in +
       Multiset.replicate b₁ 1 ∧
     fullCycleType z = _s c_in + _e b_cur + _e c_in +
       Multiset.replicate c₁ 1 ∧
     x * y * z = 1 ∧ Transitive x y z := by
 have hn2 : (M - 3) + 2 = M - 1 := by clear * - hM3; omega
 let eN : Fin ((M - 3) + 2) ≃ Fin (M - 1) := finCongr hn2
 have heN : ∀ u : Fin ((M - 3) + 2), (eN u).val = u.val := fun _ => rfl
 have heNs : ∀ v : Fin (M - 1), (eN.symm v).val = v.val := fun _ => rfl
 refine _au hM3 hp2 hpq hq3 hqt hMt1 hMpq hDm3 b_cur c_in hblen hclen
   hb_all hc_all hbd_b hbd_c js je d_int eb_int ec_int hdil hebl hecl hd_tot hb0_eq hc0_eq hpt
   heb_tot hec_tot hjs_ne hsum_f hcost_leB (Or.inl ?_) hd
 refine ⟨?_, ?_, ?_, ?_⟩
 · simp only [Fin.cases_zero, Fin.val_zero, ite_true, Bool.false_eq_true, ite_false]
   rw [_a1] at hW0u0_ge; exact hW0u0_ge
 · rw [Fin.sum_univ_succ]
   simp only [Fin.cases_zero, Fin.cases_succ, Fin.val_zero, Fin.val_succ, ite_true, Bool.false_eq_true, ite_false]
   have hsum_tail : (∑ u : Fin ((M - 3) + 2),
       (eb_int[u.val]'(by clear * - hebl hM3 u; omega) + ec_int[u.val]'(by clear * - hecl hM3 u; omega) +
         (((b_cur[u.val + 1]'(by clear * - hblen hM3 u; omega)).ops.map _j).count 1 +
          ((c_in[u.val + 1]'(by clear * - hclen hM3 u; omega)).ops.map _j).count 1))) =
       ((List.finRange (M - 1)).map (fun u : Fin (M - 1) =>
         (eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)) +
         (((b_cur[u.val + 1]'(_h hblen u.isLt)).ops ++ (c_in[u.val + 1]'(_h hclen u.isLt)).ops).filter
           (fun op => decide (_j op = 1))).length)).sum := by
     have h1 : ∀ (f : Fin (M - 1) → ℕ), ((List.finRange (M - 1)).map f).sum = ∑ u : Fin (M - 1), f u := fun f => by
       rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp); intro i hi _; simp
     rw [h1, ← Equiv.sum_comp eN]
     refine Finset.sum_congr rfl (fun u _ => ?_)
     simp only [_a1, heN]
   rw [_a1, ← hsum_tail] at hCap0_ge; exact hCap0_ge
 · intro u
   have hu := hO_ub (eN u)
   dsimp only at hu ⊢
   rw [_aJ, _aJ, _a1, _b1] at hu
   simpa only [Fin.val_zero, Fin.val_succ, heN, ite_true, Bool.false_eq_true, ite_false] using hu
 · intro htight
   simp only [Fin.cases_zero, Fin.val_zero, ite_true, Bool.false_eq_true, ite_false] at htight
   have h2 := h2wu_if_tight (by rw [_a1]; exact htight)
   have hcard : (univ.filter (fun u : Fin ((M - 3) + 2) =>
       1 ≤ (eb_int[u.val]'(by clear * - hebl hM3 u; omega) + ec_int[u.val]'(by clear * - hecl hM3 u; omega)) +
         (((b_cur[u.val + 1]'(by clear * - hblen hM3 u; omega)).ops.map _j).count 1 +
          ((c_in[u.val + 1]'(by clear * - hclen hM3 u; omega)).ops.map _j).count 1))).card =
       ((List.finRange (M - 1)).filter (fun u : Fin (M - 1) =>
         decide (1 ≤ (eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)) +
           (((b_cur[u.val + 1]'(_h hblen u.isLt)).ops ++ (c_in[u.val + 1]'(_h hclen u.isLt)).ops).filter
             (fun op => decide (_j op = 1))).length))).length := by
     rw [← List.toFinset_card_of_nodup ((List.nodup_finRange (M - 1)).filter _)]
     refine Finset.card_bij (fun u _ => eN u) (fun u hu => ?_) (fun _ _ _ _ h => eN.injective h) (fun v hv => ?_)
     · rw [List.mem_toFinset, List.mem_filter]; refine ⟨List.mem_finRange _, ?_⟩
       have hf := (Finset.mem_filter.mp hu).2
       simp only [decide_eq_true_eq, _a1, heN]; exact hf
     · rw [List.mem_toFinset, List.mem_filter] at hv
       refine ⟨eN.symm v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
       have hv2 := of_decide_eq_true hv.2
       rw [_a1] at hv2; simp only [heNs]; exact hv2
   simp only [Fin.cases_succ, Fin.val_succ, ite_true, Bool.false_eq_true, ite_false]
   rw [hcard]; exact h2

omit [Fact H1] [Fact H2] in
private lemma _aX {d M p q t sr b₁ c₁ Dm d_00 d_start d_end eb0 ec0 u0_box W0_box : ℕ}
   (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
   (hMt1 : M + 1 ≤ t) (hMpq : M ≤ p + q - 2) (hDm3 : 3 ≤ Dm)
   (b_cur c_in : List _b) (hblen : b_cur.length = M) (hclen : c_in.length = M)
   (hb_all : ∀ it ∈ b_cur, it.valid true) (hc_all : ∀ it ∈ c_in, it.valid false)
   (hbd_b : ∀ it ∈ b_cur, ∀ op ∈ it.ops, 1 ≤ _j op ∧ _j op ≤ Dm)
   (hbd_c : ∀ it ∈ c_in, ∀ op ∈ it.ops, 1 ≤ _j op ∧ _j op ≤ Dm)
   (js je : Fin (M - 1)) (d_int eb_int ec_int : List ℕ)
   (hdil : d_int.length = M - 1) (hebl : eb_int.length = M - 1) (hecl : ec_int.length = M - 1)
   (hd_tot : d_00 + d_start + d_end + d_int.sum = sr)
   (hb0_eq : 3 + d_00 + d_start + eb0 = (b_cur[0]'(_w hblen hM3)).deg)
   (hc0_eq : 3 + d_00 + d_end + ec0 = (c_in[0]'(_w hclen hM3)).deg)
   (hpt : ∀ i (hi : i < M - 1),
     2 + d_int[i]'(hdil.symm ▸ hi) + (if i = je.val then d_end else 0) + eb_int[i]'(hebl.symm ▸ hi) =
       (b_cur[i + 1]'(_h hblen hi)).deg ∧
     2 + d_int[i]'(hdil.symm ▸ hi) + (if i = js.val then d_start else 0) + ec_int[i]'(hecl.symm ▸ hi) =
       (c_in[i + 1]'(_h hclen hi)).deg)
   (heb_tot : eb0 + eb_int.sum = c₁) (hec_tot : ec0 + ec_int.sum = b₁)
   (hjs_ne : 0 < d_start → 0 < d_end → js ≠ je)
   (hsum_f : p + q + t = (2 * M + 1) + _a b_cur + _a c_in + b₁ + c₁)
   (hu0_ge : Dm - 2 ≤ u0_box) (hW0_pos : 1 ≤ W0_box)
   (hW0u0_eq : W0_box + u0_box = (eb0 + ec0) +
     (((b_cur[0]'(_w hblen hM3)).ops ++ (c_in[0]'(_w hclen hM3)).ops).filter (fun op => decide (_j op = 1))).length)
   (hCap0_ge : Dm + u0_box ≤ (eb0 + ec0) +
     (((b_cur[0]'(_w hblen hM3)).ops ++ (c_in[0]'(_w hclen hM3)).ops).filter (fun op => decide (_j op = 1))).length +
     ((List.finRange (M - 1)).map (fun u : Fin (M - 1) =>
       (eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)) +
       (((b_cur[u.val + 1]'(_h hblen u.isLt)).ops ++ (c_in[u.val + 1]'(_h hclen u.isLt)).ops).filter
         (fun op => decide (_j op = 1))).length)).sum)
   (hO_ub : ∀ u : Fin (M - 1),
     let ops0 := ((b_cur[0]'(_w hblen hM3)).ops ++ (c_in[0]'(_w hclen hM3)).ops).filter (fun op => decide (2 ≤ _j op))
     let O0_eff := (ops0.map _j).sum + (u0_box - (Dm - 2))
     let opsu := ((b_cur[u.val + 1]'(_h hblen u.isLt)).ops ++ (c_in[u.val + 1]'(_h hclen u.isLt)).ops).filter (fun op => decide (2 ≤ _j op))
     (opsu.map _j).sum ≤ O0_eff + Dm ∨
     ((opsu.map _j).sum ≤ O0_eff + Dm + 2 ∧ ∃ op ∈ opsu, _j op = 2))
   (hcost_leB : ∀ u : Fin (M - 1),
     1 + ((b_cur[u.val + 1]'(_h hblen u.isLt)).dF + (c_in[u.val + 1]'(_h hclen u.isLt)).dF) +
       (eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)) ≤ (t - M) + q - 1)
   (hd : d = p + q + t + sr + _g b_cur + _g c_in) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x = t ::ₘ p ::ₘ q ::ₘ
       Multiset.replicate (sr + _g b_cur + _g c_in) 1 ∧
     fullCycleType y = _r b_cur + _d b_cur + _d c_in +
       Multiset.replicate b₁ 1 ∧
     fullCycleType z = _s c_in + _e b_cur + _e c_in +
       Multiset.replicate c₁ 1 ∧
     x * y * z = 1 ∧ Transitive x y z := by
 have hn2 : (M - 3) + 2 = M - 1 := by clear * - hM3; omega
 let eN : Fin ((M - 3) + 2) ≃ Fin (M - 1) := finCongr hn2
 have heN : ∀ u : Fin ((M - 3) + 2), (eN u).val = u.val := fun _ => rfl
 refine _au hM3 hp2 hpq hq3 hqt hMt1 hMpq hDm3 b_cur c_in hblen hclen
   hb_all hc_all hbd_b hbd_c js je d_int eb_int ec_int hdil hebl hecl hd_tot hb0_eq hc0_eq hpt
   heb_tot hec_tot hjs_ne hsum_f hcost_leB (Or.inr ⟨u0_box, hu0_ge, ?_, ?_, ?_⟩) hd
 · simp only [Fin.cases_zero, Fin.val_zero, ite_true, Bool.false_eq_true, ite_false]
   rw [_a1] at hW0u0_eq; clear * - hW0_pos hW0u0_eq; omega
 · rw [Fin.sum_univ_succ]
   simp only [Fin.cases_zero, Fin.cases_succ, Fin.val_zero, Fin.val_succ, ite_true, Bool.false_eq_true, ite_false]
   have hsum_tail : (∑ u : Fin ((M - 3) + 2),
       (eb_int[u.val]'(by clear * - hebl hM3 u; omega) + ec_int[u.val]'(by clear * - hecl hM3 u; omega) +
         (((b_cur[u.val + 1]'(by clear * - hblen hM3 u; omega)).ops.map _j).count 1 +
          ((c_in[u.val + 1]'(by clear * - hclen hM3 u; omega)).ops.map _j).count 1))) =
       ((List.finRange (M - 1)).map (fun u : Fin (M - 1) =>
         (eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)) +
         (((b_cur[u.val + 1]'(_h hblen u.isLt)).ops ++ (c_in[u.val + 1]'(_h hclen u.isLt)).ops).filter
           (fun op => decide (_j op = 1))).length)).sum := by
     have h1 : ∀ (f : Fin (M - 1) → ℕ), ((List.finRange (M - 1)).map f).sum = ∑ u : Fin (M - 1), f u := fun f => by
       rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp); intro i hi _; simp
     rw [h1, ← Equiv.sum_comp eN]
     refine Finset.sum_congr rfl (fun u _ => ?_)
     simp only [_a1, heN]
   rw [_a1, ← hsum_tail] at hCap0_ge; exact hCap0_ge
 · intro u
   have hu := hO_ub (eN u)
   dsimp only at hu ⊢
   rw [_aJ, _aJ, _b1] at hu
   simpa only [Fin.val_zero, Fin.val_succ, heN, ite_true, Bool.false_eq_true, ite_false] using hu

omit [Fact H1] [Fact H2] in
private lemma _a5 {d M p q t sr b₁ c₁ Dm d_00 d_start d_end eb0 ec0 : ℕ}
   (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
   (hMt1 : M + 1 ≤ t) (hMpq : M ≤ p + q - 2) (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁) (hDm3 : 3 ≤ Dm)
   (b_cur c_in : List _b) (hblen : b_cur.length = M) (hclen : c_in.length = M)
   (hb_all : ∀ it ∈ b_cur, it.valid true) (hc_all : ∀ it ∈ c_in, it.valid false)
   (hb_op1 : ∀ it ∈ b_cur, ∀ op ∈ it.ops, _j op = 1)
   (hc_ops : ∀ it ∈ c_in, ∀ op ∈ it.ops, 1 ≤ _j op ∧ _j op ≤ Dm)
   (hb_d2 : ∀ z ∈ b_cur, z.deg = 2 → z.dF = 0 ∨ ∃ w ∈ b_cur.erase z, z.dF ≤ w.dF + 1)
   (hCap0 : Dm + max (Dm - 2) ((b_cur[0]'(_w hblen hM3)).dF + (c_in[0]'(_w hclen hM3)).u1) ≤
     b₁ + c₁ + _a b_cur + _n c_in)
   (hCap_df : 3 * Dm - 2 ≤ b₁ + c₁ + _a b_cur + _a c_in)
   (hDm_ex : Dm ≤ _a c_in)
   (hO_dom : ∀ u : Fin (M - 1),
     ((c_in[u.val + 1]'(_h hclen u.isLt)).dF ≤ (c_in[0]'(_w hclen hM3)).dF + Dm ∨
       ((c_in[u.val + 1]'(_h hclen u.isLt)).deg = 2 ∧
         _m (c_in[u.val + 1]'(_h hclen u.isLt)) = 0 ∧
         2 * (c_in[u.val + 1]'(_h hclen u.isLt)).dF + Dm ≤ _a c_in + 1)) ∧
     (Dm - 2 ≤ (b_cur[0]'(_w hblen hM3)).dF ∨
       _m (c_in[u.val + 1]'(_h hclen u.isLt)) ≤
         _m (c_in[0]'(_w hclen hM3)) +
         (max (Dm - 2) ((b_cur[0]'(_w hblen hM3)).dF + (c_in[0]'(_w hclen hM3)).u1) - (Dm - 2)) + Dm))
   (hC_tight :
     ((∀ u : Fin (M - 1), 3 ≤ (c_in[u.val + 1]'(_h hclen u.isLt)).deg →
         (c_in[u.val + 1]'(_h hclen u.isLt)).dF ≤ (c_in[0]'(_w hclen hM3)).dF) ∧
       Dm + 1 ≤ (c_in[0]'(_w hclen hM3)).dF ∧
       ((∃ z ∈ b_cur, z.deg = 2) → ∀ it ∈ c_in, it.deg ≤ (c_in[0]'(_w hclen hM3)).deg + 2)) ∨
     (∀ it ∈ c_in, it.deg ≤ (c_in[0]'(_w hclen hM3)).deg) ∨
     ((b_cur[0]'(_w hblen hM3)).deg = 3 →
       (c_in[0]'(_w hclen hM3)).deg = 3 →
       c₁ = 1 → (t - M) + q - 1 < 3 + (_a b_cur - (b_cur[0]'(_w hblen hM3)).dF) + (c_in[0]'(_w hclen hM3)).dF) ∨
     ((Dm - 1 ≤ (b_cur[0]'(_w hblen hM3)).dF + (c_in[0]'(_w hclen hM3)).u1 ∧
         (Dm - 1 ≤ (b_cur[0]'(_w hblen hM3)).dF ∨
           ∀ u : Fin (M - 1), _m (c_in[u.val + 1]'(_h hclen u.isLt)) ≤
             _m (c_in[0]'(_w hclen hM3)) +
             ((b_cur[0]'(_w hblen hM3)).dF + (c_in[0]'(_w hclen hM3)).u1 - 1 - (Dm - 2)) + Dm)) ∨
       4 ≤ (b_cur[0]'(_w hblen hM3)).deg ∨
       4 ≤ (c_in[0]'(_w hclen hM3)).deg ∨
       (((∀ it ∈ b_cur, 3 ≤ it.deg) ∧ 3 ≤ b₁ + c₁ ∧
         ∀ u : Fin (M - 1), 3 ≤ (c_in[u.val + 1]'(_h hclen u.isLt)).deg →
           (c_in[u.val + 1]'(_h hclen u.isLt)).dF ≤ (c_in[0]'(_w hclen hM3)).dF) ∨
       (∃ u1 u2 : Fin (M - 1), u1 ≠ u2 ∧
         1 ≤ (b_cur[u1.val + 1]'(_h hblen u1.isLt)).dF ∧
         1 ≤ (b_cur[u2.val + 1]'(_h hblen u2.isLt)).dF))))
   (hdom_or_strict : (∀ it ∈ b_cur, it.deg ≤ (b_cur[0]'(_w hblen hM3)).deg) ∨
     ((Dm - 1 ≤ (b_cur[0]'(_w hblen hM3)).dF + (c_in[0]'(_w hclen hM3)).u1 ∧
         (Dm - 1 ≤ (b_cur[0]'(_w hblen hM3)).dF ∨
           ∀ u : Fin (M - 1), _m (c_in[u.val + 1]'(_h hclen u.isLt)) ≤
             _m (c_in[0]'(_w hclen hM3)) +
             ((b_cur[0]'(_w hblen hM3)).dF + (c_in[0]'(_w hclen hM3)).u1 - 1 - (Dm - 2)) + Dm)) ∨
       4 ≤ (b_cur[0]'(_w hblen hM3)).deg ∨
       4 ≤ (c_in[0]'(_w hclen hM3)).deg ∨
       (((∀ it ∈ b_cur, 3 ≤ it.deg) ∧ 3 ≤ b₁ + c₁ ∧
         ∀ u : Fin (M - 1), 3 ≤ (c_in[u.val + 1]'(_h hclen u.isLt)).deg →
           (c_in[u.val + 1]'(_h hclen u.isLt)).dF ≤ (c_in[0]'(_w hclen hM3)).dF) ∨
       (∃ u1 u2 : Fin (M - 1), u1 ≠ u2 ∧
         1 ≤ (b_cur[u1.val + 1]'(_h hblen u1.isLt)).dF ∧
         1 ≤ (b_cur[u2.val + 1]'(_h hblen u2.isLt)).dF))))
   (hub_b : 3 + sr + _a b_cur ≤ M + b₁)
   (hna3 : ¬ ((∀ it ∈ b_cur, it.deg = 3) ∧ (∀ it ∈ c_in, it.deg = 3) ∧ sr = M - 2 ∧ b₁ = 1 ∧ c₁ = 1))
   (js je : Fin (M - 1)) (d_int eb_int ec_int : List ℕ)
   (hdil : d_int.length = M - 1) (hebl : eb_int.length = M - 1) (hecl : ec_int.length = M - 1)
   (hDm_hub : Dm - 2 ≤ (b_cur[0]'(_w hblen hM3)).dF + (c_in[0]'(_w hclen hM3)).u1 ∨
     (Dm - 2 ≤ (eb0 + ec0) + (b_cur[0]'(_w hblen hM3)).dF + (c_in[0]'(_w hclen hM3)).u1 ∧
       (Dm - 1 ≤ (eb0 + ec0) + (b_cur[0]'(_w hblen hM3)).dF + (c_in[0]'(_w hclen hM3)).u1 ∨
         ∃ u1 u2 : Fin (M - 1), u1 ≠ u2 ∧
           1 ≤ (eb_int[u1.val]'(hebl.symm ▸ u1.isLt) + ec_int[u1.val]'(hecl.symm ▸ u1.isLt)) +
             (b_cur[u1.val + 1]'(_h hblen u1.isLt)).dF + (c_in[u1.val + 1]'(_h hclen u1.isLt)).u1 ∧
           1 ≤ (eb_int[u2.val]'(hebl.symm ▸ u2.isLt) + ec_int[u2.val]'(hecl.symm ▸ u2.isLt)) +
             (b_cur[u2.val + 1]'(_h hblen u2.isLt)).dF + (c_in[u2.val + 1]'(_h hclen u2.isLt)).u1)))
   (hd_tot : d_00 + d_start + d_end + d_int.sum = sr)
   (hb0_eq : 3 + d_00 + d_start + eb0 = (b_cur[0]'(_w hblen hM3)).deg)
   (hc0_eq : 3 + d_00 + d_end + ec0 = (c_in[0]'(_w hclen hM3)).deg)
   (hpt : ∀ i (hi : i < M - 1),
     2 + d_int[i]'(hdil.symm ▸ hi) + (if i = je.val then d_end else 0) + eb_int[i]'(hebl.symm ▸ hi) =
       (b_cur[i + 1]'(_h hblen hi)).deg ∧
     2 + d_int[i]'(hdil.symm ▸ hi) + (if i = js.val then d_start else 0) + ec_int[i]'(hecl.symm ▸ hi) =
       (c_in[i + 1]'(_h hclen hi)).deg)
   (heb_tot : eb0 + eb_int.sum = c₁) (hec_tot : ec0 + ec_int.sum = b₁)
   (hjs_ne : 0 < d_start → 0 < d_end → js ≠ je)
   (hxor_all : 0 < d_00 + d_start + d_end → ∀ i (hi : i < M - 1),
     eb_int[i]'(hebl.symm ▸ hi) = 0 ∨ ec_int[i]'(hecl.symm ▸ hi) = 0)
   (hsum_f : p + q + t = (2 * M + 1) + _a b_cur + _a c_in + b₁ + c₁)
   (hcost_leB : ∀ u : Fin (M - 1),
     1 + ((b_cur[u.val + 1]'(_h hblen u.isLt)).dF + (c_in[u.val + 1]'(_h hclen u.isLt)).dF) +
       (eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)) ≤ (t - M) + q - 1)
   (hd : d = p + q + t + sr + _g b_cur + _g c_in) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x = t ::ₘ p ::ₘ q ::ₘ
       Multiset.replicate (sr + _g b_cur + _g c_in) 1 ∧
     fullCycleType y = _r b_cur + _d b_cur + _d c_in +
       Multiset.replicate b₁ 1 ∧
     fullCycleType z = _s c_in + _e b_cur + _e c_in +
       Multiset.replicate c₁ 1 ∧
     x * y * z = 1 ∧ Transitive x y z := by
 have hb_u1_eq : ∀ it ∈ b_cur, (it.ops.filter (fun op => decide (_j op = 1))).length = it.dF :=
   fun it hit => (_G it (hb_op1 it hit)).2
 have hb_gt1_0 : ∀ it ∈ b_cur, ((it.ops.filter (fun op => decide (2 ≤ _j op))).map _j).sum = 0 :=
   fun it hit => (_G it (hb_op1 it hit)).1
 have hc_split : ∀ it ∈ c_in,
     ((it.ops.filter (fun op => decide (2 ≤ _j op))).map _j).sum +
       (it.ops.filter (fun op => decide (_j op = 1))).length = it.dF := fun it hit => by
   have h := _c it (fun op hop => (hc_ops it hit op hop).1)
   dsimp only [_b.u1, _D, _m] at h; clear * - h; omega
 have hbd_b : ∀ it ∈ b_cur, ∀ op ∈ it.ops, 1 ≤ _j op ∧ _j op ≤ Dm := fun it hit op hop => by
   have h := hb_op1 it hit op hop; clear * - h hDm3; omega
 have hmap_fr : ∀ {n : ℕ} (f : Fin n → ℕ), ((List.finRange n).map f).sum = ∑ u : Fin n, f u := by
   intro n f; rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem <;> simp
 have hcap_sum : ∀ (b' : List _b) (hb'l : b'.length = M) (hb'ms : (b' : Multiset _b) = (b_cur : Multiset _b))
     (ebi' eci' : List ℕ) (hebl' : ebi'.length = M - 1) (hecl' : eci'.length = M - 1),
     eb0 + ebi'.sum = c₁ → ec0 + eci'.sum = b₁ →
     (eb0 + ec0) +
       (((b'[0]'(by clear * - hM3 hb'l; omega)).ops ++ (c_in[0]'(by clear * - hM3 hclen; omega)).ops).filter (fun op => decide (_j op = 1))).length +
       ((List.finRange (M - 1)).map (fun u : Fin (M - 1) =>
         (ebi'[u.val]'(by clear * - u hebl'; omega) + eci'[u.val]'(by clear * - u hecl'; omega)) +
         (((b'[u.val + 1]'(by clear * - u hb'l; omega)).ops ++ (c_in[u.val + 1]'(by clear * - u hclen; omega)).ops).filter
           (fun op => decide (_j op = 1))).length)).sum =
     b₁ + c₁ + _a b_cur + _n c_in := by
   intro b' hb'l hb'ms ebi' eci' hebl' hecl' hebt' hect'
   have hb'_sub : ∀ it ∈ b', it ∈ b_cur := fun it hit => Multiset.mem_coe.mp (hb'ms ▸ Multiset.mem_coe.mpr hit)
   have hms_df : _a b' = _a b_cur := by simpa [_a] using congrArg (fun m : Multiset _b => (m.map _b.dF).sum) hb'ms
   have hLsum : ∀ (L : List ℕ) (hL : L.length = M - 1), L.sum = ((List.finRange (M - 1)).map (fun u : Fin (M - 1) => L[u.val]'(by clear * - u hL; omega))).sum := by
     intro L hL; rw [hmap_fr, ← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hL]); intro i hi _; simp
   have hsp_b : ((b'[0]'(by clear * - hM3 hb'l; omega)).ops.filter (fun op => decide (_j op = 1))).length +
       ((List.finRange (M - 1)).map (fun u : Fin (M - 1) => ((b'[u.val + 1]'(by clear * - u hb'l; omega)).ops.filter (fun op => decide (_j op = 1))).length)).sum =
       _a b' := by
     rw [hb_u1_eq _ (hb'_sub _ (List.getElem_mem _))]
     have hmap : (List.finRange (M - 1)).map (fun u : Fin (M - 1) => ((b'[u.val + 1]'(by clear * - u hb'l; omega)).ops.filter (fun op => decide (_j op = 1))).length) =
         (List.finRange (M - 1)).map (fun u : Fin (M - 1) => (b'[u.val + 1]'(by clear * - u hb'l; omega)).dF) :=
       List.map_congr_left (fun u _ => hb_u1_eq _ (hb'_sub _ (List.getElem_mem _)))
     rw [hmap]; cases b' with | nil => simp at hb'l; clear * - hb'l hM3; omega | cons a tl =>
       simp only [_a, List.map_cons, List.sum_cons, List.getElem_cons_zero]
       congr 1; rw [hmap_fr, ← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp at hb'l ⊢; clear * - hb'l; omega)
       intro i hi _; simp [List.getElem_cons_succ]
   have hsp_c : ((c_in[0]'(by clear * - hM3 hclen; omega)).ops.filter (fun op => decide (_j op = 1))).length +
       ((List.finRange (M - 1)).map (fun u : Fin (M - 1) => ((c_in[u.val + 1]'(by clear * - u hclen; omega)).ops.filter (fun op => decide (_j op = 1))).length)).sum =
       _n c_in := by
     cases c_in with | nil => simp at hclen; clear * - hclen hM3; omega | cons a tl =>
       simp only [_n, _D, List.map_cons, List.sum_cons, List.getElem_cons_zero]
       congr 1; rw [hmap_fr, ← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp at hclen ⊢; clear * - hclen; omega)
       intro i hi _; simp [List.getElem_cons_succ, _D]
   have htot : ((List.finRange (M - 1)).map (fun u : Fin (M - 1) =>
       (ebi'[u.val]'(by clear * - u hebl'; omega) + eci'[u.val]'(by clear * - u hecl'; omega)) +
       (((b'[u.val + 1]'(by clear * - u hb'l; omega)).ops ++ (c_in[u.val + 1]'(by clear * - u hclen; omega)).ops).filter
         (fun op => decide (_j op = 1))).length)).sum =
       ebi'.sum + eci'.sum +
       ((List.finRange (M - 1)).map (fun u : Fin (M - 1) => ((b'[u.val + 1]'(by clear * - u hb'l; omega)).ops.filter (fun op => decide (_j op = 1))).length)).sum +
       ((List.finRange (M - 1)).map (fun u : Fin (M - 1) => ((c_in[u.val + 1]'(by clear * - u hclen; omega)).ops.filter (fun op => decide (_j op = 1))).length)).sum := by
     rw [hLsum ebi' hebl', hLsum eci' hecl', hmap_fr, hmap_fr, hmap_fr, hmap_fr, hmap_fr]
     rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
     refine Finset.sum_congr rfl (fun u _ => by simp only [List.filter_append, List.length_append]; clear * - ; omega)
   rw [List.filter_append, List.length_append, htot]
   clear * - hms_df hsp_b hsp_c hebt' hect'; omega
 have hrun_core : ∀ (b' : List _b) (hb'l : b'.length = M) (hb'ms : (b' : Multiset _b) = (b_cur : Multiset _b))
     (hb'0 : b'[0]'(by clear * - hM3 hb'l; omega) = b_cur[0]'(by clear * - hM3 hblen; omega))
     (di' ebi' eci' : List ℕ) (hdil' : di'.length = M - 1) (hebl' : ebi'.length = M - 1) (hecl' : eci'.length = M - 1),
     d_00 + d_start + d_end + di'.sum = sr →
     (∀ i (hi : i < M - 1),
       2 + di'[i]'(by clear * - hi hdil'; omega) + (if i = je.val then d_end else 0) + ebi'[i]'(by clear * - hi hebl'; omega) =
         (b'[i + 1]'(by clear * - hi hb'l; omega)).deg ∧
       2 + di'[i]'(by clear * - hi hdil'; omega) + (if i = js.val then d_start else 0) + eci'[i]'(by clear * - hi hecl'; omega) =
         (c_in[i + 1]'(by clear * - hi hclen; omega)).deg) →
     eb0 + ebi'.sum = c₁ → ec0 + eci'.sum = b₁ →
     (∀ u : Fin (M - 1), 1 + ((b'[u.val + 1]'(by clear * - u hb'l; omega)).dF + (c_in[u.val + 1]'(by clear * - u hclen; omega)).dF) +
       (ebi'[u.val]'(by clear * - u hebl'; omega) + eci'[u.val]'(by clear * - u hecl'; omega)) ≤ (t - M) + q - 1) →
     ((eb0 + ec0) + (((b'[0]'(by clear * - hM3 hb'l; omega)).ops ++ (c_in[0]'(by clear * - hM3 hclen; omega)).ops).filter (fun op => decide (_j op = 1))).length ≤
       max (Dm - 2) (((b'[0]'(by clear * - hM3 hb'l; omega)).ops ++ (c_in[0]'(by clear * - hM3 hclen; omega)).ops).filter (fun op => decide (_j op = 1))).length →
       ∃ u1 u2 : Fin (M - 1), u1 ≠ u2 ∧
         1 ≤ (ebi'[u1.val]'(by clear * - u1 hebl'; omega) + eci'[u1.val]'(by clear * - u1 hecl'; omega)) +
           (((b'[u1.val + 1]'(by clear * - u1 hb'l; omega)).ops ++ (c_in[u1.val + 1]'(by clear * - u1 hclen; omega)).ops).filter (fun op => decide (_j op = 1))).length ∧
         1 ≤ (ebi'[u2.val]'(by clear * - u2 hebl'; omega) + eci'[u2.val]'(by clear * - u2 hecl'; omega)) +
           (((b'[u2.val + 1]'(by clear * - u2 hb'l; omega)).ops ++ (c_in[u2.val + 1]'(by clear * - u2 hclen; omega)).ops).filter (fun op => decide (_j op = 1))).length) →
     ∃ x y z : Perm (Fin d),
       fullCycleType x = t ::ₘ p ::ₘ q ::ₘ Multiset.replicate (sr + _g b_cur + _g c_in) 1 ∧
       fullCycleType y = _r b_cur + _d b_cur + _d c_in + Multiset.replicate b₁ 1 ∧
       fullCycleType z = _s c_in + _e b_cur + _e c_in + Multiset.replicate c₁ 1 ∧
       x * y * z = 1 ∧ Transitive x y z := by
   intro b' hb'l hb'ms hb'0 di' ebi' eci' hdil' hebl' hecl' hdt' hpt' hebt' hect' hcost' h2wu_ex
   have hb'_sub : ∀ it ∈ b', it ∈ b_cur := fun it hit => Multiset.mem_coe.mp (hb'ms ▸ Multiset.mem_coe.mpr hit)
   have hms_w : _r b' = _r b_cur := by simpa [_r] using congrArg (fun m : Multiset _b => m.map (fun it => it.deg + it.dbw)) hb'ms
   have hms_be : _d b' = _d b_cur := by simpa [_d] using congrArg (fun m : Multiset _b => (m.map _b.bExt).sum) hb'ms
   have hms_ce : _e b' = _e b_cur := by simpa [_e] using congrArg (fun m : Multiset _b => (m.map _b.cExt).sum) hb'ms
   have hms_df : _a b' = _a b_cur := by simpa [_a] using congrArg (fun m : Multiset _b => (m.map _b.dF).sum) hb'ms
   have hms_ds : _g b' = _g b_cur := by simpa [_g] using congrArg (fun m : Multiset _b => (m.map _b.ds).sum) hb'ms
   have hu0_raw_eq : (((b'[0]'(by clear * - hM3 hb'l; omega)).ops ++ (c_in[0]'(by clear * - hM3 hclen; omega)).ops).filter (fun op => decide (_j op = 1))).length =
       (b_cur[0]'(by clear * - hM3 hblen; omega)).dF + (c_in[0]'(by clear * - hM3 hclen; omega)).u1 := by
     rw [List.filter_append, List.length_append, hb'0, hb_u1_eq _ (List.getElem_mem _)]; rfl
   have hW0u0 : Dm - 2 ≤ (eb0 + ec0) +
       (((b'[0]'(by clear * - hM3 hb'l; omega)).ops ++ (c_in[0]'(by clear * - hM3 hclen; omega)).ops).filter (fun op => decide (_j op = 1))).length := by
     rw [hu0_raw_eq]; rcases hDm_hub with h | ⟨h, _⟩ <;> (clear * - h; omega)
   have hCap0' : Dm + max (Dm - 2)
       (((b'[0]'(by clear * - hM3 hb'l; omega)).ops ++ (c_in[0]'(by clear * - hM3 hclen; omega)).ops).filter (fun op => decide (_j op = 1))).length ≤
       (eb0 + ec0) +
       (((b'[0]'(by clear * - hM3 hb'l; omega)).ops ++ (c_in[0]'(by clear * - hM3 hclen; omega)).ops).filter (fun op => decide (_j op = 1))).length +
       ((List.finRange (M - 1)).map (fun u : Fin (M - 1) =>
         (ebi'[u.val]'(by clear * - u hebl'; omega) + eci'[u.val]'(by clear * - u hecl'; omega)) +
         (((b'[u.val + 1]'(by clear * - u hb'l; omega)).ops ++ (c_in[u.val + 1]'(by clear * - u hclen; omega)).ops).filter
           (fun op => decide (_j op = 1))).length)).sum := by
     rw [hcap_sum b' hb'l hb'ms ebi' eci' hebl' hecl' hebt' hect', hu0_raw_eq]; exact hCap0
   have hO_ub : ∀ u : Fin (M - 1),
       let ops0 := ((b'[0]'(by clear * - hM3 hb'l; omega)).ops ++ (c_in[0]'(by clear * - hM3 hclen; omega)).ops).filter (fun op => decide (2 ≤ _j op))
       let u0_raw := (((b'[0]'(by clear * - hM3 hb'l; omega)).ops ++ (c_in[0]'(by clear * - hM3 hclen; omega)).ops).filter (fun op => decide (_j op = 1))).length
       let O0_eff := (ops0.map _j).sum + (max (Dm - 2) u0_raw - (Dm - 2))
       let opsu := ((b'[u.val + 1]'(by clear * - u hb'l; omega)).ops ++ (c_in[u.val + 1]'(by clear * - u hclen; omega)).ops).filter (fun op => decide (2 ≤ _j op))
       (opsu.map _j).sum ≤ O0_eff + Dm ∨ ((opsu.map _j).sum ≤ O0_eff + Dm + 2 ∧ ∃ op ∈ opsu, _j op = 2) := by
     intro u ops0 u0_raw O0_eff opsu; left
     have h0_sp := hc_split _ (List.getElem_mem (l := c_in) (n := 0) (by clear * - hM3 hclen; omega))
     have hu_sp := hc_split _ (List.getElem_mem (l := c_in) (n := u.val + 1) (by clear * - u hclen; omega))
     have hO0_eq : (ops0.map _j).sum = (((c_in[0]'(by clear * - hM3 hclen; omega)).ops.filter (fun op => decide (2 ≤ _j op))).map _j).sum := by
       dsimp only [ops0]; rw [List.filter_append, List.map_append, List.sum_append, hb_gt1_0 _ (hb'_sub _ (List.getElem_mem _)), zero_add]
     have hOu_eq : (opsu.map _j).sum = (((c_in[u.val + 1]'(by clear * - u hclen; omega)).ops.filter (fun op => decide (2 ≤ _j op))).map _j).sum := by
       dsimp only [opsu]; rw [List.filter_append, List.map_append, List.sum_append, hb_gt1_0 _ (hb'_sub _ (List.getElem_mem _)), zero_add]
     have hu0_eq : u0_raw = (b_cur[0]'(by clear * - hM3 hblen; omega)).dF +
         ((c_in[0]'(by clear * - hM3 hclen; omega)).ops.filter (fun op => decide (_j op = 1))).length := by
       dsimp only [u0_raw]; rw [List.filter_append, List.length_append, hb'0, hb_u1_eq _ (List.getElem_mem _)]
     rcases (hO_dom u).2 with hDm_b0 | hO_ok
     · rcases (hO_dom u).1 with hdom | ⟨_, hO0, _⟩
       · dsimp only [O0_eff]; rw [hO0_eq, hOu_eq, hu0_eq]; clear * - h0_sp hu_sp hDm_b0 hdom; omega
       · dsimp only [O0_eff]; rw [hOu_eq]; dsimp only [_m] at hO0; clear * - hO0; omega
     · dsimp only [O0_eff]; rw [hO0_eq, hOu_eq, hu0_eq]; simpa only [_m, _b.u1, _D] using hO_ok
   rcases _aO (d := d) hM3 hp2 hpq hq3 hqt hMt1 hMpq hDm3 b' c_in hb'l hclen
       (fun it hit => hb_all it (hb'_sub it hit)) hc_all (fun it hit => hbd_b it (hb'_sub it hit)) hc_ops
       js je di' ebi' eci' hdil' hebl' hecl' hdt' (by rw [hb'0]; exact hb0_eq) hc0_eq hpt' hebt' hect' hjs_ne
       (by rw [hms_df]; exact hsum_f) hW0u0 hCap0' hO_ub hcost' (fun htight => by
         rcases h2wu_ex htight with ⟨u1, u2, hne, h1, h2⟩
         let pred : Fin (M - 1) → Bool := fun u =>
           decide (1 ≤ (ebi'[u.val]'(by clear * - u hebl'; omega) + eci'[u.val]'(by clear * - u hecl'; omega)) +
             (((b'[u.val + 1]'(by clear * - u hb'l; omega)).ops ++ (c_in[u.val + 1]'(by clear * - u hclen; omega)).ops).filter
               (fun op => decide (_j op = 1))).length)
         have hnd : ((List.finRange (M - 1)).filter pred).Nodup := (List.nodup_finRange _).filter _
         rw [← List.toFinset_card_of_nodup hnd]
         have hsub : ({u1, u2} : Finset (Fin (M - 1))) ⊆ ((List.finRange (M - 1)).filter pred).toFinset := by
           intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
           simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and, pred, decide_eq_true_eq]
           rcases hx with rfl | rfl; exact h1; exact h2
         have := Finset.card_le_card hsub; rw [Finset.card_pair hne] at this; exact this)
       (by rw [hms_ds]; exact hd) with ⟨x, y, z, hx, hy, hz, hxyz, htr⟩
   exact ⟨x, y, z, by rw [hx, hms_ds], by rw [hy, hms_w, hms_be], by rw [hz, hms_ce], hxyz, htr⟩
 by_cases hnot_tight : ¬ ((eb0 + ec0) + (((b_cur[0]'(by clear * - hM3 hblen; omega)).ops ++ (c_in[0]'(by clear * - hM3 hclen; omega)).ops).filter (fun op => decide (_j op = 1))).length ≤
       max (Dm - 2) (((b_cur[0]'(by clear * - hM3 hblen; omega)).ops ++ (c_in[0]'(by clear * - hM3 hclen; omega)).ops).filter (fun op => decide (_j op = 1))).length) ∨
     ∃ u1 u2 : Fin (M - 1), u1 ≠ u2 ∧
       1 ≤ (eb_int[u1.val]'(by clear * - u1 hebl; omega) + ec_int[u1.val]'(by clear * - u1 hecl; omega)) +
         (((b_cur[u1.val + 1]'(by clear * - u1 hblen; omega)).ops ++ (c_in[u1.val + 1]'(by clear * - u1 hclen; omega)).ops).filter (fun op => decide (_j op = 1))).length ∧
       1 ≤ (eb_int[u2.val]'(by clear * - u2 hebl; omega) + ec_int[u2.val]'(by clear * - u2 hecl; omega)) +
         (((b_cur[u2.val + 1]'(by clear * - u2 hblen; omega)).ops ++ (c_in[u2.val + 1]'(by clear * - u2 hclen; omega)).ops).filter (fun op => decide (_j op = 1))).length
 · exact hrun_core b_cur hblen rfl rfl d_int eb_int ec_int hdil hebl hecl hd_tot hpt heb_tot hec_tot hcost_leB
     (fun htight => hnot_tight.resolve_left (fun h => h htight))
 · push Not at hnot_tight
   rcases hnot_tight with ⟨htight, hno2⟩
   have hu0_cur_eq : (((b_cur[0]'(by clear * - hM3 hblen; omega)).ops ++ (c_in[0]'(by clear * - hM3 hclen; omega)).ops).filter (fun op => decide (_j op = 1))).length =
       (b_cur[0]'(by clear * - hM3 hblen; omega)).dF + (c_in[0]'(by clear * - hM3 hclen; omega)).u1 := by
     rw [List.filter_append, List.length_append, hb_u1_eq _ (List.getElem_mem _)]; rfl
   have hDm_hub0 : Dm - 2 ≤ (b_cur[0]'(by clear * - hM3 hblen; omega)).dF + (c_in[0]'(by clear * - hM3 hclen; omega)).u1 := by
     rcases hDm_hub with h | ⟨hge, hstr | ⟨u1, u2, hne, h1, h2⟩⟩
     · exact h
     · rw [hu0_cur_eq] at htight; clear * - htight hstr hDm3; omega
     · exfalso
       have h1' : 1 ≤ (eb_int[u1.val]'(by clear * - u1 hebl; omega) + ec_int[u1.val]'(by clear * - u1 hecl; omega)) +
           (((b_cur[u1.val + 1]'(by clear * - u1 hblen; omega)).ops ++ (c_in[u1.val + 1]'(by clear * - u1 hclen; omega)).ops).filter (fun op => decide (_j op = 1))).length := by
         rw [List.filter_append, List.length_append, hb_u1_eq _ (List.getElem_mem _)]; dsimp only [_b.u1, _D] at h1; clear * - h1; omega
       have h2' : 1 ≤ (eb_int[u2.val]'(by clear * - u2 hebl; omega) + ec_int[u2.val]'(by clear * - u2 hecl; omega)) +
           (((b_cur[u2.val + 1]'(by clear * - u2 hblen; omega)).ops ++ (c_in[u2.val + 1]'(by clear * - u2 hclen; omega)).ops).filter (fun op => decide (_j op = 1))).length := by
         rw [List.filter_append, List.length_append, hb_u1_eq _ (List.getElem_mem _)]; dsimp only [_b.u1, _D] at h2; clear * - h2; omega
       have := hno2 u1 u2 hne h1'; clear * - this h2'; omega
   have hW0z : eb0 + ec0 = 0 := by
     rw [hu0_cur_eq] at htight; clear * - htight hDm_hub0; omega
   have hclose_strict :
       (Dm - 1 ≤ (b_cur[0]'(_w hblen hM3)).dF + (c_in[0]'(_w hclen hM3)).u1 ∧
         (Dm - 1 ≤ (b_cur[0]'(_w hblen hM3)).dF ∨
           ∀ u : Fin (M - 1), _m (c_in[u.val + 1]'(_h hclen u.isLt)) ≤
             _m (c_in[0]'(_w hclen hM3)) +
             ((b_cur[0]'(_w hblen hM3)).dF + (c_in[0]'(_w hclen hM3)).u1 - 1 - (Dm - 2)) + Dm)) →
       ∃ x y z : Perm (Fin d),
         fullCycleType x = t ::ₘ p ::ₘ q ::ₘ Multiset.replicate (sr + _g b_cur + _g c_in) 1 ∧
         fullCycleType y = _r b_cur + _d b_cur + _d c_in + Multiset.replicate b₁ 1 ∧
         fullCycleType z = _s c_in + _e b_cur + _e c_in + Multiset.replicate c₁ 1 ∧
         x * y * z = 1 ∧ Transitive x y z := by
     rintro ⟨hge1, hO_str⟩
     let u0_b := (b_cur[0]'(by clear * - hM3 hblen; omega)).dF + (c_in[0]'(by clear * - hM3 hclen; omega)).u1 - 1
     exact _aX (u0_box := u0_b) (W0_box := 1) hM3 hp2 hpq hq3 hqt hMt1 hMpq hDm3
       b_cur c_in hblen hclen hb_all hc_all hbd_b hc_ops js je d_int eb_int ec_int hdil hebl hecl
       hd_tot hb0_eq hc0_eq hpt heb_tot hec_tot hjs_ne hsum_f
       (by dsimp only [u0_b]; clear * - hge1 hDm3; omega) le_rfl
       (by rw [hu0_cur_eq]; dsimp only [u0_b]; clear * - hW0z hge1 hDm3; omega)
       (by rw [hcap_sum b_cur hblen rfl eb_int ec_int hebl hecl heb_tot hec_tot]
           dsimp only [u0_b]; clear * - hCap0 hge1 hDm3; omega)
       (fun u => by
         left; dsimp only [u0_b]
         have h0_sp := hc_split _ (List.getElem_mem (l := c_in) (n := 0) (by clear * - hM3 hclen; omega))
         have hu_sp := hc_split _ (List.getElem_mem (l := c_in) (n := u.val + 1) (by clear * - u hclen; omega))
         have hO0_eq : ((((b_cur[0]'(_w hblen hM3)).ops ++ (c_in[0]'(_w hclen hM3)).ops).filter (fun op => decide (2 ≤ _j op))).map _j).sum =
             _m (c_in[0]'(_w hclen hM3)) := by
           rw [List.filter_append, List.map_append, List.sum_append, hb_gt1_0 _ (List.getElem_mem _), zero_add]; rfl
         have hOu_eq : ((((b_cur[u.val + 1]'(_h hblen u.isLt)).ops ++ (c_in[u.val + 1]'(_h hclen u.isLt)).ops).filter (fun op => decide (2 ≤ _j op))).map _j).sum =
             _m (c_in[u.val + 1]'(_h hclen u.isLt)) := by
           rw [List.filter_append, List.map_append, List.sum_append, hb_gt1_0 _ (List.getElem_mem _), zero_add]; rfl
         rw [hO0_eq, hOu_eq]
         rcases hO_str with hbdm | hO_u
         · rcases (hO_dom u).1 with hdom | ⟨_, hO0, _⟩
           · dsimp only [_m, _b.u1, _D] at h0_sp hu_sp ⊢; clear * - h0_sp hu_sp hbdm hdom hDm3; omega
           · clear * - hO0; omega
         · exact hO_u u)
       hcost_leB hd
   have hDm_sum0 : Dm - 2 ≤ (b_cur[0]'(by clear * - hM3 hblen; omega)).dF + (c_in[0]'(by clear * - hM3 hclen; omega)).dF := by
     have h0_sp := hc_split _ (List.getElem_mem (l := c_in) (n := 0) (by clear * - hM3 hclen; omega))
     dsimp only [_b.u1, _D] at hDm_hub0; clear * - hDm_hub0 h0_sp; omega
   have hex_b : ∃ ub : Fin (M - 1), 1 ≤ eb_int[ub.val]'(by clear * - ub hebl; omega) := by
     by_contra h0; push Not at h0
     have hz : eb_int.sum = 0 := List.sum_eq_zero (fun x hx => by
       rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩; have := h0 ⟨i, by clear * - hi hebl; omega⟩; dsimp only at this; clear * - this; omega)
     clear * - hz heb_tot hW0z hc1; omega
   have hex_c : ∃ uc : Fin (M - 1), 1 ≤ ec_int[uc.val]'(by clear * - uc hecl; omega) := by
     by_contra h0; push Not at h0
     have hz : ec_int.sum = 0 := List.sum_eq_zero (fun x hx => by
       rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩; have := h0 ⟨i, by clear * - hi hecl; omega⟩; dsimp only at this; clear * - this; omega)
     clear * - hz hec_tot hW0z hb1; omega
   rcases hex_b with ⟨u0, hu0_b⟩; rcases hex_c with ⟨uc, huc_c⟩
   have hu0_eq : uc = u0 := by
     by_contra hne; have := hno2 u0 uc (Ne.symm hne) (by clear * - hu0_b; omega); clear * - this huc_c; omega
   subst uc
   have hd_hub0 : d_00 + d_start + d_end = 0 := by
     by_contra hpos; rcases hxor_all (by clear * - hpos; omega) u0.val u0.isLt with h | h <;>
       (clear * - h hu0_b huc_c; omega)
   have hu0_uniq : ∀ v : Fin (M - 1), v ≠ u0 →
       eb_int[v.val]'(by clear * - v hebl; omega) + ec_int[v.val]'(by clear * - v hecl; omega) = 0 := fun v hv => by
     have := hno2 u0 v hv.symm (by clear * - hu0_b; omega); clear * - this; omega
   have hsum_only : ∀ (L : List ℕ) (hL : L.length = M - 1),
       (∀ v : Fin (M - 1), v ≠ u0 → L[v.val]'(by clear * - v hL; omega) = 0) →
       L.sum = L[u0.val]'(by clear * - u0 hL; omega) := fun L hL hz => by
     have hof : L = List.ofFn (fun k : Fin (M - 1) => L[k.val]'(by clear * - k hL; omega)) := by
       apply List.ext_getElem (by simp [hL]); intro i hi _; simp
     rw [congrArg List.sum hof, List.sum_ofFn, ← Finset.add_sum_erase _ _ (Finset.mem_univ u0)]
     simp [Finset.sum_eq_zero (fun v hv => hz v (Finset.ne_of_mem_erase hv))]
   have heb_u0 : eb_int[u0.val]'(by clear * - u0 hebl; omega) = c₁ := by
     have h1 := hsum_only eb_int hebl (fun v hv => by have := hu0_uniq v hv; clear * - this; omega)
     clear * - h1 heb_tot hW0z; omega
   have hec_u0 : ec_int[u0.val]'(by clear * - u0 hecl; omega) = b₁ := by
     have h1 := hsum_only ec_int hecl (fun v hv => by have := hu0_uniq v hv; clear * - this; omega)
     clear * - h1 hec_tot hW0z; omega
   have hb0_3 : (b_cur[0]'(by clear * - hM3 hblen; omega)).deg = 3 := by clear * - hb0_eq hd_hub0 hW0z; omega
   have hc0_3 : (c_in[0]'(by clear * - hM3 hclen; omega)).deg = 3 := by clear * - hc0_eq hd_hub0 hW0z; omega
   have hds_z : d_start = 0 := by clear * - hd_hub0; omega
   have hde_z : d_end = 0 := by clear * - hd_hub0; omega
   have hpt0 : ∀ i (hi : i < M - 1),
       2 + d_int[i]'(hdil.symm ▸ hi) + eb_int[i]'(hebl.symm ▸ hi) = (b_cur[i + 1]'(_h hblen hi)).deg ∧
       2 + d_int[i]'(hdil.symm ▸ hi) + ec_int[i]'(hecl.symm ▸ hi) = (c_in[i + 1]'(_h hclen hi)).deg := fun i hi => by
     have := hpt i hi; simp only [hds_z, hde_z, ite_self, add_zero] at this; exact this
   have hsum_set : ∀ (L : List ℕ) (idx : ℕ) (hidx : idx < L.length) (val : ℕ),
       (L.set idx val).sum + L[idx]'hidx = L.sum + val := by
     intro L; induction L with
     | nil => intro _ h; simp at h
     | cons a r ih =>
       intro idx hidx val; cases idx with
       | zero => simp; clear * - ; omega
       | succ k => have h := ih k (by simp at hidx; clear * - hidx; omega) val; simp only [List.set_cons_succ, List.sum_cons, List.getElem_cons_succ]; clear * - h; omega
   have hsum0_v : ∀ (L : List _b) (hL : L.length = M) (v : Fin (M - 1)),
       (L[0]'(by clear * - hM3 hL; omega)).dF + (L[v.val + 1]'(by clear * - v hL; omega)).dF ≤ _a L := fun L hL v => by
     cases L with
     | nil => simp at hL; clear * - hL hM3; omega
     | cons a tl =>
       simp only [_a, List.map_cons, List.sum_cons, List.getElem_cons_zero, List.getElem_cons_succ]
       have := List.le_sum_of_mem (List.mem_map_of_mem (f := _b.dF) (List.getElem_mem (l := tl) (n := v.val) (by simp at hL; clear * - hL v; omega))); clear * - this; omega
   rcases hdom_or_strict with hb_dom | (hstr | h4b | h4c | ⟨hb_ge3, hE3, hCu3_dom⟩ | ⟨u1, u2, hne12, hu1d, hu2d⟩)
   · have hc1_eq1 : c₁ = 1 := by
       have hptu := hpt u0.val u0.isLt; have hle := hb_dom _ (List.getElem_mem (n := u0.val + 1) (by clear * - u0 hblen; omega))
       clear * - hptu hle hb0_3 heb_u0 hc1 hd_hub0; omega
     have hdi_u0_0 : d_int[u0.val]'(by clear * - u0 hdil; omega) = 0 := by
       have hptu := hpt u0.val u0.isLt; have hle := hb_dom _ (List.getElem_mem (n := u0.val + 1) (by clear * - u0 hblen; omega))
       clear * - hptu hle hb0_3 heb_u0 hc1_eq1 hd_hub0; omega
     have hC_clean_or :
         (((∀ u : Fin (M - 1), 3 ≤ (c_in[u.val + 1]'(_h hclen u.isLt)).deg →
             (c_in[u.val + 1]'(_h hclen u.isLt)).dF ≤ (c_in[0]'(_w hclen hM3)).dF) ∧
           Dm + 1 ≤ (c_in[0]'(_w hclen hM3)).dF ∧
           ((∃ z ∈ b_cur, z.deg = 2) → ∀ it ∈ c_in, it.deg ≤ (c_in[0]'(_w hclen hM3)).deg + 2)) ∨
         (∀ it ∈ c_in, it.deg ≤ (c_in[0]'(_w hclen hM3)).deg) ∨
         ((b_cur[0]'(_w hblen hM3)).deg = 3 →
           (c_in[0]'(_w hclen hM3)).deg = 3 →
           c₁ = 1 → (t - M) + q - 1 < 3 + (_a b_cur - (b_cur[0]'(_w hblen hM3)).dF) + (c_in[0]'(_w hclen hM3)).dF) ∨
         ((∀ it ∈ b_cur, 3 ≤ it.deg) ∧ 3 ≤ b₁ + c₁ ∧
           ∀ u : Fin (M - 1), 3 ≤ (c_in[u.val + 1]'(_h hclen u.isLt)).deg →
             (c_in[u.val + 1]'(_h hclen u.isLt)).dF ≤ (c_in[0]'(_w hclen hM3)).dF)) ∨
         ∃ x y z : Perm (Fin d),
           fullCycleType x = t ::ₘ p ::ₘ q ::ₘ Multiset.replicate (sr + _g b_cur + _g c_in) 1 ∧
           fullCycleType y = _r b_cur + _d b_cur + _d c_in + Multiset.replicate b₁ 1 ∧
           fullCycleType z = _s c_in + _e b_cur + _e c_in + Multiset.replicate c₁ 1 ∧
           x * y * z = 1 ∧ Transitive x y z := by
       rcases hC_tight with h | h | h | (hstr | h4b | h4c | h | ⟨u1, u2, hne12, hu1d, hu2d⟩)
       · exact Or.inl (Or.inl h)
       · exact Or.inl (Or.inr (Or.inl h))
       · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
       · exact Or.inr (hclose_strict hstr)
       · exfalso; clear * - h4b hb0_3; omega
       · exfalso; clear * - h4c hc0_3; omega
       · exact Or.inl (Or.inr (Or.inr (Or.inr h)))
       · exfalso
         have h1 := hno2 u1 u2 hne12 (by rw [List.filter_append, List.length_append, hb_u1_eq _ (List.getElem_mem _)]; clear * - hu1d; omega)
         rw [List.filter_append, List.length_append, hb_u1_eq _ (List.getElem_mem _)] at h1; clear * - h1 hu2d; omega
     rcases hC_clean_or with hC_clean | hsol
     swap
     · exact hsol
     by_cases hv_z : ∃ v : Fin (M - 1), v ≠ u0 ∧ d_int[v.val]'(by clear * - v hdil; omega) = 0
     · rcases hv_z with ⟨v, hv_ne, hv_di0⟩
       have hne_val : v.val ≠ u0.val := fun h => hv_ne (Fin.ext h)
       set b_sw := b_cur.swap (u0.val + 1) (v.val + 1)
       have hbsw_l : b_sw.length = M := by simp [b_sw, hblen]
       have hbsw_ms : (b_sw : Multiset _b) = (b_cur : Multiset _b) := Multiset.coe_eq_coe.mpr (List.swap_perm _ _ _)
       have hbsw_0 : b_sw[0]'(by clear * - hM3 hbsw_l; omega) = b_cur[0]'(by clear * - hM3 hblen; omega) :=
         List.getElem_swap_of_ne (by clear * - ; omega) (by clear * - ; omega) _
       have hbsw_u0 : b_sw[u0.val + 1]'(by clear * - u0 hbsw_l; omega) = b_cur[v.val + 1]'(by clear * - v hblen; omega) := by
         dsimp only [b_sw]; rw [List.getElem_swap_left]; rw [dif_pos (by clear * - v hblen; omega)]
       have hbsw_v : b_sw[v.val + 1]'(by clear * - v hbsw_l; omega) = b_cur[u0.val + 1]'(by clear * - u0 hblen; omega) := by
         dsimp only [b_sw]; rw [List.getElem_swap_right]; rw [dif_pos (by clear * - u0 hblen; omega)]
       have hbsw_o : ∀ i (hi : i < M), i ≠ u0.val + 1 → i ≠ v.val + 1 →
           b_sw[i]'(by clear * - hi hbsw_l; omega) = b_cur[i]'(by clear * - hi hblen; omega) := fun i hi h1 h2 =>
         List.getElem_swap_of_ne h1 h2 _
       set ebi' := (eb_int.set u0.val 0).set v.val 1
       have hebi'_l : ebi'.length = M - 1 := by simp [ebi', hebl]
       have hebi'_s : eb0 + ebi'.sum = c₁ := by
         have h1 := hsum_set eb_int u0.val (by clear * - u0 hebl; omega) 0
         have h2 := hsum_set (eb_int.set u0.val 0) v.val (by simp [hebl]) 1
         have hget : (eb_int.set u0.val 0)[v.val]'(by simp [hebl]) = 0 := by
           rw [List.getElem_set_ne (Ne.symm hne_val)]; have := hu0_uniq v hv_ne; clear * - this; omega
         rw [hget] at h2; dsimp only [ebi']; clear * - h1 h2 heb_tot heb_u0 hc1_eq1; omega
       have hbv2 : (b_cur[v.val + 1]'(by clear * - v hblen; omega)).deg = 2 := by
         have h := hpt0 v.val v.isLt; have hz := hu0_uniq v hv_ne; clear * - h hz hv_di0; omega
       have hbv_d2 : 2 * (b_cur[v.val + 1]'(by clear * - v hblen; omega)).dF ≤ _a b_cur + 1 := by
         rcases hb_d2 _ (List.getElem_mem _) hbv2 with h0 | ⟨w, hw_er, hzw⟩
         · clear * - h0; omega
         · have hms := Multiset.cons_erase (Multiset.mem_coe.mpr (List.getElem_mem (l := b_cur) (n := v.val + 1) (by clear * - v hblen; omega)))
           have hsum := congrArg (fun m : Multiset _b => (m.map _b.dF).sum) hms
           simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at hsum
           rw [Multiset.coe_erase, Multiset.map_coe, Multiset.sum_coe] at hsum
           have hwle := List.le_sum_of_mem (List.mem_map_of_mem (f := _b.dF) hw_er)
           dsimp only [_a]; clear * - hsum hwle hzw; omega
       have hB0_u0_v : (b_cur[0]'(by clear * - hM3 hblen; omega)).dF +
           (b_cur[u0.val + 1]'(by clear * - u0 hblen; omega)).dF +
           (b_cur[v.val + 1]'(by clear * - v hblen; omega)).dF ≤ _a b_cur := by
         have h1 : (b_cur.map _b.dF).sum = ∑ k : Fin M, (b_cur[k.val]'(by clear * - k hblen; omega)).dF := by
           rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hblen]); intro k hk _; simp
         dsimp only [_a]; rw [h1]
         let f0 : Fin M := ⟨0, by clear * - hM3; omega⟩
         let fu : Fin M := ⟨u0.val + 1, by clear * - u0; omega⟩
         let fv : Fin M := ⟨v.val + 1, by clear * - v; omega⟩
         have hne1 : f0 ≠ fu := fun h => by have := congrArg Fin.val h; simp [f0, fu] at this
         have hne2 : f0 ≠ fv := fun h => by have := congrArg Fin.val h; simp [f0, fv] at this
         have hne3 : fu ≠ fv := fun h => hne_val (by have := congrArg Fin.val h; simp [fu, fv] at this; clear * - this; omega)
         have hle := Finset.sum_le_sum_of_subset (f := fun k : Fin M => (b_cur[k.val]'(by clear * - k hblen; omega)).dF)
           (Finset.subset_univ ({f0, fu, fv} : Finset (Fin M)))
         rw [Finset.sum_insert (by simp [hne1, hne2]), Finset.sum_pair hne3] at hle; dsimp only [f0, fu, fv] at hle; clear * - hle; omega
       have hC0_u0_v : (c_in[0]'(by clear * - hM3 hclen; omega)).dF +
           (c_in[u0.val + 1]'(by clear * - u0 hclen; omega)).dF +
           (c_in[v.val + 1]'(by clear * - v hclen; omega)).dF ≤ _a c_in := by
         have h1 : (c_in.map _b.dF).sum = ∑ k : Fin M, (c_in[k.val]'(by clear * - k hclen; omega)).dF := by
           rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hclen]); intro k hk _; simp
         dsimp only [_a]; rw [h1]
         let f0 : Fin M := ⟨0, by clear * - hM3; omega⟩
         let fu : Fin M := ⟨u0.val + 1, by clear * - u0; omega⟩
         let fv : Fin M := ⟨v.val + 1, by clear * - v; omega⟩
         have hne1 : f0 ≠ fu := fun h => by have := congrArg Fin.val h; simp [f0, fu] at this
         have hne2 : f0 ≠ fv := fun h => by have := congrArg Fin.val h; simp [f0, fv] at this
         have hne3 : fu ≠ fv := fun h => hne_val (by have := congrArg Fin.val h; simp [fu, fv] at this; clear * - this; omega)
         have hle := Finset.sum_le_sum_of_subset (f := fun k : Fin M => (c_in[k.val]'(by clear * - k hclen; omega)).dF)
           (Finset.subset_univ ({f0, fu, fv} : Finset (Fin M)))
         rw [Finset.sum_insert (by simp [hne1, hne2]), Finset.sum_pair hne3] at hle; dsimp only [f0, fu, fv] at hle; clear * - hle; omega
       have hcu10 : (c_in[0]'(by clear * - hM3 hclen; omega)).u1 ≤ (c_in[0]'(by clear * - hM3 hclen; omega)).dF := by
         have haux : ∀ (L : List S5Op), (∀ op ∈ L, 1 ≤ _j op) → (L.filter (fun op => decide (_j op = 1))).length ≤ _y L := by
           intro L; induction L with | nil => intro _; simp [_y] | cons a tl ih =>
             intro h; have h1 := h a (by simp); have h2 := ih (fun x hx => h x (by simp [hx]))
             simp only [_y]; by_cases ha : _j a = 1
             · rw [List.filter_cons_of_pos (by simpa using ha), List.length_cons]; clear * - h1 h2; omega
             · rw [List.filter_cons_of_neg (by simpa using ha)]; clear * - h1 h2; omega
         exact haux _ (fun op hop => (hc_ops _ (List.getElem_mem _) op hop).1)
       have hno2_v := hno2 u0 v hv_ne.symm (by clear * - hu0_b; omega)
       rw [List.filter_append, List.length_append, hb_u1_eq _ (List.getElem_mem _)] at hno2_v
       have hbv_dF0 : (b_cur[v.val + 1]'(by clear * - v hblen; omega)).dF = 0 := by clear * - hno2_v; omega
       have hcv_u1_0 : ((c_in[v.val + 1]'(by clear * - v hclen; omega)).ops.filter (fun op => decide (_j op = 1))).length = 0 := by
         clear * - hno2_v; omega
       have hCv_O : Dm - 2 ≤ (b_cur[0]'(by clear * - hM3 hblen; omega)).dF ∨
           (c_in[v.val + 1]'(by clear * - v hclen; omega)).dF ≤
             (b_cur[0]'(by clear * - hM3 hblen; omega)).dF + (c_in[0]'(by clear * - hM3 hclen; omega)).dF + 2 := by
         rcases (hO_dom v).2 with h | h
         · exact Or.inl h
         · right
           have h0_sp := hc_split _ (List.getElem_mem (l := c_in) (n := 0) (by clear * - hM3 hclen; omega))
           have hv_sp := hc_split _ (List.getElem_mem (l := c_in) (n := v.val + 1) (by clear * - v hclen; omega))
           dsimp only [_m, _b.u1, _D] at h hDm_hub0; clear * - h h0_sp hv_sp hcv_u1_0 hDm_hub0 hDm3; omega
       have h3pq : 3 * ((t - p) + q) ≥ p + q + t := by clear * - hpq hqt; omega
       have hcost_sw : ∀ w : Fin (M - 1), 1 + ((b_sw[w.val + 1]'(by clear * - w hbsw_l; omega)).dF + (c_in[w.val + 1]'(by clear * - w hclen; omega)).dF) +
           (ebi'[w.val]'(by clear * - w hebi'_l; omega) + ec_int[w.val]'(by clear * - w hecl; omega)) ≤ (t - M) + q - 1 := fun w => by
         by_cases hwu : w = u0
         · subst w; rw [hbsw_u0]; simp only [ebi', List.getElem_set_ne hne_val, List.getElem_set_self]
           have h := hcost_leB u0; clear * - h hbv_dF0; omega
         · by_cases hwv : w = v
           · subst w; rw [hbsw_v]; simp only [ebi', List.getElem_set_self]
             have hvz := hu0_uniq v hv_ne
             rcases (hO_dom v).1 with hCv | ⟨_, _, hCv2⟩
             · rcases hC_clean with ⟨_, hC0_lb, _⟩ | hc_dom | hlim_f | ⟨hb_ge3, _, _⟩
               · clear * - hM3 hp2 hpq hq3 hqt hMt1 hb1 hc1_eq1 hDm3 hsum_f h3pq hCap_df hDm_sum0 hub_b hB0_u0_v hC0_u0_v hCv hC0_lb hvz; omega
               · have hb1_eq1 : b₁ = 1 := by
                   have h := hpt0 u0.val u0.isLt; have h2 := hc_dom _ (List.getElem_mem (n := u0.val + 1) (by clear * - u0 hclen; omega))
                   clear * - h h2 hc0_3 hec_u0 hb1; omega
                 rcases hCv_O with hB0_dm | hCv_le
                 · clear * - hM3 hp2 hpq hq3 hqt hMt1 hb1_eq1 hc1_eq1 hDm3 hsum_f hCap_df hDm_sum0 hcu10 hDm_ex hub_b hB0_u0_v hC0_u0_v hCv hvz hB0_dm; omega
                 · clear * - hM3 hp2 hpq hq3 hqt hMt1 hb1_eq1 hc1_eq1 hDm3 hsum_f hCap_df hDm_sum0 hcu10 hDm_ex hub_b hB0_u0_v hC0_u0_v hCv hvz hCv_le; omega
               · have hlim_lt := hlim_f hb0_3 hc0_3 hc1_eq1
                 clear * - hM3 hp2 hpq hq3 hqt hMt1 hb1 hc1_eq1 hDm3 hsum_f h3pq hCap_df hDm_sum0 hDm_ex hub_b hB0_u0_v hC0_u0_v hCv hvz hlim_lt; omega
               · exfalso; have := hb_ge3 _ (List.getElem_mem (n := v.val + 1) (by clear * - v hblen; omega)); clear * - this hbv2; omega
             · clear * - hM3 hp2 hpq hq3 hqt hMt1 hb1 hc1_eq1 hDm3 hsum_f h3pq hCap_df hDm_sum0 hDm_ex hub_b hB0_u0_v hC0_u0_v hCv2 hvz; omega
           · have hne1 : w.val ≠ u0.val := fun h => hwu (Fin.ext h)
             have hne2 : w.val ≠ v.val := fun h => hwv (Fin.ext h)
             rw [hbsw_o (w.val + 1) (by clear * - w; omega) (by clear * - hne1; omega) (by clear * - hne2; omega)]
             simp only [ebi', List.getElem_set_ne (Ne.symm hne2), List.getElem_set_ne (Ne.symm hne1)]
             exact hcost_leB w
       exact hrun_core b_sw hbsw_l hbsw_ms hbsw_0 d_int ebi' ec_int hdil hebi'_l hecl hd_tot (fun i hi => by
           have h := hpt0 i hi; refine ⟨?_, (hpt i hi).2⟩
           simp only [hde_z, ite_self, add_zero]
           by_cases hiu : i = u0.val
           · subst hiu; rw [hbsw_u0]; simp only [ebi', List.getElem_set_ne hne_val, List.getElem_set_self]
             clear * - hdi_u0_0 hbv2; omega
           · by_cases hiv : i = v.val
             · subst hiv; rw [hbsw_v]; simp only [ebi', List.getElem_set_self]
               have hu := hpt0 u0.val u0.isLt; clear * - hu hdi_u0_0 hv_di0 heb_u0 hc1_eq1; omega
             · rw [hbsw_o (i + 1) (by clear * - hi; omega) (by clear * - hiu; omega) (by clear * - hiv; omega)]
               simp only [ebi', List.getElem_set_ne (Ne.symm hiv), List.getElem_set_ne (Ne.symm hiu)]; exact h.1)
         hebi'_s hec_tot hcost_sw (fun _ => ⟨u0, v, hv_ne.symm, by clear * - hec_u0 hb1; omega,
           by simp only [ebi', List.getElem_set_self]; clear * - ; omega⟩)
     · push Not at hv_z
       have hdi_all1 : ∀ v : Fin (M - 1), v ≠ u0 → d_int[v.val]'(by clear * - v hdil; omega) = 1 := fun v hv => by
         have hpos : 1 ≤ d_int[v.val]'(by clear * - v hdil; omega) := Nat.pos_of_ne_zero (hv_z v hv)
         have h := hpt0 v.val v.isLt; have hz := hu0_uniq v hv
         have hle := hb_dom _ (List.getElem_mem (n := v.val + 1) (by clear * - v hblen; omega))
         clear * - hpos h hz hle hb0_3; omega
       by_cases hb1_ge2 : 2 ≤ b₁
       · let v : Fin (M - 1) := if u0.val = 0 then ⟨1, by clear * - hM3; omega⟩ else ⟨0, by clear * - hM3; omega⟩
         have hv_ne : v ≠ u0 := fun h => by
           have := congrArg Fin.val h; dsimp only [v] at this
           split_ifs at this with h0 <;> (dsimp only at this; clear * - this h0; omega)
         have hne_val : v.val ≠ u0.val := fun h => hv_ne (Fin.ext h)
         have hv_di1 : d_int[v.val]'(by clear * - v hdil; omega) = 1 := hdi_all1 v hv_ne
         set di' := (d_int.set u0.val 1).set v.val 0
         set ebi' := (eb_int.set u0.val 0).set v.val 1
         set eci' := (ec_int.set u0.val (b₁ - 1)).set v.val 1
         have hdi'_s : di'.sum = d_int.sum := by
           have h1 := hsum_set d_int u0.val (by clear * - u0 hdil; omega) 1
           have h2 := hsum_set (d_int.set u0.val 1) v.val (by simp [hdil]) 0
           have hg : (d_int.set u0.val 1)[v.val]'(by simp [hdil]) = 1 := by rw [List.getElem_set_ne (Ne.symm hne_val)]; exact hv_di1
           rw [hg] at h2; dsimp only [di']; clear * - h1 h2 hdi_u0_0; omega
         have hebi'_s : eb0 + ebi'.sum = c₁ := by
           have h1 := hsum_set eb_int u0.val (by clear * - u0 hebl; omega) 0
           have h2 := hsum_set (eb_int.set u0.val 0) v.val (by simp [hebl]) 1
           have hg : (eb_int.set u0.val 0)[v.val]'(by simp [hebl]) = 0 := by
             rw [List.getElem_set_ne (Ne.symm hne_val)]; have := hu0_uniq v hv_ne; clear * - this; omega
           rw [hg] at h2; dsimp only [ebi']; clear * - h1 h2 heb_tot heb_u0 hc1_eq1; omega
         have heci'_s : ec0 + eci'.sum = b₁ := by
           have h1 := hsum_set ec_int u0.val (by clear * - u0 hecl; omega) (b₁ - 1)
           have h2 := hsum_set (ec_int.set u0.val (b₁ - 1)) v.val (by simp [hecl]) 1
           have hg : (ec_int.set u0.val (b₁ - 1))[v.val]'(by simp [hecl]) = 0 := by
             rw [List.getElem_set_ne (Ne.symm hne_val)]; have := hu0_uniq v hv_ne; clear * - this; omega
           rw [hg] at h2; dsimp only [eci']; clear * - h1 h2 hec_tot hec_u0 hb1_ge2; omega
         have hcost_sh : ∀ w : Fin (M - 1), 1 + ((b_cur[w.val + 1]'(by clear * - w hblen; omega)).dF + (c_in[w.val + 1]'(by clear * - w hclen; omega)).dF) +
             (ebi'[w.val]'(by simp [ebi', hebl]) + eci'[w.val]'(by simp [eci', hecl])) ≤ (t - M) + q - 1 := fun w => by
           by_cases hwu : w = u0
           · subst w; simp only [ebi', eci', List.getElem_set_ne hne_val, List.getElem_set_self]
             have h := hcost_leB u0; clear * - h heb_u0 hec_u0 hc1_eq1 hb1_ge2; omega
           · by_cases hwv : w = v
             · subst w; simp only [ebi', eci', List.getElem_set_self]
               have h3pq : 3 * ((t - p) + q) ≥ p + q + t := by clear * - hpq hqt; omega
               have hB0_v := hsum0_v b_cur hblen v
               have hC0_v := hsum0_v c_in hclen v
               have hcv_3 : 3 ≤ (c_in[v.val + 1]'(by clear * - v hclen; omega)).deg := by
                 have h := hpt0 v.val v.isLt; clear * - h hv_di1; omega
               have hsr_m2 : sr = M - 2 := by
                 have hdis : d_int.sum = M - 2 := by
                   have hof : d_int = List.ofFn (fun k : Fin (M - 1) => d_int[k.val]'(by clear * - k hdil; omega)) := by
                     apply List.ext_getElem (by simp [hdil]); intro i hi _; simp
                   rw [congrArg List.sum hof, List.sum_ofFn, ← Finset.add_sum_erase _ _ (Finset.mem_univ u0), hdi_u0_0, zero_add]
                   rw [Finset.sum_congr rfl (fun k hk => hdi_all1 k (Finset.ne_of_mem_erase hk))]; simp; clear * - hM3; omega
                 clear * - hd_tot hd_hub0 hdis; omega
               rcases hC_clean with ⟨hCu3, _, _⟩ | hc_dom | hlim_f | ⟨_, _, hCu3⟩
               · have hC_le := hCu3 v hcv_3
                 clear * - hM3 hp2 hpq hq3 hqt hMt1 hb1_ge2 hc1_eq1 hDm3 hsum_f h3pq hCap_df hDm_sum0 hub_b hsr_m2 hB0_v hC0_v hC_le; omega
               · exfalso; have h := hpt0 u0.val u0.isLt; have hle := hc_dom _ (List.getElem_mem (n := u0.val + 1) (by clear * - u0 hclen; omega))
                 clear * - h hle hc0_3 hec_u0 hb1_ge2; omega
               · have hlim_lt := hlim_f hb0_3 hc0_3 hc1_eq1
                 have hCv : (c_in[v.val + 1]'(by clear * - v hclen; omega)).dF ≤ (c_in[0]'(by clear * - hM3 hclen; omega)).dF + Dm := by
                   rcases (hO_dom v).1 with h | ⟨hd2, _, _⟩
                   · exact h
                   · exfalso; clear * - hcv_3 hd2; omega
                 clear * - hM3 hp2 hpq hq3 hqt hMt1 hb1_ge2 hc1_eq1 hDm3 hsum_f h3pq hCap_df hDm_sum0 hDm_ex hub_b hsr_m2 hB0_v hC0_v hCv hlim_lt; omega
               · have hC_le := hCu3 v hcv_3
                 clear * - hM3 hp2 hpq hq3 hqt hMt1 hb1_ge2 hc1_eq1 hDm3 hsum_f h3pq hCap_df hDm_sum0 hub_b hsr_m2 hB0_v hC0_v hC_le; omega
             · have hne1 : w.val ≠ u0.val := fun h => hwu (Fin.ext h)
               have hne2 : w.val ≠ v.val := fun h => hwv (Fin.ext h)
               simp only [ebi', eci', List.getElem_set_ne (Ne.symm hne2), List.getElem_set_ne (Ne.symm hne1)]
               exact hcost_leB w
         exact hrun_core b_cur hblen rfl rfl di' ebi' eci' (by simp [di', hdil]) (by simp [ebi', hebl]) (by simp [eci', hecl])
           (by clear * - hd_tot hdi'_s; omega) (fun i hi => by
             have h := hpt0 i hi; simp only [hds_z, hde_z, ite_self, add_zero]
             by_cases hiu : i = u0.val
             · subst hiu; simp only [di', ebi', eci', List.getElem_set_ne hne_val, List.getElem_set_self]
               clear * - h hdi_u0_0 heb_u0 hec_u0 hc1_eq1 hb1_ge2; omega
             · by_cases hiv : i = v.val
               · subst hiv; have hvz := hu0_uniq v hv_ne
                 simp only [di', ebi', eci', List.getElem_set_self]; clear * - h hvz hv_di1; omega
               · simp only [di', ebi', eci', List.getElem_set_ne (Ne.symm hiv), List.getElem_set_ne (Ne.symm hiu)]; exact h)
           hebi'_s heci'_s hcost_sh (fun _ => ⟨u0, v, hv_ne.symm,
             by simp only [ebi', eci', List.getElem_set_ne hne_val, List.getElem_set_self]; clear * - hb1_ge2; omega,
             by simp only [ebi', eci', List.getElem_set_self]; clear * - ; omega⟩)
       · exfalso
         have hb1_eq1 : b₁ = 1 := by clear * - hb1 hb1_ge2; omega
         exact hna3 ⟨fun it hit => by
             rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
             cases i with | zero => exact hb0_3 | succ j =>
               have hj := hpt0 j (by clear * - hi hblen; omega)
               by_cases hju : j = u0.val
               · subst hju; clear * - hj hdi_u0_0 heb_u0 hc1_eq1; omega
               · have h1 := hdi_all1 ⟨j, by clear * - hi hblen; omega⟩ (fun he => hju (congrArg Fin.val he))
                 have hz := hu0_uniq ⟨j, by clear * - hi hblen; omega⟩ (fun he => hju (congrArg Fin.val he))
                 dsimp only at h1 hz; clear * - hj h1 hz; omega,
           fun it hit => by
             rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
             cases i with | zero => exact hc0_3 | succ j =>
               have hj := hpt0 j (by clear * - hi hclen; omega)
               by_cases hju : j = u0.val
               · subst hju; clear * - hj hdi_u0_0 hec_u0 hb1_eq1; omega
               · have h1 := hdi_all1 ⟨j, by clear * - hi hclen; omega⟩ (fun he => hju (congrArg Fin.val he))
                 have hz := hu0_uniq ⟨j, by clear * - hi hclen; omega⟩ (fun he => hju (congrArg Fin.val he))
                 dsimp only at h1 hz; clear * - hj h1 hz; omega,
           by
             have hdis : d_int.sum = M - 2 := by
               have hof : d_int = List.ofFn (fun k : Fin (M - 1) => d_int[k.val]'(by clear * - k hdil; omega)) := by
                 apply List.ext_getElem (by simp [hdil]); intro i hi _; simp
               rw [congrArg List.sum hof, List.sum_ofFn, ← Finset.add_sum_erase _ _ (Finset.mem_univ u0), hdi_u0_0, zero_add]
               rw [Finset.sum_congr rfl (fun k hk => hdi_all1 k (Finset.ne_of_mem_erase hk))]; simp; clear * - hM3; omega
             clear * - hd_tot hd_hub0 hdis; omega, hb1_eq1, hc1_eq1⟩
   · exact hclose_strict hstr
   · exfalso; clear * - h4b hb0_3; omega
   · exfalso; clear * - h4c hc0_3; omega
   · rcases _ab hM3 hp2 hpq hq3 hqt hMt1 hb1 hc1 hDm3 b_cur c_in hblen hclen
         hCap_df hDm_ex hub_b d_int eb_int ec_int hdil hebl hecl hd_tot hds_z hde_z js je hpt0 heb_tot hec_tot
         hsum_f hcost_leB u0 hu0_uniq heb_u0 hec_u0 hb_ge3 hE3 hCu3_dom with
       ⟨di', ebi', eci', hdi'_l, hebi'_l, heci'_l, hdt', hpt', hebt', hect', hcost', u1, u2, hne12, h1, h2⟩
     exact hrun_core b_cur hblen rfl rfl di' ebi' eci' hdi'_l hebi'_l heci'_l hdt' hpt' hebt' hect' hcost'
       (fun _ => ⟨u1, u2, hne12, by clear * - h1; omega, by clear * - h2; omega⟩)
   · exfalso
     have h1 := hno2 u1 u2 hne12 (by rw [List.filter_append, List.length_append, hb_u1_eq _ (List.getElem_mem _)]; clear * - hu1d; omega)
     rw [List.filter_append, List.length_append, hb_u1_eq _ (List.getElem_mem _)] at h1; clear * - h1 hu2d; omega

omit [Fact H1] [Fact H2] in
private lemma _at {d M p q t sr b₁ c₁ Dm : ℕ}
   (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
   (hMt1 : M + 1 ≤ t) (hMpq : M ≤ p + q - 2) (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁) (hDm3 : 3 ≤ Dm)
   (bf cf : List _b) (hbfl : bf.length = M) (hcfl : cf.length = M)
   (hbflex : List.Pairwise _o bf) (hcflex : List.Pairwise _o cf)
   (hbf_all : ∀ it ∈ bf, it.valid true) (hcf_all : ∀ it ∈ cf, it.valid false)
   (hbf0 : (bf[0]'(by clear * - hM3 hbfl; omega)).deg = 4)
   (hbf_ge3 : ∀ it ∈ bf, 3 ≤ it.deg)
   (hcf0 : 4 ≤ (cf[0]'(by clear * - hM3 hcfl; omega)).deg)
   (hcf_le6 : ∀ it ∈ cf, it.deg ≤ 6)
   (hbf_op1 : ∀ it ∈ bf, ∀ op ∈ it.ops, _j op = 1)
   (hcf_ops : ∀ it ∈ cf, ∀ op ∈ it.ops, 1 ≤ _j op ∧ _j op ≤ Dm)
   (hbf_dom_dF : ∀ it ∈ bf, it.dF ≤ (bf[0]'(by clear * - hM3 hbfl; omega)).dF)
   (hcf_O_le : ∀ it ∈ cf, _m it ≤ _m (cf[0]'(by clear * - hM3 hcfl; omega)) + Dm ∧
     ((cf[0]'(by clear * - hM3 hcfl; omega)).dF + Dm < it.dF → _m it ≤ Dm))
   (hcf_d2_inv : ∀ z ∈ cf, z.deg = 2 → z.dF ≤ (cf[0]'(by clear * - hM3 hcfl; omega)).dF + Dm ∨
     (_m z = 0 ∧ 2 * z.dF + Dm ≤ _a cf + 1))
   (hC0_lb : Dm - 3 ≤ (bf[0]'(by clear * - hM3 hbfl; omega)).dF + (cf[0]'(by clear * - hM3 hcfl; omega)).dF)
   (hCap0_pair : 2 * (Dm - 1) ≤ b₁ + c₁ + _a bf + _n cf ∧
     ∀ it_b ∈ bf, ∀ it_c ∈ cf, Dm + (it_b.dF + it_c.u1) ≤ b₁ + c₁ + _a bf + _n cf)
   (hDc_ge : _n cf + Dm ≤ _a cf)
   (hs1 : (bf.map _b.deg).sum = (2 * M + 1) + sr + c₁)
   (hs2 : (bf.map _b.deg).sum + b₁ = (cf.map _b.deg).sum + c₁)
   (hsum_f : p + q + t = (2 * M + 1) + _a bf + _a cf + b₁ + c₁)
   (hsrc : sr + 3 ≤ M + c₁) (hsrb : sr + 3 ≤ M + b₁)
   (hub_b : 3 + sr + _a bf ≤ M + b₁)
   (hsr : sr ≤ _x bf cf)
   (hmax_big : ∃ u_hi : Fin (M - 1), 3 ≤ (cf[u_hi.val + 1]'(by clear * - u_hi hcfl; omega)).deg ∧
     (cf[0]'(by clear * - hM3 hcfl; omega)).dF + Dm < (cf[u_hi.val + 1]'(by clear * - u_hi hcfl; omega)).dF)
   (hd : d = p + q + t + sr + _g bf + _g cf) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x = t ::ₘ p ::ₘ q ::ₘ
       Multiset.replicate (sr + _g bf + _g cf) 1 ∧
     fullCycleType y = _r bf + _d bf + _d cf +
       Multiset.replicate b₁ 1 ∧
     fullCycleType z = _s cf + _e bf + _e cf +
       Multiset.replicate c₁ 1 ∧
     x * y * z = 1 ∧ Transitive x y z := by
 have hCap0 := hCap0_pair.1
 have hbpw := _z hbflex
 have hcpw := _z hcflex
 have hb2 : ∀ it ∈ bf, 2 ≤ it.deg := fun it hit => (hbf_all it hit).1
 have hc2 : ∀ it ∈ cf, 2 ≤ it.deg := fun it hit => (hcf_all it hit).1
 have hb_dom : ∀ it ∈ bf, it.deg ≤ (bf[0]'(by clear * - hM3 hbfl; omega)).deg := fun it hit => by
   rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
   cases i with | zero => exact le_rfl | succ j => exact _l hbpw (i := 0) (j := j + 1) (by omega) hi
 have hc_dom : ∀ it ∈ cf, it.deg ≤ (cf[0]'(by clear * - hM3 hcfl; omega)).deg := fun it hit => by
   rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
   cases i with | zero => exact le_rfl | succ j => exact _l hcpw (i := 0) (j := j + 1) (by omega) hi
 have hbf_d2 : ∀ z ∈ bf, z.deg = 2 → z.dF = 0 ∨ ∃ w ∈ bf.erase z, z.dF ≤ w.dF + 1 := fun z hz h2 => by
   exfalso; have := hbf_ge3 z hz; clear * - this h2; omega
 have hna3 : ¬ ((∀ it ∈ bf, it.deg = 3) ∧ (∀ it ∈ cf, it.deg = 3) ∧ sr = M - 2 ∧ b₁ = 1 ∧ c₁ = 1) := by
   rintro ⟨h1, _⟩; have := h1 _ (List.getElem_mem (l := bf) (n := 0) (by clear * - hM3 hbfl; omega)); clear * - this hbf0; omega
 have hCap_df : 3 * Dm - 2 ≤ b₁ + c₁ + _a bf + _a cf := by clear * - hCap0 hDc_ge hDm3; omega
 have hDm_ex : Dm ≤ _a cf := by clear * - hDc_ge; omega
 have h3pq : 3 * ((t - p) + q) ≥ p + q + t := by clear * - hpq hqt; omega
 have hsum_dF2 : ∀ (L : List _b) (hL : L.length = M) (i j : ℕ) (hi : i < M) (hj : j < M), i ≠ j →
     (L[i]'(by clear * - hi hL; omega)).dF + (L[j]'(by clear * - hj hL; omega)).dF ≤ _a L := fun L hL i j hi hj hij => by
   have h1 : (L.map _b.dF).sum = ∑ k : Fin M, (L[k.val]'(by clear * - k hL; omega)).dF := by
     rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by clear * - hL; simp [hL]); intro k hk _; simp
   dsimp only [_a]; rw [h1]
   have hle := Finset.sum_le_sum_of_subset (f := fun k : Fin M => (L[k.val]'(by clear * - k hL; omega)).dF)
     (Finset.subset_univ ({⟨i, hi⟩, ⟨j, hj⟩} : Finset (Fin M)))
   rw [Finset.sum_pair (fun h => hij (congrArg Fin.val h))] at hle; exact hle
 have hS_ne : (Finset.univ.filter (fun i : Fin M => 3 ≤ (cf[i.val]'(by clear * - i hcfl; omega)).deg)).Nonempty :=
   ⟨⟨0, by clear * - hM3; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; clear * - hcf0; omega⟩⟩
 rcases Finset.exists_max_image _ (fun i : Fin M => (cf[i.val]'(by clear * - i hcfl; omega)).dF) hS_ne with
   ⟨ic, hic_mem, hic_max⟩
 have hic_deg3 : 3 ≤ (cf[ic.val]'(by clear * - ic hcfl; omega)).deg := (Finset.mem_filter.mp hic_mem).2
 have hic_gt : (cf[0]'(by clear * - hM3 hcfl; omega)).dF + Dm < (cf[ic.val]'(by clear * - ic hcfl; omega)).dF := by
   rcases hmax_big with ⟨u_hi, hu3, hugt⟩
   have hle := hic_max ⟨u_hi.val + 1, by clear * - u_hi; omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu3⟩)
   dsimp only at hle; clear * - hugt hle; omega
 have hic_pos : 0 < ic.val := by
   by_contra hz; have h0 : ic.val = 0 := by clear * - hz; omega
   simp only [h0] at hic_gt; clear * - hic_gt hDm3; omega
 have hic_u1_lb : Dm - 2 ≤ (bf[0]'(by clear * - hM3 hbfl; omega)).dF + (cf[ic.val]'(by clear * - ic hcfl; omega)).u1 := by
   have hsp := _c (cf[ic.val]'(by clear * - ic hcfl; omega)) (fun op hop => (hcf_ops _ (List.getElem_mem _) op hop).1)
   have hO := (hcf_O_le _ (List.getElem_mem (l := cf) (n := ic.val) (by clear * - ic hcfl; omega))).2 hic_gt
   clear * - hsp hO hic_gt hC0_lb hDm3; omega
 have hic_dF_lb : 2 * Dm - 2 ≤ (bf[0]'(by clear * - hM3 hbfl; omega)).dF + (cf[ic.val]'(by clear * - ic hcfl; omega)).dF := by
   clear * - hic_gt hC0_lb hDm3; omega
 let u_ic : Fin (M - 1) := ⟨ic.val - 1, by clear * - ic hic_pos; omega⟩
 have huic_eq : u_ic.val + 1 = ic.val := by dsimp only [u_ic]; clear * - hic_pos; omega
 have hsr_c : (sr ≤ _x bf cf ∨ M = 3) ∧
     (M = 3 → sr ≤ b₁ ∧ sr ≤ c₁ ∧ (bf[1]'(by clear * - hM3 hbfl; omega)).deg ≤ (bf[0]'(by clear * - hM3 hbfl; omega)).deg ∧
       (bf[2]'(by clear * - hM3 hbfl; omega)).deg ≤ (bf[0]'(by clear * - hM3 hbfl; omega)).deg) :=
   ⟨Or.inl hsr, fun h3 => ⟨by clear * - hsrb h3; omega, by clear * - hsrc h3; omega, hb_dom _ (List.getElem_mem _), hb_dom _ (List.getElem_mem _)⟩⟩
 rcases _be bf cf hM3 hbfl hcfl hb2 (by clear * - hbf0; omega) hc2 (by clear * - hcf0; omega)
     hs1 hs2 hsr_c u_ic (by simpa [huic_eq] using hic_deg3) with
   ⟨d00, ds, de, js, je, di, ebi, eci, eb0, ec0, hdil, hebl, hecl,
    hcswl, hcswms, hcsw0, _, _, hdt, hb0e, hc0e, hpt, hebt, hect, hne, hxor⟩
 let c_sw := cf.swap 0 (u_ic.val + 1)
 change c_sw.length = M at hcswl
 change (c_sw : Multiset _b) = (cf : Multiset _b) at hcswms
 change c_sw[0]'(by clear * - hM3 hcswl; omega) = cf[u_ic.val + 1]'(by clear * - u_ic hcfl; omega) at hcsw0
 change ∀ i (hi : i < M - 1),
   2 + di[i]'(by clear * - hi hdil; omega) + (if i = je.val then de else 0) + ebi[i]'(by clear * - hi hebl; omega) =
     (bf[i + 1]'(by clear * - hi hbfl; omega)).deg ∧
   2 + di[i]'(by clear * - hi hdil; omega) + (if i = js.val then ds else 0) + eci[i]'(by clear * - hi hecl; omega) =
     (c_sw[i + 1]'(by clear * - hi hcswl; omega)).deg at hpt
 have hms_map : ∀ {α : Type} (f : _b → α), (c_sw.map f : Multiset α) = (cf.map f : Multiset α) := fun f => by
   rw [← Multiset.map_coe, ← Multiset.map_coe, hcswms]
 have hms_c : _s c_sw = _s cf := by
   dsimp only [_s]; exact hms_map (fun it => it.deg + it.dbc)
 have hms_be : _d c_sw = _d cf := by
   dsimp only [_d]; rw [← Multiset.sum_coe, ← Multiset.sum_coe, hms_map _b.bExt]
 have hms_ce : _e c_sw = _e cf := by
   dsimp only [_e]; rw [← Multiset.sum_coe, ← Multiset.sum_coe, hms_map _b.cExt]
 have hms_df : _a c_sw = _a cf := by
   dsimp only [_a]; rw [← Multiset.sum_coe, ← Multiset.sum_coe, hms_map _b.dF]
 have hms_ds : _g c_sw = _g cf := by
   dsimp only [_g]; rw [← Multiset.sum_coe, ← Multiset.sum_coe, hms_map _b.ds]
 have hms_u1 : _n c_sw = _n cf := by
   dsimp only [_n]; rw [← Multiset.sum_coe, ← Multiset.sum_coe, hms_map _D]
 have hcsw_sub : ∀ it ∈ c_sw, it ∈ cf := fun it hit => Multiset.mem_coe.mp (hcswms ▸ Multiset.mem_coe.mpr hit)
 have hcsw0_eq : c_sw[0]'(by clear * - hM3 hcswl; omega) = cf[ic.val]'(by clear * - ic hcfl; omega) := by
   rw [hcsw0]; congr 1
 have hDc_lb : 2 * Dm - 2 ≤ _a bf + _a cf := by
   have h1 := List.le_sum_of_mem (List.mem_map_of_mem (f := _b.dF) (List.getElem_mem (l := cf) (n := ic.val) (by clear * - ic hcfl; omega)))
   have h2 := List.le_sum_of_mem (List.mem_map_of_mem (f := _b.dF) (List.getElem_mem (l := bf) (n := 0) (by clear * - hM3 hbfl; omega)))
   dsimp only [_a]; clear * - h1 h2 hic_dF_lb; omega
 have hcost_sw : ∀ v : Fin (M - 1), 1 + ((bf[v.val + 1]'(by clear * - v hbfl; omega)).dF +
     (c_sw[v.val + 1]'(by clear * - v hcswl; omega)).dF) +
     (ebi[v.val]'(by clear * - v hebl; omega) + eci[v.val]'(by clear * - v hecl; omega)) ≤ (t - M) + q - 1 := fun v => by
   have hB0v := hsum_dF2 bf hbfl 0 (v.val + 1) (by clear * - hM3; omega) (by clear * - v; omega) (by clear * -; omega)
   have hBv_le : 2 * (bf[v.val + 1]'(by clear * - v hbfl; omega)).dF ≤ _a bf := by
     have h1 := hbf_dom_dF _ (List.getElem_mem (l := bf) (n := v.val + 1) (by clear * - v hbfl; omega))
     clear * - h1 hB0v; omega
   have hCv_sum : (c_sw[0]'(by clear * - hM3 hcswl; omega)).dF + (c_sw[v.val + 1]'(by clear * - v hcswl; omega)).dF ≤ _a cf := by
     rw [← hms_df]; exact hsum_dF2 c_sw hcswl 0 (v.val + 1) (by clear * - hM3; omega) (by clear * - v; omega) (by clear * -; omega)
   have hptv := hpt v.val v.isLt
   have hbv_le4 := hb_dom _ (List.getElem_mem (l := bf) (n := v.val + 1) (by clear * - v hbfl; omega))
   have hcv_le6 := hcf_le6 _ (hcsw_sub _ (List.getElem_mem (l := c_sw) (n := v.val + 1) (by clear * - v hcswl; omega)))
   have hebv_le := List.le_sum_of_mem (List.getElem_mem (l := ebi) (n := v.val) (by clear * - v hebl; omega))
   have hecv_le := List.le_sum_of_mem (List.getElem_mem (l := eci) (n := v.val) (by clear * - v hecl; omega))
   have hebv_2 : ebi[v.val]'(by clear * - v hebl; omega) ≤ 2 := by clear * - hptv hbv_le4 hbf0; omega
   have hecv_4 : eci[v.val]'(by clear * - v hecl; omega) ≤ 4 := by clear * - hptv hcv_le6; omega
   have hW_xor_or : ebi[v.val]'(by clear * - v hebl; omega) = 0 ∨ eci[v.val]'(by clear * - v hecl; omega) = 0 ∨
       ebi[v.val]'(by clear * - v hebl; omega) + 1 ≤ c₁ := by
     by_cases hdp : 0 < d00 + ds + de
     · rcases hxor hdp v.val v.isLt with hz | hz; exact Or.inl hz; exact Or.inr (Or.inl hz)
     · right; right; have : 1 ≤ eb0 := by clear * - hb0e hbf0 hdp; omega
       clear * - this hebv_le hebt; omega
   by_cases hcv3 : 3 ≤ (c_sw[v.val + 1]'(by clear * - v hcswl; omega)).deg
   · have hCv_le : (c_sw[v.val + 1]'(by clear * - v hcswl; omega)).dF ≤ (c_sw[0]'(by clear * - hM3 hcswl; omega)).dF := by
       rcases List.getElem_of_mem (hcsw_sub _ (List.getElem_mem (l := c_sw) (n := v.val + 1) (by clear * - v hcswl; omega))) with ⟨j, hj, hj_eq⟩
       rw [hcsw0_eq, ← hj_eq]; exact hic_max ⟨j, by clear * - hj hcfl; omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hj_eq]; exact hcv3⟩)
     have h2Cv : 2 * (c_sw[v.val + 1]'(by clear * - v hcswl; omega)).dF ≤ _a cf := by clear * - hCv_le hCv_sum; omega
     by_cases hcv6 : (c_sw[v.val + 1]'(by clear * - v hcswl; omega)).deg = 6
     · have hcf0_6 : (cf[0]'(by clear * - hM3 hcfl; omega)).deg = 6 := by
         have h1 := hc_dom _ (hcsw_sub _ (List.getElem_mem (l := c_sw) (n := v.val + 1) (by clear * - v hcswl; omega)))
         have h2 := hcf_le6 _ (List.getElem_mem (l := cf) (n := 0) (by clear * - hM3 hcfl; omega))
         clear * - h1 h2 hcv6; omega
       have hCv_le0 : (c_sw[v.val + 1]'(by clear * - v hcswl; omega)).dF ≤ (cf[0]'(by clear * - hM3 hcfl; omega)).dF := by
         rcases List.getElem_of_mem (hcsw_sub _ (List.getElem_mem (l := c_sw) (n := v.val + 1) (by clear * - v hcswl; omega))) with ⟨j, hj, hj_eq⟩
         cases j with | zero => rw [← hj_eq] | succ m =>
           have hrel := List.pairwise_iff_getElem.mp hcflex 0 (m + 1) (by clear * - hM3 hcfl; omega) hj (by omega)
           dsimp only [_o] at hrel; rw [hj_eq] at hrel; clear * - hrel hcf0_6 hcv6; omega
       have h2Cv_s : 2 * (c_sw[v.val + 1]'(by clear * - v hcswl; omega)).dF + Dm + 1 ≤ _a cf := by
         rw [hcsw0_eq] at hCv_sum; clear * - hCv_sum hCv_le0 hic_gt; omega
       rcases hW_xor_or with h1 | h2 | h3
       · clear * - hM3 hp2 hpq hq3 hqt hMt1 hb1 hc1 hDm3 hsum_f h3pq hCap_df hDc_lb hB0v hBv_le h2Cv_s hebv_le hecv_le hebt hect hebv_2 hecv_4 h1; omega
       · clear * - hM3 hp2 hpq hq3 hqt hMt1 hb1 hc1 hDm3 hsum_f h3pq hCap_df hDc_lb hB0v hBv_le h2Cv_s hebv_le hecv_le hebt hect hebv_2 hecv_4 h2; omega
       · clear * - hM3 hp2 hpq hq3 hqt hMt1 hb1 hc1 hDm3 hsum_f h3pq hCap_df hDc_lb hB0v hBv_le h2Cv_s hebv_le hecv_le hebt hect hebv_2 hecv_4 h3; omega
     · have hecv_3 : eci[v.val]'(by clear * - v hecl; omega) ≤ 3 := by clear * - hptv hcv_le6 hcv6; omega
       rcases hW_xor_or with h1 | h2 | h3
       · clear * - hM3 hp2 hpq hq3 hqt hMt1 hb1 hc1 hDm3 hsum_f h3pq hCap_df hDc_lb hB0v hBv_le h2Cv hebv_le hecv_le hebt hect hebv_2 hecv_3 h1; omega
       · clear * - hM3 hp2 hpq hq3 hqt hMt1 hb1 hc1 hDm3 hsum_f h3pq hCap_df hDc_lb hB0v hBv_le h2Cv hebv_le hecv_le hebt hect hebv_2 hecv_3 h2; omega
       · clear * - hM3 hp2 hpq hq3 hqt hMt1 hb1 hc1 hDm3 hsum_f h3pq hCap_df hDc_lb hB0v hBv_le h2Cv hebv_le hecv_le hebt hect hebv_2 hecv_3 h3; omega
   · have hcv2 : (c_sw[v.val + 1]'(by clear * - v hcswl; omega)).deg = 2 := by
       have := hc2 _ (hcsw_sub _ (List.getElem_mem (l := c_sw) (n := v.val + 1) (by clear * - v hcswl; omega))); clear * - this hcv3; omega
     have hecv0 : eci[v.val]'(by clear * - v hecl; omega) = 0 := by clear * - hptv hcv2; omega
     have h2Cv : 2 * (c_sw[v.val + 1]'(by clear * - v hcswl; omega)).dF ≤ _a cf := by
       rcases hcf_d2_inv _ (hcsw_sub _ (List.getElem_mem (l := c_sw) (n := v.val + 1) (by clear * - v hcswl; omega))) hcv2 with htop | ⟨_, h2⟩
       · rw [hcsw0_eq] at hCv_sum; clear * - htop hic_gt hCv_sum; omega
       · clear * - h2 hDm3; omega
     clear * - hM3 hp2 hpq hq3 hqt hMt1 hb1 hc1 hDm3 hsum_f h3pq hCap_df hDc_lb hB0v hBv_le h2Cv hebv_le hebt hebv_2 hecv0; omega
 have hna3' : ¬ ((∀ it ∈ bf, it.deg = 3) ∧ (∀ it ∈ c_sw, it.deg = 3) ∧ sr = M - 2 ∧ b₁ = 1 ∧ c₁ = 1) := by
   rintro ⟨h1, _⟩; exact hna3 ⟨h1, fun _ _ => by exfalso; have := h1 _ (List.getElem_mem (l := bf) (n := 0) (by clear * - hM3 hbfl; omega)); clear * - this hbf0; omega, by omega, by omega, by omega⟩
 rcases _a5 (d := d) hM3 hp2 hpq hq3 hqt hMt1 hMpq hb1 hc1 hDm3 bf c_sw hbfl hcswl
     hbf_all (fun it hit => hcf_all it (hcsw_sub it hit)) hbf_op1 (fun it hit => hcf_ops it (hcsw_sub it hit))
     hbf_d2
     (by
       rw [hms_u1]
       have h1 := hCap0_pair.1
       have h2 := hCap0_pair.2 _ (List.getElem_mem (l := bf) (n := 0) (by clear * - hM3 hbfl; omega)) _
         (hcsw_sub _ (List.getElem_mem (l := c_sw) (n := 0) (by clear * - hM3 hcswl; omega)))
       clear * - h1 h2; omega)
     (by rw [hms_df]; exact hCap_df) (by rw [hms_df]; exact hDm_ex)
     (fun v => ⟨by
         by_cases hcv3 : 3 ≤ (c_sw[v.val + 1]'(by clear * - v hcswl; omega)).deg
         · left; rcases List.getElem_of_mem (hcsw_sub _ (List.getElem_mem (l := c_sw) (n := v.val + 1) (by clear * - v hcswl; omega))) with ⟨j, hj, hj_eq⟩
           rw [hcsw0_eq, ← hj_eq]
           have := hic_max ⟨j, by clear * - hj hcfl; omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hj_eq]; exact hcv3⟩)
           dsimp only at this; clear * - this; omega
         · have hcv2 : (c_sw[v.val + 1]'(by clear * - v hcswl; omega)).deg = 2 := by
             have := hc2 _ (hcsw_sub _ (List.getElem_mem (l := c_sw) (n := v.val + 1) (by clear * - v hcswl; omega))); clear * - this hcv3; omega
           rcases hcf_d2_inv _ (hcsw_sub _ (List.getElem_mem (l := c_sw) (n := v.val + 1) (by clear * - v hcswl; omega))) hcv2 with htop | ⟨hO0, h2⟩
           · left; rw [hcsw0_eq]; clear * - htop hic_gt; omega
           · right; rw [hms_df]; exact ⟨hcv2, hO0, h2⟩,
       Or.inr (by
         have hOv := (hcf_O_le _ (hcsw_sub _ (List.getElem_mem (l := c_sw) (n := v.val + 1) (by clear * - v hcswl; omega)))).1
         have hsp0 := _c (cf[0]'(by clear * - hM3 hcfl; omega)) (fun op hop => (hcf_ops _ (List.getElem_mem _) op hop).1)
         have hspic := _c (cf[ic.val]'(by clear * - ic hcfl; omega)) (fun op hop => (hcf_ops _ (List.getElem_mem _) op hop).1)
         rw [hcsw0_eq]; clear * - hOv hsp0 hspic hic_gt hic_u1_lb hDm3; omega)⟩)
     (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - hbf0; omega))))))
     (Or.inl hb_dom) hub_b hna3' js je di ebi eci hdil hebl hecl
     (Or.inl (by rw [hcsw0_eq]; exact hic_u1_lb))
     hdt hb0e hc0e hpt hebt hect hne hxor
     (by rw [hms_df]; exact hsum_f) hcost_sw (by rw [hms_ds]; exact hd) with ⟨x, y, z, hx, hy, hz, hxyz, htr⟩
 exact ⟨x, y, z, by rw [hx, hms_ds], by rw [hy, hms_be], by rw [hz, hms_c, hms_ce], hxyz, htr⟩

omit [Fact H2] in
private lemma _aK {d M p q t sr b₁ c₁ Dm : ℕ}
   (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
   (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁) (hDm3 : 3 ≤ Dm)
   (bf cf : List _b) (hbfl : bf.length = M) (hcfl : cf.length = M)
   (hbflex : List.Pairwise _o bf) (hcflex : List.Pairwise _o cf)
   (hbf_all : ∀ it ∈ bf, it.valid true) (hcf_all : ∀ it ∈ cf, it.valid false)
   (hbf0 : (bf[0]'(by clear * - hM3 hbfl; omega)).deg = 4)
   (hbf_ge3 : ∀ it ∈ bf, 3 ≤ it.deg)
   (hcf0 : 4 ≤ (cf[0]'(by clear * - hM3 hcfl; omega)).deg)
   (hcf_le6 : ∀ it ∈ cf, it.deg ≤ 6)
   (hbf_op1 : ∀ it ∈ bf, ∀ op ∈ it.ops, _j op = 1)
   (hcf_ops : ∀ it ∈ cf, ∀ op ∈ it.ops, 1 ≤ _j op ∧ _j op ≤ Dm)
   (hbf_dom_dF : ∀ it ∈ bf, it.dF ≤ (bf[0]'(by clear * - hM3 hbfl; omega)).dF)
   (hcf_O_le : ∀ it ∈ cf, _m it ≤ _m (cf[0]'(by clear * - hM3 hcfl; omega)) + Dm ∧
     ((cf[0]'(by clear * - hM3 hcfl; omega)).dF + Dm < it.dF → _m it ≤ Dm))
   (hcf_O_deg : ∀ it ∈ cf, 0 < _m it → (3 ≤ it.deg ∧ it.deg ≤ 4) ∨ (it.deg = 5 ∧ _m it = 2 ∧ 2 * it.u1 ≤ _n cf))
   (hcf_d2_inv : ∀ z ∈ cf, z.deg = 2 → z.dF ≤ (cf[0]'(by clear * - hM3 hcfl; omega)).dF + Dm ∨
     (_m z = 0 ∧ 2 * z.dF + Dm ≤ _a cf + 1))
   (hC0_lb : Dm - 3 ≤ (bf[0]'(by clear * - hM3 hbfl; omega)).dF + (cf[0]'(by clear * - hM3 hcfl; omega)).dF)
   (hC0_c4 : (cf[0]'(by clear * - hM3 hcfl; omega)).deg = 4 → Dm - 2 ≤ (cf[0]'(by clear * - hM3 hcfl; omega)).dF)
   (hDm_u1 : Dm ≤ 3 + (bf[0]'(by clear * - hM3 hbfl; omega)).dF + (cf[0]'(by clear * - hM3 hcfl; omega)).u1)
   (hDm_c4_d00 : (cf[0]'(by clear * - hM3 hcfl; omega)).deg = 4 →
     sr ≤ _v bf cf ∨ Dm - 2 ≤ (bf[0]'(by clear * - hM3 hbfl; omega)).dF + (cf[0]'(by clear * - hM3 hcfl; omega)).u1)
   (hCap0_pair : 2 * (Dm - 1) ≤ b₁ + c₁ + _a bf + _n cf ∧
     ∀ it_b ∈ bf, ∀ it_c ∈ cf, Dm + (it_b.dF + it_c.u1) ≤ b₁ + c₁ + _a bf + _n cf)
   (hDm_O_ex : ∃ y ∈ cf, Dm ≤ _m y)
   (hDc_ge : _n cf + Dm ≤ _a cf)
   (hs1 : (bf.map _b.deg).sum = (2 * M + 1) + sr + c₁)
   (hs2 : (bf.map _b.deg).sum + b₁ = (cf.map _b.deg).sum + c₁)
   (hsum_f : p + q + t = (2 * M + 1) + _a bf + _a cf + b₁ + c₁)
   (hsrc : sr + 3 ≤ M + c₁) (hsrb : sr + 3 ≤ M + b₁)
   (hub_b : 3 + sr + _a bf ≤ M + b₁)
   (hsr : sr ≤ _x bf cf)
   (hd : d = p + q + t + sr + _g bf + _g cf) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x = t ::ₘ p ::ₘ q ::ₘ
       Multiset.replicate (sr + _g bf + _g cf) 1 ∧
     fullCycleType y = _r bf + _d bf + _d cf +
       Multiset.replicate b₁ 1 ∧
     fullCycleType z = _s cf + _e bf + _e cf +
       Multiset.replicate c₁ 1 ∧
     x * y * z = 1 ∧ Transitive x y z := by
 by_cases hlow : M + 1 ≤ t ∧ M ≤ p + q - 2
 swap
 · exact _a0 hM3 hp2 hpq hq3 hqt hlow hb1 hc1 bf cf hbfl hcfl hbflex hcflex
     hbf_all (by clear * - hbf0; omega) hcf_all (by clear * - hcf0; omega)
     (fun _ ⟨h3, _⟩ => by clear * - h3 hbf0; omega) hs1 hs2 hsum_f hsrc hsrb (Or.inl hsr) hd
 rcases hlow with ⟨hMt1, hMpq⟩
 have hCap0 := hCap0_pair.1
 have hbpw := _z hbflex
 have hcpw := _z hcflex
 have hb2 : ∀ it ∈ bf, 2 ≤ it.deg := fun it hit => (hbf_all it hit).1
 have hc2 : ∀ it ∈ cf, 2 ≤ it.deg := fun it hit => (hcf_all it hit).1
 have hb_dom : ∀ it ∈ bf, it.deg ≤ (bf[0]'(by clear * - hM3 hbfl; omega)).deg := fun it hit => by
   rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
   cases i with | zero => exact le_rfl | succ j => exact _l hbpw (i := 0) (j := j + 1) (by omega) hi
 have hc_dom : ∀ it ∈ cf, it.deg ≤ (cf[0]'(by clear * - hM3 hcfl; omega)).deg := fun it hit => by
   rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
   cases i with | zero => exact le_rfl | succ j => exact _l hcpw (i := 0) (j := j + 1) (by omega) hi
 have hbf_d2 : ∀ z ∈ bf, z.deg = 2 → z.dF = 0 ∨ ∃ w ∈ bf.erase z, z.dF ≤ w.dF + 1 := fun z hz h2 => by
   exfalso; have := hbf_ge3 z hz; clear * - this h2; omega
 have hna3 : ¬ ((∀ it ∈ bf, it.deg = 3) ∧ (∀ it ∈ cf, it.deg = 3) ∧ sr = M - 2 ∧ b₁ = 1 ∧ c₁ = 1) := by
   rintro ⟨h1, _⟩; have := h1 _ (List.getElem_mem (l := bf) (n := 0) (by clear * - hM3 hbfl; omega)); clear * - this hbf0; omega
 have hCap_df : 3 * Dm - 2 ≤ b₁ + c₁ + _a bf + _a cf := by clear * - hCap0 hDc_ge hDm3; omega
 have hDm_ex : Dm ≤ _a cf := by clear * - hDc_ge; omega
 have h3pq : 3 * ((t - p) + q) ≥ p + q + t := by clear * - hpq hqt; omega
 have hsum_dF2 : ∀ (L : List _b) (hL : L.length = M) (i j : ℕ) (hi : i < M) (hj : j < M), i ≠ j →
     (L[i]'(by clear * - hi hL; omega)).dF + (L[j]'(by clear * - hj hL; omega)).dF ≤ _a L := fun L hL i j hi hj hij => by
   have h1 : (L.map _b.dF).sum = ∑ k : Fin M, (L[k.val]'(by clear * - k hL; omega)).dF := by
     rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by clear * - hL; simp [hL]); intro k hk _; simp
   dsimp only [_a]; rw [h1]
   have hle := Finset.sum_le_sum_of_subset (f := fun k : Fin M => (L[k.val]'(by clear * - k hL; omega)).dF)
     (Finset.subset_univ ({⟨i, hi⟩, ⟨j, hj⟩} : Finset (Fin M)))
   rw [Finset.sum_pair (fun h => hij (congrArg Fin.val h))] at hle; exact hle
 by_cases hmax_big : ∃ u_hi : Fin (M - 1), 3 ≤ (cf[u_hi.val + 1]'(by clear * - u_hi hcfl; omega)).deg ∧
     (cf[0]'(by clear * - hM3 hcfl; omega)).dF + Dm < (cf[u_hi.val + 1]'(by clear * - u_hi hcfl; omega)).dF
 · exact _at hM3 hp2 hpq hq3 hqt hMt1 hMpq hb1 hc1 hDm3 bf cf hbfl hcfl
     hbflex hcflex hbf_all hcf_all hbf0 hbf_ge3 hcf0 hcf_le6 hbf_op1 hcf_ops hbf_dom_dF hcf_O_le
     hcf_d2_inv hC0_lb hCap0_pair hDc_ge hs1 hs2 hsum_f hsrc hsrb hub_b hsr hmax_big hd
 · push Not at hmax_big
   let caps : List ℕ := List.ofFn (fun u : Fin (M - 1) =>
     min ((bf[u.val + 1]'(by clear * - u hbfl; omega)).deg - 2) ((cf[u.val + 1]'(by clear * - u hcfl; omega)).deg - 2))
   have hcaps_len : caps.length = M - 1 := by simp [caps]
   have hcaps_sum : caps.sum = _v bf cf := by
     dsimp only [caps, _v]; congr 1
     apply List.ext_getElem (by clear * - hbfl hcfl; simp [hbfl, hcfl]); intro i hi _; simp
   let di : List ℕ := _a4 caps sr
   have hdil : di.length = M - 1 := by rw [_b9, hcaps_len]
   rcases _bk caps sr with ⟨hdi_sum, hdi_le, hdi_full⟩
   rw [hcaps_sum] at hdi_sum hdi_full
   change di.sum = min (_v bf cf) sr at hdi_sum
   let d00 : ℕ := sr - _v bf cf
   let ds : ℕ := 0
   let de : ℕ := 0
   let js : Fin (M - 1) := ⟨0, by clear * - hM3; omega⟩
   let je : Fin (M - 1) := js
   let eb0 : ℕ := (bf[0]'(by clear * - hM3 hbfl; omega)).deg - 3 - d00
   let ec0 : ℕ := (cf[0]'(by clear * - hM3 hcfl; omega)).deg - 3 - d00
   let ebi : List ℕ := List.ofFn (fun u : Fin (M - 1) =>
     (bf[u.val + 1]'(by clear * - u hbfl; omega)).deg - 2 - di[u.val]'(by clear * - u hdil; omega))
   let eci : List ℕ := List.ofFn (fun u : Fin (M - 1) =>
     (cf[u.val + 1]'(by clear * - u hcfl; omega)).deg - 2 - di[u.val]'(by clear * - u hdil; omega))
   have hebl : ebi.length = M - 1 := by simp [ebi]
   have hecl : eci.length = M - 1 := by simp [eci]
   have hds0 : ds = 0 := rfl
   have hde0 : de = 0 := rfl
   have hd00_eq : d00 = sr - _v bf cf := rfl
   have hd00_cap : d00 ≤ min ((bf[0]'(by clear * - hM3 hbfl; omega)).deg - 3) ((cf[0]'(by clear * - hM3 hcfl; omega)).deg - 3) := by
     dsimp only [_x] at hsr
     rw [_Y bf (by clear * - hM3; omega) hbfl, _Y cf (by clear * - hM3; omega) hcfl] at hsr
     dsimp only [d00]; clear * - hsr; omega
   have hdt : d00 + ds + de + di.sum = sr := by dsimp only [d00, ds, de]; clear * - hdi_sum; omega
   have hb0e : 3 + d00 + ds + eb0 = (bf[0]'(by clear * - hM3 hbfl; omega)).deg := by
     dsimp only [ds, eb0]; clear * - hd00_cap hbf0; omega
   have hc0e : 3 + d00 + de + ec0 = (cf[0]'(by clear * - hM3 hcfl; omega)).deg := by
     dsimp only [de, ec0]; clear * - hd00_cap hcf0; omega
   have hdi_le_i : ∀ i (hi : i < M - 1), di[i]'(by clear * - hi hdil; omega) ≤
       min ((bf[i + 1]'(by clear * - hi hbfl; omega)).deg - 2) ((cf[i + 1]'(by clear * - hi hcfl; omega)).deg - 2) := fun i hi => by
     have h := hdi_le i (by clear * - hi hcaps_len; omega)
     simp only [caps, List.getElem_ofFn] at h; exact h
   have hpt_clean : ∀ i (hi : i < M - 1),
       2 + di[i]'(by clear * - hi hdil; omega) + ebi[i]'(by clear * - hi hebl; omega) = (bf[i + 1]'(by clear * - hi hbfl; omega)).deg ∧
       2 + di[i]'(by clear * - hi hdil; omega) + eci[i]'(by clear * - hi hecl; omega) = (cf[i + 1]'(by clear * - hi hcfl; omega)).deg := fun i hi => by
     have hle := hdi_le_i i hi
     have hb_i := hb2 _ (List.getElem_mem (l := bf) (n := i + 1) (by clear * - hi hbfl; omega))
     have hc_i := hc2 _ (List.getElem_mem (l := cf) (n := i + 1) (by clear * - hi hcfl; omega))
     simp only [ebi, eci, List.getElem_ofFn]; clear * - hle hb_i hc_i; omega
   have hpt : ∀ i (hi : i < M - 1),
       2 + di[i]'(by clear * - hi hdil; omega) + (if i = je.val then de else 0) + ebi[i]'(by clear * - hi hebl; omega) =
         (bf[i + 1]'(by clear * - hi hbfl; omega)).deg ∧
       2 + di[i]'(by clear * - hi hdil; omega) + (if i = js.val then ds else 0) + eci[i]'(by clear * - hi hecl; omega) =
         (cf[i + 1]'(by clear * - hi hcfl; omega)).deg := fun i hi => by
     have h := hpt_clean i hi; dsimp only [ds, de]; simp only [ite_self, add_zero]; exact h
   have hlist_split : ∀ (L : List _b) (hL : L.length = M),
       (L.map _b.deg).sum = (L[0]'(by clear * - hM3 hL; omega)).deg +
         ∑ u : Fin (M - 1), (L[u.val + 1]'(by clear * - u hL; omega)).deg := fun L hL => by
     have heq : L = (L[0]'(by clear * - hM3 hL; omega)) :: List.ofFn (fun u : Fin (M - 1) => L[u.val + 1]'(by clear * - u hL; omega)) := by
       apply List.ext_getElem (by clear * - hL hM3; simp [hL]; omega)
       intro i hi _; cases i with | zero => simp | succ j => simp
     conv_lhs => rw [heq]
     simp only [List.map_cons, List.sum_cons, List.map_ofFn, Function.comp, List.sum_ofFn]
   have hdi_ofFn : di.sum = ∑ u : Fin (M - 1), di[u.val]'(by clear * - u hdil; omega) := by
     rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by clear * - hdil; simp [hdil]); intro i hi _; simp
   have hebt : eb0 + ebi.sum = c₁ := by
     have hsp := hlist_split bf hbfl
     have htail : 2 * (M - 1) + di.sum + ebi.sum = ∑ u : Fin (M - 1), (bf[u.val + 1]'(by clear * - u hbfl; omega)).deg := by
       have h2m : 2 * (M - 1) = ∑ _u : Fin (M - 1), 2 := by simp [mul_comm]
       have hebi_s : ebi.sum = ∑ u : Fin (M - 1), ebi[u.val]'(by clear * - u hebl; omega) := by
         rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by clear * - hebl; simp [hebl]); intro i hi _; simp
       rw [h2m, hdi_ofFn, hebi_s, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
       exact Finset.sum_congr rfl (fun u _ => (hpt_clean u.val u.isLt).1)
     clear * - hsp htail hb0e hdt hds0 hde0 hs1 hM3; omega
   have hect : ec0 + eci.sum = b₁ := by
     have hsp := hlist_split cf hcfl
     have htail : 2 * (M - 1) + di.sum + eci.sum = ∑ u : Fin (M - 1), (cf[u.val + 1]'(by clear * - u hcfl; omega)).deg := by
       have h2m : 2 * (M - 1) = ∑ _u : Fin (M - 1), 2 := by simp [mul_comm]
       have heci_s : eci.sum = ∑ u : Fin (M - 1), eci[u.val]'(by clear * - u hecl; omega) := by
         rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by clear * - hecl; simp [hecl]); intro i hi _; simp
       rw [h2m, hdi_ofFn, heci_s, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
       exact Finset.sum_congr rfl (fun u _ => (hpt_clean u.val u.isLt).2)
     clear * - hsp htail hc0e hdt hds0 hde0 hs1 hs2 hM3; omega
   have hne : 0 < ds → 0 < de → js ≠ je := fun h _ => by clear * - h hds0; omega
   have hxor : 0 < d00 + ds + de → ∀ i (hi : i < M - 1),
       ebi[i]'(by clear * - hi hebl; omega) = 0 ∨ eci[i]'(by clear * - hi hecl; omega) = 0 := fun hpos i hi => by
     have hfull : di = caps := hdi_full (by dsimp only [d00, ds, de] at hpos; clear * - hpos; omega)
     have hdi_eq : di[i]'(by clear * - hi hdil; omega) =
         min ((bf[i + 1]'(by clear * - hi hbfl; omega)).deg - 2) ((cf[i + 1]'(by clear * - hi hcfl; omega)).deg - 2) := by
       simp only [hfull, caps, List.getElem_ofFn]
     have hp := hpt_clean i hi; clear * - hdi_eq hp; omega
   have hW_le2 : ∀ i (hi : i < M - 1),
       ebi[i]'(by clear * - hi hebl; omega) + eci[i]'(by clear * - hi hecl; omega) ≤ eb0 + ec0 + 2 := fun i hi => by
     have hp := hpt_clean i hi
     have hbd := hb_dom _ (List.getElem_mem (l := bf) (n := i + 1) (by clear * - hi hbfl; omega))
     have hcd := hc_dom _ (List.getElem_mem (l := cf) (n := i + 1) (by clear * - hi hcfl; omega))
     have hbg := hbf_ge3 _ (List.getElem_mem (l := bf) (n := i + 1) (by clear * - hi hbfl; omega))
     by_cases hd0 : d00 = 0
     · clear * - hp hbd hcd hb0e hc0e hd0 hds0 hde0; omega
     · rcases hxor (by clear * - hd0; omega) i hi with hz | hz
       · clear * - hp hz hcd hbg hb0e hc0e hbf0 hds0 hde0; omega
       · clear * - hp hz hbd hbf0 hds0 hde0; omega
   have heb0_eq : eb0 = (bf[0]'(by clear * - hM3 hbfl; omega)).deg - 3 - (sr - _v bf cf) := rfl
   have hec0_eq : ec0 = (cf[0]'(by clear * - hM3 hcfl; omega)).deg - 3 - (sr - _v bf cf) := rfl
   have hDm_hub_e0 : Dm - 2 ≤ (bf[0]'(by clear * - hM3 hbfl; omega)).dF + (cf[0]'(by clear * - hM3 hcfl; omega)).u1 ∨
       (Dm - 2 ≤ (eb0 + ec0) + (bf[0]'(by clear * - hM3 hbfl; omega)).dF + (cf[0]'(by clear * - hM3 hcfl; omega)).u1 ∧
         (Dm - 1 ≤ (eb0 + ec0) + (bf[0]'(by clear * - hM3 hbfl; omega)).dF + (cf[0]'(by clear * - hM3 hcfl; omega)).u1 ∨
           ∃ u1 u2 : Fin (M - 1), u1 ≠ u2 ∧
             1 ≤ (ebi[u1.val]'(by clear * - u1 hebl; omega) + eci[u1.val]'(by clear * - u1 hecl; omega)) +
               (bf[u1.val + 1]'(by clear * - u1 hbfl; omega)).dF + (cf[u1.val + 1]'(by clear * - u1 hcfl; omega)).u1 ∧
             1 ≤ (ebi[u2.val]'(by clear * - u2 hebl; omega) + eci[u2.val]'(by clear * - u2 hecl; omega)) +
               (bf[u2.val + 1]'(by clear * - u2 hbfl; omega)).dF + (cf[u2.val + 1]'(by clear * - u2 hcfl; omega)).u1)) := by
     by_cases hge2 : 2 ≤ eb0 + ec0
     · exact Or.inr ⟨by clear * - hge2 hDm_u1 hDm3; omega, Or.inl (by clear * - hge2 hDm_u1 hDm3; omega)⟩
     · by_cases heq0 : eb0 + ec0 = 0
       · have hd00_1 : d00 = 1 := by clear * - hb0e hbf0 heq0 hds0; omega
         have hc0_4 : (cf[0]'(by clear * - hM3 hcfl; omega)).deg = 4 := by clear * - hc0e hcf0 hd00_1 heq0 hde0; omega
         rcases hDm_c4_d00 hc0_4 with hle | hok
         · exfalso; clear * - hd00_1 hd00_eq hle; omega
         · exact Or.inl hok
       · have heq1 : eb0 + ec0 = 1 := by clear * - hge2 heq0; omega
         have hd00_1 : d00 = 1 := by clear * - hb0e hc0e hbf0 hcf0 heq1 hds0 hde0; omega
         have heb0_0 : eb0 = 0 := by clear * - hb0e hbf0 hd00_1 hds0; omega
         have hec0_1 : ec0 = 1 := by clear * - heq1 heb0_0; omega
         right; refine ⟨by clear * - heq1 hDm_u1 hDm3; omega, Or.inr ?_⟩
         by_contra hno2; push Not at hno2
         have hex_eb : ∃ u0 : Fin (M - 1), 1 ≤ ebi[u0.val]'(by clear * - u0 hebl; omega) := by
           by_contra hz; push Not at hz
           have hs0 : ebi.sum = 0 := List.sum_eq_zero (fun x hx => by
             rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
             have := hz ⟨i, by clear * - hi hebl; omega⟩; dsimp only at this; clear * - this; omega)
           clear * - hs0 hebt heb0_0 hc1; omega
         rcases hex_eb with ⟨u0, hu0_eb⟩
         have hec_u0 : eci[u0.val]'(by clear * - u0 hecl; omega) = 0 := by
           rcases hxor (by clear * - hd00_1; omega) u0.val u0.isLt with hz | hz
           · exfalso; clear * - hz hu0_eb; omega
           · exact hz
         have hall_ne : ∀ v : Fin (M - 1), v ≠ u0 →
             ebi[v.val]'(by clear * - v hebl; omega) = 0 ∧ eci[v.val]'(by clear * - v hecl; omega) = 0 := fun v hv => by
           have := hno2 u0 v hv.symm (by clear * - hu0_eb; omega); clear * - this; omega
         have heci_sum0 : eci.sum = 0 := by
           apply List.sum_eq_zero; intro x hx; rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
           by_cases hiu : i = u0.val; · subst hiu; exact hec_u0
           · exact (hall_ne ⟨i, by clear * - hi hecl; omega⟩ (fun h => hiu (congrArg Fin.val h))).2
         have hb1_1 : b₁ = 1 := by clear * - hect hec0_1 heci_sum0; omega
         have hdi_sum : M - 2 ≤ di.sum := by
           have hof : di = List.ofFn (fun k : Fin (M - 1) => di[k.val]'(by clear * - k hdil; omega)) := by
             apply List.ext_getElem (by clear * - hdil; simp [hdil]); intro i hi _; simp
           rw [hof, List.sum_ofFn, ← Finset.add_sum_erase _ _ (Finset.mem_univ u0)]
           have hle : M - 2 ≤ ∑ k ∈ Finset.univ.erase u0, di[k.val]'(by clear * - k hdil; omega) := by
             calc M - 2 = ∑ _ ∈ Finset.univ.erase u0, 1 := by simp [Finset.card_erase_of_mem (Finset.mem_univ u0)]; clear * - hM3; omega
               _ ≤ _ := Finset.sum_le_sum (fun k hk => by
                 have hptk := hpt_clean k.val k.isLt
                 have hbk3 := hbf_ge3 _ (List.getElem_mem (l := bf) (n := k.val + 1) (by clear * - k hbfl; omega))
                 have hzk := (hall_ne k (Finset.ne_of_mem_erase hk)).1
                 clear * - hptk hbk3 hzk; omega)
           clear * - hle; omega
         clear * - hdt hd00_1 hdi_sum hsrb hb1_1 hM3; omega
   have hO_dom_all : ∀ u : Fin (M - 1),
       (cf[u.val + 1]'(by clear * - u hcfl; omega)).dF ≤ (cf[0]'(by clear * - hM3 hcfl; omega)).dF + Dm ∨
       ((cf[u.val + 1]'(by clear * - u hcfl; omega)).deg = 2 ∧
         _m (cf[u.val + 1]'(by clear * - u hcfl; omega)) = 0 ∧
         2 * (cf[u.val + 1]'(by clear * - u hcfl; omega)).dF + Dm ≤ _a cf + 1) := fun u => by
     by_cases h3 : 3 ≤ (cf[u.val + 1]'(by clear * - u hcfl; omega)).deg
     · exact Or.inl (hmax_big u h3)
     · have hd2 : (cf[u.val + 1]'(by clear * - u hcfl; omega)).deg = 2 := by
         have := hc2 _ (List.getElem_mem (l := cf) (n := u.val + 1) (by clear * - u hcfl; omega)); clear * - this h3; omega
       rcases hcf_d2_inv _ (List.getElem_mem (l := cf) (n := u.val + 1) (by clear * - u hcfl; omega)) hd2 with htop | ⟨hO0, h2⟩
       · exact Or.inl htop
       · exact Or.inr ⟨hd2, hO0, h2⟩
   have hcost_all : ∀ u : Fin (M - 1), 1 + ((bf[u.val + 1]'(by clear * - u hbfl; omega)).dF +
       (cf[u.val + 1]'(by clear * - u hcfl; omega)).dF) +
       (ebi[u.val]'(by clear * - u hebl; omega) + eci[u.val]'(by clear * - u hecl; omega)) ≤ (t - M) + q - 1 := fun u => by
     have hB0u := hsum_dF2 bf hbfl 0 (u.val + 1) (by clear * - hM3; omega) (by clear * - u; omega) (by clear * -; omega)
     have hBu_le : 2 * (bf[u.val + 1]'(by clear * - u hbfl; omega)).dF ≤ _a bf := by
       have h1 := hbf_dom_dF _ (List.getElem_mem (l := bf) (n := u.val + 1) (by clear * - u hbfl; omega))
       clear * - h1 hB0u; omega
     have hC0u := hsum_dF2 cf hcfl 0 (u.val + 1) (by clear * - hM3; omega) (by clear * - u; omega) (by clear * -; omega)
     have hptu := hpt_clean u.val u.isLt
     have hbu_le4 := hb_dom _ (List.getElem_mem (l := bf) (n := u.val + 1) (by clear * - u hbfl; omega))
     have hbu_ge3 := hbf_ge3 _ (List.getElem_mem (l := bf) (n := u.val + 1) (by clear * - u hbfl; omega))
     have hebu_le := List.le_sum_of_mem (List.getElem_mem (l := ebi) (n := u.val) (by clear * - u hebl; omega))
     have hecu_le := List.le_sum_of_mem (List.getElem_mem (l := eci) (n := u.val) (by clear * - u hecl; omega))
     have hWu_le2 : 2 * (ebi[u.val]'(by clear * - u hebl; omega) + eci[u.val]'(by clear * - u hecl; omega)) ≤ b₁ + c₁ + 2 := by
       have h3 := hW_le2 u.val u.isLt; clear * - hebu_le hecu_le h3 hebt hect; omega
     have hebu_2 : ebi[u.val]'(by clear * - u hebl; omega) ≤ 2 := by clear * - hptu hbu_le4 hbf0; omega
     by_cases hcu2 : (cf[u.val + 1]'(by clear * - u hcfl; omega)).deg = 2
     · have hecu0 : eci[u.val]'(by clear * - u hecl; omega) = 0 := by clear * - hptu hcu2; omega
       have hO0_u : _m (cf[u.val + 1]'(by clear * - u hcfl; omega)) = 0 := by
         by_contra hneO
         rcases hcf_O_deg _ (List.getElem_mem (l := cf) (n := u.val + 1) (by clear * - u hcfl; omega)) (by clear * - hneO; omega) with ⟨h3, _⟩ | ⟨h5, _⟩
         · clear * - h3 hcu2; omega
         · clear * - h5 hcu2; omega
       have hCu_u1 : (cf[u.val + 1]'(by clear * - u hcfl; omega)).dF ≤ _n cf := by
         have hsp := _c (cf[u.val + 1]'(by clear * - u hcfl; omega)) (fun op hop => (hcf_ops _ (List.getElem_mem _) op hop).1)
         have hu1_le := List.le_sum_of_mem (List.mem_map_of_mem (f := _D) (List.getElem_mem (l := cf) (n := u.val + 1) (by clear * - u hcfl; omega)))
         dsimp only [_n]; dsimp only [_b.u1] at hsp; clear * - hsp hO0_u hu1_le; omega
       rcases hcf_d2_inv _ (List.getElem_mem (l := cf) (n := u.val + 1) (by clear * - u hcfl; omega)) hcu2 with htop | ⟨_, h2Cu⟩
       · by_cases h2le : 2 * (cf[u.val + 1]'(by clear * - u hcfl; omega)).dF + Dm ≤ _a cf + 1
         · clear * - hM3 hp2 hpq hq3 hqt hMt1 hb1 hc1 hDm3 hsum_f h3pq hCap0 hDc_ge hCap_df hBu_le h2le hWu_le2 hebu_le hecu0 hebt hebu_2; omega
         · have h2le2 : 2 * (cf[u.val + 1]'(by clear * - u hcfl; omega)).dF ≤ _a cf + Dm := by clear * - htop hC0u; omega
           clear * - hM3 hp2 hpq hq3 hqt hMt1 hMpq hb1 hc1 hDm3 hsum_f h3pq hCap0 hDc_ge hCap_df hBu_le hCu_u1 h2le2 hWu_le2 hebu_le hecu0 hebt hebu_2; omega
       · clear * - hM3 hp2 hpq hq3 hqt hMt1 hb1 hc1 hDm3 hsum_f h3pq hCap0 hDc_ge hCap_df hBu_le h2Cu hWu_le2 hebu_le hecu0 hebt hebu_2; omega
     · have hcu3 : 3 ≤ (cf[u.val + 1]'(by clear * - u hcfl; omega)).deg := by
         have := hc2 _ (List.getElem_mem (l := cf) (n := u.val + 1) (by clear * - u hcfl; omega)); clear * - this hcu2; omega
       have hCu_le : (cf[u.val + 1]'(by clear * - u hcfl; omega)).dF ≤ (cf[0]'(by clear * - hM3 hcfl; omega)).dF + Dm :=
         hmax_big u hcu3
       by_cases hO_u : 0 < _m (cf[u.val + 1]'(by clear * - u hcfl; omega))
       · rcases hcf_O_deg _ (List.getElem_mem (l := cf) (n := u.val + 1) (by clear * - u hcfl; omega)) hO_u with ⟨_, hcu_le4⟩ | ⟨hcu5, hOu2, h2u1_u⟩
         · have hecu_2 : eci[u.val]'(by clear * - u hecl; omega) ≤ 2 := by clear * - hptu hcu_le4; omega
           by_cases hd00_p : 0 < d00
           · have hW1 : ebi[u.val]'(by clear * - u hebl; omega) + eci[u.val]'(by clear * - u hecl; omega) ≤ 1 := by
               rcases hxor (by clear * - hd00_p; omega) u.val u.isLt with hz | hz
               · clear * - hptu hz hbu_ge3 hbu_le4 hbf0 hcu3 hcu_le4; omega
               · clear * - hptu hz hbu_ge3 hbu_le4 hbf0 hcu3 hcu_le4; omega
             clear * - hM3 hp2 hpq hq3 hqt hMt1 hb1 hc1 hDm3 hsum_f h3pq hCap0 hDc_ge hCap_df hB0u hBu_le hC0u hCu_le hC0_lb hW1; omega
           · have hd00_0 : d00 = 0 := by clear * - hd00_p; omega
             have heb0_1 : 1 ≤ eb0 := by clear * - hb0e hbf0 hd00_0 hds0; omega
             have hebu_c1 : ebi[u.val]'(by clear * - u hebl; omega) + 1 ≤ c₁ := by clear * - hebu_le heb0_1 hebt; omega
             by_cases hc0_ge5 : 5 ≤ (cf[0]'(by clear * - hM3 hcfl; omega)).deg
             · have hec0_2 : 2 ≤ ec0 := by clear * - hc0e hc0_ge5 hd00_0 hde0; omega
               have hecu_b1 : eci[u.val]'(by clear * - u hecl; omega) + 2 ≤ b₁ := by clear * - hecu_le hec0_2 hect; omega
               clear * - hM3 hp2 hpq hq3 hqt hMt1 hb1 hc1 hDm3 hsum_f h3pq hCap0 hDc_ge hCap_df hB0u hBu_le hC0u hCu_le hC0_lb
                 hWu_le2 hebu_2 hecu_2 hebu_c1 hecu_b1; omega
             · have hc0_4 : (cf[0]'(by clear * - hM3 hcfl; omega)).deg = 4 := by clear * - hcf0 hc0_ge5; omega
               have hC0_Dm : Dm - 2 ≤ (cf[0]'(by clear * - hM3 hcfl; omega)).dF := hC0_c4 hc0_4
               have hec0_1 : 1 ≤ ec0 := by clear * - hc0e hc0_4 hd00_0 hde0; omega
               have hecu_b1 : eci[u.val]'(by clear * - u hecl; omega) + 1 ≤ b₁ := by clear * - hecu_le hec0_1 hect; omega
               by_cases hcu4 : (cf[u.val + 1]'(by clear * - u hcfl; omega)).deg = 4
               · have hCu_le0 : (cf[u.val + 1]'(by clear * - u hcfl; omega)).dF ≤ (cf[0]'(by clear * - hM3 hcfl; omega)).dF := by
                   have hrel := List.pairwise_iff_getElem.mp hcflex 0 (u.val + 1) (by clear * - hM3 hcfl; omega) (by clear * - u hcfl; omega) (by clear * -; omega)
                   dsimp only [_o] at hrel; clear * - hrel hc0_4 hcu4; omega
                 clear * - hM3 hp2 hpq hq3 hqt hMt1 hb1 hc1 hDm3 hsum_f h3pq hCap0 hDc_ge hCap_df hBu_le hC0u hCu_le0 hC0_Dm
                   hWu_le2 hebu_2 hecu_2 hebu_c1 hecu_b1; omega
               · have hecu_1 : eci[u.val]'(by clear * - u hecl; omega) ≤ 1 := by clear * - hptu hcu_le4 hcu4; omega
                 clear * - hM3 hp2 hpq hq3 hqt hMt1 hb1 hc1 hDm3 hsum_f h3pq hCap0 hDc_ge hCap_df hBu_le hC0u hCu_le hC0_Dm
                   hWu_le2 hebu_2 hecu_1 hebu_c1 hecu_b1; omega
         · have hc0_ge5 : 5 ≤ (cf[0]'(by clear * - hM3 hcfl; omega)).deg := by
             have := hc_dom _ (List.getElem_mem (l := cf) (n := u.val + 1) (by clear * - u hcfl; omega)); clear * - this hcu5; omega
           have he0_ge1 : 1 ≤ eb0 + ec0 := by clear * - hb0e hc0e hbf0 hc0_ge5 hds0 hde0; omega
           have h2Cu : 2 * (cf[u.val + 1]'(by clear * - u hcfl; omega)).dF ≤ _a cf := by
             rcases hDm_O_ex with ⟨ydm, hydm_in, hydm_O⟩
             rcases List.getElem_of_mem hydm_in with ⟨kdm, hkdm, rfl⟩
             have hne_dm : kdm ≠ u.val + 1 := fun he => by subst he; clear * - hydm_O hOu2 hDm3; omega
             have hsp_all : _a cf = _n cf + (cf.map _m).sum := by
               have h1 : ∀ L : List _b, (∀ it ∈ L, ∀ op ∈ it.ops, 1 ≤ _j op) →
                   _a L = _n L + (L.map _m).sum := fun L => by
                 induction L with
                 | nil => intro _; simp [_a, _n]
                 | cons a tl ihL =>
                   intro h1op; have hspa := _c a (h1op a (by simp))
                   dsimp only [_b.u1] at hspa
                   have ihr := ihL (fun x hx => h1op x (List.mem_cons_of_mem a hx))
                   dsimp only [_a, _n] at ihr ⊢; simp only [List.map_cons, List.sum_cons]; clear * - hspa ihr; omega
               exact h1 cf (fun it hit op hop => (hcf_ops it hit op hop).1)
             have h2O : _m (cf[kdm]'hkdm) + _m (cf[u.val + 1]'(by clear * - u hcfl; omega)) ≤ (cf.map _m).sum := by
               have h1 : (cf.map _m).sum = ∑ k : Fin M, _m (cf[k.val]'(by clear * - k hcfl; omega)) := by
                 rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by clear * - hcfl; simp [hcfl]); intro k hk _; simp
               rw [h1]
               have hle := Finset.sum_le_sum_of_subset (f := fun k : Fin M => _m (cf[k.val]'(by clear * - k hcfl; omega)))
                 (Finset.subset_univ ({⟨kdm, by clear * - hkdm hcfl; omega⟩, ⟨u.val + 1, by clear * - u; omega⟩} : Finset (Fin M)))
               rw [Finset.sum_pair (fun h => hne_dm (congrArg Fin.val h))] at hle; exact hle
             have hsp_u := _c (cf[u.val + 1]'(by clear * - u hcfl; omega)) (fun op hop => (hcf_ops _ (List.getElem_mem _) op hop).1)
             clear * - hsp_all h2O hydm_O hOu2 h2u1_u hsp_u hDm3; omega
           clear * - hM3 hp2 hpq hq3 hqt hMt1 hb1 hc1 hDm3 hsum_f h3pq hCap0 hDc_ge hCap_df hBu_le h2Cu hWu_le2 hebu_le hecu_le hebt hect he0_ge1; omega
       · have hO0_u : _m (cf[u.val + 1]'(by clear * - u hcfl; omega)) = 0 := by clear * - hO_u; omega
         have hCu_eq : (cf[u.val + 1]'(by clear * - u hcfl; omega)).dF = (cf[u.val + 1]'(by clear * - u hcfl; omega)).u1 := by
           have := _c (cf[u.val + 1]'(by clear * - u hcfl; omega)) (fun op hop => (hcf_ops _ (List.getElem_mem _) op hop).1); clear * - this hO0_u; omega
         have hCu_u1 : (cf[u.val + 1]'(by clear * - u hcfl; omega)).dF ≤ _n cf := by
           have hu1_le := List.le_sum_of_mem (List.mem_map_of_mem (f := _D) (List.getElem_mem (l := cf) (n := u.val + 1) (by clear * - u hcfl; omega)))
           dsimp only [_n]; dsimp only [_b.u1] at hCu_eq; clear * - hCu_eq hu1_le; omega
         have h2Cu2 : 2 * (cf[u.val + 1]'(by clear * - u hcfl; omega)).dF ≤ _a cf + Dm := by
           clear * - hC0u hCu_le; omega
         by_cases he0z : eb0 + ec0 = 0
         · have hd00_1 : d00 = 1 := by clear * - hb0e hbf0 he0z hds0; omega
           have hc0_4 : (cf[0]'(by clear * - hM3 hcfl; omega)).deg = 4 := by clear * - hc0e hcf0 hd00_1 he0z hde0; omega
           have hcu_le4 : (cf[u.val + 1]'(by clear * - u hcfl; omega)).deg ≤ 4 := by
             have := hc_dom _ (List.getElem_mem (l := cf) (n := u.val + 1) (by clear * - u hcfl; omega)); clear * - this hc0_4; omega
           have hW_le1 : ebi[u.val]'(by clear * - u hebl; omega) + eci[u.val]'(by clear * - u hecl; omega) ≤ 1 := by
             rcases hxor (by clear * - hd00_1; omega) u.val u.isLt with hz | hz
             · clear * - hptu hz hbu_ge3 hbu_le4 hbf0 hcu3 hcu_le4; omega
             · clear * - hptu hz hbu_ge3 hbu_le4 hbf0 hcu3 hcu_le4; omega
           clear * - hM3 hp2 hpq hq3 hqt hMt1 hMpq hb1 hc1 hDm3 hsum_f h3pq hCap0 hDc_ge hCap_df hBu_le hCu_u1 h2Cu2 hW_le1; omega
         · have he0_ge1 : 1 ≤ eb0 + ec0 := by clear * - he0z; omega
           clear * - hM3 hp2 hpq hq3 hqt hMt1 hMpq hb1 hc1 hDm3 hsum_f h3pq hCap0 hDc_ge hCap_df hBu_le hCu_u1 h2Cu2 hWu_le2 hebu_le hecu_le hebt hect he0_ge1; omega
   exact _a5 hM3 hp2 hpq hq3 hqt hMt1 hMpq hb1 hc1 hDm3 bf cf hbfl hcfl
     hbf_all hcf_all hbf_op1 hcf_ops hbf_d2
     (by have h1 := hCap0_pair.1
         have h2 := hCap0_pair.2 _ (List.getElem_mem (l := bf) (n := 0) (by clear * - hM3 hbfl; omega)) _
           (List.getElem_mem (l := cf) (n := 0) (by clear * - hM3 hcfl; omega))
         clear * - h1 h2; omega)
     hCap_df hDm_ex
     (fun u => ⟨hO_dom_all u, Or.inr (by have := (hcf_O_le _ (List.getElem_mem (l := cf) (n := u.val + 1) (by clear * - u hcfl; omega))).1; clear * - this; omega)⟩)
     (Or.inr (Or.inl hc_dom)) (Or.inl hb_dom) hub_b hna3 js je di ebi eci hdil hebl hecl hDm_hub_e0 hdt hb0e hc0e hpt
     hebt hect hne hxor hsum_f hcost_all hd

private lemma _aP {d M p q t sr b₁ c₁ : ℕ}
   (hM4 : 4 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
   (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁)
   (bf cf : List _b) (hbfl : bf.length = M) (hcfl : cf.length = M)
   (hbflex : List.Pairwise _o bf) (hcflex : List.Pairwise _o cf)
   (hbf_all : ∀ it ∈ bf, it.valid true) (hcf_all : ∀ it ∈ cf, it.valid false)
   (hbf_eq4 : ∀ it ∈ bf, it.deg = 4 ∧ it.ops = [])
   (hcf0 : (cf[0]'(by clear * - hM4 hcfl; omega)).deg = 6)
   (hcf_op1 : ∀ it ∈ cf, ∀ op ∈ it.ops, _j op = 1)
   (hcf_d2t : ∀ z ∈ cf, z.deg = 2 → z.ops ≠ [] → z.dF ≤ (cf[0]'(by clear * - hM4 hcfl; omega)).dF + 1)
   (hs1 : (bf.map _b.deg).sum = (2 * M + 1) + sr + c₁)
   (hs2 : (bf.map _b.deg).sum + b₁ = (cf.map _b.deg).sum + c₁)
   (hsum_f : p + q + t = (2 * M + 1) + _a bf + _a cf + b₁ + c₁)
   (hsrc : sr + 3 ≤ M + c₁) (hsrb : sr + 3 ≤ M + b₁)
   (hub_c : 3 + sr + _n cf ≤ M + c₁)
   (hd : d = p + q + t + sr + _g bf + _g cf) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x = t ::ₘ p ::ₘ q ::ₘ
       Multiset.replicate (sr + _g bf + _g cf) 1 ∧
     fullCycleType y = _r bf + _d bf + _d cf +
       Multiset.replicate b₁ 1 ∧
     fullCycleType z = _s cf + _e bf + _e cf +
       Multiset.replicate c₁ 1 ∧
     x * y * z = 1 ∧ Transitive x y z := by
 let u0 := (cf[0]'(by clear * - hM4 hcfl; omega)).u1
 have hcpw := _z hcflex
 have hcfrng : ∀ it ∈ cf, 2 ≤ it.deg ∧ it.deg ≤ 6 := fun it hit => by
   refine ⟨(hcf_all it hit).1, ?_⟩
   rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
   cases i with
   | zero => clear * - hcf0; omega
   | succ j => have := _l hcpw (i := 0) (j := j + 1) (by omega) hi; clear * - this hcf0; omega
 have hcf_O0 : ∀ it ∈ cf, _m it = 0 := fun it hit => (_G it (hcf_op1 it hit)).1
 have hcf_u1_eq : ∀ it ∈ cf, it.dF = it.u1 := fun it hit => by
   have hsp := _c it (fun op hop => by rw [hcf_op1 it hit op hop])
   rw [hcf_O0 it hit] at hsp; clear * - hsp; omega
 have hk3O_0 : (cf.filter (fun z => decide (z.deg = 3 ∧ 0 < _m z))).length = 0 :=
   List.length_eq_zero_iff.mpr (List.filter_eq_nil_iff.mpr (fun z hz => by simp [hcf_O0 z hz]))
 rcases _aW M (u0_init := u0) bf cf le_rfl (by clear * - hM4; omega) hb1 hc1 le_rfl
     hbfl hcfl hbflex hcflex hbf_all hcf_all hbf_eq4 hcfrng (Or.inl hcf0)
     (fun it hit op hop => by rw [hcf_op1 it hit op hop]; omega)
     (fun it hit => by rw [hcf_O0 it hit]; omega)
     (fun it hit hO => by exfalso; rw [hcf_O0 it hit] at hO; omega)
     (fun it hit _ => hcf_O0 it hit) (fun _ it hit _ => hcf_O0 it hit)
     (fun z hz h2 => by
       by_cases hne : z.ops = []
       · simp [_b.u1, _D, hne]
       · have hle := hcf_d2t z hz h2 hne
         rw [hcf_u1_eq z hz, hcf_u1_eq _ (List.getElem_mem _)] at hle; exact hle)
     (fun z hz _ => hcf_O0 z hz) (fun _ _ _ => by omega) (fun _ => rfl) (fun h4 => by exfalso; clear * - h4 hcf0; omega)
     (Or.inl (by omega)) ⟨cf[0]'(by clear * - hM4 hcfl; omega), List.getElem_mem _, by clear * - hcf0; omega, le_rfl⟩
     (by rw [hk3O_0]; clear * - hub_c; omega) hs1 hs2 hsrc hsrb with
   ⟨bf', cf', M', srf, Dmf, hM3', hM'le, hbfl', hcfl', hDm'1, hbflex', hcflex', hbfall', hcfall',
    hbfeq4', hcfrng', hc0_64', hcfops', hcfOle', hcfOdeg', hcfd2', hc6u0', hc4inv', hDm'inv,
    hw_u0', hs1', hs2', hwm', hcm', hds', hdf', hsrc', hsrb', hdone'⟩
 have hsum_f' : p + q + t = (2 * M' + 1) + _a bf' + _a cf' + b₁ + c₁ := by
   clear * - hsum_f hdf'; omega
 have hd' : d = p + q + t + srf + _g bf' + _g cf' := by clear * - hd hds'; omega
 have hbf_op1' : ∀ it ∈ bf', ∀ op ∈ it.ops, _j op = 1 := fun it hit op hop => by
   rw [(hbfeq4' it hit).2] at hop; simp at hop
 have hbf_dF0' : ∀ it ∈ bf', it.dF = 0 := fun it hit => by simp [_b.dF, (hbfeq4' it hit).2, _y]
 have hDb0' : _a bf' = 0 := by
   dsimp only [_a]; apply List.sum_eq_zero; intro x hx
   rcases List.mem_map.mp hx with ⟨a, ha, rfl⟩; exact hbf_dF0' a ha
 have hna3' : ¬ ((∀ it ∈ bf', it.deg = 3) ∧ (∀ it ∈ cf', it.deg = 3) ∧ srf = M' - 2 ∧ b₁ = 1 ∧ c₁ = 1) := by
   rintro ⟨h1, _⟩
   have h3_0 := h1 _ (List.getElem_mem (l := bf') (n := 0) (by clear * - hM3' hbfl'; omega))
   have h4_0 := (hbfeq4' _ (List.getElem_mem (l := bf') (n := 0) (by clear * - hM3' hbfl'; omega))).1
   clear * - h3_0 h4_0; omega
 have h2u1_d2 : ∀ z ∈ cf', z.deg = 2 → 2 * z.u1 ≤ _n cf' + 1 := fun z hz h2 => by
   rcases hw_u0' with ⟨w, hw_in, hw3, hwu0⟩
   rcases List.getElem_of_mem hz with ⟨iz, hiz, rfl⟩
   rcases List.getElem_of_mem hw_in with ⟨iw, hiw, rfl⟩
   have hne : iz ≠ iw := fun he => by subst he; clear * - h2 hw3; omega
   have h2s : (cf'[iz]'hiz).u1 + (cf'[iw]'hiw).u1 ≤ _n cf' := by
     have h1 : (cf'.map _D).sum = ∑ k : Fin M', (cf'[k.val]'(by clear * - k hcfl'; omega)).u1 := by
       rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by clear * - hcfl'; simp [hcfl']); intro k hk _; simp [_b.u1]
     dsimp only [_n]; rw [h1]
     have hle := Finset.sum_le_sum_of_subset (f := fun k : Fin M' => (cf'[k.val]'(by clear * - k hcfl'; omega)).u1)
       (Finset.subset_univ ({⟨iz, by clear * - hiz hcfl'; omega⟩, ⟨iw, by clear * - hiw hcfl'; omega⟩} : Finset (Fin M')))
     rw [Finset.sum_pair (fun h => hne (congrArg Fin.val h))] at hle; exact hle
   have hle := (hcfd2' _ (List.getElem_mem _) h2).2
   clear * - h2s hwu0 hle; omega
 have hsol : ∃ x y z : Perm (Fin d),
     fullCycleType x = t ::ₘ p ::ₘ q ::ₘ Multiset.replicate (srf + _g bf' + _g cf') 1 ∧
     fullCycleType y = _r bf' + _d bf' + _d cf' + Multiset.replicate b₁ 1 ∧
     fullCycleType z = _s cf' + _e bf' + _e cf' + Multiset.replicate c₁ 1 ∧
     x * y * z = 1 ∧ Transitive x y z := by
   by_cases hDm2 : Dmf ≤ 2
   · exact _V hM3' hp2 hpq hq3 hqt hb1 hc1 bf' cf' hbfl' hcfl'
       hbflex' hcflex' hbfall' (by have := (hbfeq4' _ (List.getElem_mem (l := bf') (n := 0) (by clear * - hM3' hbfl'; omega))).1; omega)
       hcfall' (by rcases hc0_64' with h | h <;> omega)
       (fun it hit op hop => by rw [hbf_op1' it hit op hop]; omega)
       (fun it hit op hop => le_trans (hcfops' it hit op hop).2 hDm2)
       hs1' hs2' hsum_f' hsrc' hsrb'
       (fun i hi h2 => by exfalso; have := (hbfeq4' _ (List.getElem_mem (l := bf') (n := i) (by clear * - hi hbfl'; omega))).1; clear * - this h2; omega)
       (fun i hi h2 => by
         have h1 := h2u1_d2 _ (List.getElem_mem (l := cf') (n := i) (by clear * - hi hcfl'; omega)) h2
         have hO0 := (hcfd2' _ (List.getElem_mem _) h2).1
         have hsp := _c (cf'[i]'(by clear * - hi hcfl'; omega)) (fun op hop => (hcfops' _ (List.getElem_mem _) op hop).1)
         have hu1_le_dF : _n cf' ≤ _a cf' :=
           _bn cf' (fun it hit op hop => (hcfops' it hit op hop).1)
         clear * - h1 hO0 hsp hu1_le_dF; omega)
       (Or.inl (fun it hit h2 => by exfalso; have := (hbfeq4' it hit).1; clear * - this h2; omega))
       (fun _ ⟨h3, _⟩ => by have := (hbfeq4' _ (List.getElem_mem (l := bf') (n := 0) (by clear * - hM3' hbfl'; omega))).1; clear * - this h3; omega)
       hna3' hdone' hd'
   · have hDm3 : 3 ≤ Dmf := by clear * - hDm2; omega
     rcases hDm'inv.resolve_left hDm2 with ⟨hDm_3u, hDm_c1, ⟨ydm, hydm_in, hydm_O⟩⟩
     have hDc_ge : _n cf' + Dmf ≤ _a cf' :=
       _af (fun it hit op hop => (hcfops' it hit op hop).1) ⟨ydm, hydm_in, hydm_O⟩
     have hu0_le_U1 : u0 ≤ _n cf' := by
       rcases hw_u0' with ⟨w, hw_in, _, hwu0⟩
       have := List.le_sum_of_mem (List.mem_map_of_mem (f := _D) hw_in)
       dsimp only [_n]; dsimp only [_b.u1] at hwu0; clear * - this hwu0; omega
     have hCap0 : 2 * (Dmf - 1) ≤ b₁ + c₁ + _a bf' + _n cf' := by
       clear * - hDm_3u hDm_c1 hu0_le_U1 hb1; omega
     have hsr_le_dcap : srf ≤ _x bf' cf' := by
       rcases hdone' with h | hM3_eq
       · exact h
       · have hsb : (bf'.map _b.deg).sum = 12 := by
           have h1 : bf'.map _b.deg = List.replicate 3 4 := by
             apply List.ext_getElem (by simp [hbfl', hM3_eq]); intro i hi _
             simp only [List.getElem_map, List.getElem_replicate]
             exact (hbfeq4' _ (List.getElem_mem _)).1
           rw [h1, List.sum_replicate, smul_eq_mul]
         have hdcap1 : 1 ≤ _x bf' cf' := by
           dsimp only [_x]
           rw [_Y bf' (by clear * - hM3'; omega) hbfl',
               _Y cf' (by clear * - hM3'; omega) hcfl']
           have hb0 := (hbfeq4' _ (List.getElem_mem (l := bf') (n := 0) (by clear * - hM3' hbfl'; omega))).1
           rcases hc0_64' with h6 | h4
           · clear * - hb0 h6; omega
           · clear * - hb0 h4; omega
         clear * - hsb hs1' hM3_eq hDm_c1 hDm3 hdcap1; omega
     have hbf0_4 : (bf'[0]'(by clear * - hM3' hbfl'; omega)).deg = 4 := (hbfeq4' _ (List.getElem_mem _)).1
     have hC0_lb : Dmf - 3 ≤ (bf'[0]'(by clear * - hM3' hbfl'; omega)).dF + (cf'[0]'(by clear * - hM3' hcfl'; omega)).dF := by
       have hsp0 := _c (cf'[0]'(by clear * - hM3' hcfl'; omega)) (fun op hop => (hcfops' _ (List.getElem_mem _) op hop).1)
       rcases hc0_64' with h6 | h4
       · have hu := hc6u0' h6; clear * - hu hsp0 hDm_3u; omega
       · have h4i := (hc4inv' h4).1; clear * - h4i hDm3; omega
     have hDm_u1 : Dmf ≤ 3 + (bf'[0]'(by clear * - hM3' hbfl'; omega)).dF + (cf'[0]'(by clear * - hM3' hcfl'; omega)).u1 := by
       rcases hc0_64' with h6 | h4
       · have hu := hc6u0' h6; clear * - hu hDm_3u; omega
       · have hu := (hc4inv' h4).2; clear * - hu hDm_3u; omega
     have hDm_c4_d00 : (cf'[0]'(by clear * - hM3' hcfl'; omega)).deg = 4 →
         srf ≤ _v bf' cf' ∨ Dmf - 2 ≤ (bf'[0]'(by clear * - hM3' hbfl'; omega)).dF + (cf'[0]'(by clear * - hM3' hcfl'; omega)).u1 := fun hc0_4 => by
       left
       have hcpw' := _z hcflex'
       have hle4 : ∀ it ∈ cf', it.deg ≤ 4 := fun it hit => by
         rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
         cases i with
         | zero => clear * - hc0_4; omega
         | succ j => have := _l hcpw' (i := 0) (j := j + 1) (by omega) hi; clear * - this hc0_4; omega
       have hdcap_id' := _aF bf' cf' hM3' hbfl' hcfl' (fun it hit => (hbfeq4' it hit).1) hcfrng' (by clear * - hc0_4; omega)
       have hk60 : (cf'.filter (fun z => decide (z.deg = 6))).length = 0 :=
         List.length_eq_zero_iff.mpr (List.filter_eq_nil_iff.mpr (fun z hz => by have := hle4 z hz; simp; omega))
       have hk50 : (cf'.filter (fun z => decide (z.deg = 5))).length = 0 :=
         List.length_eq_zero_iff.mpr (List.filter_eq_nil_iff.mpr (fun z hz => by have := hle4 z hz; simp; omega))
       have hall_eq : _x bf' cf' = 1 + _v bf' cf' := by
         dsimp only [_x, _v]
         cases hb : bf' with | nil => simp [hb] at hbfl'; omega | cons b0 _ =>
         cases hc : cf' with | nil => simp [hc] at hcfl'; omega | cons c0 _ =>
           have hb0' := (hbfeq4' b0 (by simp [hb])).1; have hc0' : c0.deg = 4 := by simpa [hc] using hc0_4
           simp [hb0', hc0']
       clear * - hdcap_id' hk60 hk50 hs1' hs2' hb1 hall_eq; omega
     have hcf_O_deg' : ∀ it ∈ cf', 0 < _m it → (3 ≤ it.deg ∧ it.deg ≤ 4) ∨
         (it.deg = 5 ∧ _m it = 2 ∧ 2 * it.u1 ≤ _n cf') := fun it hit hOp => by
       rcases hcfOdeg' it hit hOp with h | ⟨h5, hO2, hu1le⟩
       · exact Or.inl h
       · right; refine ⟨h5, hO2, ?_⟩
         rcases hc0_64' with h6 | h4
         · rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
           have hne0 : i ≠ 0 := fun h0 => by subst h0; clear * - h5 h6; omega
           have h2s : (cf'[0]'(by clear * - hM3' hcfl'; omega)).u1 + (cf'[i]'hi).u1 ≤ _n cf' := by
             have h1 : (cf'.map _b.u1).sum = ∑ k : Fin M', (cf'[k.val]'(by clear * - k hcfl'; omega)).u1 := by
               rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hcfl']); intro k hk _; simp
             dsimp only [_n]; rw [h1]
             have hle := Finset.sum_le_sum_of_subset (f := fun k : Fin M' => (cf'[k.val]'(by clear * - k hcfl'; omega)).u1)
               (Finset.subset_univ ({⟨0, by clear * - hM3'; omega⟩, ⟨i, by clear * - hi hcfl'; omega⟩} : Finset (Fin M')))
             rw [Finset.sum_pair (fun h => hne0 (congrArg Fin.val h).symm)] at hle; exact hle
           have h0eq := hc6u0' h6; clear * - h2s h0eq hu1le; omega
         · exfalso
           have hcpw' := _z hcflex'
           rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
           cases i with
           | zero => clear * - h4 h5; omega
           | succ j => have := _l hcpw' (i := 0) (j := j + 1) (by omega) hi; clear * - this h4 h5; omega
     exact _aK hM3' hp2 hpq hq3 hqt hb1 hc1 hDm3 bf' cf' hbfl' hcfl'
       hbflex' hcflex' hbfall' hcfall' hbf0_4 (fun it hit => by have := (hbfeq4' it hit).1; omega)
       (by rcases hc0_64' with h | h <;> omega) (fun it hit => (hcfrng' it hit).2)
       hbf_op1' hcfops' (fun it hit => by rw [hbf_dF0' it hit]; omega)
       (fun it hit => ⟨by have := hcfOle' it hit; omega, fun _ => hcfOle' it hit⟩) hcf_O_deg'
       (fun z hz h2 => Or.inr ⟨(hcfd2' z hz h2).1, by
         have h1 := h2u1_d2 z hz h2
         have hsp := _c z (fun op hop => (hcfops' z hz op hop).1)
         have hO0 := (hcfd2' z hz h2).1
         clear * - h1 hsp hO0 hDc_ge; omega⟩)
       hC0_lb (fun h4 => by have := (hc4inv' h4).1; clear * - this hDm3; omega) hDm_u1 hDm_c4_d00
       ⟨hCap0, fun it_b hit_b it_c hit_c => by
         have hb := List.le_sum_of_mem (List.mem_map_of_mem (f := _b.dF) hit_b)
         have hc := List.le_sum_of_mem (List.mem_map_of_mem (f := _D) hit_c)
         dsimp only [_a, _n, _b.u1] at hb hc ⊢; clear * - hDm_c1 hb1 hb hc; omega⟩
       ⟨ydm, hydm_in, hydm_O⟩ hDc_ge
       hs1' hs2' hsum_f' hsrc' hsrb' (by rw [hDb0']; clear * - hsrb'; omega) hsr_le_dcap hd'
 rcases hsol with ⟨x, y, z, hx, hy, hz, hxyz, htr⟩
 exact ⟨x, y, z, by rw [hx, hds'], by rw [hy, hwm'], by rw [hz, hcm'], hxyz, htr⟩

omit [Fact H1] [Fact H2] in
private lemma _ai {d Mf p q t srf b₁ c₁ Dmf u0c u3f u2f : ℕ}
   (hMf4 : 4 ≤ Mf) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
   (hMt1' : Mf + 1 ≤ t) (hMpq' : Mf ≤ p + q - 2) (hb1 : 1 ≤ b₁) (hb1_ge2 : 2 ≤ b₁) (hc1 : 1 ≤ c₁)
   (hDm3 : 3 ≤ Dmf) (Bf Cf : List _b) (hBfl : Bf.length = Mf) (hCfl : Cf.length = Mf)
   (hCflex : List.Pairwise _o Cf)
   (hBfall : ∀ it ∈ Bf, it.valid true) (hCfall : ∀ it ∈ Cf, it.valid false)
   (hBfrng : ∀ it ∈ Bf, 2 ≤ it.deg ∧ it.deg ≤ 5)
   (hBf0 : (Bf[0]'(by clear * - hMf4 hBfl; omega)).deg = 5)
   (hBfl2 : (Bf[Mf - 1]'(by clear * - hMf4 hBfl; omega)).deg = 2)
   (hBf2cl : ∀ z ∈ Bf, z.deg = 2 → z.ops = [])
   (hBfop1 : ∀ it ∈ Bf, ∀ op ∈ it.ops, _j op = 1)
   (hCfrng : ∀ it ∈ Cf, 2 ≤ it.deg ∧ it.deg ≤ 4)
   (hCf0 : (Cf[0]'(by clear * - hMf4 hCfl; omega)).deg = 4)
   (hCf0u : (Cf[0]'(by clear * - hMf4 hCfl; omega)).u1 = u0c)
   (hCf0O : _m (Cf[0]'(by clear * - hMf4 hCfl; omega)) = 0)
   (hCfops : ∀ it ∈ Cf, ∀ op ∈ it.ops, 1 ≤ _j op ∧ _j op ≤ Dmf)
   (hCfO : ∀ it ∈ Cf, 0 < _m it → it.deg = 3 ∧ it.u1 ≤ u0c ∧ _m it ≤ Dmf)
   (hCfd2 : ∀ z ∈ Cf, z.deg = 2 → _m z = 0 ∧ 1 ≤ z.u1 ∧ z.u1 ≤ u0c + 1)
   (hCfl2 : (Cf[Mf - 1]'(by clear * - hMf4 hCfl; omega)).deg = 2)
   (hk3f : 2 ≤ (Bf.filter (fun z => decide (z.deg = 3))).length)
   (hu3f : ∀ it ∈ Bf, it.deg = 3 → u3f ≤ it.u1)
   (hu2f : ∀ z ∈ Cf, z.deg = 2 → u2f ≤ z.u1)
   (hDm_le : Dmf ≤ 2 + u3f + u2f) (hu2_le : u2f ≤ u0c + 1)
   (hDm_ex : ∃ y ∈ Cf, Dmf ≤ _m y)
   (hubBf : 3 + srf + _a Bf ≤ Mf + c₁)
   (hs1f : (Bf.map _b.deg).sum = (2 * Mf + 1) + srf + b₁)
   (hs2f : (Bf.map _b.deg).sum + c₁ = (Cf.map _b.deg).sum + b₁)
   (hsum_f' : p + q + t = (2 * Mf + 1) + _a Bf + _a Cf + c₁ + b₁)
   (hdonef : srf = _v Bf Cf)
   (hd' : d = p + q + t + srf + _g Bf + _g Cf) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x = t ::ₘ p ::ₘ q ::ₘ Multiset.replicate (srf + _g Bf + _g Cf) 1 ∧
     fullCycleType y = _r Bf + _d Bf + _d Cf + Multiset.replicate c₁ 1 ∧
     fullCycleType z = _s Cf + _e Bf + _e Cf + Multiset.replicate b₁ 1 ∧
     x * y * z = 1 ∧ Transitive x y z := by
 have hDc_ge : _n Cf + Dmf ≤ _a Cf :=
   _af (fun it hit op hop => (hCfops it hit op hop).1) hDm_ex
 have h2u3_Db : 2 * u3f ≤ _a Bf := by
   have hS3 : 1 < (Finset.univ.filter (fun k : Fin Mf => (Bf[k.val]'(by clear * - k hBfl; omega)).deg = 3)).card := by
     have hof : Bf = List.ofFn (fun k : Fin Mf => Bf[k.val]'(by clear * - k hBfl; omega)) := by
       apply List.ext_getElem (by simp [hBfl]); intro k hk _; simp
     have hlen : (Bf.filter (fun z => decide (z.deg = 3))).length =
         (Finset.univ.filter (fun k : Fin Mf => (Bf[k.val]'(by clear * - k hBfl; omega)).deg = 3)).card := by
       conv_lhs => rw [hof]
       rw [List.ofFn_eq_map, List.filter_map, List.length_map, ← List.toFinset_card_of_nodup ((List.nodup_finRange Mf).filter _)]
       congr 1; ext k; simp [Function.comp]
     clear * - hk3f hlen; omega
   rcases Finset.one_lt_card.mp hS3 with ⟨i1, hi1, i2, hi2, hne⟩
   have h1d := (Finset.mem_filter.mp hi1).2; have h2d := (Finset.mem_filter.mp hi2).2
   have h1u := hu3f _ (List.getElem_mem _) h1d; have h2u := hu3f _ (List.getElem_mem _) h2d
   have hsp1 := _c (Bf[i1.val]'(by clear * - i1 hBfl; omega)) (fun q hq => by rw [hBfop1 _ (List.getElem_mem _) q hq])
   have hsp2 := _c (Bf[i2.val]'(by clear * - i2 hBfl; omega)) (fun q hq => by rw [hBfop1 _ (List.getElem_mem _) q hq])
   have hsum : (Bf[i1.val]'(by clear * - i1 hBfl; omega)).dF + (Bf[i2.val]'(by clear * - i2 hBfl; omega)).dF ≤ _a Bf := by
     have h1 : (Bf.map _b.dF).sum = ∑ k : Fin Mf, (Bf[k.val]'(by clear * - k hBfl; omega)).dF := by
       rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hBfl]); intro k hk _; simp
     dsimp only [_a]; rw [h1]
     have hle := Finset.sum_le_sum_of_subset (f := fun k : Fin Mf => (Bf[k.val]'(by clear * - k hBfl; omega)).dF)
       (Finset.subset_univ ({i1, i2} : Finset (Fin Mf)))
     rw [Finset.sum_pair hne] at hle; exact hle
   clear * - hsum h1u h2u hsp1 hsp2; omega
 have h2u2_U1c : 2 * u2f ≤ _n Cf + 1 := by
   have hlast_u := hu2f _ (List.getElem_mem (l := Cf) (n := Mf - 1) (by clear * - hMf4 hCfl; omega)) hCfl2
   have h2s : (Cf[0]'(by clear * - hMf4 hCfl; omega)).u1 + (Cf[Mf - 1]'(by clear * - hMf4 hCfl; omega)).u1 ≤ _n Cf := by
     have h1 : (Cf.map _D).sum = ∑ k : Fin Mf, (Cf[k.val]'(by clear * - k hCfl; omega)).u1 := by
       rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by clear * - hCfl; simp [hCfl]); intro k hk _; simp [_b.u1]
     dsimp only [_n]; rw [h1]
     have hle := Finset.sum_le_sum_of_subset (f := fun k : Fin Mf => (Cf[k.val]'(by clear * - k hCfl; omega)).u1)
       (Finset.subset_univ ({⟨0, by clear * - hMf4; omega⟩, ⟨Mf - 1, by clear * - hMf4; omega⟩} : Finset (Fin Mf)))
     rw [Finset.sum_pair (by intro h; have := congrArg Fin.val h; simp at this; clear * - this hMf4; omega)] at hle; exact hle
   clear * - h2s hCf0u hlast_u hu2_le; omega
 have hCap0 : 2 * (Dmf - 1) ≤ c₁ + b₁ + _a Bf + _n Cf := by
   clear * - hDm_le h2u3_Db h2u2_U1c hb1_ge2 hc1; omega
 have hCap_df : 3 * Dmf - 2 ≤ c₁ + b₁ + _a Bf + _a Cf := by clear * - hCap0 hDc_ge hDm3; omega
 have hSb_ne : (Finset.univ.filter (fun i : Fin Mf => 3 ≤ (Bf[i.val]'(by clear * - i hBfl; omega)).deg)).Nonempty :=
   ⟨⟨0, by clear * - hMf4; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; clear * - hBf0; omega⟩⟩
 rcases Finset.exists_max_image _ (fun i : Fin Mf => (Bf[i.val]'(by clear * - i hBfl; omega)).dF) hSb_ne with ⟨ib, hib_mem, hib_max⟩
 have hib_deg3 : 3 ≤ (Bf[ib.val]'(by clear * - ib hBfl; omega)).deg := (Finset.mem_filter.mp hib_mem).2
 have hib_u3 : u3f ≤ (Bf[ib.val]'(by clear * - ib hBfl; omega)).dF := by
   rcases List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos (by show 0 < (Bf.filter (fun z => decide (z.deg = 3))).length; clear * - hk3f; omega)) with ⟨z, hzf⟩
   rcases List.mem_filter.mp hzf with ⟨hz, hzp⟩; simp at hzp
   rcases List.getElem_of_mem hz with ⟨j, hj, rfl⟩
   have hle := hib_max ⟨j, by clear * - hj hBfl; omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; clear * - hzp; omega⟩)
   have hu := hu3f _ (List.getElem_mem _) hzp
   have hsp := _c (Bf[j]'hj) (fun q hq => by rw [hBfop1 _ (List.getElem_mem _) q hq])
   dsimp only at hle; dsimp only [_b.u1] at hu hsp; clear * - hle hu hsp; omega
 let B_sw := Bf.swap 0 ib.val
 have hBswl : B_sw.length = Mf := by dsimp only [B_sw]; rw [List.length_swap, hBfl]
 have hBswms : (B_sw : Multiset _b) = (Bf : Multiset _b) := by
   dsimp only [B_sw]; exact Multiset.coe_eq_coe.mpr (List.swap_perm Bf 0 ib.val)
 have hBsw_sub : ∀ it ∈ B_sw, it ∈ Bf := fun it hit => Multiset.mem_coe.mp (hBswms ▸ Multiset.mem_coe.mpr hit)
 have hBsw0 : B_sw[0]'(by clear * - hMf4 hBswl; omega) = Bf[ib.val]'(by clear * - ib hBfl; omega) := by
   dsimp only [B_sw]; rw [List.getElem_swap_left, dif_pos (by clear * - ib hBfl; omega)]
 have hBsw_ge : ∀ i (hi : i < Mf - 1), (Bf[i + 1]'(by clear * - hi hBfl; omega)).deg ≤ (B_sw[i + 1]'(by clear * - hi hBswl; omega)).deg := fun i hi => by
   dsimp only [B_sw]
   by_cases h1 : i + 1 = ib.val
   · simp only [h1, List.getElem_swap_right]
     rw [dif_pos (by clear * - hMf4 hBfl; omega)]
     have := (hBfrng _ (List.getElem_mem (l := Bf) (n := ib.val) (by clear * - ib hBfl; omega))).2
     rw [hBf0]; exact this
   · rw [List.getElem_swap_of_ne (by omega) h1]
 have hSc_ne : (Finset.univ.filter (fun i : Fin Mf => 3 ≤ (Cf[i.val]'(by clear * - i hCfl; omega)).deg)).Nonempty :=
   ⟨⟨0, by clear * - hMf4; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; clear * - hCf0; omega⟩⟩
 rcases Finset.exists_max_image _ (fun i : Fin Mf => (Cf[i.val]'(by clear * - i hCfl; omega)).dF) hSc_ne with ⟨ic_max, hicm_mem, hicm_max⟩
 let ic : Fin Mf := if (Cf[0]'(by clear * - hMf4 hCfl; omega)).dF + Dmf < (Cf[ic_max.val]'(by clear * - ic_max hCfl; omega)).dF then ic_max else ⟨0, by clear * - hMf4; omega⟩
 let C_sw := Cf.swap 0 ic.val
 have hCswl : C_sw.length = Mf := by dsimp only [C_sw]; rw [List.length_swap, hCfl]
 have hCswms : (C_sw : Multiset _b) = (Cf : Multiset _b) := by
   dsimp only [C_sw]; exact Multiset.coe_eq_coe.mpr (List.swap_perm Cf 0 ic.val)
 have hCsw_sub : ∀ it ∈ C_sw, it ∈ Cf := fun it hit => Multiset.mem_coe.mp (hCswms ▸ Multiset.mem_coe.mpr hit)
 have hCsw0 : C_sw[0]'(by clear * - hMf4 hCswl; omega) = Cf[ic.val]'(by clear * - ic hCfl; omega) := by
   dsimp only [C_sw]; rw [List.getElem_swap_left, dif_pos (by clear * - ic hCfl; omega)]
 have hCsw_ge : ∀ i (hi : i < Mf - 1), (Cf[i + 1]'(by clear * - hi hCfl; omega)).deg ≤ (C_sw[i + 1]'(by clear * - hi hCswl; omega)).deg := fun i hi => by
   dsimp only [C_sw]
   by_cases h1 : i + 1 = ic.val
   · simp only [h1, List.getElem_swap_right]
     rw [dif_pos (by clear * - hMf4 hCfl; omega)]
     have := (hCfrng _ (List.getElem_mem (l := Cf) (n := ic.val) (by clear * - ic hCfl; omega))).2
     rw [hCf0]; exact this
   · rw [List.getElem_swap_of_ne (by omega) h1]
 have hBsw_map : ∀ {α : Type} (f : _b → α), (B_sw.map f : Multiset α) = (Bf.map f : Multiset α) := fun f => by
   rw [← Multiset.map_coe, ← Multiset.map_coe, hBswms]
 have hCsw_map : ∀ {α : Type} (f : _b → α), (C_sw.map f : Multiset α) = (Cf.map f : Multiset α) := fun f => by
   rw [← Multiset.map_coe, ← Multiset.map_coe, hCswms]
 have hBsw_ag : _r B_sw = _r Bf ∧ _d B_sw = _d Bf ∧ _e B_sw = _e Bf ∧
     _a B_sw = _a Bf ∧ _g B_sw = _g Bf :=
   ⟨by dsimp only [_r]; exact hBsw_map (fun it => it.deg + it.dbw),
    by dsimp only [_d]; rw [← Multiset.sum_coe, ← Multiset.sum_coe, hBsw_map _b.bExt],
    by dsimp only [_e]; rw [← Multiset.sum_coe, ← Multiset.sum_coe, hBsw_map _b.cExt],
    by dsimp only [_a]; rw [← Multiset.sum_coe, ← Multiset.sum_coe, hBsw_map _b.dF],
    by dsimp only [_g]; rw [← Multiset.sum_coe, ← Multiset.sum_coe, hBsw_map _b.ds]⟩
 have hCsw_ag : _s C_sw = _s Cf ∧ _d C_sw = _d Cf ∧ _e C_sw = _e Cf ∧
     _a C_sw = _a Cf ∧ _g C_sw = _g Cf ∧ _n C_sw = _n Cf :=
   ⟨by dsimp only [_s]; exact hCsw_map (fun it => it.deg + it.dbc),
    by dsimp only [_d]; rw [← Multiset.sum_coe, ← Multiset.sum_coe, hCsw_map _b.bExt],
    by dsimp only [_e]; rw [← Multiset.sum_coe, ← Multiset.sum_coe, hCsw_map _b.cExt],
    by dsimp only [_a]; rw [← Multiset.sum_coe, ← Multiset.sum_coe, hCsw_map _b.dF],
    by dsimp only [_g]; rw [← Multiset.sum_coe, ← Multiset.sum_coe, hCsw_map _b.ds],
    by dsimp only [_n]; rw [← Multiset.sum_coe, ← Multiset.sum_coe, hCsw_map _D]⟩
 let di : List ℕ := List.ofFn (fun i : Fin (Mf - 1) =>
   min ((Bf[i.val + 1]'(by clear * - i hBfl; omega)).deg - 2) ((Cf[i.val + 1]'(by clear * - i hCfl; omega)).deg - 2))
 let ebi : List ℕ := List.ofFn (fun i : Fin (Mf - 1) =>
   ((B_sw[i.val + 1]'(by clear * - i hBswl; omega)).deg - 2) - di[i.val]'(by simp [di]))
 let eci : List ℕ := List.ofFn (fun i : Fin (Mf - 1) =>
   ((C_sw[i.val + 1]'(by clear * - i hCswl; omega)).deg - 2) - di[i.val]'(by simp [di]))
 let eb0 := (B_sw[0]'(by clear * - hMf4 hBswl; omega)).deg - 3
 let ec0 := (C_sw[0]'(by clear * - hMf4 hCswl; omega)).deg - 3
 have hdil : di.length = Mf - 1 := by simp [di]
 have hebl : ebi.length = Mf - 1 := by simp [ebi]
 have hecl : eci.length = Mf - 1 := by simp [eci]
 have hdi_sum : di.sum = srf := by
   have hcap_ofFn : ∀ (L1 L2 : List _b) (h1 : L1.length = Mf) (h2 : L2.length = Mf),
       (List.ofFn (fun i : Fin (Mf - 1) =>
         min ((L1[i.val + 1]'(by clear * - i h1; omega)).deg - 2) ((L2[i.val + 1]'(by clear * - i h2; omega)).deg - 2))).sum =
       _v L1 L2 := by
     intro L1 L2 h1 h2; dsimp only [_v]
     cases L1 with | nil => simp at h1; omega | cons b0 btl =>
     cases L2 with | nil => simp at h2; omega | cons c0 ctl =>
       simp only [List.tail_cons]; congr 1
       apply List.ext_getElem (by simp at h1 h2 ⊢; clear * - h1 h2; omega)
       intro i hi _; simp [List.getElem_cons_succ]
   rw [hdonef]; exact hcap_ofFn Bf Cf hBfl hCfl
 have hpt : ∀ i (hi : i < Mf - 1),
     2 + di[i]'(by clear * - hi hdil; omega) + (if i = (⟨0, by clear * - hMf4; omega⟩ : Fin (Mf - 1)).val then 0 else 0) +
       ebi[i]'(by clear * - hi hebl; omega) = (B_sw[i + 1]'(by clear * - hi hBswl; omega)).deg ∧
     2 + di[i]'(by clear * - hi hdil; omega) + (if i = (⟨0, by clear * - hMf4; omega⟩ : Fin (Mf - 1)).val then 0 else 0) +
       eci[i]'(by clear * - hi hecl; omega) = (C_sw[i + 1]'(by clear * - hi hCswl; omega)).deg := fun i hi => by
   simp only [ite_self, add_zero, ebi, eci, List.getElem_ofFn]
   have hbg := hBsw_ge i hi; have hcg := hCsw_ge i hi
   have hb2 := (hBfrng _ (List.getElem_mem (l := Bf) (n := i + 1) (by clear * - hi hBfl; omega))).1
   have hc2 := (hCfrng _ (List.getElem_mem (l := Cf) (n := i + 1) (by clear * - hi hCfl; omega))).1
   have hdi_def : di[i]'(by clear * - hi hdil; omega) = min ((Bf[i + 1]'(by clear * - hi hBfl; omega)).deg - 2) ((Cf[i + 1]'(by clear * - hi hCfl; omega)).deg - 2) := by
     dsimp only [di]; rw [List.getElem_ofFn]
   rw [hdi_def]; clear * - hbg hcg hb2 hc2; omega
 have hsum_tail : ∀ (L : List _b) (hL : L.length = Mf),
     (L.map _b.deg).sum = (L[0]'(by clear * - hMf4 hL; omega)).deg +
       ∑ i : Fin (Mf - 1), (L[i.val + 1]'(by clear * - i hL; omega)).deg := by
   intro L hL; cases L with | nil => simp at hL; omega | cons a tl =>
     simp only [List.map_cons, List.sum_cons, List.getElem_cons_zero]
     congr 1; rw [← List.sum_ofFn]; congr 1
     apply List.ext_getElem (by simp at hL ⊢; clear * - hL; omega); intro i hi _; simp
 have hsum_Bsw := hsum_tail B_sw hBswl
 have hsum_Csw := hsum_tail C_sw hCswl
 have hBsw_dsum : (B_sw.map _b.deg).sum = (Bf.map _b.deg).sum := by
   rw [← Multiset.sum_coe, ← Multiset.sum_coe, hBsw_map _b.deg]
 have hCsw_dsum : (C_sw.map _b.deg).sum = (Cf.map _b.deg).sum := by
   rw [← Multiset.sum_coe, ← Multiset.sum_coe, hCsw_map _b.deg]
 have hebt : eb0 + ebi.sum = b₁ := by
   have h1 : (B_sw.map _b.deg).sum = (2 * Mf + 1) + di.sum + (eb0 + ebi.sum) := by
     rw [hsum_Bsw]
     have h2 : ∑ i : Fin (Mf - 1), (B_sw[i.val + 1]'(by clear * - i hBswl; omega)).deg =
         2 * (Mf - 1) + di.sum + ebi.sum := by
       have hof_d : di.sum = ∑ i : Fin (Mf - 1), di[i.val]'(by clear * - i hdil; omega) := by
         rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hdil]); intro i hi _; simp
       have hof_e : ebi.sum = ∑ i : Fin (Mf - 1), ebi[i.val]'(by clear * - i hebl; omega) := by
         rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hebl]); intro i hi _; simp
       rw [hof_d, hof_e, show 2 * (Mf - 1) = ∑ _i : Fin (Mf - 1), 2 by simp [Nat.mul_comm], ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
       refine Finset.sum_congr rfl (fun i _ => ?_)
       have hp := (hpt i.val i.isLt).1; simp only [ite_self, add_zero] at hp; exact hp.symm
     rw [h2]; dsimp only [eb0]; rw [hBsw0]; clear * - hib_deg3 hMf4; omega
   rw [hBsw_dsum, hs1f, hdi_sum] at h1; clear * - h1; omega
 have hect : ec0 + eci.sum = c₁ := by
   have h1 : (C_sw.map _b.deg).sum = (2 * Mf + 1) + di.sum + (ec0 + eci.sum) := by
     rw [hsum_Csw]
     have h2 : ∑ i : Fin (Mf - 1), (C_sw[i.val + 1]'(by clear * - i hCswl; omega)).deg =
         2 * (Mf - 1) + di.sum + eci.sum := by
       have hof_d : di.sum = ∑ i : Fin (Mf - 1), di[i.val]'(by clear * - i hdil; omega) := by
         rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hdil]); intro i hi _; simp
       have hof_e : eci.sum = ∑ i : Fin (Mf - 1), eci[i.val]'(by clear * - i hecl; omega) := by
         rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hecl]); intro i hi _; simp
       rw [hof_d, hof_e, show 2 * (Mf - 1) = ∑ _i : Fin (Mf - 1), 2 by simp [Nat.mul_comm], ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
       refine Finset.sum_congr rfl (fun i _ => ?_)
       have hp := (hpt i.val i.isLt).2; simp only [ite_self, add_zero] at hp; exact hp.symm
     rw [h2]; dsimp only [ec0]; rw [hCsw0]
     have hic3 : 3 ≤ (Cf[ic.val]'(by clear * - ic hCfl; omega)).deg := by
       dsimp only [ic]; split_ifs
       · exact (Finset.mem_filter.mp hicm_mem).2
       · dsimp only; clear * - hCf0; omega
     clear * - hic3 hMf4; omega
   rw [hCsw_dsum, hdi_sum] at h1; clear * - h1 hs1f hs2f; omega
 have hDm_hub : Dmf - 2 ≤ (B_sw[0]'(by clear * - hMf4 hBswl; omega)).dF + (C_sw[0]'(by clear * - hMf4 hCswl; omega)).u1 ∨
     (Dmf - 2 ≤ (eb0 + ec0) + (B_sw[0]'(by clear * - hMf4 hBswl; omega)).dF + (C_sw[0]'(by clear * - hMf4 hCswl; omega)).u1 ∧
       (Dmf - 1 ≤ (eb0 + ec0) + (B_sw[0]'(by clear * - hMf4 hBswl; omega)).dF + (C_sw[0]'(by clear * - hMf4 hCswl; omega)).u1 ∨
         ∃ u1 u2 : Fin (Mf - 1), u1 ≠ u2 ∧
           1 ≤ (ebi[u1.val]'(by clear * - u1 hebl; omega) + eci[u1.val]'(by clear * - u1 hecl; omega)) +
             (B_sw[u1.val + 1]'(by clear * - u1 hBswl; omega)).dF + (C_sw[u1.val + 1]'(by clear * - u1 hCswl; omega)).u1 ∧
           1 ≤ (ebi[u2.val]'(by clear * - u2 hebl; omega) + eci[u2.val]'(by clear * - u2 hecl; omega)) +
             (B_sw[u2.val + 1]'(by clear * - u2 hBswl; omega)).dF + (C_sw[u2.val + 1]'(by clear * - u2 hCswl; omega)).u1)) := by
   by_cases hbig : (Cf[0]'(by clear * - hMf4 hCfl; omega)).dF + Dmf < (Cf[ic_max.val]'(by clear * - ic_max hCfl; omega)).dF
   · left; rw [hBsw0, hCsw0]; simp only [ic, hbig, ↓reduceIte]
     have hsp0 := _c (Cf[0]'(by clear * - hMf4 hCfl; omega)) (fun q hq => (hCfops _ (List.getElem_mem _) q hq).1)
     have hspic := _c (Cf[ic_max.val]'(by clear * - ic_max hCfl; omega)) (fun q hq => (hCfops _ (List.getElem_mem _) q hq).1)
     have hOic : _m (Cf[ic_max.val]'(by clear * - ic_max hCfl; omega)) ≤ Dmf := by
       by_cases hOp : 0 < _m (Cf[ic_max.val]'(by clear * - ic_max hCfl; omega))
       · exact (hCfO _ (List.getElem_mem _) hOp).2.2
       · omega
     clear * - hib_u3 hbig hsp0 hspic hOic hCf0u hCf0O hu2_le hDm_le; omega
   · right
     have hic0 : ic.val = 0 := by simp [ic, hbig]
     have hec0_1 : ec0 = 1 := by dsimp only [ec0]; rw [hCsw0]; simp [hic0, hCf0]
     have hCsw0_u : (C_sw[0]'(by clear * - hMf4 hCswl; omega)).u1 = u0c := by rw [hCsw0]; simp [hic0, hCf0u]
     refine ⟨by rw [hBsw0, hCsw0_u, hec0_1]; clear * - hib_u3 hu2_le hDm_le; omega, ?_⟩
     by_cases hge2 : 2 ≤ eb0 + ec0
     · exact Or.inl (by rw [hBsw0, hCsw0_u]; clear * - hge2 hib_u3 hu2_le hDm_le; omega)
     · right
       have heb0_0 : eb0 = 0 := by clear * - hge2 hec0_1; omega
       have hne_eb : ∃ u1 : Fin (Mf - 1), 1 ≤ ebi[u1.val]'(by clear * - u1 hebl; omega) := by
         by_contra h0; push Not at h0
         have hs0 : ebi.sum = 0 := List.sum_eq_zero (fun x hx => by
           rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
           have h := h0 ⟨i, by clear * - hi hebl; omega⟩; dsimp only at h; clear * - h; omega)
         clear * - hs0 hebt heb0_0 hb1; omega
       rcases hne_eb with ⟨u1, hu1_eb⟩
       let u2 : Fin (Mf - 1) := ⟨Mf - 2, by clear * - hMf4; omega⟩
       have hu2_ne_ib : Mf - 1 ≠ ib.val := fun he => by
         have hEq : Bf[Mf - 1]'(by clear * - hMf4 hBfl; omega) = Bf[ib.val]'(by clear * - ib hBfl; omega) := by congr 1
         have h2 := hBfl2; rw [hEq] at h2; clear * - h2 hib_deg3; omega
       have hu2_ne_ic : Mf - 1 ≠ ic.val := by rw [hic0]; clear * - hMf4; omega
       have hBsw_last : (B_sw[u2.val + 1]'(by clear * - u2 hBswl; omega)).deg = 2 := by
         have hEq : B_sw[u2.val + 1]'(by clear * - u2 hBswl; omega) = B_sw[Mf - 1]'(by clear * - hMf4 hBswl; omega) := by
           congr 1; dsimp only [u2]; clear * - hMf4; omega
         rw [hEq]; dsimp only [B_sw]
         rw [List.getElem_swap_of_ne (by clear * - hMf4; omega) hu2_ne_ib]; exact hBfl2
       have hCsw_last : C_sw[u2.val + 1]'(by clear * - u2 hCswl; omega) = Cf[Mf - 1]'(by clear * - hMf4 hCfl; omega) := by
         have hEq : C_sw[u2.val + 1]'(by clear * - u2 hCswl; omega) = C_sw[Mf - 1]'(by clear * - hMf4 hCswl; omega) := by
           congr 1; dsimp only [u2]; clear * - hMf4; omega
         rw [hEq]; dsimp only [C_sw]
         rw [List.getElem_swap_of_ne (by clear * - hMf4; omega) hu2_ne_ic]
       have hu2_eb0 : ebi[u2.val]'(by clear * - u2 hebl; omega) = 0 := by
         have hp := (hpt u2.val u2.isLt).1; simp only [ite_self, add_zero, hBsw_last] at hp; clear * - hp; omega
       have hu2_cu1 : 1 ≤ (C_sw[u2.val + 1]'(by clear * - u2 hCswl; omega)).u1 := by
         rw [hCsw_last]; exact (hCfd2 _ (List.getElem_mem _) hCfl2).2.1
       exact ⟨u1, u2, fun he => by subst he; clear * - hu1_eb hu2_eb0; omega,
         by clear * - hu1_eb; omega, by clear * - hu2_cu1; omega⟩
 have hcost_all := _aU hMf4 hp2 hpq hq3 hqt hMt1' hb1 hb1_ge2 hc1 hDm3
   Bf Cf hBfl hCfl hCflex hBfrng hBf2cl hBfop1 hCfrng hCf0 hCf0u hCf0O hCfops hCfd2 hCfl2
   hk3f hu3f hu2f hDm_le hsum_f' hDc_ge h2u3_Db hCap_df ib hib_deg3 hib_max ic_max hicm_mem hicm_max
   di ebi eci hdil hebl hecl (fun i hi => by dsimp only [di]; rw [List.getElem_ofFn]) hebt hect
   hBswl hCswl hBswms hCswms hBsw0 hCsw0 hBsw_ag.2.2.2.1 hCsw_ag.2.2.2.1 hpt
 have hna3' : ¬ ((∀ it ∈ B_sw, it.deg = 3) ∧ (∀ it ∈ C_sw, it.deg = 3) ∧ srf = Mf - 2 ∧ c₁ = 1 ∧ b₁ = 1) := by
   rintro ⟨h1, _⟩
   have hm : Bf[0]'(by clear * - hMf4 hBfl; omega) ∈ B_sw := Multiset.mem_coe.mp (hBswms.symm ▸ Multiset.mem_coe.mpr (List.getElem_mem _))
   have := h1 _ hm; clear * - this hBf0; omega
 have hic3 : 3 ≤ (C_sw[0]'(by clear * - hMf4 hCswl; omega)).deg := by
   rw [hCsw0]; dsimp only [ic]; split_ifs
   · exact (Finset.mem_filter.mp hicm_mem).2
   · dsimp only; clear * - hCf0; omega
 have hO_dom : ∀ u : Fin (Mf - 1),
     ((C_sw[u.val + 1]'(by clear * - u hCswl; omega)).dF ≤ (C_sw[0]'(by clear * - hMf4 hCswl; omega)).dF + Dmf ∨
       ((C_sw[u.val + 1]'(by clear * - u hCswl; omega)).deg = 2 ∧ _m (C_sw[u.val + 1]'(by clear * - u hCswl; omega)) = 0 ∧
         2 * (C_sw[u.val + 1]'(by clear * - u hCswl; omega)).dF + Dmf ≤ _a C_sw + 1)) ∧
     (Dmf - 2 ≤ (B_sw[0]'(by clear * - hMf4 hBswl; omega)).dF ∨
       _m (C_sw[u.val + 1]'(by clear * - u hCswl; omega)) ≤
         _m (C_sw[0]'(by clear * - hMf4 hCswl; omega)) +
         (max (Dmf - 2) ((B_sw[0]'(by clear * - hMf4 hBswl; omega)).dF + (C_sw[0]'(by clear * - hMf4 hCswl; omega)).u1) - (Dmf - 2)) + Dmf) := fun u => by
   refine ⟨?_, Or.inr (by
     by_cases hOp : 0 < _m (C_sw[u.val + 1]'(by clear * - u hCswl; omega))
     · have := (hCfO _ (hCsw_sub _ (List.getElem_mem _)) hOp).2.2; omega
     · omega)⟩
   left
   by_cases h3 : 3 ≤ (C_sw[u.val + 1]'(by clear * - u hCswl; omega)).deg
   · rcases List.getElem_of_mem (hCsw_sub _ (List.getElem_mem (l := C_sw) (n := u.val + 1) (by clear * - u hCswl; omega))) with ⟨j, hj, hj_eq⟩
     have h1 := hicm_max ⟨j, by clear * - hj hCfl; omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; rw [hj_eq]; exact h3⟩)
     dsimp only at h1; rw [hCsw0, ← hj_eq]; dsimp only [ic]; split_ifs with hbig
     · clear * - h1; omega
     · dsimp only; clear * - h1 hbig; omega
   · have h2 : (C_sw[u.val + 1]'(by clear * - u hCswl; omega)).deg = 2 := by
       have := (hCfrng _ (hCsw_sub _ (List.getElem_mem (l := C_sw) (n := u.val + 1) (by clear * - u hCswl; omega)))).1; clear * - this h3; omega
     have hle := (hCfd2 _ (hCsw_sub _ (List.getElem_mem (l := C_sw) (n := u.val + 1) (by clear * - u hCswl; omega))) h2).2.2
     have hO0 := (hCfd2 _ (hCsw_sub _ (List.getElem_mem (l := C_sw) (n := u.val + 1) (by clear * - u hCswl; omega))) h2).1
     have hsp := _c (C_sw[u.val + 1]'(by clear * - u hCswl; omega)) (fun q hq => (hCfops _ (hCsw_sub _ (List.getElem_mem _)) q hq).1)
     have hsp0 := _c (Cf[0]'(by clear * - hMf4 hCfl; omega)) (fun q hq => (hCfops _ (List.getElem_mem _) q hq).1)
     have hCsw0_ge : (Cf[0]'(by clear * - hMf4 hCfl; omega)).dF ≤ (C_sw[0]'(by clear * - hMf4 hCswl; omega)).dF := by
       rw [hCsw0]; dsimp only [ic]; split_ifs with hbig
       · clear * - hbig; omega
       · exact le_rfl
     clear * - hle hO0 hsp hsp0 hCf0u hCf0O hCsw0_ge hDm3; omega
 have hC_tight :
     ((∀ u : Fin (Mf - 1), 3 ≤ (C_sw[u.val + 1]'(by clear * - u hCswl; omega)).deg →
         (C_sw[u.val + 1]'(by clear * - u hCswl; omega)).dF ≤ (C_sw[0]'(by clear * - hMf4 hCswl; omega)).dF) ∧
       Dmf + 1 ≤ (C_sw[0]'(by clear * - hMf4 hCswl; omega)).dF ∧
       ((∃ z ∈ B_sw, z.deg = 2) → ∀ it ∈ C_sw, it.deg ≤ (C_sw[0]'(by clear * - hMf4 hCswl; omega)).deg + 2)) ∨
     (∀ it ∈ C_sw, it.deg ≤ (C_sw[0]'(by clear * - hMf4 hCswl; omega)).deg) ∨
     ((B_sw[0]'(by clear * - hMf4 hBswl; omega)).deg = 3 → (C_sw[0]'(by clear * - hMf4 hCswl; omega)).deg = 3 →
       b₁ = 1 → (t - Mf) + q - 1 < 3 + (_a B_sw - (B_sw[0]'(by clear * - hMf4 hBswl; omega)).dF) + (C_sw[0]'(by clear * - hMf4 hCswl; omega)).dF) ∨
     ((Dmf - 1 ≤ (B_sw[0]'(by clear * - hMf4 hBswl; omega)).dF + (C_sw[0]'(by clear * - hMf4 hCswl; omega)).u1 ∧
         (Dmf - 1 ≤ (B_sw[0]'(by clear * - hMf4 hBswl; omega)).dF ∨
           ∀ u : Fin (Mf - 1), _m (C_sw[u.val + 1]'(by clear * - u hCswl; omega)) ≤
             _m (C_sw[0]'(by clear * - hMf4 hCswl; omega)) +
             ((B_sw[0]'(by clear * - hMf4 hBswl; omega)).dF + (C_sw[0]'(by clear * - hMf4 hCswl; omega)).u1 - 1 - (Dmf - 2)) + Dmf)) ∨
       4 ≤ (B_sw[0]'(by clear * - hMf4 hBswl; omega)).deg ∨
       4 ≤ (C_sw[0]'(by clear * - hMf4 hCswl; omega)).deg ∨
       (((∀ it ∈ B_sw, 3 ≤ it.deg) ∧ 3 ≤ c₁ + b₁ ∧
         ∀ u : Fin (Mf - 1), 3 ≤ (C_sw[u.val + 1]'(by clear * - u hCswl; omega)).deg →
           (C_sw[u.val + 1]'(by clear * - u hCswl; omega)).dF ≤ (C_sw[0]'(by clear * - hMf4 hCswl; omega)).dF) ∨
       (∃ u1 u2 : Fin (Mf - 1), u1 ≠ u2 ∧
         1 ≤ (B_sw[u1.val + 1]'(by clear * - u1 hBswl; omega)).dF ∧
         1 ≤ (B_sw[u2.val + 1]'(by clear * - u2 hBswl; omega)).dF))) := by
   by_cases hbig : (Cf[0]'(by clear * - hMf4 hCfl; omega)).dF + Dmf < (Cf[ic_max.val]'(by clear * - ic_max hCfl; omega)).dF
   · left
     refine ⟨fun u hu3 => ?_, ?_, fun _ it hit => ?_⟩
     · rcases List.getElem_of_mem (hCsw_sub _ (List.getElem_mem (l := C_sw) (n := u.val + 1) (by clear * - u hCswl; omega))) with ⟨j, hj, hj_eq⟩
       rw [hCsw0, ← hj_eq]; simp only [ic, hbig, ↓reduceIte]
       exact hicm_max ⟨j, by clear * - hj hCfl; omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; rw [hj_eq]; exact hu3⟩)
     · rw [hCsw0]; simp only [ic, hbig, ↓reduceIte]; clear * - hbig; omega
     · have hle4 := (hCfrng it (hCsw_sub it hit)).2; clear * - hle4 hic3; omega
   · right; left; intro it hit
     have hle4 := (hCfrng it (hCsw_sub it hit)).2
     rw [hCsw0]; simp only [ic, hbig, ↓reduceIte, hCf0]; exact hle4
 have hdom_or_strict : (∀ it ∈ B_sw, it.deg ≤ (B_sw[0]'(by clear * - hMf4 hBswl; omega)).deg) ∨
     ((Dmf - 1 ≤ (B_sw[0]'(by clear * - hMf4 hBswl; omega)).dF + (C_sw[0]'(by clear * - hMf4 hCswl; omega)).u1 ∧
         (Dmf - 1 ≤ (B_sw[0]'(by clear * - hMf4 hBswl; omega)).dF ∨
           ∀ u : Fin (Mf - 1), _m (C_sw[u.val + 1]'(by clear * - u hCswl; omega)) ≤
             _m (C_sw[0]'(by clear * - hMf4 hCswl; omega)) +
             ((B_sw[0]'(by clear * - hMf4 hBswl; omega)).dF + (C_sw[0]'(by clear * - hMf4 hCswl; omega)).u1 - 1 - (Dmf - 2)) + Dmf)) ∨
       4 ≤ (B_sw[0]'(by clear * - hMf4 hBswl; omega)).deg ∨
       4 ≤ (C_sw[0]'(by clear * - hMf4 hCswl; omega)).deg ∨
       (((∀ it ∈ B_sw, 3 ≤ it.deg) ∧ 3 ≤ c₁ + b₁ ∧
         ∀ u : Fin (Mf - 1), 3 ≤ (C_sw[u.val + 1]'(by clear * - u hCswl; omega)).deg →
           (C_sw[u.val + 1]'(by clear * - u hCswl; omega)).dF ≤ (C_sw[0]'(by clear * - hMf4 hCswl; omega)).dF) ∨
       (∃ u1 u2 : Fin (Mf - 1), u1 ≠ u2 ∧
         1 ≤ (B_sw[u1.val + 1]'(by clear * - u1 hBswl; omega)).dF ∧
         1 ≤ (B_sw[u2.val + 1]'(by clear * - u2 hBswl; omega)).dF))) := by
   by_cases hbig : (Cf[0]'(by clear * - hMf4 hCfl; omega)).dF + Dmf < (Cf[ic_max.val]'(by clear * - ic_max hCfl; omega)).dF
   · right; left
     refine ⟨?_, Or.inr (fun u => by
       by_cases hOp : 0 < _m (C_sw[u.val + 1]'(by clear * - u hCswl; omega))
       · have := (hCfO _ (hCsw_sub _ (List.getElem_mem _)) hOp).2.2; omega
       · omega)⟩
     rw [hBsw0, hCsw0]; simp only [ic, hbig, ↓reduceIte]
     have hspic := _c (Cf[ic_max.val]'(by clear * - ic_max hCfl; omega)) (fun q hq => (hCfops _ (List.getElem_mem _) q hq).1)
     have hsp0 := _c (Cf[0]'(by clear * - hMf4 hCfl; omega)) (fun q hq => (hCfops _ (List.getElem_mem _) q hq).1)
     have hOic0 : _m (Cf[ic_max.val]'(by clear * - ic_max hCfl; omega)) = 0 := by
       by_contra hne
       have h := hCfO _ (List.getElem_mem (l := Cf) (n := ic_max.val) (by clear * - ic_max hCfl; omega)) (by clear * - hne; omega)
       dsimp only [_b.u1] at hspic hsp0 hCf0u h; clear * - h hbig hspic hsp0 hCf0u hCf0O; omega
     dsimp only [_b.u1] at hspic hsp0 hCf0u ⊢; clear * - hib_u3 hbig hspic hsp0 hOic0 hCf0u hCf0O hu2_le hDm_le hDm3; omega
   · right; right; right; left
     rw [hCsw0]; simp only [ic, hbig, ↓reduceIte, hCf0]; omega
 have hCap0_alloc : Dmf + max (Dmf - 2) ((B_sw[0]'(by clear * - hMf4 hBswl; omega)).dF + (C_sw[0]'(by clear * - hMf4 hCswl; omega)).u1) ≤
     c₁ + b₁ + _a B_sw + _n C_sw := by
   rw [hBsw_ag.2.2.2.1, hCsw_ag.2.2.2.2.2, hBsw0, hCsw0]
   have hB_pair : (Bf[ib.val]'(by clear * - ib hBfl; omega)).dF + u3f ≤ _a Bf := by
     have hS3 : 1 < (Finset.univ.filter (fun k : Fin Mf => (Bf[k.val]'(by clear * - k hBfl; omega)).deg = 3)).card := by
       have hof : Bf = List.ofFn (fun k : Fin Mf => Bf[k.val]'(by clear * - k hBfl; omega)) := by
         apply List.ext_getElem (by simp [hBfl]); intro k hk _; simp
       have hlen : (Bf.filter (fun z => decide (z.deg = 3))).length =
           (Finset.univ.filter (fun k : Fin Mf => (Bf[k.val]'(by clear * - k hBfl; omega)).deg = 3)).card := by
         conv_lhs => rw [hof]
         rw [List.ofFn_eq_map, List.filter_map, List.length_map, ← List.toFinset_card_of_nodup ((List.nodup_finRange Mf).filter _)]
         congr 1; ext k; simp [Function.comp]
       clear * - hk3f hlen; omega
     rcases Finset.one_lt_card.mp hS3 with ⟨i1, hi1, i2, hi2, hne12⟩
     have hoth : ∃ j : Fin Mf, j ≠ ib ∧ (Bf[j.val]'(by clear * - j hBfl; omega)).deg = 3 := by
       by_cases h1 : i1 = ib
       · exact ⟨i2, fun h => hne12 (h1.trans h.symm), (Finset.mem_filter.mp hi2).2⟩
       · exact ⟨i1, h1, (Finset.mem_filter.mp hi1).2⟩
     rcases hoth with ⟨j, hj_ne, hj3⟩
     have hju := hu3f _ (List.getElem_mem _) hj3
     have hspj := _c (Bf[j.val]'(by clear * - j hBfl; omega)) (fun q hq => by rw [hBfop1 _ (List.getElem_mem _) q hq])
     have hof : _a Bf = ∑ k : Fin Mf, (Bf[k.val]'(by clear * - k hBfl; omega)).dF := by
       dsimp only [_a]; rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hBfl]); intro k hk _; simp
     rw [hof]
     have hle := Finset.sum_le_sum_of_subset (f := fun k : Fin Mf => (Bf[k.val]'(by clear * - k hBfl; omega)).dF)
       (Finset.subset_univ ({ib, j} : Finset (Fin Mf)))
     rw [Finset.sum_pair hj_ne.symm] at hle; clear * - hle hju hspj; omega
   have hC_pair : (Cf[ic.val]'(by clear * - ic hCfl; omega)).u1 + u2f ≤ _n Cf := by
     have hic_ne : ic ≠ ⟨Mf - 1, by clear * - hMf4; omega⟩ := by
       intro h; have := congrArg (fun k : Fin Mf => (Cf[k.val]'(by clear * - k hCfl; omega)).deg) h
       dsimp only at this; rw [hCfl2] at this; rw [hCsw0] at hic3; clear * - this hic3; omega
     have hlast_u := hu2f _ (List.getElem_mem (l := Cf) (n := Mf - 1) (by clear * - hMf4 hCfl; omega)) hCfl2
     have hof : _n Cf = ∑ k : Fin Mf, (Cf[k.val]'(by clear * - k hCfl; omega)).u1 := by
       dsimp only [_n]; rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hCfl]); intro k hk _; simp [_b.u1]
     rw [hof]
     have hle := Finset.sum_le_sum_of_subset (f := fun k : Fin Mf => (Cf[k.val]'(by clear * - k hCfl; omega)).u1)
       (Finset.subset_univ ({ic, ⟨Mf - 1, by clear * - hMf4; omega⟩} : Finset (Fin Mf)))
     rw [Finset.sum_pair hic_ne] at hle; dsimp only at hle; clear * - hle hlast_u; omega
   clear * - hCap0 hDm_le hB_pair hC_pair hb1_ge2 hc1; omega
 let j0 : Fin (Mf - 1) := ⟨0, by clear * - hMf4; omega⟩
 rcases _a5 (d := d) (d_00 := 0) (d_start := 0) (d_end := 0) (by clear * - hMf4; omega) hp2 hpq hq3 hqt hMt1' hMpq' hc1 hb1 hDm3
     B_sw C_sw hBswl hCswl (fun it hit => hBfall it (hBsw_sub it hit)) (fun it hit => hCfall it (hCsw_sub it hit))
     (fun it hit => hBfop1 it (hBsw_sub it hit)) (fun it hit => hCfops it (hCsw_sub it hit))
     (fun z hz h2 => Or.inl (by simp [_b.dF, hBf2cl z (hBsw_sub z hz) h2, _y]))
     hCap0_alloc
     (by rw [hBsw_ag.2.2.2.1, hCsw_ag.2.2.2.1]; exact hCap_df)
     (by rw [hCsw_ag.2.2.2.1]; clear * - hDc_ge; omega) hO_dom hC_tight hdom_or_strict
     (by rw [hBsw_ag.2.2.2.1]; exact hubBf) hna3' j0 j0 di ebi eci hdil hebl hecl
     hDm_hub
     (by rw [hdi_sum]; omega) (by dsimp only [eb0]; rw [hBsw0]; clear * - hib_deg3; omega)
     (by dsimp only [ec0]; clear * - hic3; omega) hpt hebt hect (fun h => by omega) (fun h => by omega)
     (by rw [hBsw_ag.2.2.2.1, hCsw_ag.2.2.2.1]; exact hsum_f') hcost_all
     (by rw [hBsw_ag.2.2.2.2, hCsw_ag.2.2.2.2.1]; exact hd') with ⟨x, y, z, hx, hy, hz, hxyz, htr⟩
 exact ⟨x, y, z, by rw [hx, hBsw_ag.2.2.2.2, hCsw_ag.2.2.2.2.1],
   by rw [hy, hBsw_ag.1, hBsw_ag.2.1, hCsw_ag.2.1],
   by rw [hz, hCsw_ag.1, hBsw_ag.2.2.1, hCsw_ag.2.2.1], hxyz, htr⟩

private lemma _av {d M p q t sr b₁ c₁ : ℕ}
   (hM4 : 4 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
   (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁)
   (bf cf : List _b) (hbfl : bf.length = M) (hcfl : cf.length = M)
   (hbflex : List.Pairwise _o bf) (hcflex : List.Pairwise _o cf)
   (hbf_all : ∀ it ∈ bf, it.valid true) (hcf_all : ∀ it ∈ cf, it.valid false)
   (hbf0 : (bf[0]'(by clear * - hM4 hbfl; omega)).deg = 4)
   (hcf0 : (cf[0]'(by clear * - hM4 hcfl; omega)).deg = 5)
   (hcf_last : (cf[M - 1]'(by clear * - hM4 hcfl; omega)).deg = 2)
   (hbf_att : ∀ it ∈ bf, ∀ op ∈ it.ops, ∃ x, op = S5Op.attachC x [])
   (hcf_att : ∀ it ∈ cf, ∀ op ∈ it.ops, ∃ x, op = S5Op.attachW x [])
   (hbf_d2_dirty : ∀ z ∈ bf, z.deg = 2 → z.ops ≠ [])
   (hbf_d2t : ∀ z ∈ bf, z.deg = 2 → z.ops ≠ [] → z.dF ≤ (bf[0]'(by clear * - hM4 hbfl; omega)).dF + 1)
   (hcf_d2_clean : ∀ z ∈ cf, z.deg = 2 → z.ops = [])
   (h3le : (bf.filter (fun z => decide (3 ≤ z.deg))).length ≤ (cf.filter (fun z => decide (3 ≤ z.deg))).length)
   (hs1 : (bf.map _b.deg).sum = (2 * M + 1) + sr + c₁)
   (hs2 : (bf.map _b.deg).sum + b₁ = (cf.map _b.deg).sum + c₁)
   (hsum_f : p + q + t = (2 * M + 1) + _a bf + _a cf + b₁ + c₁)
   (hsrc : sr + 3 ≤ M + c₁) (hsrb : sr + 3 ≤ M + b₁)
   (hub_b : 3 + sr + _n bf ≤ M + b₁) (hub_c : 3 + sr + _n cf ≤ M + c₁)
   (hover : _x bf cf < sr)
   (hd : d = p + q + t + sr + _g bf + _g cf) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x = t ::ₘ p ::ₘ q ::ₘ
       Multiset.replicate (sr + _g bf + _g cf) 1 ∧
     fullCycleType y = _r bf + _d bf + _d cf +
       Multiset.replicate b₁ 1 ∧
     fullCycleType z = _s cf + _e bf + _e cf +
       Multiset.replicate c₁ 1 ∧
     x * y * z = 1 ∧ Transitive x y z := by
 have hb_sym := (_O bf (fun it hit op hop => Or.inl (hbf_att it hit op hop))).1
 have hc_sym := (_O cf (fun it hit op hop => Or.inr (hcf_att it hit op hop))).1
 rcases _a6 bf hb_sym with ⟨hfl_bl, hfl_bdg, hfl_bdf, hfl_bds, hfl_bu1, hfl_ball, _, _, _⟩
 rcases _a6 cf hc_sym with ⟨hfl_cl, hfl_cdg, hfl_cdf, hfl_cds, hfl_cu1, _, hfl_call, _, _⟩
 apply _bm bf cf hb_sym hc_sym
 let B0 := cf.map _t
 let C0 := bf.map _t
 have hB0l : B0.length = M := by dsimp only [B0]; rw [hfl_cl, hcfl]
 have hC0l : C0.length = M := by dsimp only [C0]; rw [hfl_bl, hbfl]
 have hB0lex : List.Pairwise _o B0 := _b7 cf hcflex hc_sym
 have hC0lex : List.Pairwise _o C0 := _b7 bf hbflex hb_sym
 have hB0all : ∀ it ∈ B0, it.valid true := fun it hit => by
   rcases List.mem_map.mp hit with ⟨a, ha, rfl⟩; exact _aT a false (hcf_all a ha) (hc_sym a ha)
 have hC0all : ∀ it ∈ C0, it.valid false := fun it hit => by
   rcases List.mem_map.mp hit with ⟨a, ha, rfl⟩; exact _aT a true (hbf_all a ha) (hb_sym a ha)
 have hB0op1 : ∀ it ∈ B0, ∀ op ∈ it.ops, _j op = 1 := fun it hit op hop => by
   rcases List.mem_map.mp hit with ⟨a, ha, rfl⟩
   have hfl : ∀ (ops : List S5Op), (∀ q ∈ ops, ∃ x, q = S5Op.attachW x []) → ∀ q ∈ _E ops, _j q = 1 := by
     intro ops h; induction ops with
     | nil => intro _ hq; simp [_E] at hq
     | cons x xs ih =>
       intro q hq; rcases List.mem_cons.mp hq with rfl | hr
       · rcases h x (by simp) with ⟨v, rfl⟩; simp [_A, _E, _j, _y]
       · exact ih (fun y hy => h y (by simp [hy])) q hr
   exact hfl a.ops (hcf_att a ha) op hop
 have hC0op1 : ∀ it ∈ C0, ∀ op ∈ it.ops, _j op = 1 := fun it hit op hop => by
   rcases List.mem_map.mp hit with ⟨a, ha, rfl⟩
   have hfl : ∀ (ops : List S5Op), (∀ q ∈ ops, ∃ x, q = S5Op.attachC x []) → ∀ q ∈ _E ops, _j q = 1 := by
     intro ops h; induction ops with
     | nil => intro _ hq; simp [_E] at hq
     | cons x xs ih =>
       intro q hq; rcases List.mem_cons.mp hq with rfl | hr
       · rcases h x (by simp) with ⟨v, rfl⟩; simp [_A, _E, _j, _y]
       · exact ih (fun y hy => h y (by simp [hy])) q hr
   exact hfl a.ops (hbf_att a ha) op hop
 have hB0_O0 : ∀ it ∈ B0, _m it = 0 := fun it hit => (_G it (hB0op1 it hit)).1
 have hC0_O0 : ∀ it ∈ C0, _m it = 0 := fun it hit => (_G it (hC0op1 it hit)).1
 have hB00 : (B0[0]'(by clear * - hM4 hB0l; omega)).deg = 5 := by dsimp only [B0]; simp [_t, hcf0]
 have hC00 : (C0[0]'(by clear * - hM4 hC0l; omega)).deg = 4 := by dsimp only [C0]; simp [_t, hbf0]
 have hB0l2 : (B0[M - 1]'(by clear * - hM4 hB0l; omega)).deg = 2 := by dsimp only [B0]; simp [_t, hcf_last]
 have hB0pw := _z hB0lex
 have hC0pw := _z hC0lex
 have hB0rng : ∀ it ∈ B0, 2 ≤ it.deg ∧ it.deg ≤ 5 := fun it hit => by
   refine ⟨(hB0all it hit).1, ?_⟩
   rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
   cases i with
   | zero => clear * - hB00; omega
   | succ j => have := _l hB0pw (i := 0) (j := j + 1) (by omega) hi; clear * - this hB00; omega
 have hC0rng : ∀ it ∈ C0, 2 ≤ it.deg ∧ it.deg ≤ 4 := fun it hit => by
   refine ⟨(hC0all it hit).1, ?_⟩
   rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
   cases i with
   | zero => clear * - hC00; omega
   | succ j => have := _l hC0pw (i := 0) (j := j + 1) (by omega) hi; clear * - this hC00; omega
 have hs1_f : (B0.map _b.deg).sum = (2 * M + 1) + sr + b₁ := by dsimp only [B0]; rw [hfl_cdg]; clear * - hs1 hs2; omega
 have hs2_f : (B0.map _b.deg).sum + c₁ = (C0.map _b.deg).sum + b₁ := by dsimp only [B0, C0]; rw [hfl_cdg, hfl_bdg]; clear * - hs2; omega
 have hflt_eq : ∀ (p : ℕ → Bool) (L : List _b), ((L.map _t).filter (fun z => p z.deg)).length =
     (L.filter (fun z => p z.deg)).length := fun p L => by
   induction L with | nil => simp | cons a tl ihL => by_cases hp : p a.deg <;> simp [_t, hp, ihL]
 have h3le_f : (C0.filter (fun z => decide (3 ≤ z.deg))).length ≤ (B0.filter (fun z => decide (3 ≤ z.deg))).length := by
   dsimp only [B0, C0]; rw [hflt_eq (fun n => decide (3 ≤ n)) bf, hflt_eq (fun n => decide (3 ≤ n)) cf]; exact h3le
 have hdcap_fl : _x B0 C0 = _x bf cf := by
   have h1 := _U B0 C0 (by clear * - hM4; omega) hB0l hC0l (by clear * - hB00; omega) (by clear * - hC00; omega)
   have h2 := _U bf cf (by clear * - hM4; omega) hbfl hcfl (by clear * - hbf0; omega) (by clear * - hcf0; omega)
   have hzip : ((B0.map (fun it => it.deg - 2)).zip (C0.map (fun it => it.deg - 2))).map (fun p => min p.1 p.2) =
       ((bf.map (fun it => it.deg - 2)).zip (cf.map (fun it => it.deg - 2))).map (fun p => min p.1 p.2) := by
     apply List.ext_getElem (by clear * - hB0l hC0l hbfl hcfl; simp [hB0l, hC0l, hbfl, hcfl]); intro i hi _
     simp only [B0, C0, List.getElem_map, List.getElem_zip, _t]
     exact min_comm _ _
   rw [hzip] at h1; clear * - h1 h2; omega
 have hsr_gt_int0 : _v B0 C0 < sr := by
   have h1 : _x B0 C0 = _v B0 C0 + 1 := by
     dsimp only [_x, _v]
     cases hB : B0 with | nil => simp [hB] at hB0l; omega | cons b0 btl =>
     cases hC : C0 with | nil => simp [hC] at hC0l; omega | cons c0 ctl =>
       have hb0' : b0.deg = 5 := by simpa [hB] using hB00
       have hc0' : c0.deg = 4 := by simpa [hC] using hC00
       simp [hb0', hc0']; omega
   clear * - hover hdcap_fl h1; omega
 have h4le_f : (B0.filter (fun z => decide (4 ≤ z.deg))).length ≤ (C0.filter (fun z => decide (z.deg = 4))).length := by
   by_contra hgt
   have hlt : (C0.filter (fun z => decide (z.deg = 4))).length < (B0.filter (fun z => decide (4 ≤ z.deg))).length := by clear * - hgt; omega
   have h1 : ∀ (L1 L2 : List _b), L1.length = M → L2.length = M →
       List.Pairwise (fun a b : _b => b.deg ≤ a.deg) L1 → List.Pairwise (fun a b : _b => b.deg ≤ a.deg) L2 →
       (∀ it ∈ L1, 2 ≤ it.deg ∧ it.deg ≤ 5) → (∀ it ∈ L2, 2 ≤ it.deg ∧ it.deg ≤ 4) →
       (L2.filter (fun z => decide (3 ≤ z.deg))).length ≤ (L1.filter (fun z => decide (3 ≤ z.deg))).length →
       (L2.filter (fun z => decide (z.deg = 4))).length < (L1.filter (fun z => decide (4 ≤ z.deg))).length →
       (L2.map _b.deg).sum ≤ 2 * M + ((L1.zip L2).map (fun x : _b × _b => min (x.1.deg - 2) (x.2.deg - 2))).sum := by
     intro L1 L2 hL1 hL2 hpw1 hpw2 hr1 hr2 h3l h4l
     have hge_iff : ∀ (L : List _b) (hL : L.length = M) (hpw : List.Pairwise (fun a b : _b => b.deg ≤ a.deg) L)
         (t_d cnt : ℕ), (L.filter (fun z => decide (t_d ≤ z.deg))).length = cnt →
         ∀ i (hi : i < M), t_d ≤ (L[i]'(by clear * - hi hL; omega)).deg ↔ i < cnt := fun L hL hpw t_d cnt hcnt_eq i hi => by
       have hcnt : (Finset.univ.filter (fun k : Fin M => t_d ≤ (L[k.val]'(by clear * - k hL; omega)).deg)).card = cnt := by
         have hof : L = List.ofFn (fun k : Fin M => L[k.val]'(by clear * - k hL; omega)) := by
           apply List.ext_getElem (by simp [hL]); intro k hk _; simp
         rw [← hcnt_eq]; conv_rhs => rw [hof]
         rw [List.ofFn_eq_map, List.filter_map, List.length_map, ← List.toFinset_card_of_nodup ((List.nodup_finRange M).filter _)]
         congr 1; ext k; simp [Function.comp]
       constructor
       · intro ht
         have hsub : Finset.range (i + 1) ⊆ (Finset.univ.filter (fun k : Fin M => t_d ≤ (L[k.val]'(by clear * - k hL; omega)).deg)).map ⟨Fin.val, Fin.val_injective⟩ := by
           intro x hx; simp only [Finset.mem_range] at hx
           simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
           refine ⟨⟨x, by clear * - hx hi; omega⟩, ?_, rfl⟩
           by_cases he : x = i; subst he; exact ht
           exact le_trans ht (_l hpw (i := x) (j := i) (by clear * - hx he; omega) (by clear * - hi hL; omega))
         have hcard := Finset.card_le_card hsub; simp only [Finset.card_range, Finset.card_map, hcnt] at hcard; clear * - hcard; omega
       · intro hlt'; by_contra hlt_d
         have hsub : (Finset.univ.filter (fun k : Fin M => t_d ≤ (L[k.val]'(by clear * - k hL; omega)).deg)).map ⟨Fin.val, Fin.val_injective⟩ ⊆ Finset.range i := by
           intro x hx; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk] at hx
           rcases hx with ⟨k, hkd, rfl⟩; simp only [Finset.mem_range]
           by_contra hge
           have hle : i ≤ k.val := by clear * - hge; omega
           by_cases he : i = k.val; subst he; exact hlt_d hkd
           exact hlt_d (le_trans hkd (_l hpw (i := i) (j := k.val) (by clear * - hle he; omega) (by clear * - k hL; omega)))
         have hcard := Finset.card_le_card hsub; simp only [Finset.card_map, Finset.card_range, hcnt] at hcard; clear * - hcard hlt'; omega
     have h14 := hge_iff L1 hL1 hpw1 4 _ rfl
     have h13 := hge_iff L1 hL1 hpw1 3 _ rfl
     have h24 := hge_iff L2 hL2 hpw2 4 (L2.filter (fun z => decide (z.deg = 4))).length (by congr 1; apply List.filter_congr; intro z hz; have := (hr2 z hz).2; simp; omega)
     have h23 := hge_iff L2 hL2 hpw2 3 _ rfl
     have hsum_L2 : (L2.map _b.deg).sum = ∑ k : Fin M, (L2[k.val]'(by clear * - k hL2; omega)).deg := by
       rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hL2]); intro i hi _; simp
     have hsum_z : ((L1.zip L2).map (fun x : _b × _b => min (x.1.deg - 2) (x.2.deg - 2))).sum =
         ∑ k : Fin M, min ((L1[k.val]'(by clear * - k hL1; omega)).deg - 2) ((L2[k.val]'(by clear * - k hL2; omega)).deg - 2) := by
       rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hL1, hL2]); intro i hi _; simp
     rw [hsum_L2, hsum_z, show 2 * M = ∑ _k : Fin M, 2 by simp [Nat.mul_comm], ← Finset.sum_add_distrib]
     refine Finset.sum_le_sum (fun k _ => ?_)
     have h1k := hr1 _ (List.getElem_mem (l := L1) (n := k.val) (by clear * - k hL1; omega))
     have h2k := hr2 _ (List.getElem_mem (l := L2) (n := k.val) (by clear * - k hL2; omega))
     by_cases hc4 : 4 ≤ (L2[k.val]'(by clear * - k hL2; omega)).deg
     · have hlt2 := (h24 k.val k.isLt).mp hc4
       have hb4 := (h14 k.val k.isLt).mpr (by clear * - hlt2 h4l; omega)
       clear * - hc4 hb4 h2k; omega
     · by_cases hc3 : 3 ≤ (L2[k.val]'(by clear * - k hL2; omega)).deg
       · have hlt2 := (h23 k.val k.isLt).mp hc3
         have hb3 := (h13 k.val k.isLt).mpr (by clear * - hlt2 h3l; omega)
         clear * - hc4 hc3 hb3 h2k; omega
       · clear * - hc3 h2k; omega
   have hsum_le := h1 B0 C0 hB0l hC0l hB0pw hC0pw hB0rng hC0rng h3le_f hlt
   have hall_eq : _x B0 C0 + 1 = ((B0.zip C0).map (fun x : _b × _b => min (x.1.deg - 2) (x.2.deg - 2))).sum := by
     dsimp only [_x, _v]
     cases hB : B0 with | nil => simp [hB] at hB0l; omega | cons b0 btl =>
     cases hC : C0 with | nil => simp [hC] at hC0l; omega | cons c0 ctl =>
       have hb0' : b0.deg = 5 := by simpa [hB] using hB00
       have hc0' : c0.deg = 4 := by simpa [hC] using hC00
       simp [hb0', hc0']; omega
   clear * - hsum_le hall_eq hs1_f hs2_f hover hdcap_fl hc1; omega
 have hca2_ub : 3 + sr + (C0.filter (fun z => decide (z.deg = 2))).length ≤ M + b₁ := by
   have ha2_le : (C0.filter (fun z => decide (z.deg = 2))).length ≤ _n bf := by
     dsimp only [C0]; rw [hflt_eq (fun n => decide (n = 2)) bf]
     have h1 : ∀ L : List _b, (∀ z ∈ L, z.deg = 2 → z.ops ≠ []) →
         (∀ it ∈ L, ∀ op ∈ it.ops, ∃ x, op = S5Op.attachC x []) →
         (L.filter (fun z => decide (z.deg = 2))).length ≤ _n L := by
       intro L; induction L with | nil => intro _ _; simp [_n] | cons a tl ihL =>
         intro hd2 hatt; have ihr := ihL (fun z hz => hd2 z (List.mem_cons_of_mem a hz)) (fun it hit => hatt it (List.mem_cons_of_mem a hit))
         dsimp only [_n] at ihr
         simp only [List.filter_cons, _n, List.map_cons, List.sum_cons, decide_eq_true_eq]
         by_cases h2 : a.deg = 2
         · have hne := hd2 a (by simp) h2
           have hu1 : 1 ≤ _D a := by
             cases hops : a.ops with
             | nil => exact absurd hops hne
             | cons q r =>
               rcases hatt a (by simp) q (by simp [hops]) with ⟨x, rfl⟩
               simp [_D, hops, _j, _y]
           simp [h2]; clear * - ihr hu1; omega
         · simp [h2]; clear * - ihr; omega
     exact h1 bf hbf_d2_dirty hbf_att
   clear * - ha2_le hub_b; omega
 have hubB0 : 3 + sr + _a B0 ≤ M + c₁ := by
   dsimp only [B0]; rw [hfl_cdf]
   have h1 := (_O cf (fun it hit op hop => Or.inr (hcf_att it hit op hop))).2
   clear * - hub_c h1; omega
 let u0c := (C0[0]'(by clear * - hM4 hC0l; omega)).u1
 have hC0_u1_eq : ∀ it ∈ C0, it.dF = it.u1 := fun it hit => by
   have hsp := _c it (fun q hq => by rw [hC0op1 it hit q hq])
   rw [hC0_O0 it hit] at hsp; clear * - hsp; omega
 rcases _aB M (u0c := u0c) (u3_max := 0) (u2_max := 0) B0 C0 le_rfl hM4 hc1 hb1 le_rfl
     hB0l hC0l hB0lex hC0lex hB0all hC0all hB0rng hB00 hB0l2
     (fun z hz h2 => by rcases List.mem_map.mp hz with ⟨a, ha, rfl⟩; simp only [_t] at h2 ⊢; simp [hcf_d2_clean a ha h2, _E])
     hB0op1 hC0rng hC00 rfl (hC0_O0 _ (List.getElem_mem _)) (fun it hit _ => hC0_O0 it hit)
     (fun it hit op hop => by rw [hC0op1 it hit op hop]; omega)
     (fun it hit hO => by exfalso; rw [hC0_O0 it hit] at hO; omega)
     (fun z hz h2 => by
       rcases List.mem_map.mp hz with ⟨a, ha, rfl⟩
       simp only [_t] at h2
       have hne := hbf_d2_dirty a ha h2
       have hle := hbf_d2t a ha h2 hne
       have ha_u1 : (_t a).u1 = a.dF := by
         have h1 := hC0_u1_eq (_t a) (List.mem_map_of_mem ha)
         have h2' : (_t a).dF = a.dF := by
           have := (_a6 [a] (fun x hx => by rcases List.mem_singleton.mp hx with rfl; exact hb_sym _ ha)).2.2.1
           simpa [_a] using this
         clear * - h1 h2'; omega
       have h0_u1 : u0c = (bf[0]'(by clear * - hM4 hbfl; omega)).dF := by
         dsimp only [u0c, C0]
         have h1 := hC0_u1_eq (_t (bf[0]'(by clear * - hM4 hbfl; omega))) (List.mem_map_of_mem (List.getElem_mem _))
         have h2' : (_t (bf[0]'(by clear * - hM4 hbfl; omega))).dF = (bf[0]'(by clear * - hM4 hbfl; omega)).dF := by
           have := (_a6 [bf[0]'(by clear * - hM4 hbfl; omega)] (fun x hx => by rcases List.mem_singleton.mp hx with rfl; exact hb_sym _ (List.getElem_mem _))).2.2.1
           simpa [_a] using this
         simp only [List.getElem_map]; clear * - h1 h2'; omega
       have hpos : 1 ≤ a.dF := by
         cases hops : a.ops with
         | nil => exact absurd hops hne
         | cons q r =>
           rcases hbf_att a ha q (by simp [hops]) with ⟨x, rfl⟩
           simp [_b.dF, hops, _y, _j]
       exact ⟨hC0_O0 _ (List.mem_map_of_mem ha), by rw [ha_u1]; exact hpos, by rw [ha_u1, h0_u1]; exact hle⟩)
     (fun _ _ _ => Nat.zero_le _) (fun _ _ _ => Nat.zero_le _) (Or.inl (by omega))
     h3le_f h4le_f hca2_ub hubB0 hs1_f hs2_f hsrb hsrc (by clear * - hsr_gt_int0; omega)
     (fun heq => by exfalso; clear * - heq hsr_gt_int0; omega) with
   ⟨Bf, Cf, Mf, srf, Dmf, u3f, u2f, hMf4, hMfle, hBfl, hCfl, hDmf1, hBflex, hCflex, hBfall, hCfall,
    hBfrng, hBf0, hBfl2, hBf2cl, hBfop1, hCfrng, hCf0, hCf0u, hCf0O, hCfops, hCfO, hCfd2, hCfl2,
    hk3f, hu3f, hu2f, hDmf_inv, hubBf, hs1f, hs2f, hwmf, hcmf, hdsf, hdff, hsrcf, hsrbf, hb1_ge2, hdonef⟩
 have hsum_f' : p + q + t = (2 * Mf + 1) + _a Bf + _a Cf + c₁ + b₁ := by
   have h0 : _a B0 + _a C0 = _a cf + _a bf := by dsimp only [B0, C0]; rw [hfl_cdf, hfl_bdf]
   clear * - hsum_f hdff h0; omega
 have hd' : d = p + q + t + srf + _g Bf + _g Cf := by
   have h0 : _g B0 + _g C0 = _g cf + _g bf := by dsimp only [B0, C0]; rw [hfl_cds, hfl_bds]
   clear * - hd hdsf h0; omega
 have hsr_all : srf ≤ _x Bf Cf := by
   have h1 : _x Bf Cf = _v Bf Cf + 1 := by
     dsimp only [_x, _v]
     cases hB : Bf with | nil => simp [hB] at hBfl; omega | cons b0 btl =>
     cases hC : Cf with | nil => simp [hC] at hCfl; omega | cons c0 ctl =>
       have hb0' : b0.deg = 5 := by simpa [hB] using hBf0
       have hc0' : c0.deg = 4 := by simpa [hC] using hCf0
       simp [hb0', hc0']; omega
   clear * - hdonef h1; omega
 have hsol : ∃ x y z : Perm (Fin d),
     fullCycleType x = t ::ₘ p ::ₘ q ::ₘ Multiset.replicate (srf + _g Bf + _g Cf) 1 ∧
     fullCycleType y = _r Bf + _d Bf + _d Cf + Multiset.replicate c₁ 1 ∧
     fullCycleType z = _s Cf + _e Bf + _e Cf + Multiset.replicate b₁ 1 ∧
     x * y * z = 1 ∧ Transitive x y z := by
   by_cases hDm2 : Dmf ≤ 2
   · have hna3' : ¬ ((∀ it ∈ Bf, it.deg = 3) ∧ (∀ it ∈ Cf, it.deg = 3) ∧ srf = Mf - 2 ∧ c₁ = 1 ∧ b₁ = 1) := by
       rintro ⟨h1, _⟩; have := h1 _ (List.getElem_mem (l := Bf) (n := 0) (by clear * - hMf4 hBfl; omega)); clear * - this hBf0; omega
     exact _V (by clear * - hMf4; omega) hp2 hpq hq3 hqt hc1 hb1 Bf Cf hBfl hCfl
       hBflex hCflex hBfall (by clear * - hBf0; omega) hCfall (by clear * - hCf0; omega)
       (fun it hit op hop => by rw [hBfop1 it hit op hop]; omega)
       (fun it hit op hop => le_trans (hCfops it hit op hop).2 hDm2)
       hs1f hs2f hsum_f' hsrcf hsrbf
       (fun i hi h2 => by simp [_b.dF, hBf2cl _ (List.getElem_mem (l := Bf) (n := i) (by clear * - hi hBfl; omega)) h2, _y])
       (fun i hi h2 => by
         have hne : i ≠ 0 := fun h0 => by subst h0; clear * - h2 hCf0; omega
         have hle := (hCfd2 _ (List.getElem_mem (l := Cf) (n := i) (by clear * - hi hCfl; omega)) h2).2.2
         have hO0 := (hCfd2 _ (List.getElem_mem (l := Cf) (n := i) (by clear * - hi hCfl; omega)) h2).1
         have hspi := _c (Cf[i]'(by clear * - hi hCfl; omega)) (fun q hq => (hCfops _ (List.getElem_mem _) q hq).1)
         have hsp0 := _c (Cf[0]'(by clear * - hMf4 hCfl; omega)) (fun q hq => (hCfops _ (List.getElem_mem _) q hq).1)
         have h2s : (Cf[0]'(by clear * - hMf4 hCfl; omega)).dF + (Cf[i]'(by clear * - hi hCfl; omega)).dF ≤ _a Cf := by
           have h1 : (Cf.map _b.dF).sum = ∑ k : Fin Mf, (Cf[k.val]'(by clear * - k hCfl; omega)).dF := by
             rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hCfl]); intro k hk _; simp
           dsimp only [_a]; rw [h1]
           have hle' := Finset.sum_le_sum_of_subset (f := fun k : Fin Mf => (Cf[k.val]'(by clear * - k hCfl; omega)).dF)
             (Finset.subset_univ ({⟨0, by clear * - hMf4; omega⟩, ⟨i, hi⟩} : Finset (Fin Mf)))
           rw [Finset.sum_pair (fun h => hne (congrArg Fin.val h).symm)] at hle'; exact hle'
         clear * - h2s hle hO0 hspi hsp0 hCf0u hCf0O; omega)
       (Or.inl (fun it hit h2 => by simp [_b.dF, hBf2cl it hit h2, _y]))
       (fun _ ⟨h3, _⟩ => by clear * - h3 hBf0; omega) hna3' (Or.inl hsr_all) hd'
   · have hDm3 : 3 ≤ Dmf := by clear * - hDm2; omega
     by_cases hlow : Mf + 1 ≤ t ∧ Mf ≤ p + q - 2
     swap
     · exact _a0 (by clear * - hMf4; omega) hp2 hpq hq3 hqt hlow hc1 hb1
         Bf Cf hBfl hCfl hBflex hCflex hBfall (by clear * - hBf0; omega) hCfall (by clear * - hCf0; omega)
         (fun _ ⟨h3, _⟩ => by clear * - h3 hBf0; omega) hs1f hs2f hsum_f' hsrcf hsrbf (Or.inl hsr_all) hd'
     rcases hlow with ⟨hMt1', hMpq'⟩
     rcases hDmf_inv.resolve_left hDm2 with ⟨hDm_le, hu2_le, hDm_ex⟩
     exact _ai hMf4 hp2 hpq hq3 hqt hMt1' hMpq' hb1 hb1_ge2 hc1 hDm3
       Bf Cf hBfl hCfl hCflex hBfall hCfall hBfrng hBf0 hBfl2 hBf2cl hBfop1 hCfrng hCf0 hCf0u hCf0O
       hCfops hCfO hCfd2 hCfl2 hk3f hu3f hu2f hDm_le hu2_le hDm_ex hubBf hs1f hs2f hsum_f' hdonef hd'
 rcases hsol with ⟨x, y, z, hx, hy, hz, hxyz, htr⟩
 exact ⟨x, y, z, by rw [hx, hdsf], by rw [hy, hwmf], by rw [hz, hcmf], hxyz, htr⟩

end

private lemma _ag (w : Bool) (L : List (ℕ × List ℕ))
   (h0 : L.countP (fun z => z.1 == 2 && !z.2.isEmpty) = 0) :
   ∀ z ∈ L.map (_q w), z.deg = 2 → z.ops = [] := by
 intro z hz hz2
 rcases List.mem_map.mp hz with ⟨r, hr, rfl⟩
 have hcp := List.countP_eq_zero.mp h0 r hr
 have hr2 : r.1 = 2 := hz2
 have hnil : r.2 = [] := by
   cases hrc : r.2 with
   | nil => rfl
   | cons x xs => simp [hr2, hrc] at hcp
 exact (_p w r).2.1.mpr hnil

private lemma _bb (w : Bool) (L : List (ℕ × List ℕ))
   (hex : ∃ z ∈ L.map (_q w), z.deg = 2 ∧ z.ops ≠ []) :
   0 < L.countP (fun z => z.1 == 2 && !z.2.isEmpty) := by
 rcases hex with ⟨z, hz, hz2, hzne⟩
 rcases List.mem_map.mp hz with ⟨r, hr, rfl⟩
 have hr2 : r.1 = 2 := hz2
 have hrne : r.2 ≠ [] := fun h0 => hzne ((_p w r).2.1.mpr h0)
 by_contra hle
 have h0 : L.countP (fun z => z.1 == 2 && !z.2.isEmpty) = 0 := by omega
 have hcp := List.countP_eq_zero.mp h0 r hr
 cases hrc : r.2 with
 | nil => exact hrne hrc
 | cons x xs => simp [hr2, hrc] at hcp

private lemma _b3 (w : Bool) (L : List (ℕ × List ℕ))
   (hpos : 0 < L.countP (fun z => z.1 == 2 && !z.2.isEmpty)) :
   ∃ z ∈ L.map (_q w), z.deg = 2 ∧ z.ops ≠ [] := by
 induction L with
 | nil => simp at hpos
 | cons r tl ih =>
   simp only [List.countP_cons] at hpos
   cases hb : (r.1 == 2 && !r.2.isEmpty)
   · simp only [hb] at hpos
     rcases ih hpos with ⟨z, hz, h2, hne⟩
     exact ⟨z, List.mem_cons_of_mem _ hz, h2, hne⟩
   · simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hb
     exact ⟨_q w r, List.mem_cons_self, hb.1, fun h0 => hb.2 ((_p w r).2.1.mp h0)⟩

private lemma _ah (w : Bool) (L : List (ℕ × List ℕ)) :
   ((L.map (_q w)).filter (fun z => decide (3 ≤ z.deg))).length =
   L.countP (fun z => decide (3 ≤ z.1)) := by
 induction L with
 | nil => rfl
 | cons r tl ih =>
   simp only [List.map_cons, List.filter_cons, List.countP_cons, _q]
   by_cases h3 : 3 ≤ r.1 <;> simp [h3, ih]

theorem main : H1 → H2 → H3 → H4 → OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1.H1 := by
 intro hH1 hH2 hH3 hH4 p q t sr b₁ c₁ bF cF
 dsimp only
 intro hM4 hp2 hpq hq3 hqt hb1 hc1 hcFl hokb hokc hbH3 hcH3 hbgap hcgap hs1 hs2 hsumf hubb hubc hover
   hb4_f _ hcL2_f hone2 hbd2t hcd2t _ hcb_g _ hcase
 have : Fact H1 := ⟨hH1⟩
 have : Fact H2 := ⟨hH2⟩
 have : Fact H3 := ⟨hH3⟩
 have : Fact H4 := ⟨hH4⟩
 set M := bF.length
 let bf := bF.map (_q true)
 let cf := cF.map (_q false)
 rcases _aG true bF with ⟨hbfl0, hbfdeg, hbfdf, hbfu1, hbfds, hbfw, _⟩
 rcases _aG false cF with ⟨hcfl0, hcfdeg, hcfdf, hcfu1, hcfds, _, hcfc⟩
 rcases hbfw rfl with ⟨hbfwms, hbfbext0, hbfcext⟩
 rcases hcfc rfl with ⟨hcfcms, hcfbext, hcfcext0⟩
 have hbfl : bf.length = M := hbfl0
 have hcfl : cf.length = M := by rw [hcfl0, hcFl]
 have hbflex : List.Pairwise _o bf := by
   dsimp only [bf]; rw [List.pairwise_map]
   exact hokb.1.imp (fun {u v} h => by
     have pu := _p true u; have pv := _p true v
     dsimp only [_o]; rw [pu.1, pv.1, pu.2.2.1, pv.2.2.1]; exact h)
 have hcflex : List.Pairwise _o cf := by
   dsimp only [cf]; rw [List.pairwise_map]
   exact hokc.1.imp (fun {u v} h => by
     have pu := _p false u; have pv := _p false v
     dsimp only [_o]; rw [pu.1, pv.1, pu.2.2.1, pv.2.2.1]; exact h)
 have hbf_all : ∀ it ∈ bf, it.valid true := fun it hit => by
   rcases List.mem_map.mp hit with ⟨r, hr, rfl⟩
   exact (_p true r).2.2.2.2.2.2.2.1 (hokb.2.1 r hr).1 (hokb.2.1 r hr).2
 have hcf_all : ∀ it ∈ cf, it.valid false := fun it hit => by
   rcases List.mem_map.mp hit with ⟨r, hr, rfl⟩
   exact (_p false r).2.2.2.2.2.2.2.1 (hokc.2.1 r hr).1 (hokc.2.1 r hr).2
 have hbH_eq : bF.headD (0, []) = bF[0]'(by clear * - hM4; omega) := _bc bF (0, []) (by clear * - hM4; omega)
 have hcH_eq : cF.headD (0, []) = cF[0]'(by rw [hcFl]; clear * - hM4; omega) := _bc cF (0, []) (by rw [hcFl]; clear * - hM4; omega)
 have hbL_eq : bF.getLastD (0, []) = bF[M - 1]'(by clear * - hM4; omega) := _aZ bF (0, []) (by clear * - hM4; omega)
 have hcL_eq : cF.getLastD (0, []) = cF[M - 1]'(by rw [hcFl]; clear * - hM4; omega) := by
   have h := _aZ cF (0, []) (by rw [hcFl]; clear * - hM4; omega); simpa [hcFl] using h
 have hbf0 : 3 ≤ (bf[0]'(by clear * - hbfl hM4; omega)).deg := by rw [hbH_eq] at hbH3; simpa [bf, _q] using hbH3
 have hcf0 : 3 ≤ (cf[0]'(by clear * - hcfl hM4; omega)).deg := by rw [hcH_eq] at hcH3; simpa [cf, _q] using hcH3
 have hbf_att : ∀ it ∈ bf, ∀ op ∈ it.ops, ∃ x, op = S5Op.attachC x [] := fun it hit op hop => by
   rcases List.mem_map.mp hit with ⟨r, hr, rfl⟩
   simpa using (_p true r).2.2.2.2.2.2.2.2 op hop
 have hcf_att : ∀ it ∈ cf, ∀ op ∈ it.ops, ∃ x, op = S5Op.attachW x [] := fun it hit op hop => by
   rcases List.mem_map.mp hit with ⟨r, hr, rfl⟩
   simpa using (_p false r).2.2.2.2.2.2.2.2 op hop
 have hbf_gap : ∀ it ∈ bf, it.ops ≠ [] → (bf[0]'(by clear * - hbfl hM4; omega)).deg ≤ it.deg + (cf[M - 1]'(by clear * - hcfl hM4; omega)).deg := by
   intro it hit hne; rcases List.mem_map.mp hit with ⟨r, hr, rfl⟩
   have hrne : r.2 ≠ [] := fun h0 => hne ((_p true r).2.1.mpr h0)
   have h := hbgap r hr hrne; rw [hbH_eq, hcL_eq] at h; simpa [bf, cf, _q] using h
 have hcf_gap : ∀ it ∈ cf, it.ops ≠ [] → (cf[0]'(by clear * - hcfl hM4; omega)).deg ≤ it.deg + (bf[M - 1]'(by clear * - hbfl hM4; omega)).deg := by
   intro it hit hne; rcases List.mem_map.mp hit with ⟨r, hr, rfl⟩
   have hrne : r.2 ≠ [] := fun h0 => hne ((_p false r).2.1.mpr h0)
   have h := hcgap r hr hrne; rw [hcH_eq, hbL_eq] at h; simpa [bf, cf, _q] using h
 have hbf_d2 : ∀ z ∈ bf, z.deg = 2 → z.dF = 0 ∨ ∃ w ∈ bf.erase z, z.dF ≤ w.dF + 1 := by
   intro z hz hz2; rcases List.mem_map.mp hz with ⟨r, hr, rfl⟩
   have pr := _p true r
   rcases hokb.2.2 r hr hz2 with hnil | ⟨w, hw, hw3, hwle⟩
   · left; rw [pr.2.2.1, hnil]; rfl
   · right
     have pw := _p true w
     have hne : _q true w ≠ _q true r := fun heq => by
       have := congrArg _b.deg heq; simp [_q] at this; omega
     exact ⟨_q true w, (List.mem_erase_of_ne hne).mpr (List.mem_map_of_mem hw), by rw [pr.2.2.1, pw.2.2.1]; exact hwle⟩
 have hcf_d2 : ∀ z ∈ cf, z.deg = 2 → z.dF = 0 ∨ ∃ w ∈ cf.erase z, z.dF ≤ w.dF + 1 := by
   intro z hz hz2; rcases List.mem_map.mp hz with ⟨r, hr, rfl⟩
   have pr := _p false r
   rcases hokc.2.2 r hr hz2 with hnil | ⟨w, hw, hw3, hwle⟩
   · left; rw [pr.2.2.1, hnil]; rfl
   · right
     have pw := _p false w
     have hne : _q false w ≠ _q false r := fun heq => by
       have := congrArg _b.deg heq; simp [_q] at this; omega
     exact ⟨_q false w, (List.mem_erase_of_ne hne).mpr (List.mem_map_of_mem hw), by rw [pr.2.2.1, pw.2.2.1]; exact hwle⟩
 have hbf_d2t : ∀ z ∈ bf, z.deg = 2 → z.ops ≠ [] → (bf[0]'(by clear * - hbfl hM4; omega)).deg = 2 + (cf[M - 1]'(by clear * - hcfl hM4; omega)).deg →
     z.dF ≤ (bf[0]'(by clear * - hbfl hM4; omega)).dF + 1 := by
   intro z hz hz2 hzne heq; rcases List.mem_map.mp hz with ⟨r, hr, rfl⟩
   have pr := _p true r
   have hrne : r.2 ≠ [] := fun h0 => hzne (pr.2.1.mpr h0)
   have h1 := hbd2t r hr hz2 hrne (by rw [hbH_eq, hcL_eq]; simpa [bf, cf, _q] using heq)
   rw [hbH_eq] at h1
   have p0 := _p true (bF[0]'(by clear * - hM4; omega))
   simp only [bf, List.getElem_map]; rw [pr.2.2.1, p0.2.2.1]; exact h1
 have hcf_d2t : ∀ z ∈ cf, z.deg = 2 → z.ops ≠ [] → (cf[0]'(by clear * - hcfl hM4; omega)).deg = 2 + (bf[M - 1]'(by clear * - hbfl hM4; omega)).deg →
     z.dF ≤ (cf[0]'(by clear * - hcfl hM4; omega)).dF + 1 := by
   intro z hz hz2 hzne heq; rcases List.mem_map.mp hz with ⟨r, hr, rfl⟩
   have pr := _p false r
   have hrne : r.2 ≠ [] := fun h0 => hzne (pr.2.1.mpr h0)
   have h1 := hcd2t r hr hz2 hrne (by rw [hcH_eq, hbL_eq]; simpa [bf, cf, _q] using heq)
   rw [hcH_eq] at h1
   have p0 := _p false (cF[0]'(by rw [hcFl]; clear * - hM4; omega))
   simp only [cf, List.getElem_map]; rw [pr.2.2.1, p0.2.2.1]; exact h1
 have hone2f : (∀ z ∈ bf, z.deg = 2 → z.ops = []) ∨ (∀ z ∈ cf, z.deg = 2 → z.ops = []) := by
   rcases hone2 with hb0 | hc0
   · exact Or.inl (_ag true bF hb0)
   · exact Or.inr (_ag false cF hc0)
 have hs1' : (bf.map _b.deg).sum = (2 * M + 1) + sr + c₁ := by rw [hbfdeg]; exact hs1
 have hs2' : (bf.map _b.deg).sum + b₁ = (cf.map _b.deg).sum + c₁ := by rw [hbfdeg, hcfdeg]; exact hs2
 have hsumf' : p + q + t = (2 * M + 1) + _a bf + _a cf + b₁ + c₁ := by rw [hbfdf, hcfdf]; exact hsumf
 have hub_b' : 3 + sr + _n bf ≤ M + b₁ := by rw [hbfu1]; exact hubb
 have hub_c' : 3 + sr + _n cf ≤ M + c₁ := by rw [hcfu1]; exact hubc
 have hsrc' : sr + 3 ≤ M + c₁ := by clear * - hub_c'; omega
 have hsrb' : sr + 3 ≤ M + b₁ := by clear * - hub_b'; omega
 have hover' : _x bf cf < sr := by
   have h1 : bF.map (·.1 - 2) = bf.map (fun it => it.deg - 2) := by
     have hL : bF.map (·.1 - 2) = (bF.map (·.1)).map (· - 2) := by simp [List.map_map, Function.comp_def]
     have hR : bf.map (fun it => it.deg - 2) = (bf.map _b.deg).map (· - 2) := by simp [List.map_map, Function.comp_def]
     rw [hL, hR, hbfdeg]
   have h2 : cF.map (·.1 - 2) = cf.map (fun it => it.deg - 2) := by
     have hL : cF.map (·.1 - 2) = (cF.map (·.1)).map (· - 2) := by simp [List.map_map, Function.comp_def]
     have hR : cf.map (fun it => it.deg - 2) = (cf.map _b.deg).map (· - 2) := by simp [List.map_map, Function.comp_def]
     rw [hL, hR, hcfdeg]
   rw [h1, h2, ← _U bf cf (by clear * - hM4; omega) hbfl hcfl hbf0 hcf0, Nat.add_sub_cancel] at hover
   exact hover

 have hBp := _O bf (fun it hit op hop => Or.inl (hbf_att it hit op hop))
 have hCp := _O cf (fun it hit op hop => Or.inr (hcf_att it hit op hop))
 have hBpw := _z hbflex
 have hB4 : (bf[0]'(by clear * - hbfl hM4; omega)).deg = 4 := by rw [hbH_eq] at hb4_f; simpa [bf, _q] using hb4_f
 have hcL2 : (cf[M - 1]'(by clear * - hcfl hM4; omega)).deg = 2 := by rw [hcL_eq] at hcL2_f; simpa [cf, _q] using hcL2_f
 have hcb_d2g : (∃ z ∈ cf, z.deg = 2 ∧ z.ops ≠ []) →
     ∀ w ∈ bf, w.ops ≠ [] → (cf[0]'(by clear * - hcfl hM4; omega)).deg ≤ w.deg + 1 ∨
       (cf[0]'(by clear * - hcfl hM4; omega)).deg ≤ (bf[0]'(by clear * - hbfl hM4; omega)).deg := fun hex w hw hwne => by
   rcases List.mem_map.mp hw with ⟨r, hr, rfl⟩
   have hrne : r.2 ≠ [] := fun h0 => hwne ((_p true r).2.1.mpr h0)
   have h := hcb_g (_bb false cF hex) r hr hrne
   rw [hbH_eq, hcH_eq] at h; simpa [bf, cf, _q] using h
 have hres : ∃ x y z : Perm (Fin (p + q + t + sr + _g bf + _g cf)),
     fullCycleType x = t ::ₘ p ::ₘ q ::ₘ replicate (sr + _g bf + _g cf) 1 ∧
     fullCycleType y = _r bf + _d bf + _d cf + replicate b₁ 1 ∧
     fullCycleType z = _s cf + _e bf + _e cf + replicate c₁ 1 ∧
     x * y * z = 1 ∧ Transitive x y z := by
   rcases hcase with ⟨hn2c_pos, hbL4_f, hc6_f⟩ | ⟨hn2c0, hc5_f, hbL2_f, hbLne_f, h3le_f⟩
   · have hC6 : (cf[0]'(by clear * - hcfl hM4; omega)).deg = 6 := by rw [hcH_eq] at hc6_f; simpa [cf, _q] using hc6_f
     have hxb4 : (bf[M - 1]'(by clear * - hbfl hM4; omega)).deg = 4 := by rw [hbL_eq] at hbL4_f; simpa [bf, _q] using hbL4_f
     have hbf_eq4 : ∀ it ∈ bf, it.deg = 4 := fun it hit => by
       rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
       have hhi : (bf[i]'hi).deg ≤ 4 := by
         cases i with | zero => exact le_of_eq hB4 | succ j =>
           have := _l hBpw (i := 0) (j := j + 1) (by omega) hi; clear * - this hB4; omega
       have hlo : 4 ≤ (bf[i]'hi).deg := by
         by_cases he : i = M - 1
         · subst he; exact le_of_eq hxb4.symm
         · have := _l hBpw (i := i) (j := M - 1) (by clear * - hi he hbfl; omega) (by clear * - hM4 hbfl; omega); clear * - this hxb4; omega
       clear * - hhi hlo; omega
     have hdir_c2 := _b3 false cF hn2c_pos
     have hbf_cl : ∀ it ∈ bf, it.deg = 4 ∧ it.ops = [] := fun it hit => ⟨hbf_eq4 it hit, by
       by_contra hne
       have := hcb_d2g hdir_c2 it hit hne
       have h4 := hbf_eq4 it hit; clear * - this h4 hB4 hC6; omega⟩
     exact _aP hM4 hp2 hpq hq3 hqt hb1 hc1 bf cf hbfl hcfl
       hbflex hcflex hbf_all hcf_all hbf_cl hC6 hCp.2.1
       (fun z hz h2 hne => hcf_d2t z hz h2 hne (by rw [hC6, hxb4]))
       hs1' hs2' hsumf' hsrc' hsrb' hub_c' rfl
   · have hC5 : (cf[0]'(by clear * - hcfl hM4; omega)).deg = 5 := by rw [hcH_eq] at hc5_f; simpa [cf, _q] using hc5_f
     have hxb2 : (bf[M - 1]'(by clear * - hbfl hM4; omega)).deg = 2 := by rw [hbL_eq] at hbL2_f; simpa [bf, _q] using hbL2_f
     have hb_tail_ne : (bf[M - 1]'(by clear * - hbfl hM4; omega)).ops ≠ [] := by
       rw [hbL_eq] at hbLne_f; intro h0
       exact hbLne_f ((_p true _).2.1.mp (by simpa [bf] using h0))
     have hbf_d2_dirty : ∀ z ∈ bf, z.deg = 2 → z.ops ≠ [] := fun z hz h2 => by
       rcases List.getElem_of_mem hz with ⟨i, hi, rfl⟩
       have hd_tail : 1 ≤ (bf[M - 1]'(by clear * - hM4 hbfl; omega)).dF := by
         cases hxo : (bf[M - 1]'(by clear * - hM4 hbfl; omega)).ops with
         | nil => exact absurd hxo hb_tail_ne
         | cons op rest =>
           have h1 := hBp.2.1 _ (List.getElem_mem _) op (by rw [hxo]; exact List.mem_cons_self)
           dsimp only [_b.dF]; rw [hxo]; simp [_y, h1]
       have hd_ge : (bf[M - 1]'(by clear * - hM4 hbfl; omega)).dF ≤ (bf[i]'hi).dF := by
         by_cases he : i = M - 1
         · subst he; exact le_rfl
         · have hlex := List.pairwise_iff_getElem.mp hbflex i (M - 1) hi (by clear * - hM4 hbfl; omega) (by clear * - hi he hbfl; omega)
           dsimp only [_o] at hlex; clear * - hlex h2 hxb2; omega
       intro hnil; have hd0 : (bf[i]'hi).dF = 0 := by simp [_b.dF, hnil, _y]
       clear * - hd_tail hd_ge hd0; omega
     have h3le : (bf.filter (fun z => decide (3 ≤ z.deg))).length ≤ (cf.filter (fun z => decide (3 ≤ z.deg))).length := by
       rw [_ah true bF, _ah false cF]; exact h3le_f
     exact _av hM4 hp2 hpq hq3 hqt hb1 hc1 bf cf hbfl hcfl
       hbflex hcflex hbf_all hcf_all hB4 hC5 hcL2 hbf_att hcf_att hbf_d2_dirty
       (fun z hz h2 hne => hbf_d2t z hz h2 hne (by rw [hB4, hcL2]))
       (_ag false cF hn2c0) h3le hs1' hs2' hsumf' hsrc' hsrb' hub_b' hub_c' hover' rfl
 rw [hbfds, hcfds, hbfwms, hbfbext0, add_zero, hcfbext, hcfcms, hbfcext, hcfcext0, add_zero] at hres
 exact hres

end OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1