import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1

-- Reduction aist-zieve-conjecture-three-branch-points.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H1.R1.H2.R1
-- Credit: @pokemonlover1234

/-!
# F3-A H4.R1.H1.R1.H2 (fam1) Universal Reduction

Reduces the F3-A ge5 Family I branch (ycge5_contra, fam1_yc4, fam1_yc3) to the four universal F3-A terminal leaves (HI, DM2, DMGE3, THETA).
-/

namespace OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1

open Equiv Equiv.Perm
open Multiset (replicate)
open Finset (univ)
open OMA.S_aist_zieve_conjecture_three_branch_points

private lemma _au {d : ℕ} (p : Perm (Fin d)) :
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
 private def _Q : S5Op → ℕ
   | .pairW _ _ ws cs => 1 + _E ws + _E cs
   | .attachC _ cs => 1 + _E cs
   | .pairC _ _ ws cs => 1 + _E ws + _E cs
   | .attachW _ ws => 1 + _E ws

 private def _E : List S5Op → ℕ
   | [] => 0
   | op :: rest => _Q op + _E rest
end

mutual
 private def _a6 : S5Op → Prop
   | .pairW x y ws cs => 2 ≤ x ∧ x < y ∧ _y true ws ∧ _y false cs
   | .attachC x cs => 2 ≤ x ∧ _y false cs
   | .pairC x y ws cs => 2 ≤ y ∧ y < x ∧ _y true ws ∧ _y false cs
   | .attachW x ws => 2 ≤ x ∧ _y true ws

 private def _y (side : Bool) : List S5Op → Prop
   | [] => True
   | op :: rest => op.isW = side ∧ _a6 op ∧ _y side rest
end

mutual
 private def _q : S5Op → ℕ
   | .pairW _ _ ws cs => 2 + _t ws + _t cs
   | .attachC _ cs => 1 + _t cs
   | .pairC _ _ ws cs => 2 + _t ws + _t cs
   | .attachW _ ws => 1 + _t ws

 private def _t : List S5Op → ℕ
   | [] => 0
   | op :: rest => _q op + _t rest
end

mutual
 private def _aM : S5Op → ℕ
   | .pairW _ y ws cs => (y - 2) + _W ws + _W cs
   | .attachC x cs => (x - 1) + _W cs
   | .pairC x _ ws cs => (x - 2) + _W ws + _W cs
   | .attachW x ws => (x - 1) + _W ws

 private def _W : List S5Op → ℕ
   | [] => 0
   | op :: rest => _aM op + _W rest
end

mutual
 private def _ad : S5Op → ℕ
   | .pairW x y _ _ => y - x
   | .attachC x _ => x
   | .pairC _ _ _ _ => 0
   | .attachW _ _ => 0

 private def _J : List S5Op → ℕ
   | [] => 0
   | op :: rest => _ad op + _J rest
end

mutual
 private def _ae : S5Op → ℕ
   | .pairW _ _ _ _ => 0
   | .attachC _ _ => 0
   | .pairC x y _ _ => x - y
   | .attachW x _ => x

 private def _N : List S5Op → ℕ
   | [] => 0
   | op :: rest => _ae op + _N rest
end

mutual
 private def _bq : S5Op → ℕ
   | .pairW _ y ws cs => y + _aD ws + _aD cs
   | .attachC x cs => x + _aD cs
   | .pairC x _ ws cs => x + _aD ws + _aD cs
   | .attachW x ws => x + _aD ws

 private def _aD : List S5Op → ℕ
   | [] => 0
   | op :: rest => _bq op + _aD rest
end

mutual
 private def _R : S5Op → Multiset ℕ
   | .pairW x _ ws cs => (x + _J ws) ::ₘ (_v ws + _v cs)
   | .attachC _ cs => _v cs
   | .pairC x _ ws cs => (x + _J ws) ::ₘ (_v ws + _v cs)
   | .attachW x ws => (x + _J ws) ::ₘ _v ws

 private def _v : List S5Op → Multiset ℕ
   | [] => 0
   | op :: rest => _R op + _v rest
end

mutual
 private def _S : S5Op → Multiset ℕ
   | .pairW _ y ws cs => (y + _N cs) ::ₘ (_w ws + _w cs)
   | .attachC x cs => (x + _N cs) ::ₘ _w cs
   | .pairC _ y ws cs => (y + _N cs) ::ₘ (_w ws + _w cs)
   | .attachW _ ws => _w ws

 private def _w : List S5Op → Multiset ℕ
   | [] => 0
   | op :: rest => _S op + _w rest
end

private lemma _C {α : Type*} {r : α → α → Prop} {L : List α}
   (hpw : List.Pairwise r L) (hne : L ≠ []) {z : α} (hz : z ∈ L) :
   z = L.head hne ∨ r (L.head hne) z := by
 cases L with
 | nil => exact (hne rfl).elim
 | cons hd tl =>
   rcases List.mem_cons.mp hz with rfl | htl
   · exact Or.inl rfl
   · exact Or.inr ((List.pairwise_cons.mp hpw).1 z htl)

private structure _a where
 deg : ℕ
 ops : List S5Op

private noncomputable instance instDecEqS5Item : DecidableEq _a := Classical.decEq _a

private def _a.valid (side : Bool) (it : _a) : Prop :=
 2 ≤ it.deg ∧ _y side it.ops

private def _a.dF (it : _a) : ℕ := _t it.ops

private def _a.ds (it : _a) : ℕ := _W it.ops

private def _a.dbw (it : _a) : ℕ := _J it.ops

private def _a.dbc (it : _a) : ℕ := _N it.ops

private def _a.dAdd (it : _a) : ℕ := _aD it.ops

private def _a.bExt (it : _a) : Multiset ℕ := _v it.ops

private def _a.cExt (it : _a) : Multiset ℕ := _w it.ops

private def _b (L : List _a) : ℕ := (L.map _a.dF).sum

private def _i (L : List _a) : ℕ := (L.map _a.ds).sum

private def _c (L : List _a) : Multiset ℕ := (L.map _a.bExt).sum

private def _d (L : List _a) : Multiset ℕ := (L.map _a.cExt).sum

private def _n (L : List _a) : Multiset ℕ := (L.map (fun it => it.deg + it.dbw) : Multiset ℕ)

private def _o (L : List _a) : Multiset ℕ := (L.map (fun it => it.deg + it.dbc) : Multiset ℕ)

private def _P (x : _a) : List _a → List _a
 | [] => [x]
 | hd :: tl =>
   if x.deg > hd.deg ∨ (x.deg = hd.deg ∧ x.dF ≥ hd.dF) then x :: hd :: tl
   else hd :: _P x tl

private def _K : List _a → List _a
 | [] => []
 | x :: rest => _P x (_K rest)

private lemma _aN (x : _a) (L : List _a)
   (hpw : List.Pairwise (fun a b => a.deg ≥ b.deg) L) :
   (_P x L).length = L.length + 1 ∧
   ((_P x L : Multiset _a) = x ::ₘ (L : Multiset _a)) ∧
   List.Pairwise (fun a b => a.deg ≥ b.deg) (_P x L) := by
 induction L with
 | nil => simp [_P]
 | cons hd tl ih =>
   rcases ih (List.pairwise_cons.mp hpw).2 with ⟨hl, hms, hpw'⟩
   have hhd := (List.pairwise_cons.mp hpw).1
   simp only [_P]
   split_ifs with h
   · refine ⟨by simp, by simp, List.pairwise_cons.mpr ⟨?_, hpw⟩⟩
     intro z hz
     rcases List.mem_cons.mp hz with rfl | hzt
     · omega
     · have := hhd z hzt; omega
   · refine ⟨by simp [hl], ?_, List.pairwise_cons.mpr ⟨?_, hpw'⟩⟩
     · simp only [← Multiset.cons_coe, hms, Multiset.cons_swap]
     · intro z hz
       have hm : z ∈ (_P x tl : Multiset _a) := Multiset.mem_coe.mpr hz
       rw [hms] at hm
       rcases Multiset.mem_cons.mp hm with rfl | hzt
       · omega
       · exact hhd z (Multiset.mem_coe.mp hzt)

private lemma _ac (L : List _a) :
   (_K L).length = L.length ∧
   ((_K L : Multiset _a) = (L : Multiset _a)) ∧
   List.Pairwise (fun a b => a.deg ≥ b.deg) (_K L) := by
 induction L with
 | nil => simp [_K]
 | cons x rest ih =>
   rcases ih with ⟨hl, hms, hpw⟩
   rcases _aN x (_K rest) hpw with ⟨hl', hms', hpw'⟩
   refine ⟨by simp [_K, hl', hl], ?_, hpw'⟩
   simp only [_K, hms', hms, Multiset.cons_coe]

private def _D {α : Type*} (L : List α) (j : ℕ) : List α :=
 L.take j ++ L.drop (j + 1)

private lemma _aI {α : Type*} (L : List α) {j : ℕ} (hj : j < L.length) :
   (_D L j).length = L.length - 1 ∧
   ((L[j] :: _D L j : List α) : Multiset α) = (L : Multiset α) := by
 have hsplit : L = L.take j ++ L[j] :: L.drop (j + 1) := by
   have h1 : L.drop j = L[j] :: L.drop (j + 1) := List.drop_eq_getElem_cons hj
   rw [← h1, List.take_append_drop]
 refine ⟨?_, ?_⟩
 · simp [_D]; omega
 · conv_rhs => rw [hsplit]
   simp only [_D, ← Multiset.cons_coe, ← Multiset.coe_add, Multiset.add_cons]

private lemma _b2 {α : Type*} (L : List α) {jh jp : ℕ} (hjh : jh < L.length)
   (hjp : jp < L.length) (hne : jp ≠ jh) (x' : α) :
   let Lrep := L.set jh x'
   let Lpop := _D Lrep jp
   Lpop.length = L.length - 1 ∧
   ((L[jp]'hjp) ::ₘ (L[jh]'hjh) ::ₘ (Lpop : Multiset α)) = (x' ::ₘ (L : Multiset α)) := by
 dsimp only
 have hrep_len : (L.set jh x').length = L.length := by simp
 have hrep_jp : (L.set jh x')[jp]'(by omega) = L[jp]'hjp := List.getElem_set_ne (Ne.symm hne) (by omega)
 rcases _aI (L.set jh x') (j := jp) (by omega) with ⟨hpl, hpms⟩
 have hrep_ms : ((L[jh]'hjh) ::ₘ ((L.set jh x') : Multiset α)) = (x' ::ₘ (L : Multiset α)) := by
   have h1 : L = L.take jh ++ (L[jh]'hjh) :: L.drop (jh + 1) := by
     rw [← List.drop_eq_getElem_cons hjh, List.take_append_drop]
   have h2 : L.set jh x' = L.take jh ++ x' :: L.drop (jh + 1) := List.set_eq_take_cons_drop _ hjh
   conv_lhs => rw [h2]
   conv_rhs => rw [h1]
   simp only [← Multiset.cons_coe, ← Multiset.coe_add, Multiset.add_cons]
   exact Multiset.cons_swap _ _ _
 refine ⟨by omega, ?_⟩
 have h1 : ((L[jp]'hjp) ::ₘ (_D (L.set jh x') jp : Multiset α)) =
     ((L.set jh x') : Multiset α) := by
   rw [← hrep_jp]; simpa [← Multiset.cons_coe] using hpms
 calc (L[jp]'hjp) ::ₘ (L[jh]'hjh) ::ₘ (_D (L.set jh x') jp : Multiset α)
     = (L[jh]'hjh) ::ₘ (L[jp]'hjp) ::ₘ (_D (L.set jh x') jp : Multiset α) := Multiset.cons_swap _ _ _
   _ = (L[jh]'hjh) ::ₘ ((L.set jh x') : Multiset α) := by rw [h1]
   _ = x' ::ₘ (L : Multiset α) := hrep_ms

private lemma _e {α : Type*} {r : α → α → Prop} {L : List α}
   (hpw : List.Pairwise r L) {i j : ℕ} (hij : i < j) (hj : j < L.length) :
   r (L[i]'(by omega)) (L[j]'hj) :=
 List.pairwise_iff_getElem.mp hpw i j (by omega) hj hij

private def _b5 (b_cur c_in : List _a) : ℕ :=
 ((b_cur.tail.zip c_in.tail).map (fun p => min (p.1.deg - 2) (p.2.deg - 2))).sum

private def _j (b_cur c_in : List _a) : ℕ :=
 min ((b_cur.headD ⟨3, []⟩).deg - 3) ((c_in.headD ⟨3, []⟩).deg - 3) + _b5 b_cur c_in

private lemma _af (L : List _a) (h2 : ∀ it ∈ L, 2 ≤ it.deg) :
   (L.map (fun it => it.deg - 2)).sum + 2 * L.length = (L.map _a.deg).sum := by
 induction L with
 | nil => simp
 | cons u us ih =>
   have hu := h2 u (by simp); have hr := ih (fun z hz => h2 z (by simp [hz]))
   simp only [List.map_cons, List.sum_cons, List.length_cons]; omega

private def _g (a b : _a) : Prop :=
 a.deg > b.deg ∨ (a.deg = b.deg ∧ a.dF ≥ b.dF)

private lemma _aO (x : _a) (L : List _a)
   (hpw : List.Pairwise _g L) :
   List.Pairwise _g (_P x L) := by
 induction L with
 | nil => simp [_P]
 | cons hd tl ih =>
   have hhd := (List.pairwise_cons.mp hpw).1
   have htl := (List.pairwise_cons.mp hpw).2
   have hpw' := ih htl
   simp only [_P]
   split_ifs with h
   · refine List.pairwise_cons.mpr ⟨?_, hpw⟩
     intro z hz
     rcases List.mem_cons.mp hz with rfl | hzt
     · exact h
     · have h1 := hhd z hzt
       dsimp only [_g] at h h1 ⊢
       omega
   · refine List.pairwise_cons.mpr ⟨?_, hpw'⟩
     intro z hz
     have hm : z ∈ (_P x tl : Multiset _a) := Multiset.mem_coe.mpr hz
     have hpw_deg : List.Pairwise (fun a b => a.deg ≥ b.deg) tl :=
       htl.imp (fun {a b} hab => by dsimp only [_g] at hab; omega)
     rw [(_aN x tl hpw_deg).2.1] at hm
     rcases Multiset.mem_cons.mp hm with rfl | hzt
     · dsimp only [_g] at h ⊢; omega
     · exact hhd z (Multiset.mem_coe.mp hzt)

private lemma _T (L : List _a) :
   List.Pairwise _g (_K L) := by
 induction L with
 | nil => simp [_K]
 | cons x rest ih => exact _aO x (_K rest) ih

private lemma _p {M : ℕ} (b c : List _a) (hM1 : 1 ≤ M)
   (hb : b.length = M) (hc : c.length = M)
   (hb0 : 3 ≤ (b[0]'(by omega)).deg) (hc0 : 3 ≤ ((c)[0]'(by omega)).deg) :
   _j b c + 1 =
     (((b.map (fun it : _a => it.deg - 2)).zip (c.map (fun it : _a => it.deg - 2))).map
       (fun p => min p.1 p.2)).sum := by
 cases b with
 | nil => simp at hb; omega
 | cons b0 btl =>
   cases c with
   | nil => simp at hc; omega
   | cons c0 ctl =>
     simp only [_j, _b5, List.headD_cons, List.tail_cons,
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

private lemma _U {M n : ℕ} (h1 : n = M) (h2 : 3 ≤ M) : 0 < n := by omega

private def _al (it : _a) : ℕ :=
 (it.ops.filter (fun op => decide (_q op = 1))).length

private def _A (L : List _a) : ℕ :=
 (L.map _al).sum

private lemma _b0 {M n : ℕ} (h1 : n = M) (h2 : 2 ≤ M) : 0 < n := by omega

private lemma _ag {M n : ℕ} (h1 : n = M - 1) (h2 : 4 ≤ M) : 0 < n := by omega

private lemma _aA {M n : ℕ} (h1 : n = M) (h2 : 3 ≤ M) : M - 1 < n := by omega

private abbrev _a.u1 (it : _a) : ℕ := _al it

private lemma _Z {M sr c₁ : ℕ} (b c : List _a)
   (hM2 : 2 ≤ M) (hblen : b.length = M) (hclen : c.length = M)
   (hb2 : ∀ it ∈ b, 2 ≤ it.deg) (hb0 : 3 ≤ (b[0]'(_b0 hblen hM2)).deg)
   (hc0 : 3 ≤ ((c)[0]'(_b0 hclen hM2)).deg) (hc1 : 1 ≤ c₁)
   (hsum1 : (b.map _a.deg).sum = (2 * M + 1) + sr + c₁)
   (hle : ∀ i (hi : i < M), (b[i]'(hblen.symm ▸ hi)).deg ≤ ((c)[i]'(hclen.symm ▸ hi)).deg) :
   sr < _j b c := by
 have h1 := _p b c (by clear * - hM2; omega) hblen hclen hb0 hc0
 have hzip : (((b.map (fun it => it.deg - 2)).zip (c.map (fun it => it.deg - 2))).map
     (fun p => min p.1 p.2)).sum = (b.map (fun it => it.deg - 2)).sum := by
   congr 1
   apply List.ext_getElem (by simp [hblen, hclen])
   intro i hi _
   simp only [List.getElem_map, List.getElem_zip]
   have h := hle i (by simp [hblen, hclen] at hi; exact hi)
   clear * - h; omega
 have hsub := _af b hb2
 clear * - h1 hzip hsub hblen hsum1 hc1; omega

private lemma _aE {M sr b₁ c₁ : ℕ} (b c : List _a)
   (hM2 : 2 ≤ M) (hblen : b.length = M) (hclen : c.length = M)
   (hc2 : ∀ it ∈ c, 2 ≤ it.deg) (hb0 : 3 ≤ (b[0]'(_b0 hblen hM2)).deg)
   (hc0 : 3 ≤ ((c)[0]'(_b0 hclen hM2)).deg) (hb1 : 1 ≤ b₁)
   (hsum1 : (b.map _a.deg).sum = (2 * M + 1) + sr + c₁)
   (hsum2 : (b.map _a.deg).sum + b₁ = (c.map _a.deg).sum + c₁)
   (hge : ∀ i (hi : i < M), ((c)[i]'(hclen.symm ▸ hi)).deg ≤ (b[i]'(hblen.symm ▸ hi)).deg) :
   sr < _j b c := by
 have h1 := _p b c (by clear * - hM2; omega) hblen hclen hb0 hc0
 have hzip : (((b.map (fun it => it.deg - 2)).zip (c.map (fun it => it.deg - 2))).map
     (fun p => min p.1 p.2)).sum = (c.map (fun it => it.deg - 2)).sum := by
   congr 1
   apply List.ext_getElem (by simp [hblen, hclen])
   intro i hi _
   simp only [List.getElem_map, List.getElem_zip]
   have h := hge i (by simp [hblen, hclen] at hi; exact hi)
   clear * - h; omega
 have hsub := _af c hc2
 clear * - h1 hzip hsub hclen hsum1 hsum2 hb1; omega

private lemma _aX {α : Type*} (L : List α) {jh jp : ℕ}
   (hjh : jh < L.length) (hjp : jp < L.length) (hne : jp ≠ jh) (x' : α) :
   x' ∈ _D (L.set jh x') jp := by
 dsimp only [_D]
 by_cases hlt : jh < jp
 · apply List.mem_append_left
   exact List.mem_iff_getElem.mpr ⟨jh, by simp; clear * - hjh hjp hlt; omega,
     by rw [List.getElem_take, List.getElem_set_self]⟩
 · apply List.mem_append_right
   exact List.mem_iff_getElem.mpr ⟨jh - (jp + 1), by simp; clear * - hjh hjp hlt hne; omega,
     by simp only [List.getElem_drop, show jp + 1 + (jh - (jp + 1)) = jh by clear * - hlt hne; omega,
       List.getElem_set_self]⟩

private lemma _aq {α : Type*} (L : List α) {jh jp k : ℕ}
   (_hjh : jh < L.length) (hjp : jp < L.length) (hk : k < L.length)
   (hkjh : k ≠ jh) (hkjp : k ≠ jp) (x' : α) :
   L[k]'hk ∈ _D (L.set jh x') jp := by
 dsimp only [_D]
 by_cases hlt : k < jp
 · apply List.mem_append_left
   exact List.mem_iff_getElem.mpr ⟨k, by simp; clear * - hk hjp hlt; omega,
     by rw [List.getElem_take, List.getElem_set_ne (Ne.symm hkjh)]⟩
 · apply List.mem_append_right
   exact List.mem_iff_getElem.mpr ⟨k - (jp + 1), by simp; clear * - hk hjp hlt hkjp; omega,
     by simp only [List.getElem_drop, show jp + 1 + (k - (jp + 1)) = k by clear * - hlt hkjp; omega,
       List.getElem_set_ne (Ne.symm hkjh)]⟩

private lemma _a3 {M c₁ b₁ sr jb hc jc : ℕ}
   (b_cur c_in : List _a)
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
   (hsum1 : (b_cur.map _a.deg).sum = (2 * M + 1) + sr + c₁)
   (hsum2 : (b_cur.map _a.deg).sum + b₁ = (c_in.map _a.deg).sum + c₁)
   (hsrc : sr + 3 ≤ M + c₁) (hsrb : sr + 3 ≤ M + b₁) :
   let c0 := c_in[hc]'(hclen.symm ▸ hhcM)
   let cj := c_in[jc]'(hclen.symm ▸ hjcM)
   let bj := b_cur[jb]'(hblen.symm ▸ hjbM)
   let op : S5Op := S5Op.pairC bj.deg cj.deg bj.ops cj.ops
   let c0' : _a := ⟨c0.deg - (bj.deg - cj.deg), op :: c0.ops⟩
   ∃ (b_next c_next : List _a) (hbn : b_next.length = M - 1) (hcn : c_next.length = M - 1),
     List.Pairwise _g b_next ∧ (∀ it ∈ b_next, it.valid true) ∧
     (3 ≤ (b_next[0]'(_ag hbn hM4)).deg) ∧
     List.Pairwise _g c_next ∧ (∀ it ∈ c_next, it.valid false) ∧
     (3 ≤ (c_next[0]'(_ag hcn hM4)).deg) ∧
     c0' ∈ c_next ∧
     (bj ::ₘ (b_next : Multiset _a)) = (b_cur : Multiset _a) ∧
     (cj ::ₘ c0 ::ₘ (c_next : Multiset _a)) = (c0' ::ₘ (c_in : Multiset _a)) ∧
     (b_next.map _a.deg).sum = (2 * (M - 1) + 1) + (sr - (bj.deg - 2)) + c₁ ∧
     (b_next.map _a.deg).sum + b₁ = (c_next.map _a.deg).sum + c₁ ∧
     _n b_next + _c b_next + _c c_next =
       _n b_cur + _c b_cur + _c c_in ∧
     _o c_next + _d b_next + _d c_next =
       _o c_in + _d b_cur + _d c_in ∧
     (sr - (bj.deg - 2)) + _i b_next + _i c_next =
       sr + _i b_cur + _i c_in ∧
     (2 * (M - 1) + 1) + _b b_next + _b c_next =
       (2 * M + 1) + _b b_cur + _b c_in ∧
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
 rcases _aI b_cur (j := jb) (by clear * - hjbM hblen; omega) with ⟨hbpl, hbpms⟩
 let b_next := _K (_D b_cur jb)
 rcases _ac (_D b_cur jb) with ⟨hbnl, hbnms, hbnpw⟩
 have hbnlex := _T (_D b_cur jb)
 change b_next.length = _ at hbnl
 have hbn_len : b_next.length = M - 1 := by clear * - hbnl hbpl hblen; omega
 have hbn_eq : (bj ::ₘ (b_next : Multiset _a)) = (b_cur : Multiset _a) := by
   rw [hbnms]; simpa [← Multiset.cons_coe] using hbpms
 rcases _b2 c_in (jh := hc) (jp := jc) (by clear * - hhcM hclen; omega)
   (by clear * - hjcM hclen; omega) hjc_ne c0' with ⟨hcpl, hcpms⟩
 let c_next := _K (_D (c_in.set hc c0') jc)
 rcases _ac (_D (c_in.set hc c0') jc) with ⟨hcnl, hcnms, hcnpw⟩
 have hcnlex := _T (_D (c_in.set hc c0') jc)
 change c_next.length = _ at hcnl
 have hcn_len : c_next.length = M - 1 := by clear * - hcnl hcpl hclen; omega
 have hcn_eq : (cj ::ₘ c0 ::ₘ (c_next : Multiset _a)) = (c0' ::ₘ (c_in : Multiset _a)) := by
   rw [hcnms]; exact hcpms
 have hc0'_in : c0' ∈ c_next := Multiset.mem_coe.mp (hcnms ▸ Multiset.mem_coe.mpr
   (_aX c_in (by clear * - hhcM hclen; omega) (by clear * - hjcM hclen; omega) hjc_ne c0'))
 have hbn_all : ∀ it ∈ b_next, it.valid true := fun it hit => by
   have hm : it ∈ (bj ::ₘ (b_next : Multiset _a)) := by simp [hit]
   rw [hbn_eq] at hm; exact hb_all it (Multiset.mem_coe.mp hm)
 have hcn_all : ∀ it ∈ c_next, it.valid false := fun it hit => by
   have hm : it ∈ (cj ::ₘ c0 ::ₘ (c_next : Multiset _a)) := by simp [hit]
   rw [hcn_eq] at hm; rcases Multiset.mem_cons.mp hm with rfl | hcur; exact hc0'_val; exact hc_all it (Multiset.mem_coe.mp hcur)
 have hbn0 : 3 ≤ (b_next[0]'(by clear * - hbn_len hM4; omega)).deg := by
   have hne : b_next ≠ [] := by intro h; rw [h] at hbn_len; simp at hbn_len; clear * - hbn_len hM4; omega
   rw [← List.head_eq_getElem_zero hne]; rcases hb_keep3 with ⟨kb, hkbM, hkb_ne, hkb3⟩
   have hbk_in : b_cur[kb]'(by clear * - hkbM hblen; omega) ∈ b_next := Multiset.mem_coe.mp (by
     rw [hbnms]; apply Multiset.mem_coe.mpr; dsimp only [_D]
     by_cases hlt_k : kb < jb
     · apply List.mem_append_left; exact List.mem_iff_getElem.mpr ⟨kb, by simp [hblen]; clear * - hkbM hlt_k; omega, by simp⟩
     · apply List.mem_append_right; exact List.mem_iff_getElem.mpr ⟨kb - (jb + 1), by simp [hblen]; clear * - hkbM hlt_k hkb_ne; omega,
         by simp only [List.getElem_drop]; congr 1; clear * - hlt_k hkb_ne; omega⟩)
   rcases _C hbnpw hne hbk_in with heq | hrel
   · rw [← heq]; exact hkb3
   · exact le_trans hkb3 hrel
 have hcn0 : 3 ≤ (c_next[0]'(by clear * - hcn_len hM4; omega)).deg := by
   have hne : c_next ≠ [] := by intro h; rw [h] at hcn_len; simp at hcn_len; clear * - hcn_len hM4; omega
   rw [← List.head_eq_getElem_zero hne]
   rcases hc_keep3 with h03 | ⟨kc, hkcM, hkc_hc, hkc_jc, hkc3⟩
   · rcases _C hcnpw hne hc0'_in with heq | hrel
     · rw [← heq]; exact h03
     · exact le_trans h03 hrel
   · have hkc_in : c_in[kc]'(by clear * - hkcM hclen; omega) ∈ c_next := Multiset.mem_coe.mp (hcnms ▸ Multiset.mem_coe.mpr
       (_aq c_in (by clear * - hhcM hclen; omega) (by clear * - hjcM hclen; omega)
         (by clear * - hkcM hclen; omega) hkc_hc hkc_jc c0'))
     rcases _C hcnpw hne hkc_in with heq | hrel
     · rw [← heq]; exact hkc3
     · exact le_trans hkc3 hrel
 have hb_dsum : (b_next.map _a.deg).sum + bj.deg = (b_cur.map _a.deg).sum := by
   have h1 := congrArg (fun m => (m.map _a.deg).sum) hbn_eq
   simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at h1
   dsimp only [bj] at h1 ⊢; clear * - h1; omega
 have hc_dsum : (c_next.map _a.deg).sum + bj.deg = (c_in.map _a.deg).sum := by
   have h1 := congrArg (fun m => (m.map _a.deg).sum) hcn_eq
   simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe, c0'] at h1
   dsimp only [c0, bj, cj] at h1 ⊢; clear * - h1 he hlt; omega
 have hdF_b := congrArg (fun m => (m.map _a.dF).sum) hbn_eq
 have hdF_c := congrArg (fun m => (m.map _a.dF).sum) hcn_eq
 simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at hdF_b hdF_c
 have hc0'_dF : c0'.dF = 2 + bj.dF + cj.dF + c0.dF := by simp only [c0', op, _a.dF, _t, _q]
 have hds_b := congrArg (fun m => (m.map _a.ds).sum) hbn_eq
 have hds_c := congrArg (fun m => (m.map _a.ds).sum) hcn_eq
 simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at hds_b hds_c
 have hc0'_ds : c0'.ds = (bj.deg - 2) + bj.ds + cj.ds + c0.ds := by simp only [c0', op, _a.ds, _W, _aM]
 refine ⟨b_next, c_next, hbn_len, hcn_len, hbnlex, hbn_all, hbn0, hcnlex, hcn_all, hcn0,
   hc0'_in, hbn_eq, hcn_eq,
   by dsimp only [bj] at hb_dsum hx3 ⊢; clear * - hb_dsum hsum1 hsr_ge hx3 hM4; omega,
   by clear * - hb_dsum hc_dsum hsum2; omega, ?_, ?_,
   by dsimp only [_i, bj] at hds_b hds_c hc0'_ds ⊢; clear * - hds_b hds_c hc0'_ds hsr_ge; omega,
   by dsimp only [_b]; clear * - hdF_b hdF_c hc0'_dF hM4; omega,
   by clear * - hsrc hx3 hM4; omega, by clear * - hsrb hx3 hM4; omega⟩
 · have h1 := congrArg (fun m => m.map (fun it => it.deg + it.dbw)) hbn_eq
   have h2 := congrArg (fun m => (m.map _a.bExt).sum) hbn_eq
   have h3 := congrArg (fun m => (m.map _a.bExt).sum) hcn_eq
   simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at h1 h2 h3
   have hb'_eq : c0'.bExt = (bj.deg + bj.dbw) ::ₘ (bj.bExt + cj.bExt) + c0.bExt := by
     simp only [c0', op, _a.bExt, _a.dbw, _v, _R]
   rw [hb'_eq, ← Multiset.singleton_add] at h3
   have h23' := add_left_cancel (show (bj.bExt + cj.bExt + c0.bExt) + (_c b_next + _c c_next) =
       (bj.bExt + cj.bExt + c0.bExt) + (_c b_cur + _c c_in + {bj.deg + bj.dbw}) by
     dsimp only [_c] at *; calc _ = (bj.bExt + (b_next.map _a.bExt).sum) + (cj.bExt + (c0.bExt + (c_next.map _a.bExt).sum)) := by abel
       _ = (b_cur.map _a.bExt).sum + (({bj.deg + bj.dbw} + (bj.bExt + cj.bExt) + c0.bExt) + (c_in.map _a.bExt).sum) := by rw [h2, h3]
       _ = _ := by abel)
   have h1' : _n b_next + {bj.deg + bj.dbw} = _n b_cur := by
     dsimp only [_n]; rw [add_comm, Multiset.singleton_add]; exact h1
   calc _n b_next + _c b_next + _c c_next
       = _n b_next + (_c b_next + _c c_next) := add_assoc _ _ _
     _ = _n b_next + (_c b_cur + _c c_in + {bj.deg + bj.dbw}) := by rw [h23']
     _ = (_n b_next + {bj.deg + bj.dbw}) + _c b_cur + _c c_in := by abel
     _ = _n b_cur + _c b_cur + _c c_in := by rw [h1']
 · have h1 := congrArg (fun m => m.map (fun it => it.deg + it.dbc)) hcn_eq
   have h2 := congrArg (fun m => (m.map _a.cExt).sum) hbn_eq
   have h3 := congrArg (fun m => (m.map _a.cExt).sum) hcn_eq
   simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at h1 h2 h3
   have h0eq : c0'.deg + c0'.dbc = c0.deg + c0.dbc := by
     simp only [c0', op, _a.dbc, _N, _ae]; dsimp only [c0, bj, cj]; clear * - he hlt; omega
   rw [h0eq] at h1
   have h1' : _o c_next + {cj.deg + cj.dbc} = _o c_in := by
     have h1s := h1; rw [Multiset.cons_swap] at h1s
     simpa [_o, Multiset.singleton_add, add_comm] using (Multiset.cons_inj_right (c0.deg + c0.dbc)).mp h1s
   have hc'_eq : c0'.cExt = (cj.deg + cj.dbc) ::ₘ (bj.cExt + cj.cExt) + c0.cExt := by
     simp only [c0', op, _a.cExt, _a.dbc, _w, _S]
   rw [hc'_eq, ← Multiset.singleton_add] at h3
   have h23' := add_left_cancel (show (bj.cExt + cj.cExt + c0.cExt) + (_d b_next + _d c_next) =
       (bj.cExt + cj.cExt + c0.cExt) + (_d b_cur + _d c_in + {cj.deg + cj.dbc}) by
     dsimp only [_d] at *; calc _ = (bj.cExt + (b_next.map _a.cExt).sum) + (cj.cExt + (c0.cExt + (c_next.map _a.cExt).sum)) := by abel
       _ = (b_cur.map _a.cExt).sum + (({cj.deg + cj.dbc} + (bj.cExt + cj.cExt) + c0.cExt) + (c_in.map _a.cExt).sum) := by rw [h2, h3]
       _ = _ := by abel)
   calc _o c_next + _d b_next + _d c_next
       = _o c_next + (_d b_next + _d c_next) := add_assoc _ _ _
     _ = _o c_next + (_d b_cur + _d c_in + {cj.deg + cj.dbc}) := by rw [h23']
     _ = (_o c_next + {cj.deg + cj.dbc}) + _d b_cur + _d c_in := by abel
     _ = _o c_in + _d b_cur + _d c_in := by rw [h1']

private lemma _b1 {M c₁ b₁ sr hb jb jc : ℕ}
   (b_cur c_in : List _a)
   (hM4 : 4 ≤ M) (hblen : b_cur.length = M) (hclen : c_in.length = M)
   (hb_all : ∀ it ∈ b_cur, it.valid true) (hc_all : ∀ it ∈ c_in, it.valid false)
   (hhbM : hb < M) (hjbM : jb < M) (hjb_ne : jb ≠ hb) (hjcM : jc < M)
   (hb_keep3 : 3 ≤ (b_cur[hb]'(hblen.symm ▸ hhbM)).deg -
       ((c_in[jc]'(hclen.symm ▸ hjcM)).deg - (b_cur[jb]'(hblen.symm ▸ hjbM)).deg) ∨
     ∃ kb, ∃ hkbM : kb < M, kb ≠ hb ∧ kb ≠ jb ∧ 3 ≤ (b_cur[kb]'(hblen.symm ▸ hkbM)).deg)
   (hc_keep3 : ∃ kc, ∃ hkcM : kc < M, kc ≠ jc ∧ 3 ≤ (c_in[kc]'(hclen.symm ▸ hkcM)).deg)
   (hlt : (b_cur[jb]'(hblen.symm ▸ hjbM)).deg < (c_in[jc]'(hclen.symm ▸ hjcM)).deg)
   (he : (c_in[jc]'(hclen.symm ▸ hjcM)).deg - (b_cur[jb]'(hblen.symm ▸ hjbM)).deg ≤
     (b_cur[hb]'(hblen.symm ▸ hhbM)).deg - 2)
   (hsr_ge : (c_in[jc]'(hclen.symm ▸ hjcM)).deg - 2 ≤ sr)
   (hsum1 : (b_cur.map _a.deg).sum = (2 * M + 1) + sr + c₁)
   (hsum2 : (b_cur.map _a.deg).sum + b₁ = (c_in.map _a.deg).sum + c₁)
   (hsrc : sr + 3 ≤ M + c₁) (hsrb : sr + 3 ≤ M + b₁) :
   let b0 := b_cur[hb]'(hblen.symm ▸ hhbM)
   let bj := b_cur[jb]'(hblen.symm ▸ hjbM)
   let cj := c_in[jc]'(hclen.symm ▸ hjcM)
   let op : S5Op := S5Op.pairW bj.deg cj.deg bj.ops cj.ops
   let b0' : _a := ⟨b0.deg - (cj.deg - bj.deg), op :: b0.ops⟩
   ∃ (b_next c_next : List _a) (hbn : b_next.length = M - 1) (hcn : c_next.length = M - 1),
     List.Pairwise _g b_next ∧ (∀ it ∈ b_next, it.valid true) ∧
     (3 ≤ (b_next[0]'(_ag hbn hM4)).deg) ∧
     List.Pairwise _g c_next ∧ (∀ it ∈ c_next, it.valid false) ∧
     (3 ≤ (c_next[0]'(_ag hcn hM4)).deg) ∧
     b0' ∈ b_next ∧
     (bj ::ₘ b0 ::ₘ (b_next : Multiset _a)) = (b0' ::ₘ (b_cur : Multiset _a)) ∧
     (cj ::ₘ (c_next : Multiset _a)) = (c_in : Multiset _a) ∧
     (b_next.map _a.deg).sum = (2 * (M - 1) + 1) + (sr - (cj.deg - 2)) + c₁ ∧
     (b_next.map _a.deg).sum + b₁ = (c_next.map _a.deg).sum + c₁ ∧
     _n b_next + _c b_next + _c c_next =
       _n b_cur + _c b_cur + _c c_in ∧
     _o c_next + _d b_next + _d c_next =
       _o c_in + _d b_cur + _d c_in ∧
     (sr - (cj.deg - 2)) + _i b_next + _i c_next =
       sr + _i b_cur + _i c_in ∧
     (2 * (M - 1) + 1) + _b b_next + _b c_next =
       (2 * M + 1) + _b b_cur + _b c_in ∧
     (sr - (cj.deg - 2)) + 3 ≤ (M - 1) + c₁ ∧
     (sr - (cj.deg - 2)) + 3 ≤ (M - 1) + b₁ := by
 intro b0 bj cj op b0'
 have hx2 : 2 ≤ bj.deg := (hb_all bj (List.getElem_mem _)).1
 have hb0_2 : 2 ≤ b0.deg := (hb_all b0 (List.getElem_mem _)).1
 have hy3 : 3 ≤ cj.deg := by dsimp only [bj, cj] at hx2 ⊢; clear * - hx2 hlt; omega
 have hb0'_val : b0'.valid true :=
   ⟨by dsimp only [b0', b0, bj, cj] at hb0_2 ⊢; clear * - he hb0_2; omega, rfl,
     ⟨hx2, hlt, (hb_all bj (List.getElem_mem _)).2, (hc_all cj (List.getElem_mem _)).2⟩,
     (hb_all b0 (List.getElem_mem _)).2⟩
 rcases _b2 b_cur (jh := hb) (jp := jb) (by clear * - hhbM hblen; omega)
   (by clear * - hjbM hblen; omega) hjb_ne b0' with ⟨hbpl, hbpms⟩
 let b_next := _K (_D (b_cur.set hb b0') jb)
 rcases _ac (_D (b_cur.set hb b0') jb) with ⟨hbnl, hbnms, hbnpw⟩
 have hbnlex := _T (_D (b_cur.set hb b0') jb)
 change b_next.length = _ at hbnl
 have hbn_len : b_next.length = M - 1 := by clear * - hbnl hbpl hblen; omega
 have hbn_eq : (bj ::ₘ b0 ::ₘ (b_next : Multiset _a)) = (b0' ::ₘ (b_cur : Multiset _a)) := by
   rw [hbnms]; exact hbpms
 have hb0'_in : b0' ∈ b_next := Multiset.mem_coe.mp (hbnms ▸ Multiset.mem_coe.mpr
   (_aX b_cur (by clear * - hhbM hblen; omega) (by clear * - hjbM hblen; omega) hjb_ne b0'))
 rcases _aI c_in (j := jc) (by clear * - hjcM hclen; omega) with ⟨hcpl, hcpms⟩
 let c_next := _K (_D c_in jc)
 rcases _ac (_D c_in jc) with ⟨hcnl, hcnms, hcnpw⟩
 have hcnlex := _T (_D c_in jc)
 change c_next.length = _ at hcnl
 have hcn_len : c_next.length = M - 1 := by clear * - hcnl hcpl hclen; omega
 have hcn_eq : (cj ::ₘ (c_next : Multiset _a)) = (c_in : Multiset _a) := by
   rw [hcnms]; simpa [← Multiset.cons_coe] using hcpms
 have hbn_all : ∀ it ∈ b_next, it.valid true := fun it hit => by
   have hm : it ∈ (bj ::ₘ b0 ::ₘ (b_next : Multiset _a)) := by simp [hit]
   rw [hbn_eq] at hm; rcases Multiset.mem_cons.mp hm with rfl | hcur; exact hb0'_val; exact hb_all it (Multiset.mem_coe.mp hcur)
 have hcn_all : ∀ it ∈ c_next, it.valid false := fun it hit => by
   have hm : it ∈ (cj ::ₘ (c_next : Multiset _a)) := by simp [hit]
   rw [hcn_eq] at hm; exact hc_all it (Multiset.mem_coe.mp hm)
 have hbn0 : 3 ≤ (b_next[0]'(by clear * - hbn_len hM4; omega)).deg := by
   have hne : b_next ≠ [] := by intro h; rw [h] at hbn_len; simp at hbn_len; clear * - hbn_len hM4; omega
   rw [← List.head_eq_getElem_zero hne]
   rcases hb_keep3 with h03 | ⟨kb, hkbM, hkb_hb, hkb_jb, hkb3⟩
   · rcases _C hbnpw hne hb0'_in with heq | hrel
     · rw [← heq]; exact h03
     · exact le_trans h03 hrel
   · have hkb_in : b_cur[kb]'(by clear * - hkbM hblen; omega) ∈ b_next := Multiset.mem_coe.mp (hbnms ▸ Multiset.mem_coe.mpr
       (_aq b_cur (by clear * - hhbM hblen; omega) (by clear * - hjbM hblen; omega)
         (by clear * - hkbM hblen; omega) hkb_hb hkb_jb b0'))
     rcases _C hbnpw hne hkb_in with heq | hrel
     · rw [← heq]; exact hkb3
     · exact le_trans hkb3 hrel
 have hcn0 : 3 ≤ (c_next[0]'(by clear * - hcn_len hM4; omega)).deg := by
   have hne : c_next ≠ [] := by intro h; rw [h] at hcn_len; simp at hcn_len; clear * - hcn_len hM4; omega
   rw [← List.head_eq_getElem_zero hne]; rcases hc_keep3 with ⟨kc, hkcM, hkc_ne, hkc3⟩
   have hck_in : c_in[kc]'(by clear * - hkcM hclen; omega) ∈ c_next := Multiset.mem_coe.mp (by
     rw [hcnms]; apply Multiset.mem_coe.mpr; dsimp only [_D]
     by_cases hlt_k : kc < jc
     · apply List.mem_append_left; exact List.mem_iff_getElem.mpr ⟨kc, by simp [hclen]; clear * - hkcM hlt_k; omega, by simp⟩
     · apply List.mem_append_right; exact List.mem_iff_getElem.mpr ⟨kc - (jc + 1), by simp [hclen]; clear * - hkcM hlt_k hkc_ne; omega,
         by simp only [List.getElem_drop]; congr 1; clear * - hlt_k hkc_ne; omega⟩)
   rcases _C hcnpw hne hck_in with heq | hrel
   · rw [← heq]; exact hkc3
   · exact le_trans hkc3 hrel
 have hb_dsum : (b_next.map _a.deg).sum + cj.deg = (b_cur.map _a.deg).sum := by
   have h1 := congrArg (fun m => (m.map _a.deg).sum) hbn_eq
   simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe, b0'] at h1
   dsimp only [b0, bj, cj] at h1 ⊢; clear * - h1 he hlt; omega
 have hc_dsum : (c_next.map _a.deg).sum + cj.deg = (c_in.map _a.deg).sum := by
   have h1 := congrArg (fun m => (m.map _a.deg).sum) hcn_eq
   simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at h1
   dsimp only [cj] at h1 ⊢; clear * - h1; omega
 have hdF_b := congrArg (fun m => (m.map _a.dF).sum) hbn_eq
 have hdF_c := congrArg (fun m => (m.map _a.dF).sum) hcn_eq
 simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at hdF_b hdF_c
 have hb0'_dF : b0'.dF = 2 + bj.dF + cj.dF + b0.dF := by simp only [b0', op, _a.dF, _t, _q]
 have hds_b := congrArg (fun m => (m.map _a.ds).sum) hbn_eq
 have hds_c := congrArg (fun m => (m.map _a.ds).sum) hcn_eq
 simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at hds_b hds_c
 have hb0'_ds : b0'.ds = (cj.deg - 2) + bj.ds + cj.ds + b0.ds := by simp only [b0', op, _a.ds, _W, _aM]
 refine ⟨b_next, c_next, hbn_len, hcn_len, hbnlex, hbn_all, hbn0, hcnlex, hcn_all, hcn0,
   hb0'_in, hbn_eq, hcn_eq,
   by dsimp only [cj] at hb_dsum hy3 ⊢; clear * - hb_dsum hsum1 hsr_ge hy3 hM4; omega,
   by clear * - hb_dsum hc_dsum hsum2; omega, ?_, ?_,
   by dsimp only [_i, cj] at hds_b hds_c hb0'_ds ⊢; clear * - hds_b hds_c hb0'_ds hsr_ge; omega,
   by dsimp only [_b]; clear * - hdF_b hdF_c hb0'_dF hM4; omega,
   by clear * - hsrc hy3 hM4; omega, by clear * - hsrb hy3 hM4; omega⟩
 · have h1 := congrArg (fun m => m.map (fun it => it.deg + it.dbw)) hbn_eq
   have h2 := congrArg (fun m => (m.map _a.bExt).sum) hbn_eq
   have h3 := congrArg (fun m => (m.map _a.bExt).sum) hcn_eq
   simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at h1 h2 h3
   have h0eq : b0'.deg + b0'.dbw = b0.deg + b0.dbw := by
     simp only [b0', op, _a.dbw, _J, _ad]; dsimp only [b0, bj, cj]; clear * - he hlt; omega
   rw [h0eq] at h1
   have h1' : _n b_next + {bj.deg + bj.dbw} = _n b_cur := by
     have h1s := h1; rw [Multiset.cons_swap] at h1s
     simpa [_n, Multiset.singleton_add, add_comm] using (Multiset.cons_inj_right (b0.deg + b0.dbw)).mp h1s
   have hb'_eq : b0'.bExt = (bj.deg + bj.dbw) ::ₘ (bj.bExt + cj.bExt) + b0.bExt := by
     simp only [b0', op, _a.bExt, _a.dbw, _v, _R]
   rw [hb'_eq, ← Multiset.singleton_add] at h2
   have h23' := add_left_cancel (show (bj.bExt + b0.bExt + cj.bExt) + (_c b_next + _c c_next) =
       (bj.bExt + b0.bExt + cj.bExt) + (_c b_cur + _c c_in + {bj.deg + bj.dbw}) by
     dsimp only [_c] at *; calc _ = (bj.bExt + (b0.bExt + (b_next.map _a.bExt).sum)) + (cj.bExt + (c_next.map _a.bExt).sum) := by abel
       _ = (({bj.deg + bj.dbw} + (bj.bExt + cj.bExt) + b0.bExt) + (b_cur.map _a.bExt).sum) + (c_in.map _a.bExt).sum := by rw [h2, h3]
       _ = _ := by abel)
   calc _n b_next + _c b_next + _c c_next
       = _n b_next + (_c b_next + _c c_next) := add_assoc _ _ _
     _ = _n b_next + (_c b_cur + _c c_in + {bj.deg + bj.dbw}) := by rw [h23']
     _ = (_n b_next + {bj.deg + bj.dbw}) + _c b_cur + _c c_in := by abel
     _ = _n b_cur + _c b_cur + _c c_in := by rw [h1']
 · have h1 := congrArg (fun m => m.map (fun it => it.deg + it.dbc)) hcn_eq
   have h2 := congrArg (fun m => (m.map _a.cExt).sum) hbn_eq
   have h3 := congrArg (fun m => (m.map _a.cExt).sum) hcn_eq
   simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at h1 h2 h3
   have hc'_eq : b0'.cExt = (cj.deg + cj.dbc) ::ₘ (bj.cExt + cj.cExt) + b0.cExt := by
     simp only [b0', op, _a.cExt, _a.dbc, _w, _S]
   rw [hc'_eq, ← Multiset.singleton_add] at h2
   have h23' := add_left_cancel (show (bj.cExt + b0.cExt + cj.cExt) + (_d b_next + _d c_next) =
       (bj.cExt + b0.cExt + cj.cExt) + (_d b_cur + _d c_in + {cj.deg + cj.dbc}) by
     dsimp only [_d] at *; calc _ = (bj.cExt + (b0.cExt + (b_next.map _a.cExt).sum)) + (cj.cExt + (c_next.map _a.cExt).sum) := by abel
       _ = (({cj.deg + cj.dbc} + (bj.cExt + cj.cExt) + b0.cExt) + (b_cur.map _a.cExt).sum) + (c_in.map _a.cExt).sum := by rw [h2, h3]
       _ = _ := by abel)
   have h1' : _o c_next + {cj.deg + cj.dbc} = _o c_in := by
     dsimp only [_o]; rw [add_comm, Multiset.singleton_add]; exact h1
   calc _o c_next + _d b_next + _d c_next
       = _o c_next + (_d b_next + _d c_next) := add_assoc _ _ _
     _ = _o c_next + (_d b_cur + _d c_in + {cj.deg + cj.dbc}) := by rw [h23']
     _ = (_o c_next + {cj.deg + cj.dbc}) + _d b_cur + _d c_in := by abel
     _ = _o c_in + _d b_cur + _d c_in := by rw [h1']

private def _G (it : _a) : ℕ :=
 ((it.ops.filter (fun op => decide (2 ≤ _q op))).map _q).sum

private lemma _B (it : _a) (h1 : ∀ op ∈ it.ops, 1 ≤ _q op) :
   it.dF = it.u1 + _G it := by
 rcases it with ⟨deg, ops⟩
 dsimp only [_a.dF, _a.u1, _al, _G] at h1 ⊢
 induction ops with
 | nil => simp [_t]
 | cons a r ih =>
   have ha := h1 a (by simp)
   have ihr := ih (fun q hq => h1 q (by simp [hq]))
   simp only [_t, List.filter_cons]
   by_cases h2 : 2 ≤ _q a
   · simp [h2, show ¬ _q a = 1 by clear * - h2; omega]; clear * - ihr; omega
   · have heq1 : _q a = 1 := by clear * - ha h2; omega
     simp [heq1]; clear * - ihr; omega

private lemma _F (it : _a) (h1 : ∀ op ∈ it.ops, _q op = 1) :
   _G it = 0 ∧ it.u1 = it.dF := by
 have hO : _G it = 0 := by
   dsimp only [_G]
   have hflt : it.ops.filter (fun op => decide (2 ≤ _q op)) = [] :=
     List.filter_eq_nil_iff.mpr (fun q hq => by simp [h1 q hq])
   simp [hflt]
 have hsp := _B it (fun q hq => by rw [h1 q hq])
 exact ⟨hO, by clear * - hO hsp; omega⟩

mutual
 private def _bi : S5Op → Prop
   | .pairW _ _ ws cs => _I ws ∧ _I cs
   | .attachC _ cs => _I cs
   | .pairC _ _ ws cs => _I ws ∧ _I cs
   | .attachW _ ws => _I ws

 private def _I : List S5Op → Prop
   | [] => True
   | op :: rest => _bi op ∧ _I rest
end

mutual
 private def _x : S5Op → S5Op
   | .pairW x y ws cs => .pairC y x (_z cs) (_z ws)
   | .attachC x cs => .attachW x (_z cs)
   | .pairC x y ws cs => .pairW y x (_z cs) (_z ws)
   | .attachW x ws => .attachC x (_z ws)

 private def _z : List S5Op → List S5Op
   | [] => []
   | op :: rest => _x op :: _z rest
end

private lemma _bk :
   ∀ (n : ℕ),
     (∀ op, _Q op ≤ n → _bi op →
       (_x op).isW = !op.isW ∧
       (_a6 op → _a6 (_x op)) ∧
       _q (_x op) = _q op ∧
       _aM (_x op) = _aM op ∧
       _ad (_x op) = _ae op ∧
       _ae (_x op) = _ad op ∧
       _R (_x op) = _S op ∧
       _S (_x op) = _R op) ∧
     (∀ ops, _E ops ≤ n → _I ops →
       (∀ side, _y side ops → _y (!side) (_z ops)) ∧
       _t (_z ops) = _t ops ∧
       _W (_z ops) = _W ops ∧
       _J (_z ops) = _N ops ∧
       _N (_z ops) = _J ops ∧
       _v (_z ops) = _w ops ∧
       _w (_z ops) = _v ops ∧
       (∀ q ∈ _z ops, ∃ p ∈ ops, q = _x p ∧ _q q = _q p) ∧
       ((_z ops).filter (fun op => decide (_q op = 1))).length =
         (ops.filter (fun op => decide (_q op = 1))).length) := by
 intro n
 induction n using Nat.strong_induction_on with
 | h n ih =>
   have hop : ∀ op, _Q op ≤ n → _bi op →
       (_x op).isW = !op.isW ∧
       (_a6 op → _a6 (_x op)) ∧
       _q (_x op) = _q op ∧
       _aM (_x op) = _aM op ∧
       _ad (_x op) = _ae op ∧
       _ae (_x op) = _ad op ∧
       _R (_x op) = _S op ∧
       _S (_x op) = _R op := by
     intro op hle hsym
     cases op with
     | pairW x y ws cs =>
       rcases hsym with ⟨hws, hcs⟩
       simp only [_Q] at hle
       rcases (ih (_E ws) (by omega)).2 ws le_rfl hws with ⟨hw_v, hw_df, hw_ds, hw_bw, hw_bc, hw_be, hw_ce, _, _⟩
       rcases (ih (_E cs) (by omega)).2 cs le_rfl hcs with ⟨hc_v, hc_df, hc_ds, hc_bw, hc_bc, hc_be, hc_ce, _, _⟩
       refine ⟨rfl, fun ⟨hx2, hxy, hvw, hvc⟩ => ⟨hx2, hxy, hc_v false hvc, hw_v true hvw⟩,
         by simp [_x, _q, hw_df, hc_df]; omega,
         by simp [_x, _aM, hw_ds, hc_ds]; omega,
         by simp [_x, _ad, _ae],
         by simp [_x, _ad, _ae],
         by simp only [_x, _R, _S]; rw [hc_bw, hw_be, hc_be, add_comm (_w cs)],
         by simp only [_x, _R, _S]; rw [hw_bc, hw_ce, hc_ce, add_comm (_v cs)]⟩
     | attachC x cs =>
       simp only [_bi] at hsym; simp only [_Q] at hle
       rcases (ih (_E cs) (by omega)).2 cs le_rfl hsym with ⟨hc_v, hc_df, hc_ds, hc_bw, hc_bc, hc_be, hc_ce, _, _⟩
       exact ⟨rfl, fun ⟨hx2, hvc⟩ => ⟨hx2, hc_v false hvc⟩,
         by simp [_x, _q, hc_df], by simp [_x, _aM, hc_ds],
         by simp [_x, _ad, _ae], by simp [_x, _ad, _ae],
         by simp only [_x, _R, _S]; rw [hc_bw, hc_be],
         by simp only [_x, _R, _S]; rw [hc_ce]⟩
     | pairC x y ws cs =>
       rcases hsym with ⟨hws, hcs⟩
       simp only [_Q] at hle
       rcases (ih (_E ws) (by omega)).2 ws le_rfl hws with ⟨hw_v, hw_df, hw_ds, hw_bw, hw_bc, hw_be, hw_ce, _, _⟩
       rcases (ih (_E cs) (by omega)).2 cs le_rfl hcs with ⟨hc_v, hc_df, hc_ds, hc_bw, hc_bc, hc_be, hc_ce, _, _⟩
       refine ⟨rfl, fun ⟨hy2, hyx, hvw, hvc⟩ => ⟨hy2, hyx, hc_v false hvc, hw_v true hvw⟩,
         by simp [_x, _q, hw_df, hc_df]; omega,
         by simp [_x, _aM, hw_ds, hc_ds]; omega,
         by simp [_x, _ad, _ae],
         by simp [_x, _ad, _ae],
         by simp only [_x, _R, _S]; rw [hc_bw, hw_be, hc_be, add_comm (_w cs)],
         by simp only [_x, _R, _S]; rw [hw_bc, hw_ce, hc_ce, add_comm (_v cs)]⟩
     | attachW x ws =>
       simp only [_bi] at hsym; simp only [_Q] at hle
       rcases (ih (_E ws) (by omega)).2 ws le_rfl hsym with ⟨hw_v, hw_df, hw_ds, hw_bw, hw_bc, hw_be, hw_ce, _, _⟩
       exact ⟨rfl, fun ⟨hx2, hvw⟩ => ⟨hx2, hw_v true hvw⟩,
         by simp [_x, _q, hw_df], by simp [_x, _aM, hw_ds],
         by simp [_x, _ad, _ae], by simp [_x, _ad, _ae],
         by simp only [_x, _R, _S]; rw [hw_be],
         by simp only [_x, _R, _S]; rw [hw_bc, hw_ce]⟩
   refine ⟨hop, ?_⟩
   intro ops hle hsym
   induction ops with
   | nil => simp [_z, _y, _t, _W, _J, _N, _v, _w]
   | cons a r ihr =>
     rcases hsym with ⟨ha_s, hr_s⟩
     simp only [_E] at hle
     have ha_pos : 1 ≤ _Q a := by cases a <;> (simp only [_Q]; omega)
     rcases hop a (by omega) ha_s with ⟨ha_w, ha_v, ha_df, ha_ds, ha_bw, ha_bc, ha_be, ha_ce⟩
     rcases ihr (by omega) hr_s with ⟨hr_v, hr_df, hr_ds, hr_bw, hr_bc, hr_be, hr_ce, hr_mem, hr_f1⟩
     refine ⟨fun side ⟨hw, hv, hvr⟩ => ⟨by rw [ha_w, hw], ha_v hv, hr_v side hvr⟩,
       by simp [_z, _t, ha_df, hr_df],
       by simp [_z, _W, ha_ds, hr_ds],
       by simp [_z, _J, _N, ha_bw, hr_bw],
       by simp [_z, _J, _N, ha_bc, hr_bc],
       by simp [_z, _v, _w, ha_be, hr_be],
       by simp [_z, _v, _w, ha_ce, hr_ce],
       fun q hq => by
         rcases List.mem_cons.mp hq with rfl | hqr
         · exact ⟨a, List.mem_cons_self, rfl, ha_df⟩
         · rcases hr_mem q hqr with ⟨p, hp, hqp, hdf⟩
           exact ⟨p, List.mem_cons_of_mem a hp, hqp, hdf⟩,
       by simp only [_z, List.filter_cons, ha_df]; split_ifs <;> simp [hr_f1]⟩

private def _f (it : _a) : _a := ⟨it.deg, _z it.ops⟩

private lemma _l (it : _a) (hsym : _I it.ops) :
   (_f it).deg = it.deg ∧
   (_f it).dF = it.dF ∧
   (_f it).ds = it.ds ∧
   (_f it).dbw = it.dbc ∧
   (_f it).dbc = it.dbw ∧
   (_f it).bExt = it.cExt ∧
   (_f it).cExt = it.bExt ∧
   _al (_f it) = _al it ∧
   ((_f it).ops = [] ↔ it.ops = []) ∧
   (∀ side, it.valid side → (_f it).valid (!side)) ∧
   (∀ q ∈ (_f it).ops, ∃ p ∈ it.ops, q = _x p ∧ _q q = _q p) := by
 rcases (_bk (_E it.ops)).2 it.ops le_rfl hsym with
   ⟨hv, hdf, hds, hbw, hbc, hbe, hce, hmem, hf1⟩
 refine ⟨rfl, hdf, hds, hbw, hbc, hbe, hce, hf1,
   by cases h : it.ops <;> simp [_f, _z, h],
   fun side ⟨h2, hvo⟩ => ⟨h2, hv side hvo⟩, hmem⟩

private lemma _H (L : List _a) (hsym : ∀ it ∈ L, _I it.ops) :
   (L.map _f).length = L.length ∧
   ((L.map _f).map _a.deg) = L.map _a.deg ∧
   _b (L.map _f) = _b L ∧
   _i (L.map _f) = _i L ∧
   _A (L.map _f) = _A L ∧
   _n (L.map _f) = _o L ∧
   _o (L.map _f) = _n L ∧
   _c (L.map _f) = _d L ∧
   _d (L.map _f) = _c L := by
 induction L with
 | nil => simp [_b, _i, _A, _n, _o, _c, _d]
 | cons a r ih =>
   rcases _l a (hsym a (by simp)) with ⟨hdeg, hdf, hds, hbw, hbc, hbe, hce, hu1, _, _, _⟩
   rcases ih (fun x hx => hsym x (by simp [hx])) with ⟨hl, hdg, h1, h2, h3, h4, h5, h6, h7⟩
   refine ⟨by simp [hl], by simp [hdeg, hdg],
     by simp only [_b, List.map_cons, List.sum_cons] at h1 ⊢; rw [hdf, h1],
     by simp only [_i, List.map_cons, List.sum_cons] at h2 ⊢; rw [hds, h2],
     by simp only [_A, List.map_cons, List.sum_cons] at h3 ⊢; rw [hu1, h3],
     by simp only [_n, _o, List.map_cons, ← Multiset.cons_coe] at h4 ⊢; rw [hdeg, hbw, h4],
     by simp only [_n, _o, List.map_cons, ← Multiset.cons_coe] at h5 ⊢; rw [hdeg, hbc, h5],
     by simp only [_c, _d, List.map_cons, List.sum_cons, hbe] at h6 ⊢; rw [h6],
     by simp only [_c, _d, List.map_cons, List.sum_cons, hce] at h7 ⊢; rw [h7]⟩

private lemma _a4 {d p q t sr b₁ c₁ : ℕ} (b_cur c_in : List _a)
   (hb_sym : ∀ it ∈ b_cur, _I it.ops) (hc_sym : ∀ it ∈ c_in, _I it.ops)
   (hsol : ∃ x y z : Perm (Fin d),
     fullCycleType x = t ::ₘ p ::ₘ q ::ₘ
       Multiset.replicate (sr + _i (c_in.map _f) + _i (b_cur.map _f)) 1 ∧
     fullCycleType y = _n (c_in.map _f) + _c (c_in.map _f) +
       _c (b_cur.map _f) + Multiset.replicate c₁ 1 ∧
     fullCycleType z = _o (b_cur.map _f) + _d (c_in.map _f) +
       _d (b_cur.map _f) + Multiset.replicate b₁ 1 ∧
     x * y * z = 1 ∧ Transitive x y z) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x = t ::ₘ p ::ₘ q ::ₘ
       Multiset.replicate (sr + _i b_cur + _i c_in) 1 ∧
     fullCycleType y = _n b_cur + _c b_cur + _c c_in +
       Multiset.replicate b₁ 1 ∧
     fullCycleType z = _o c_in + _d b_cur + _d c_in +
       Multiset.replicate c₁ 1 ∧
     x * y * z = 1 ∧ Transitive x y z := by
 rcases _H b_cur hb_sym with ⟨_, _, _, hb_ds, _, _, hb_cm, hb_be, hb_ce⟩
 rcases _H c_in hc_sym with ⟨_, _, _, hc_ds, _, hc_wm, _, hc_be, hc_ce⟩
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
 · rw [_au, hx, hb_ds, hc_ds, add_right_comm]
 · rw [_au, hz, hb_cm, hb_ce, hc_ce]; abel
 · rw [_au, hy, hc_wm, hc_be, hb_be]; abel

                                                                              

private lemma _X {ops : List S5Op}
   (hatt : ∀ op ∈ ops, (∃ x, op = S5Op.attachC x []) ∨ (∃ x, op = S5Op.attachW x [])) :
   _I ops ∧ (∀ op ∈ ops, _q op = 1) ∧
   _t ops = ops.length ∧
   (ops.filter (fun op => decide (_q op = 1))).length = ops.length := by
 induction ops with
 | nil => simp [_I, _t]
 | cons a r ih =>
   have ha := hatt a (by simp)
   rcases ih (fun q hq => hatt q (by simp [hq])) with ⟨hsr, hdf1r, hdfr, hfr⟩
   have ha_sym : _bi a := by rcases ha with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;> simp [_bi, _I]
   have ha_df : _q a = 1 := by rcases ha with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;> rfl
   refine ⟨⟨ha_sym, hsr⟩, fun op hop => by
       rcases List.mem_cons.mp hop with rfl | hr; exact ha_df; exact hdf1r op hr,
     by simp [_t, ha_df, hdfr]; omega,
     by simp [ha_df, hfr]⟩

private lemma _ax (L : List _a)
   (hatt : ∀ it ∈ L, ∀ op ∈ it.ops, (∃ x, op = S5Op.attachC x []) ∨ (∃ x, op = S5Op.attachW x [])) :
   (∀ it ∈ L, _I it.ops) ∧
   (∀ it ∈ L, ∀ op ∈ it.ops, _q op = 1) ∧
   (∀ it ∈ L, it.dF = it.ops.length) ∧
   (∀ it ∈ L, _al it = it.dF) ∧
   _A L = _b L := by
 refine ⟨fun it hit => (_X (hatt it hit)).1,
   fun it hit => (_X (hatt it hit)).2.1,
   fun it hit => (_X (hatt it hit)).2.2.1,
   fun it hit => by
     have h := _X (hatt it hit)
     dsimp only [_al, _a.dF]; rw [h.2.2.1, h.2.2.2], ?_⟩
 induction L with
 | nil => simp [_A, _b]
 | cons a r ih =>
   have ha := _X (hatt a (by simp))
   have hr := ih (fun it hit => hatt it (by simp [hit]))
   simp only [_A, _b, List.map_cons, List.sum_cons, _al, _a.dF, ha.2.2.1, ha.2.2.2]
   dsimp only [_A, _b] at hr; omega

private lemma _O {M : ℕ} (b c : List _a) (hM3 : 3 ≤ M)
   (hb : b.length = M) (hc : c.length = M)
   (hb0 : 3 ≤ (b[0]'(_U hb hM3)).deg)
   (hc0 : 3 ≤ ((c)[0]'(_U hc hM3)).deg) :
   _j b c = _j c b := by
 have h1 := _p b c (by clear * - hM3; omega) hb hc hb0 hc0
 have h2 := _p c b (by clear * - hM3; omega) hc hb hc0 hb0
 have hzip : ∀ (U V : List ℕ), U.length = V.length →
     ((U.zip V).map (fun p => min p.1 p.2)).sum = ((V.zip U).map (fun p => min p.1 p.2)).sum := by
   intro U; induction U with
   | nil => intro V h; cases V with | nil => simp | cons _ _ => simp at h
   | cons a r ih => intro V h; cases V with | nil => simp at h | cons b s =>
     simp only [List.zip_cons_cons, List.map_cons, List.sum_cons, ih s (by simpa using h)]; omega
 have hz := hzip (b.map (fun it => it.deg - 2)) (c.map (fun it => it.deg - 2)) (by simp [hb, hc])
 clear * - h1 h2 hz; omega

private lemma _M (L : List _a) (hlex : List.Pairwise _g L)
   (hsym : ∀ it ∈ L, _I it.ops) :
   List.Pairwise _g (L.map _f) := by
 induction L with
 | nil => simp
 | cons a r ih =>
   rcases List.pairwise_cons.mp hlex with ⟨ha, hr⟩
   rw [List.map_cons, List.pairwise_cons]
   refine ⟨fun x hx => ?_, ih hr (fun z hz => hsym z (by simp [hz]))⟩
   rcases List.mem_map.mp hx with ⟨b, hb, rfl⟩
   have hpa := _l a (hsym a (by simp))
   have hpb := _l b (hsym b (by simp [hb]))
   have hab := ha b hb
   dsimp only [_g] at hab ⊢
   rw [hpa.1, hpa.2.1, hpb.1, hpb.2.1]; exact hab

private lemma _b6 (L : List _a) (hsym : ∀ it ∈ L, _I it.ops)
   (hd2 : ∀ z ∈ L, z.deg = 2 → z.dF = 0 ∨ ∃ w ∈ L.erase z, z.dF ≤ w.dF + 1) :
   ∀ z ∈ L.map _f, z.deg = 2 → z.dF = 0 ∨ ∃ w ∈ (L.map _f).erase z, z.dF ≤ w.dF + 1 := by
 intro z hz hz2
 rcases List.mem_map.mp hz with ⟨a, ha, rfl⟩
 have hpa := _l a (hsym a ha)
 rcases hd2 a ha (by rw [← hpa.1]; exact hz2) with h0 | ⟨w, hw_er, haw⟩
 · left; rw [hpa.2.1, h0]
 · right
   have hw_in : w ∈ L := List.mem_of_mem_erase hw_er
   have hpw := _l w (hsym w hw_in)
   have hms_er : (a ::ₘ (L.erase a : Multiset _a)) = (L : Multiset _a) :=
     Multiset.cons_erase (Multiset.mem_coe.mpr ha)
   have hmap_er : (_f a ::ₘ ((L.erase a).map _f : Multiset _a)) =
       (L.map _f : Multiset _a) := by
     rw [← Multiset.map_coe, ← Multiset.map_cons, hms_er, Multiset.map_coe]
   have hmap_er2 : ((L.map _f).erase (_f a) : Multiset _a) =
       ((L.erase a).map _f : Multiset _a) := by
     have h1 := Multiset.cons_erase (Multiset.mem_coe.mpr (List.mem_map_of_mem (f := _f) ha))
     exact (Multiset.cons_inj_right (_f a)).mp (h1.trans hmap_er.symm)
   refine ⟨_f w, Multiset.mem_coe.mp (by rw [hmap_er2]; exact Multiset.mem_coe.mpr (List.mem_map_of_mem hw_er)), ?_⟩
   rw [hpa.2.1, hpw.2.1]; exact haw

private lemma _ap {L : List _a} (h : List.Pairwise _g L) :
   List.Pairwise (fun a b => a.deg ≥ b.deg) L :=
 h.imp (fun hab => by dsimp only [_g] at hab; omega)

private lemma _b7 (d : ℕ) (op : S5Op) (ops : List S5Op) (h2 : 2 ≤ _q op) :
   _G ⟨d, op :: ops⟩ = _q op + _G ⟨d, ops⟩ := by
 simp [_G, h2]

private lemma _ay {M b₁ sr Dm jb hc jc : ℕ}
   (b c bn cn : List _a) (hM4 : 4 ≤ M)
   (hbl : b.length = M) (hcl : c.length = M)
   (hbnl : bn.length = M - 1) (hcnl : cn.length = M - 1)
   (hblex : List.Pairwise _g b) (hclex : List.Pairwise _g c)
   (hbnlex : List.Pairwise _g bn) (hcnlex : List.Pairwise _g cn)
   (hjbM : jb < M) (hhcM : hc < M) (hjcM : jc < M)
   (hjb3 : 3 ≤ (b[jb]'(by clear * - hjbM hbl; omega)).deg)
   (hsr_ge : (b[jb]'(by clear * - hjbM hbl; omega)).deg - 2 ≤ sr)
   (hDm1 : 1 ≤ Dm)
   (hb1op : ∀ it ∈ b, ∀ op ∈ it.ops, _q op = 1)
   (hcops : ∀ it ∈ c, ∀ op ∈ it.ops, 1 ≤ _q op ∧ _q op ≤ Dm)
   (hcj_op1 : ∀ op ∈ ((c)[jc]'(by clear * - hjcM hcl; omega)).ops, _q op = 1)
   (hbd2 : ∀ z ∈ b, z.deg = 2 → z.dF = 0 ∨ ∃ w ∈ b.erase z, z.dF ≤ w.dF + 1)
   (hb_rep : ∃ w ∈ bn, 3 ≤ w.deg ∧ (b[jb]'(by clear * - hjbM hbl; omega)).dF ≤ w.dF)
   (hubb : 3 + sr + _b b ≤ M + b₁)
   (hDm3_in : 3 ≤ Dm → ∃ y ∈ c, Dm ≤ _G y)
   (hbn_eq : ((b[jb]'(by clear * - hjbM hbl; omega)) ::ₘ (bn : Multiset _a)) = (b : Multiset _a))
   (hcn_eq : (((c)[jc]'(by clear * - hjcM hcl; omega)) ::ₘ ((c)[hc]'(by clear * - hhcM hcl; omega)) ::ₘ (cn : Multiset _a)) =
     (⟨((c)[hc]'(by clear * - hhcM hcl; omega)).deg - ((b[jb]'(by clear * - hjbM hbl; omega)).deg - ((c)[jc]'(by clear * - hjcM hcl; omega)).deg),
       S5Op.pairC (b[jb]'(by clear * - hjbM hbl; omega)).deg ((c)[jc]'(by clear * - hjcM hcl; omega)).deg
         (b[jb]'(by clear * - hjbM hbl; omega)).ops ((c)[jc]'(by clear * - hjcM hcl; omega)).ops ::
         ((c)[hc]'(by clear * - hhcM hcl; omega)).ops⟩ ::ₘ (c : Multiset _a)))
   (hc0'_in : ⟨((c)[hc]'(by clear * - hhcM hcl; omega)).deg - ((b[jb]'(by clear * - hjbM hbl; omega)).deg - ((c)[jc]'(by clear * - hjcM hcl; omega)).deg),
       S5Op.pairC (b[jb]'(by clear * - hjbM hbl; omega)).deg ((c)[jc]'(by clear * - hjcM hcl; omega)).deg
         (b[jb]'(by clear * - hjbM hbl; omega)).ops ((c)[jc]'(by clear * - hjcM hcl; omega)).ops ::
         ((c)[hc]'(by clear * - hhcM hcl; omega)).ops⟩ ∈ cn) :
   let bj := b[jb]'(by clear * - hjbM hbl; omega)
   let cj := (c)[jc]'(by clear * - hjcM hcl; omega)
   let c0 := (c)[hc]'(by clear * - hhcM hcl; omega)
   let op := S5Op.pairC bj.deg cj.deg bj.ops cj.ops
   let c0' : _a := ⟨c0.deg - (bj.deg - cj.deg), op :: c0.ops⟩
   let Dm1 := max Dm (2 + bj.u1 + cj.u1)
   (∀ it ∈ bn, it ∈ b) ∧
   (∀ it ∈ cn, it = c0' ∨ it ∈ c) ∧
   _q op = 2 + bj.u1 + cj.u1 ∧
   _G c0' = 2 + bj.u1 + cj.u1 + _G c0 ∧
   c0'.u1 = c0.u1 ∧
   (∀ it ∈ bn, ∀ q ∈ it.ops, _q q = 1) ∧
   (∀ it ∈ cn, ∀ q ∈ it.ops, 1 ≤ _q q ∧ _q q ≤ Dm1) ∧
   (∀ z ∈ bn, z.deg = 2 → z.dF = 0 ∨ ∃ w ∈ bn.erase z, z.dF ≤ w.dF + 1) ∧
   3 + (sr - (bj.deg - 2)) + _b bn ≤ M - 1 + b₁ ∧
   (b[M - 1]'(by clear * - hM4 hbl; omega)).deg ≤ (bn[M - 1 - 1]'(by clear * - hM4 hbnl; omega)).deg ∧
   (cn[0]'(by clear * - hM4 hcnl; omega)).deg ≤ ((c)[0]'(by clear * - hM4 hcl; omega)).deg ∧
   (3 ≤ Dm1 → ∃ y ∈ cn, Dm1 ≤ _G y) := by
 intro bj cj c0 op c0' Dm1
 have _ := hbnlex; have _ := hcnlex; have _ := hDm1
 have hbpw := _ap hblex
 have hcpw := _ap hclex
 have hbj_u1 : bj.dF = bj.u1 :=
   (_F bj (hb1op _ (List.getElem_mem _))).2.symm
 have hcj_u1 : cj.dF = cj.u1 :=
   (_F cj hcj_op1).2.symm
 have hop_df : _q op = 2 + bj.u1 + cj.u1 := by
   simp only [op, _q]; change 2 + bj.dF + cj.dF = 2 + bj.u1 + cj.u1; rw [hbj_u1, hcj_u1]
 have hc0'_O : _G c0' = 2 + bj.u1 + cj.u1 + _G c0 := by
   have hge2 : 2 ≤ _q op := by clear * - hop_df; omega
   have h1 := _b7 (c0.deg - (bj.deg - cj.deg)) op c0.ops hge2
   change _G ⟨c0.deg - (bj.deg - cj.deg), op :: c0.ops⟩ = 2 + bj.u1 + cj.u1 + _G c0
   rw [h1, hop_df]; rfl
 have hc0'_u1 : c0'.u1 = c0.u1 := by
   have h1 : _q op ≠ 1 := by clear * - hop_df; omega
   simp [c0', _a.u1, _al, h1]
 have hbn_sub : ∀ it ∈ bn, it ∈ b := fun it hit => by
   have hm : it ∈ (bj ::ₘ (bn : Multiset _a)) := by simp [hit]
   rw [hbn_eq] at hm; exact Multiset.mem_coe.mp hm
 have hcn_mem : ∀ it ∈ cn, it = c0' ∨ it ∈ c := fun it hit => by
   have hm : it ∈ (cj ::ₘ c0 ::ₘ (cn : Multiset _a)) := by simp [hit]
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
         have hms : (bj ::ₘ ((bn.erase z : List _a) : Multiset _a)) = ((b.erase z : List _a) : Multiset _a) := by
           have h1 := congrArg (fun ms : Multiset _a => ms.erase z) hbn_eq
           rw [Multiset.erase_cons_tail _ hne_bz, Multiset.coe_erase, Multiset.coe_erase] at h1; exact h1
         have hwm : w ∈ (bj ::ₘ ((bn.erase z : List _a) : Multiset _a)) := by rw [hms]; exact Multiset.mem_coe.mpr hwer
         rcases Multiset.mem_cons.mp hwm with rfl | hw'; exact absurd rfl hwbj; exact Multiset.mem_coe.mp hw',
   by
     change (bj ::ₘ (bn : Multiset _a)) = (b : Multiset _a) at hbn_eq
     change 3 ≤ bj.deg at hjb3; change bj.deg - 2 ≤ sr at hsr_ge
     have hdf_b := congrArg (fun ms : Multiset _a => (ms.map _a.dF).sum) hbn_eq
     simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at hdf_b
     dsimp only [_b] at hubb ⊢; clear * - hubb hdf_b hjb3 hsr_ge; omega,
   by
     rcases List.getElem_of_mem (hbn_sub _ (List.getElem_mem (l := bn) (n := M - 1 - 1) (by clear * - hM4 hbnl; omega))) with ⟨i, hi, heq⟩
     rw [← heq]; by_cases he : i = M - 1; subst he; exact le_rfl
     exact _e hbpw (i := i) (j := M - 1) (by clear * - hi he hbl; omega) (by clear * - hM4 hbl; omega),
   by
     rcases hcn_mem _ (List.getElem_mem (l := cn) (n := 0) (by clear * - hM4 hcnl; omega)) with h | hin
     · rw [h]; dsimp only [c0']
       have hle : c0.deg ≤ ((c)[0]'(by clear * - hM4 hcl; omega)).deg := by
         cases hc with | zero => exact le_rfl | succ j => exact _e hcpw (i := 0) (j := j + 1) (by omega) (by clear * - hhcM hcl; omega)
       clear * - hle; omega
     · rcases List.getElem_of_mem hin with ⟨i, hi, heq⟩
       rw [← heq]; cases i with | zero => exact le_rfl | succ j => exact _e hcpw (i := 0) (j := j + 1) (by omega) hi,
   fun h3 => by
     dsimp only [Dm1] at h3 ⊢
     by_cases hle : Dm ≤ 2 + bj.u1 + cj.u1
     · exact ⟨c0', hc0'_in, by rw [hc0'_O, max_eq_right hle]; omega⟩
     · have hmax : max Dm (2 + bj.u1 + cj.u1) = Dm := max_eq_left (by clear * - hle; omega)
       rcases hDm3_in (by clear * - h3 hmax; omega) with ⟨y, hy_in, hy_O⟩
       by_cases hyc0 : y = c0
       · subst hyc0; exact ⟨c0', hc0'_in, by rw [hc0'_O, hmax]; clear * - hy_O; omega⟩
       · have hne_cj : y ≠ cj := fun h => by
           rw [h] at hy_O; have := (_F cj hcj_op1).1; clear * - this hy_O h3 hmax; omega
         have hy_cn : y ∈ cn := by
           have hcnt := congrArg (fun ms : Multiset _a => ms.count y) hcn_eq
           change (cj ::ₘ c0 ::ₘ (cn : Multiset _a)).count y =
             (c0' ::ₘ (c : Multiset _a)).count y at hcnt
           simp only [Multiset.count_cons, Multiset.coe_count] at hcnt
           rw [if_neg hne_cj, if_neg hyc0] at hcnt
           have hpos : 0 < c.count y := List.count_pos_iff.mpr hy_in
           exact List.count_pos_iff.mp (by split_ifs at hcnt <;> clear * - hcnt hpos <;> omega)
         exact ⟨y, hy_cn, by rw [hmax]; exact hy_O⟩⟩

private lemma _ah {L : List _a} {Dm : ℕ}
   (h1 : ∀ it ∈ L, ∀ op ∈ it.ops, 1 ≤ _q op)
   (hex : ∃ y ∈ L, Dm ≤ _G y) :
   _A L + Dm ≤ _b L := by
 have hsum_O : _b L = _A L + (L.map _G).sum := by
   dsimp only [_b, _A]; clear hex; induction L with
   | nil => simp
   | cons a tl ih =>
     have ha := _B a (h1 a (by simp))
     dsimp only [_a.u1] at ha
     have htl := ih (fun it hit => h1 it (by simp [hit]))
     simp only [List.map_cons, List.sum_cons]; clear * - ha htl; omega
 rcases hex with ⟨y, hy_in, hy_O⟩
 have hle := List.le_sum_of_mem (List.mem_map_of_mem (f := _G) hy_in)
 clear * - hsum_O hle hy_O; omega

private lemma _Y {L : List _a}
   (hpw : List.Pairwise (fun a b => a.deg ≥ b.deg) L) {i : ℕ} (hi : i < L.length) (h0 : 0 < L.length) :
   (L[i]'hi).deg ≤ (L[0]'h0).deg := by
 cases i with | zero => exact le_rfl | succ m => exact _e hpw (Nat.zero_lt_succ m) hi

private lemma _m {L : List _a}
   (hpw : List.Pairwise (fun a b => a.deg ≥ b.deg) L) {i j : ℕ} (hij : i ≤ j) (hi : i < L.length) (hj : j < L.length) :
   (L[j]'hj).deg ≤ (L[i]'hi).deg := by
 rcases Nat.eq_or_lt_of_le hij with rfl | hlt
 · exact le_rfl
 · exact _e hpw hlt hj

private lemma _ai {α : Type*} (f : α → ℕ) (L : List α) {i : ℕ}
   (h0 : 0 < L.length) (hi : i + 1 < L.length) :
   f (L[0]'h0) + f (L[i + 1]'hi) ≤ (L.map f).sum := by
 cases L with
 | nil => simp at h0
 | cons a tl =>
   simp only [List.map_cons, List.sum_cons, List.getElem_cons_zero, List.getElem_cons_succ]
   have htl := List.le_sum_of_mem (List.mem_map_of_mem (f := f) (List.getElem_mem (l := tl) (n := i) (by simpa using hi)))
   omega

                                                                                                    

private lemma _aj {L1 L2 : List ℕ}
   (h1 : List.Pairwise (· ≥ ·) L1) (h2 : List.Pairwise (· ≥ ·) L2)
   (h : (L1 : Multiset ℕ) = (L2 : Multiset ℕ)) : L1 = L2 := by
 induction L1 generalizing L2 with
 | nil => cases L2 with | nil => rfl | cons _ _ => simpa using congrArg Multiset.card h
 | cons a r ih =>
   cases L2 with
   | nil => simpa using congrArg Multiset.card h
   | cons d s =>
     have had : a = d := by
       have ha : a ∈ d :: s := Multiset.mem_coe.mp (by rw [← h]; exact Multiset.mem_coe.mpr (List.mem_cons_self ..))
       have hd : d ∈ a :: r := Multiset.mem_coe.mp (by rw [h]; exact Multiset.mem_coe.mpr (List.mem_cons_self ..))
       have hle1 : a ≤ d := by rcases List.mem_cons.mp ha with rfl | h'; exact le_rfl; exact (List.pairwise_cons.mp h2).1 a h'
       have hle2 : d ≤ a := by rcases List.mem_cons.mp hd with rfl | h'; exact le_rfl; exact (List.pairwise_cons.mp h1).1 d h'
       exact le_antisymm hle1 hle2
     subst had; congr 1
     exact ih (List.pairwise_cons.mp h1).2 (List.pairwise_cons.mp h2).2
       ((Multiset.cons_inj_right a).mp (by simpa using h))

                                                                                                  

private lemma _s {M : ℕ} (b c : List _a)
   (hM2 : 2 ≤ M) (hbl : b.length = M) (hcl : c.length = M)
   (hb2 : ∀ it ∈ b, 2 ≤ it.deg) (hc2 : ∀ it ∈ c, 2 ≤ it.deg)
   (hb0 : 3 ≤ (b[0]'(by clear * - hM2 hbl; omega)).deg)
   (hc0 : 3 ≤ ((c)[0]'(by clear * - hM2 hcl; omega)).deg) :
   (_j b c + 1) + (∑ i : Fin M, (((c)[i.val]'(by clear * - i hcl; omega)).deg - (b[i.val]'(by clear * - i hbl; omega)).deg)) =
     (c.map _a.deg).sum - 2 * M := by
 have hd := _p b c (by clear * - hM2; omega) hbl hcl hb0 hc0
 have hzip_sum : (((b.map (fun it => it.deg - 2)).zip (c.map (fun it => it.deg - 2))).map (fun p => min p.1 p.2)).sum =
     ∑ i : Fin M, min ((b[i.val]'(by clear * - i hbl; omega)).deg - 2) (((c)[i.val]'(by clear * - i hcl; omega)).deg - 2) := by
   rw [← List.sum_ofFn]; congr 1
   apply List.ext_getElem (by simp [hbl, hcl]); intro i hi _; simp
 have hcsum : (c.map _a.deg).sum - 2 * M = ∑ i : Fin M, (((c)[i.val]'(by clear * - i hcl; omega)).deg - 2) := by
   have h1 := _af c hc2
   have h2 : (c.map (fun it => it.deg - 2)).sum = ∑ i : Fin M, (((c)[i.val]'(by clear * - i hcl; omega)).deg - 2) := by
     rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hcl]); intro i hi _; simp
   clear * - h1 h2 hcl; omega
 rw [hd, hzip_sum, hcsum, ← Finset.sum_add_distrib]
 refine Finset.sum_congr rfl fun i _ => ?_
 have hb := hb2 _ (List.getElem_mem (l := b) (n := i.val) (by clear * - i hbl; omega))
 have hc := hc2 _ (List.getElem_mem (l := c) (n := i.val) (by clear * - i hcl; omega))
 clear * - hb hc; omega

private lemma _a8 {M sr b₁ c₁ xb hc : ℕ} (b c b' c' : List _a)
   (hM4 : 4 ≤ M) (hxb3 : 3 ≤ xb) (hbl : b.length = M) (hcl : c.length = M)
   (hbl' : b'.length = M - 1) (hcl' : c'.length = M - 1)
   (hbpw : List.Pairwise (fun a b => a.deg ≥ b.deg) b) (hcpw : List.Pairwise (fun a b => a.deg ≥ b.deg) c)
   (hbpw' : List.Pairwise (fun a b => a.deg ≥ b.deg) b') (hcpw' : List.Pairwise (fun a b => a.deg ≥ b.deg) c')
   (hb2 : ∀ it ∈ b, xb ≤ it.deg) (hc2 : ∀ it ∈ c, 2 ≤ it.deg)
   (hb2' : ∀ it ∈ b', xb ≤ it.deg) (hc2' : ∀ it ∈ c', 2 ≤ it.deg)
   (hb0' : 3 ≤ (b'[0]'(by clear * - hM4 hbl'; omega)).deg) (hc0' : 3 ≤ (c'[0]'(by clear * - hM4 hcl'; omega)).deg)
   (hhcM : hc < M) (hhc_lt : (b[hc]'(by clear * - hhcM hbl; omega)).deg < ((c)[hc]'(by clear * - hhcM hcl; omega)).deg)
   (hhc_last : ∀ j (hj : j < M), ((c)[j]'(by clear * - hj hcl; omega)).deg = ((c)[hc]'(by clear * - hhcM hcl; omega)).deg → j ≤ hc)
   (hbm : ((b[M - 1]'(by clear * - hM4 hbl; omega)) ::ₘ (b' : Multiset _a)) = (b : Multiset _a))
   (hcm : (((c)[M - 1]'(by clear * - hM4 hcl; omega)) ::ₘ ((c)[hc]'(by clear * - hhcM hcl; omega)) ::ₘ (c' : Multiset _a)) =
     (⟨((c)[hc]'(by clear * - hhcM hcl; omega)).deg - ((b[M - 1]'(by clear * - hM4 hbl; omega)).deg - 2),
       S5Op.pairC (b[M - 1]'(by clear * - hM4 hbl; omega)).deg 2 (b[M - 1]'(by clear * - hM4 hbl; omega)).ops ((c)[M - 1]'(by clear * - hM4 hcl; omega)).ops :: ((c)[hc]'(by clear * - hhcM hcl; omega)).ops⟩ ::ₘ (c : Multiset _a)))
   (hc_last : ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg = 2)
   (hch'_ge2 : 2 ≤ ((c)[hc]'(by clear * - hhcM hcl; omega)).deg - ((b[M - 1]'(by clear * - hM4 hbl; omega)).deg - 2))
   (hs1 : (b.map _a.deg).sum = (2 * M + 1) + sr + c₁) (hs2 : (b.map _a.deg).sum + b₁ = (c.map _a.deg).sum + c₁)
   (hs1' : (b'.map _a.deg).sum = (2 * (M - 1) + 1) + (sr - ((b[M - 1]'(by clear * - hM4 hbl; omega)).deg - 2)) + c₁)
   (hs2' : (b'.map _a.deg).sum + b₁ = (c'.map _a.deg).sum + c₁)
   (hover : _j b c < sr) :
   (sr - ((b[M - 1]'(by clear * - hM4 hbl; omega)).deg - 2)) - _j b' c' + 1 ≤ sr - _j b c := by
 have hb0 : 3 ≤ (b[0]'(by clear * - hM4 hbl; omega)).deg := by have := hb2 _ (List.getElem_mem (l := b) (n := 0) (by clear * - hM4 hbl; omega)); clear * - this hxb3; omega
 have hc0 : 3 ≤ ((c)[0]'(by clear * - hM4 hcl; omega)).deg := by
   have h1 := hb2 _ (List.getElem_mem (l := b) (n := hc) (by clear * - hhcM hbl; omega))
   have h2 : ((c)[hc]'(by clear * - hhcM hcl; omega)).deg ≤ ((c)[0]'(by clear * - hM4 hcl; omega)).deg := by
     cases hc with | zero => exact le_rfl | succ j => exact _e hcpw (i := 0) (j := j + 1) (by omega) (by clear * - hhcM hcl; omega)
   clear * - h1 h2 hhc_lt hxb3; omega
 have hb2_ge2 : ∀ it ∈ b, 2 ≤ it.deg := fun it hit => by have := hb2 it hit; clear * - this hxb3; omega
 have hb2'_ge2 : ∀ it ∈ b', 2 ≤ it.deg := fun it hit => by have := hb2' it hit; clear * - this hxb3; omega
 have hpos := _s b c (by clear * - hM4; omega) hbl hcl hb2_ge2 hc2 hb0 hc0
 have hpos' := _s b' c' (by clear * - hM4; omega) hbl' hcl' hb2'_ge2 hc2' hb0' hc0'
                                                                                             
 have hb'_deg : ∀ i (hi : i < M - 1), (b'[i]'(by clear * - hi hbl'; omega)).deg = (b[i]'(by clear * - hi hbl; omega)).deg := by
   have h1 : (b'.map _a.deg : Multiset ℕ) = ((b.take (M - 1)).map _a.deg : Multiset ℕ) := by
     have htk : ((b[M - 1]'(by clear * - hM4 hbl; omega)) ::ₘ (b.take (M - 1) : Multiset _a)) = (b : Multiset _a) := by
       have hdrop : b.drop (M - 1) = [b[M - 1]'(by clear * - hM4 hbl; omega)] := by
         apply List.ext_getElem (by simp [hbl]; clear * - hM4; omega)
         intro k hk _; simp at hk; have hk0 : k = 0 := by clear * - hk hbl hM4; omega
         subst hk0; simp
       conv_rhs => rw [← List.take_append_drop (M - 1) b, hdrop]
       rw [← Multiset.coe_add]; simp [← Multiset.singleton_add, add_comm]
     have h2 := congrArg (Multiset.map _a.deg) (hbm.trans htk.symm)
     simpa [Multiset.map_cons] using h2
   have hsort_eq : ∀ (L1 L2 : List ℕ), List.Pairwise (· ≥ ·) L1 → List.Pairwise (· ≥ ·) L2 →
       (L1 : Multiset ℕ) = (L2 : Multiset ℕ) → L1 = L2 := by
     intro L1; induction L1 with
     | nil => intro L2 _ _ hm; exact (List.eq_nil_of_length_eq_zero (by have := congrArg Multiset.card hm; simpa using this.symm)).symm
     | cons x r ih =>
       intro L2 hp1 hp2 hm
       cases L2 with
       | nil => exfalso; have := congrArg Multiset.card hm; simp at this
       | cons y s =>
         have hxy : x = y := by
           have hx : x ∈ (y :: s : List ℕ) := Multiset.mem_coe.mp (by rw [← hm]; simp)
           have hy : y ∈ (x :: r : List ℕ) := Multiset.mem_coe.mp (by rw [hm]; simp)
           have h1 : x ≤ y := by rcases List.mem_cons.mp hx with rfl | hs; exact le_rfl; exact (List.pairwise_cons.mp hp2).1 x hs
           have h2 : y ≤ x := by rcases List.mem_cons.mp hy with rfl | hr; exact le_rfl; exact (List.pairwise_cons.mp hp1).1 y hr
           clear * - h1 h2; omega
         subst hxy; congr 1
         exact ih s (List.pairwise_cons.mp hp1).2 (List.pairwise_cons.mp hp2).2 ((Multiset.cons_inj_right x).mp (by simpa using hm))
   have hpw1 : List.Pairwise (· ≥ ·) (b'.map _a.deg) := List.pairwise_map.mpr hbpw'
   have hpw2 : List.Pairwise (· ≥ ·) ((b.take (M - 1)).map _a.deg) :=
     List.pairwise_map.mpr (hbpw.sublist (List.take_sublist _ _))
   have heq := hsort_eq _ _ hpw1 hpw2 h1
   intro i hi
   have hget := congrArg (fun L => L[i]?) heq
   have hi1 : i < (b'.map _a.deg).length := by simp [hbl']; clear * - hi; omega
   have hi2 : i < ((b.take (M - 1)).map _a.deg).length := by simp [hbl]; clear * - hi hM4; omega
   rw [List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2] at hget
   simpa using hget
                                                                                                                                
 have hc'_le : ∀ i (hi : i < M - 1), (c'[i]'(by clear * - hi hcl'; omega)).deg ≤ ((c)[i]'(by clear * - hi hcl; omega)).deg ∧
     (i = hc → (c'[i]'(by clear * - hi hcl'; omega)).deg < ((c)[hc]'(by clear * - hhcM hcl; omega)).deg) := by
   let D_ch := ((c)[hc]'(by clear * - hhcM hcl; omega)).deg
   let D_ch' := D_ch - ((b[M - 1]'(by clear * - hM4 hbl; omega)).deg - 2)
   have hD_lt : D_ch' < D_ch := by
     have h1 := hb2 _ (List.getElem_mem (l := b) (n := M - 1) (by clear * - hM4 hbl; omega))
     have h2 := hb2 _ (List.getElem_mem (l := b) (n := hc) (by clear * - hhcM hbl; omega))
     clear * - h1 h2 hhc_lt hxb3; omega
   have hcnt_le : ∀ (T : ℕ), (c'.filter (fun z => decide (T ≤ z.deg))).length + (if T ≤ D_ch ∧ D_ch' < T then 1 else 0) ≤
       (c.filter (fun z => decide (T ≤ z.deg))).length := fun T => by
     have h1 := congrArg (fun m : Multiset _a => (m.filter (fun z => decide (T ≤ z.deg))).card) hcm
     simp only [Multiset.filter_cons, Multiset.filter_coe, decide_eq_true_eq] at h1
     have h2 : ¬ (T ≤ ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg ∧ D_ch' < T) := by
       rw [hc_last]; clear * - hch'_ge2; omega
     dsimp only [D_ch, D_ch'] at hD_lt h2 ⊢
     rw [hc_last] at h1
     clear * - h1 hD_lt h2 hch'_ge2
     split_ifs at h1 ⊢ <;>
       simp only [Multiset.card_add, Multiset.card_singleton, Multiset.coe_card, zero_add] at h1 <;>
       omega
   have hge_of_cnt : ∀ {N : ℕ} (L : List _a) (hL : L.length = N) (hpw : List.Pairwise (fun a b => a.deg ≥ b.deg) L)
       (k T : ℕ) (hk : k < N), T ≤ (L[k]'(by clear * - hk hL; omega)).deg → k + 1 ≤ (L.filter (fun z => decide (T ≤ z.deg))).length := by
     intro N L hL hpw k T hk hge
     have h1 : (L.take (k + 1)).filter (fun z => decide (T ≤ z.deg)) = L.take (k + 1) := by
       rw [List.filter_eq_self]; intro z hz
       rcases List.getElem_of_mem hz with ⟨r, hr, rfl⟩; rw [List.getElem_take]
       have h2 : (L[k]'(by clear * - hk hL; omega)).deg ≤ (L[r]'(by simp at hr; clear * - hr hL; omega)).deg := by
         by_cases he : r = k; subst he; exact le_rfl
         exact _e hpw (i := r) (j := k) (by simp at hr; clear * - hr he; omega) (by clear * - hk hL; omega)
       simp; clear * - h2 hge; omega
     have h2 : (L.take (k + 1)).length ≤ (L.filter (fun z => decide (T ≤ z.deg))).length := by
       conv_rhs => rw [← List.take_append_drop (k + 1) L]
       rw [List.filter_append, List.length_append, h1]; omega
     simp [hL, show min (k + 1) N = k + 1 by clear * - hk; omega] at h2; exact h2
   have hlt_of_cnt : ∀ {N : ℕ} (L : List _a) (hL : L.length = N) (hpw : List.Pairwise (fun a b => a.deg ≥ b.deg) L)
       (k T : ℕ) (hk : k < N), k < (L.filter (fun z => decide (T ≤ z.deg))).length → T ≤ (L[k]'(by clear * - hk hL; omega)).deg := by
     intro N L hL hpw k T hk hlt; by_contra hltT
     have hsub : (L.filter (fun z => decide (T ≤ z.deg))).length ≤ k := by
       have heq : L.filter (fun z => decide (T ≤ z.deg)) = (L.take k).filter (fun z => decide (T ≤ z.deg)) := by
         conv_lhs => rw [← List.take_append_drop k L]; rw [List.filter_append]
         have hdrop : (L.drop k).filter (fun z => decide (T ≤ z.deg)) = [] := by
           rw [List.filter_eq_nil_iff]; intro z hz
           rcases List.getElem_of_mem hz with ⟨r, hr, rfl⟩; rw [List.getElem_drop]
           have h1 : (L[k + r]'(by simp at hr; clear * - hr hL; omega)).deg ≤ (L[k]'(by clear * - hk hL; omega)).deg := by
             cases r with | zero => exact le_rfl | succ m => exact _e hpw (i := k) (j := k + m + 1) (by omega) (by simp at hr; clear * - hr hL; omega)
           simp; clear * - h1 hltT; omega
         rw [hdrop, List.append_nil]
       rw [heq]; have := List.length_filter_le (fun z : _a => decide (T ≤ z.deg)) (L.take k)
       simp [hL, show min k N = k by clear * - hk; omega] at this; exact this
     clear * - hlt hsub; omega
   intro i hi
   refine ⟨?_, fun heq => ?_⟩
   · have h1 := hge_of_cnt c' hcl' hcpw' i (c'[i]'(by clear * - hi hcl'; omega)).deg hi le_rfl
     have h2 := hcnt_le (c'[i]'(by clear * - hi hcl'; omega)).deg
     exact hlt_of_cnt c hcl hcpw i _ (by clear * - hi; omega) (by clear * - h1 h2; omega)
   · subst i; by_contra hge
     have h1 := hge_of_cnt c' hcl' hcpw' hc D_ch hi (by clear * - hge; omega)
     have h2 := hcnt_le D_ch; rw [if_pos ⟨le_rfl, hD_lt⟩] at h2
     have hcnt_c : (c.filter (fun z => decide (D_ch ≤ z.deg))).length ≤ hc + 1 := by
       have heq_f : c.filter (fun z => decide (D_ch ≤ z.deg)) = (c.take (hc + 1)).filter (fun z => decide (D_ch ≤ z.deg)) := by
         conv_lhs => rw [← List.take_append_drop (hc + 1) c]
         rw [List.filter_append]
         have hdrop : (c.drop (hc + 1)).filter (fun z => decide (D_ch ≤ z.deg)) = [] := by
           rw [List.filter_eq_nil_iff]; intro z hz
           rcases List.getElem_of_mem hz with ⟨r, hr, rfl⟩; rw [List.getElem_drop]
           have hle_c : ((c)[hc + 1 + r]'(by simp at hr; clear * - hr hcl; omega)).deg ≤ D_ch :=
             _e hcpw (i := hc) (j := hc + 1 + r) (by omega) (by simp at hr; clear * - hr hcl; omega)
           have hne_c : ((c)[hc + 1 + r]'(by simp at hr; clear * - hr hcl; omega)).deg ≠ D_ch := fun heq => by
             have := hhc_last (hc + 1 + r) (by simp at hr; clear * - hr hcl; omega) heq; omega
           simp; clear * - hle_c hne_c; omega
         rw [hdrop, List.append_nil]
       rw [heq_f]; have := List.length_filter_le (fun z : _a => decide (D_ch ≤ z.deg)) (c.take (hc + 1))
       simp [hcl, show min (hc + 1) M = hc + 1 by clear * - hi; omega] at this; exact this
     clear * - h1 h2 hcnt_c; omega
 have hhc_ltM1 : hc < M - 1 := by
   by_contra hge
   have heq : hc = M - 1 := by clear * - hhcM hge; omega
   subst heq; have h1 := hb2 _ (List.getElem_mem (l := b) (n := M - 1) (by clear * - hM4 hbl; omega))
   clear * - hhc_lt hc_last h1 hxb3; omega
 have hsum_drop : (∑ i : Fin (M - 1), ((c'[i.val]'(by clear * - i hcl'; omega)).deg - (b'[i.val]'(by clear * - i hbl'; omega)).deg)) + 1 ≤
     ∑ i : Fin M, (((c)[i.val]'(by clear * - i hcl; omega)).deg - (b[i.val]'(by clear * - i hbl; omega)).deg) := by
   have hsplit : (∑ i : Fin M, (((c)[i.val]'(by clear * - i hcl; omega)).deg - (b[i.val]'(by clear * - i hbl; omega)).deg)) =
       (∑ i : Fin (M - 1), (((c)[i.val]'(by clear * - i hcl; omega)).deg - (b[i.val]'(by clear * - i hbl; omega)).deg)) +
         (((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg - (b[M - 1]'(by clear * - hM4 hbl; omega)).deg) := by
     have hM_eq : M = (M - 1) + 1 := by clear * - hM4; omega
     have h1 : ∀ (f : ℕ → ℕ), (∑ i : Fin M, f i.val) = (∑ i : Fin (M - 1), f i.val) + f (M - 1) := fun f => by
       have h2 : (∑ i : Fin M, f i.val) = ∑ k ∈ Finset.range M, f k := Fin.sum_univ_eq_sum_range f M
       have h3 : (∑ i : Fin (M - 1), f i.val) = ∑ k ∈ Finset.range (M - 1), f k := Fin.sum_univ_eq_sum_range f (M - 1)
       rw [h2, h3]; conv_lhs => rw [hM_eq, Finset.sum_range_succ]
     exact h1 (fun k => (if hk : k < M then ((c)[k]'(by clear * - hk hcl; omega)).deg - (b[k]'(by clear * - hk hbl; omega)).deg else 0)) |> fun h => by
       simpa [show ∀ i : Fin (M - 1), i.val < M by intro i; clear * - i; omega, show M - 1 < M by clear * - hM4; omega] using h
   rw [hsplit]
   let i_hc : Fin (M - 1) := ⟨hc, hhc_ltM1⟩
   have hpt_le : ∀ i : Fin (M - 1),
       ((c'[i.val]'(by clear * - i hcl'; omega)).deg - (b'[i.val]'(by clear * - i hbl'; omega)).deg) +
         (if i = i_hc then 1 else 0) ≤
       (((c)[i.val]'(by clear * - i hcl; omega)).deg - (b[i.val]'(by clear * - i hbl; omega)).deg) := fun i => by
     have hbi := hb'_deg i.val i.isLt
     have hci := hc'_le i.val i.isLt
     by_cases he : i = i_hc
     · subst he; rw [if_pos rfl]
       have hlt := hci.2 rfl
       rw [hbi]; dsimp only [i_hc] at hlt ⊢; clear * - hlt hhc_lt; omega
     · rw [if_neg he, hbi]; have hle := hci.1; clear * - hle; omega
   have hsum_le := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpt_le i)
   rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ i_hc)] at hsum_le
   clear * - hsum_le; omega
 have hsc : (c.map _a.deg).sum - 2 * M = 1 + sr + b₁ := by clear * - hs1 hs2 hM4; omega
 have hsc' : (c'.map _a.deg).sum - 2 * (M - 1) = 1 + (sr - ((b[M - 1]'(by clear * - hM4 hbl; omega)).deg - 2)) + b₁ := by
   clear * - hs1' hs2' hM4; omega
 rw [hsc] at hpos; rw [hsc'] at hpos'
 clear * - hpos hpos' hsum_drop hover; omega

private lemma _aJ {M sr b₁ c₁ xb : ℕ} (b c : List _a)
   (hM4 : 4 ≤ M) (hxb3 : 3 ≤ xb) (hb1 : 1 ≤ b₁)
   (hbl : b.length = M) (hcl : c.length = M)
   (hbpw : List.Pairwise (fun a b => a.deg ≥ b.deg) b) (hcpw : List.Pairwise (fun a b => a.deg ≥ b.deg) c)
   (hb_ge : ∀ it ∈ b, xb ≤ it.deg) (hc_rng : ∀ it ∈ c, 2 ≤ it.deg ∧ it.deg ≤ xb + 1)
   (hc0 : 3 ≤ ((c)[0]'(by clear * - hM4 hcl; omega)).deg)
   (hs1 : (b.map _a.deg).sum = (2 * M + 1) + sr + c₁)
   (hs2 : (b.map _a.deg).sum + b₁ = (c.map _a.deg).sum + c₁)
   (hub_b : 3 + sr + _A b ≤ M + b₁)
   (hover : _j b c < sr) :
   ∃ i : Fin M, 1 ≤ i.val ∧ (b[i.val]'(by clear * - i hbl; omega)).deg = xb ∧
     (b[i.val]'(by clear * - i hbl; omega)).u1 = 0 := by
 have hb2 : ∀ it ∈ b, 2 ≤ it.deg := fun it hit => by have := hb_ge it hit; clear * - this hxb3; omega
 have hc2 : ∀ it ∈ c, 2 ≤ it.deg := fun it hit => (hc_rng it hit).1
 have hb0 : 3 ≤ (b[0]'(by clear * - hM4 hbl; omega)).deg := by have := hb_ge _ (List.getElem_mem (l := b) (n := 0) (by clear * - hM4 hbl; omega)); clear * - this hxb3; omega
 let a0 := (b.filter (fun z => decide (z.deg = xb))).length
 let k2 := (c.filter (fun z => decide (z.deg = 2))).length
 have hpos := _s b c (by clear * - hM4; omega) hbl hcl hb2 hc2 hb0 hc0
 have hsc_sub : (c.map _a.deg).sum - 2 * M = 1 + sr + b₁ := by clear * - hs1 hs2 hM4; omega
 rw [hsc_sub] at hpos
 have hdiff_ge : b₁ + 1 ≤ ∑ i : Fin M, (((c)[i.val]'(by clear * - i hcl; omega)).deg - (b[i.val]'(by clear * - i hbl; omega)).deg) := by
   clear * - hpos hover; omega
 have hdiff_le : ∑ i : Fin M, (((c)[i.val]'(by clear * - i hcl; omega)).deg - (b[i.val]'(by clear * - i hbl; omega)).deg) ≤ a0 - k2 := by
   have hhi : ∀ i (hi : i < M), i < M - a0 → xb + 1 ≤ (b[i]'(by clear * - hi hbl; omega)).deg := by
     intro i hi hlt; by_contra hlt1
     have heq0 : (b[i]'(by clear * - hi hbl; omega)).deg = xb := by
       have := hb_ge _ (List.getElem_mem (l := b) (n := i) (by clear * - hi hbl; omega)); clear * - this hlt1; omega
     have hcnt : M - i ≤ a0 := by
       have hsub : b.drop i = (b.drop i).filter (fun z => decide (z.deg = xb)) := by
         symm; rw [List.filter_eq_self]; intro z hz
         rcases List.getElem_of_mem hz with ⟨r, hr, rfl⟩; rw [List.getElem_drop]
         have h1 := hb_ge _ (List.getElem_mem (l := b) (n := i + r) (by simp at hr; clear * - hr hbl; omega))
         have h2 : (b[i + r]'(by simp at hr; clear * - hr hbl; omega)).deg ≤ (b[i]'(by clear * - hi hbl; omega)).deg := by
           cases r with | zero => exact le_rfl | succ m => exact _e hbpw (i := i) (j := i + m + 1) (by omega) (by simp at hr; clear * - hr hbl; omega)
         simp; clear * - h1 h2 heq0; omega
       have hle : (b.drop i).length ≤ a0 := by
         dsimp only [a0]; conv_rhs => rw [← List.take_append_drop i b]
         rw [List.filter_append, List.length_append, ← hsub]; omega
       simp [hbl] at hle; clear * - hle; omega
     clear * - hlt hcnt hi; omega
   have hlow : ∀ i (hi : i < M), M - k2 ≤ i → ((c)[i]'(by clear * - hi hcl; omega)).deg = 2 := by
     intro i hi him; by_contra hne
     have hgt : 3 ≤ ((c)[i]'(by clear * - hi hcl; omega)).deg := by
       have := (hc_rng _ (List.getElem_mem (l := c) (n := i) (by clear * - hi hcl; omega))).1; clear * - this hne; omega
     have hsub : k2 ≤ M - 1 - i := by
       have heq : c.filter (fun z => decide (z.deg = 2)) = (c.drop (i + 1)).filter (fun z => decide (z.deg = 2)) := by
         conv_lhs => rw [← List.take_append_drop (i + 1) c]; rw [List.filter_append]
         have htk : (c.take (i + 1)).filter (fun z => decide (z.deg = 2)) = [] := by
           rw [List.filter_eq_nil_iff]; intro z hz
           rcases List.getElem_of_mem hz with ⟨r, hr, rfl⟩; rw [List.getElem_take]
           have h1 : ((c)[i]'(by clear * - hi hcl; omega)).deg ≤ ((c)[r]'(by simp at hr; clear * - hr hcl; omega)).deg := by
             by_cases he : r = i; subst he; exact le_rfl
             exact _e hcpw (i := r) (j := i) (by simp at hr; clear * - hr he; omega) (by clear * - hi hcl; omega)
           simp; clear * - h1 hgt; omega
         rw [htk, List.nil_append]
       dsimp only [k2]; rw [heq]; have := List.length_filter_le (fun z : _a => decide (z.deg = 2)) (c.drop (i + 1))
       simp [hcl] at this; clear * - this; omega
     clear * - him hsub hi; omega
   have hpt : ∀ i : Fin M, (((c)[i.val]'(by clear * - i hcl; omega)).deg - (b[i.val]'(by clear * - i hbl; omega)).deg) ≤
       if (M - a0 ≤ i.val ∧ i.val < M - k2) then 1 else 0 := fun i => by
     by_cases h1 : i.val < M - a0
     · rw [if_neg (by clear * - h1; omega)]
       have hb := hhi i.val i.isLt h1; have hc := (hc_rng _ (List.getElem_mem (l := c) (n := i.val) (by clear * - i hcl; omega))).2; clear * - hb hc; omega
     · by_cases h2 : i.val < M - k2
       · rw [if_pos ⟨by clear * - h1; omega, h2⟩]
         have hb := hb_ge _ (List.getElem_mem (l := b) (n := i.val) (by clear * - i hbl; omega)); have hc := (hc_rng _ (List.getElem_mem (l := c) (n := i.val) (by clear * - i hcl; omega))).2; clear * - hb hc; omega
       · rw [if_neg (by clear * - h2; omega)]
         have hc := hlow i.val i.isLt (by clear * - h2; omega); have hb := hb_ge _ (List.getElem_mem (l := b) (n := i.val) (by clear * - i hbl; omega)); clear * - hb hc hxb3; omega
   have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpt i)
   have hcard : (∑ i : Fin M, if (M - a0 ≤ i.val ∧ i.val < M - k2) then 1 else 0) = a0 - k2 := by
     rw [Finset.sum_boole, Nat.cast_id]
     have ha0M : a0 ≤ M := by rw [← hbl]; exact List.length_filter_le _ b
     have hk2M : k2 ≤ M := by rw [← hcl]; exact List.length_filter_le _ c
     have hbij : Finset.univ.filter (fun i : Fin M => M - a0 ≤ i.val ∧ i.val < M - k2) =
         (Finset.range (a0 - k2)).attach.image
           (fun x => ⟨M - a0 + x.1, by have := Finset.mem_range.mp x.2; clear * - this ha0M hk2M; omega⟩) := by
       ext ⟨j, hj⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach, Fin.mk.injEq]
       constructor
       · intro ⟨h1, h2⟩; exact ⟨⟨j - (M - a0), Finset.mem_range.mpr (by clear * - h1 h2 ha0M hk2M; omega)⟩, by dsimp only; clear * - h1; omega⟩
       · rintro ⟨⟨r, hr⟩, rfl⟩; have := Finset.mem_range.mp hr; exact ⟨by dsimp only; omega, by dsimp only; clear * - this ha0M hk2M; omega⟩
     rw [hbij, Finset.card_image_of_injective _ (fun x y h => by have := congrArg Fin.val h; simpa using this)]; simp
   rw [hcard] at hs; exact hs
 have hdc_ge : M - k2 ≤ _j b c + 1 := by
   have hd := _p b c (by clear * - hM4; omega) hbl hcl hb0 hc0
   have hzip : _j b c + 1 = ∑ i : Fin M, min ((b[i.val]'(by clear * - i hbl; omega)).deg - 2) (((c)[i.val]'(by clear * - i hcl; omega)).deg - 2) := by
     rw [hd, ← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hbl, hcl]); intro i hi _; simp
   rw [hzip]
   have hpt : ∀ i : Fin M, (if 3 ≤ ((c)[i.val]'(by clear * - i hcl; omega)).deg then 1 else 0) ≤
       min ((b[i.val]'(by clear * - i hbl; omega)).deg - 2) (((c)[i.val]'(by clear * - i hcl; omega)).deg - 2) := fun i => by
     have hb := hb_ge _ (List.getElem_mem (l := b) (n := i.val) (by clear * - i hbl; omega)); split_ifs with h3 <;> (clear * - hb h3 hxb3; omega)
   have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpt i)
   have hn3 : (∑ i : Fin M, if 3 ≤ ((c)[i.val]'(by clear * - i hcl; omega)).deg then 1 else 0) = M - k2 := by
     have h1 : ∀ L : List _a, (∀ it ∈ L, 2 ≤ it.deg) →
         (L.map (fun z => if 3 ≤ z.deg then 1 else 0)).sum + (L.filter (fun z => decide (z.deg = 2))).length = L.length := by
       intro L hL; induction L with | nil => simp | cons x r ih =>
         have hx := hL x (by simp); have ihr := ih (fun z hz => hL z (by simp [hz]))
         simp only [List.map_cons, List.sum_cons, List.filter_cons, List.length_cons]
         by_cases h3 : 3 ≤ x.deg
         · simp [h3, show ¬ x.deg = 2 by clear * - h3; omega]; clear * - ihr; omega
         · simp [show x.deg = 2 by clear * - hx h3; omega]; clear * - ihr; omega
     have h2 := h1 c hc2; rw [hcl] at h2
     have h3 : (c.map (fun z => if 3 ≤ z.deg then 1 else 0)).sum =
         ∑ i : Fin M, if 3 ≤ ((c)[i.val]'(by clear * - i hcl; omega)).deg then 1 else 0 := by
       rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hcl]); intro i hi _; simp
     clear * - h2 h3; omega
   rw [hn3] at hs; exact hs
 by_contra hno
 have hall_pos : ∀ i : Fin M, 1 ≤ i.val → (b[i.val]'(by clear * - i hbl; omega)).deg = xb →
     1 ≤ (b[i.val]'(by clear * - i hbl; omega)).u1 := fun i hi1 hdeg => by
   by_contra h0; exact hno ⟨i, hi1, hdeg, by clear * - h0; omega⟩
 have hu1_ge : a0 - 1 ≤ _A b := by
   have hu1_eq : _A b = ∑ i : Fin M, (b[i.val]'(by clear * - i hbl; omega)).u1 := by
     dsimp only [_A]; rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hbl]); intro i hi _; simp
   have ha0_eq : a0 = ∑ i : Fin M, if (b[i.val]'(by clear * - i hbl; omega)).deg = xb then 1 else 0 := by
     have h1 : ∀ L : List _a, (L.filter (fun z => decide (z.deg = xb))).length =
         (L.map (fun z => if z.deg = xb then 1 else 0)).sum := by
       intro L; induction L with | nil => simp | cons x r ih =>
         simp only [List.filter_cons, List.map_cons, List.sum_cons]
         by_cases he : x.deg = xb <;> (simp [he]; clear * - ih; omega)
     dsimp only [a0]; rw [h1 b, ← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hbl]); intro i hi _; simp
   rw [hu1_eq, ha0_eq]
   have hpt : ∀ i : Fin M, (if (1 ≤ i.val ∧ (b[i.val]'(by clear * - i hbl; omega)).deg = xb) then 1 else 0) ≤
       (b[i.val]'(by clear * - i hbl; omega)).u1 := fun i => by
     split_ifs with h
     · exact hall_pos i h.1 h.2
     · omega
   have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpt i)
   have hcmp : (∑ i : Fin M, if (b[i.val]'(by clear * - i hbl; omega)).deg = xb then 1 else 0) ≤
       (∑ i : Fin M, if (1 ≤ i.val ∧ (b[i.val]'(by clear * - i hbl; omega)).deg = xb) then 1 else 0) + 1 := by
     rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by clear * - hM4; omega⟩ : Fin M)),
       ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by clear * - hM4; omega⟩ : Fin M))]
     have htail : ∑ x ∈ Finset.univ.erase (⟨0, by clear * - hM4; omega⟩ : Fin M),
           (if (b[x.val]'(by clear * - x hbl; omega)).deg = xb then 1 else 0) =
         ∑ x ∈ Finset.univ.erase (⟨0, by clear * - hM4; omega⟩ : Fin M),
           (if (1 ≤ x.val ∧ (b[x.val]'(by clear * - x hbl; omega)).deg = xb) then 1 else 0) := by
       refine Finset.sum_congr rfl (fun x hx => ?_)
       have hpos1 : 1 ≤ x.val := by
         have hne := Finset.ne_of_mem_erase hx; by_contra h; exact hne (Fin.ext (by dsimp only; clear * - h; omega))
       simp [hpos1]
     rw [htail]; split_ifs <;> omega
   clear * - hs hcmp; omega
 clear * - hu1_ge hdiff_ge hdiff_le hdc_ge hub_b hover hb1; omega

private lemma _a7 {M D : ℕ} (c : List _a) (hcl : c.length = M)
   (hex : ∃ i : Fin M, ((c)[i.val]'(by clear * - i hcl; omega)).deg = D) :
   ∃ hc : Fin M, ((c)[hc.val]'(by clear * - hc hcl; omega)).deg = D ∧
     ∀ j (hj : j < M), ((c)[j]'(by clear * - hj hcl; omega)).deg = D → j ≤ hc.val := by
 have hne : (Finset.univ.filter (fun i : Fin M => ((c)[i.val]'(by clear * - i hcl; omega)).deg = D)).Nonempty := by
   rcases hex with ⟨i, hi⟩; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
 rcases Finset.exists_max_image _ (fun i : Fin M => i.val) hne with ⟨hc, hhc_m, hhc_max⟩
 exact ⟨hc, (Finset.mem_filter.mp hhc_m).2, fun j hj hdeg =>
   hhc_max ⟨j, hj⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdeg⟩)⟩

private lemma _am :
   ∀ (k_steps : ℕ) {M sr b₁ c₁ u0 : ℕ} (b c : List _a)
     (_ : M ≤ k_steps) (_ : 3 ≤ M) (_ : 1 ≤ b₁) (_ : 1 ≤ c₁)
     (_ : b.length = M) (_ : c.length = M),
     List.Pairwise _g b → List.Pairwise _g c →
     (∀ it ∈ b, it.valid true) → (∀ it ∈ c, it.valid false) →
     (∀ it ∈ b, 3 ≤ it.deg) → (4 ≤ (b[0]'(by omega)).deg) →
     (∀ it ∈ b, it.deg = 3 → it.ops = []) →
     (3 ≤ ((c)[0]'(by omega)).deg) → (∀ it ∈ c, it.deg ≤ 5) →
     (∀ it ∈ b, ∀ op ∈ it.ops, _q op ≤ 2) →
     ((∀ it ∈ b, ∀ op ∈ it.ops, _q op = 1) ∧ 3 + sr + _b b ≤ M + b₁ ∨
       ∀ i (hi : i < M), 1 ≤ i → ((c)[i]'(by omega)).deg ≤ 4) →
     (∀ it ∈ c, ∀ op ∈ it.ops, 1 ≤ _q op ∧ _q op ≤ 2) →
     (∀ z ∈ c, z.deg = 2 → z.dF ≤ u0 + 1) →
     (∃ w ∈ c, 3 ≤ w.deg ∧ u0 ≤ w.dF) →
     (b.map _a.deg).sum = (2 * M + 1) + sr + c₁ →
     (b.map _a.deg).sum + b₁ = (c.map _a.deg).sum + c₁ →
     sr + 3 ≤ M + c₁ → sr + 3 ≤ M + b₁ →
     sr - _j b c ≤ (c.filter (fun z => decide (z.deg = 2 ∧ z.ops = []))).length →
     ∃ (bf cf : List _a) (srf : ℕ) (_ : 3 ≤ bf.length) (_ : cf.length = bf.length),
       bf.length ≤ M ∧
       List.Pairwise _g bf ∧ List.Pairwise _g cf ∧
       (∀ it ∈ bf, it.valid true) ∧ (∀ it ∈ cf, it.valid false) ∧
       (∀ it ∈ bf, 3 ≤ it.deg) ∧ (4 ≤ (bf[0]'(by omega)).deg) ∧
       (3 ≤ (cf[0]'(by omega)).deg) ∧
       (∀ it ∈ bf, ∀ op ∈ it.ops, _q op ≤ 2) ∧
       (∀ it ∈ cf, ∀ op ∈ it.ops, 1 ≤ _q op ∧ _q op ≤ 2) ∧
       (∀ z ∈ cf, z.deg = 2 → z.dF ≤ u0 + 1) ∧
       (∃ w ∈ cf, 3 ≤ w.deg ∧ u0 ≤ w.dF) ∧
       (bf.map _a.deg).sum = (2 * bf.length + 1) + srf + c₁ ∧
       (bf.map _a.deg).sum + b₁ = (cf.map _a.deg).sum + c₁ ∧
       _n bf + _c bf + _c cf = _n b + _c b + _c c ∧
       _o cf + _d bf + _d cf = _o c + _d b + _d c ∧
       srf + _i bf + _i cf = sr + _i b + _i c ∧
       (2 * bf.length + 1) + _b bf + _b cf = (2 * M + 1) + _b b + _b c ∧
       srf + 3 ≤ bf.length + c₁ ∧ srf + 3 ≤ bf.length + b₁ ∧
       (srf ≤ _j bf cf ∨ bf.length = 3) := by
 intro k_steps; induction k_steps with
 | zero => intro M _ _ _ _ _ _ hMk hM3; exfalso; clear * - hMk hM3; omega
 | succ k ih =>
   intro M sr b₁ c₁ u0 b c hMk hM3 hb1 hc1 hbl hcl hblex hclex hb_all hc_all hb_ge3 hb0 hb_3cl
     hc0 hc_le5 hb_op2 hb_op1_or_c1 hc_ops hc_d2 hw_u0 hs1 hs2 hsrc hsrb hk2cl
   by_cases hstop : sr ≤ _j b c ∨ M = 3
   · exact ⟨b, c, sr, by clear * - hM3 hbl; omega, by clear * - hbl hcl; omega, by clear * - hbl; omega,
       hblex, hclex, hb_all, hc_all, hb_ge3, hb0, hc0, hb_op2, hc_ops, hc_d2, hw_u0,
       by rw [hbl]; exact hs1, hs2, rfl, rfl, rfl, by rw [hbl],
       by rw [hbl]; exact hsrc, by rw [hbl]; exact hsrb, by rw [hbl]; exact hstop⟩
   · have hM4 : 4 ≤ M := by clear * - hM3 hstop; omega
     have hover : _j b c < sr := by clear * - hstop; omega
     have hbpw := hblex.imp (fun {a x} h => (by clear * - h; dsimp only [_g] at h; omega : a.deg ≥ x.deg))
     have hcpw := hclex.imp (fun {a x} h => (by clear * - h; dsimp only [_g] at h; omega : a.deg ≥ x.deg))
     have hc2 : ∀ it ∈ c, 2 ≤ it.deg := fun it hit => (hc_all it hit).1
                                                                
     have hcl2_ex : ∃ z ∈ c, z.deg = 2 ∧ z.ops = [] := by
       have hpos : 0 < (c.filter (fun z => decide (z.deg = 2 ∧ z.ops = []))).length := by clear * - hk2cl hover; omega
       rcases List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos hpos) with ⟨z, hz⟩
       have hzm := List.mem_filter.mp hz
       exact ⟨z, hzm.1, by simpa using hzm.2⟩
     have hc_last : ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg = 2 ∧
         ((c)[M - 1]'(by clear * - hM4 hcl; omega)).ops = [] := by
       rcases hcl2_ex with ⟨z, hz_in, hz2, hz_nil⟩
       rcases List.getElem_of_mem hz_in with ⟨i, hi, rfl⟩
       have hm2 : ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg = 2 := by
         have hlo := hc2 _ (List.getElem_mem (l := c) (n := M - 1) (by clear * - hM4 hcl; omega))
         have hle : ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg ≤ ((c)[i]'hi).deg := by
           exact _m hcpw (by clear * - hi hcl; omega) _ _
         clear * - hlo hle hz2; omega
       have hnil : ((c)[M - 1]'(by clear * - hM4 hcl; omega)).ops = [] := by
         by_cases he : i = M - 1
         · subst he; exact hz_nil
         · have hrel := List.pairwise_iff_getElem.mp hclex i (M - 1) hi (by clear * - hM4 hcl; omega) (by clear * - hi he hcl; omega)
           dsimp only [_g] at hrel
           have hzdf0 : ((c)[i]'hi).dF = 0 := by simp [_a.dF, _t, hz_nil]
           have hmdf0 : ((c)[M - 1]'(by clear * - hM4 hcl; omega)).dF = 0 := by clear * - hrel hm2 hz2 hzdf0; omega
           cases hop : ((c)[M - 1]'(by clear * - hM4 hcl; omega)).ops with
           | nil => rfl
           | cons a r =>
             have ha1 := (hc_ops _ (List.getElem_mem _) a (by rw [hop]; simp)).1
             have : 1 ≤ ((c)[M - 1]'(by clear * - hM4 hcl; omega)).dF := by simp [_a.dF, _t, hop]; clear * - ha1; omega
             clear * - this hmdf0; omega
       exact ⟨hm2, hnil⟩
                                                                                              
     have hex_lt : ∃ p : Fin M, (b[p.val]'(by clear * - p hbl; omega)).deg < ((c)[p.val]'(by clear * - p hcl; omega)).deg := by
       by_contra hno; push Not at hno
       have hle := _aE b c (by clear * - hM4; omega) hbl hcl hc2
         (by clear * - hb0; omega) hc0 hb1 hs1 hs2 (fun i hi => hno ⟨i, hi⟩)
       clear * - hle hover; omega
     let S_lt := Finset.univ.filter (fun p : Fin M => (b[p.val]'(by clear * - p hbl; omega)).deg < ((c)[p.val]'(by clear * - p hcl; omega)).deg)
     have hSne : S_lt.Nonempty := by rcases hex_lt with ⟨p, hp⟩; exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩⟩
     rcases Finset.exists_max_image S_lt (fun p : Fin M => ((c)[p.val]'(by clear * - p hcl; omega)).deg) hSne with ⟨p0, hp0_in, hp0_max⟩
     have hp0_lt : (b[p0.val]'(by clear * - p0 hbl; omega)).deg < ((c)[p0.val]'(by clear * - p0 hcl; omega)).deg := (Finset.mem_filter.mp hp0_in).2
     rcases _a7 c hcl ⟨p0, rfl⟩ with ⟨hc, hhc_deg, hhc_last⟩
     have hp0_le_hc : p0.val ≤ hc.val := hhc_last p0.val p0.isLt rfl
     have hbhc_lt : (b[hc.val]'(by clear * - hc hbl; omega)).deg < ((c)[hc.val]'(by clear * - hc hcl; omega)).deg := by
       have h1 : (b[hc.val]'(by clear * - hc hbl; omega)).deg ≤ (b[p0.val]'(by clear * - p0 hbl; omega)).deg := by
         exact _m hbpw (by clear * - hp0_le_hc ; omega) _ _
       rw [hhc_deg]; clear * - h1 hp0_lt; omega
     have hbm_lt_hc : (b[M - 1]'(by clear * - hM4 hbl; omega)).deg < ((c)[hc.val]'(by clear * - hc hcl; omega)).deg := by
       have h1 : (b[M - 1]'(by clear * - hM4 hbl; omega)).deg ≤ (b[hc.val]'(by clear * - hc hbl; omega)).deg := by
         exact _m hbpw (by clear * - hc ; omega) _ _
       clear * - h1 hbhc_lt; omega
     have hbm_ge3 : 3 ≤ (b[M - 1]'(by clear * - hM4 hbl; omega)).deg := hb_ge3 _ (List.getElem_mem _)
     have hbm_le4 : (b[M - 1]'(by clear * - hM4 hbl; omega)).deg ≤ 4 := by
       have := hc_le5 _ (List.getElem_mem (l := c) (n := hc.val) (by clear * - hc hcl; omega)); clear * - this hbm_lt_hc; omega
     have hbm_nil : (b[M - 1]'(by clear * - hM4 hbl; omega)).ops = [] := by
       by_cases h3 : (b[M - 1]'(by clear * - hM4 hbl; omega)).deg = 3
       · exact hb_3cl _ (List.getElem_mem _) h3
       · have hbm4 : (b[M - 1]'(by clear * - hM4 hbl; omega)).deg = 4 := by clear * - hbm_ge3 hbm_le4 h3; omega
         have hb_ge4 : ∀ it ∈ b, 4 ≤ it.deg := fun it hit => by
           rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
           have h1 : (b[M - 1]'(by clear * - hM4 hbl; omega)).deg ≤ (b[i]'hi).deg := by
             exact _m hbpw (by clear * - hi hbl; omega) _ _
           clear * - h1 hbm4; omega
         rcases hb_op1_or_c1 with ⟨hb_op1, hub_b⟩ | hc1_le4
         · have hu1_eq_df : _A b = _b b := by
             dsimp only [_A, _b]; congr 1; apply List.map_congr_left
             intro it hit; have h1 := _B it (fun op hop => by rw [hb_op1 it hit op hop])
             have h2 := _F it (hb_op1 it hit); dsimp only [_a.u1] at h1 h2; clear * - h1 h2; omega
           rcases _aJ (xb := 4) b c hM4 (by omega) hb1 hbl hcl hbpw hcpw hb_ge4
               (fun it hit => ⟨hc2 it hit, hc_le5 it hit⟩) hc0 hs1 hs2 (by rw [hu1_eq_df]; exact hub_b) hover with
             ⟨i0, _, hi0_deg, hi0_u1⟩
           have hi0_df0 : (b[i0.val]'(by clear * - i0 hbl; omega)).dF = 0 := by
             have hmem : b[i0.val]'(by clear * - i0 hbl; omega) ∈ b := List.getElem_mem _
             have h1 := _B _ (fun op hop => by rw [hb_op1 _ hmem op hop])
             have h2 := _F _ (hb_op1 _ hmem); dsimp only [_a.u1] at h1 h2 hi0_u1; clear * - h1 h2 hi0_u1; omega
           have hmdf0 : (b[M - 1]'(by clear * - hM4 hbl; omega)).dF = 0 := by
             by_cases he : i0.val = M - 1
             · simpa [he] using hi0_df0
             · have hrel := List.pairwise_iff_getElem.mp hblex i0.val (M - 1) (by clear * - i0 hbl; omega) (by clear * - hM4 hbl; omega) (by clear * - i0 he; omega)
               dsimp only [_g] at hrel; clear * - hrel hbm4 hi0_deg hi0_df0; omega
           cases hop : (b[M - 1]'(by clear * - hM4 hbl; omega)).ops with
           | nil => rfl
           | cons a r =>
             have ha1 := hb_op1 (b[M - 1]'(by clear * - hM4 hbl; omega)) (List.getElem_mem _) a (by rw [hop]; simp)
             have : 1 ≤ (b[M - 1]'(by clear * - hM4 hbl; omega)).dF := by simp [_a.dF, _t, hop, ha1]
             clear * - this hmdf0; omega
         · exfalso
           have hpos := _s b c (by clear * - hM4; omega) hbl hcl (fun it hit => by have := hb_ge3 it hit; omega) hc2 (by clear * - hb0; omega) hc0
           have hsum_le1 : ∑ i : Fin M, (((c)[i.val]'(by clear * - i hcl; omega)).deg - (b[i.val]'(by clear * - i hbl; omega)).deg) ≤ 1 := by
             obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
             rw [Fin.sum_univ_succ]; simp only [Fin.val_zero, Fin.val_succ]
             have h0 : ((c)[0]'(by clear * - hcl; omega)).deg - (b[0]'(by clear * - hbl; omega)).deg ≤ 1 := by
               have h5 := hc_le5 _ (List.getElem_mem (l := c) (n := 0) (by clear * - hcl; omega))
               have h4 := hb_ge4 _ (List.getElem_mem (l := b) (n := 0) (by clear * - hbl; omega))
               clear * - h5 h4; omega
             have htl : ∑ i : Fin m, (((c)[i.val + 1]'(by clear * - i hcl; omega)).deg - (b[i.val + 1]'(by clear * - i hbl; omega)).deg) = 0 := by
               apply Finset.sum_eq_zero; intro i _
               have hci := hc1_le4 (i.val + 1) (by clear * - i; omega) (by omega)
               have hbi := hb_ge4 _ (List.getElem_mem (l := b) (n := i.val + 1) (by clear * - i hbl; omega))
               clear * - hci hbi; omega
             rw [htl, add_zero]; exact h0
           clear * - hpos hsum_le1 hs1 hs2 hb1 hover; omega
     have hjc_ne : M - 1 ≠ hc.val := fun h => by
       have h1 : ((c)[hc.val]'(by clear * - hc hcl; omega)).deg = 2 := by simpa [← h] using hc_last.1
       clear * - h1 hbm_lt_hc hbm_ge3; omega
     have hsr_ge : (b[M - 1]'(by clear * - hM4 hbl; omega)).deg - 2 ≤ sr := by
       have h1 := _p b c (by clear * - hM4; omega) hbl hcl (by clear * - hb0; omega) hc0
       have hhd_b : b.headD ⟨3, []⟩ = b[0]'(by clear * - hM4 hbl; omega) := by cases b with | nil => simp at hbl; omega | cons _ _ => rfl
       have hhd_c : c.headD ⟨3, []⟩ = (c)[0]'(by clear * - hM4 hcl; omega) := by cases c with | nil => simp at hcl; omega | cons _ _ => rfl
       have hzip : _j b c + 1 = ∑ i : Fin M, min ((b[i.val]'(by clear * - i hbl; omega)).deg - 2) (((c)[i.val]'(by clear * - i hcl; omega)).deg - 2) := by
         rw [h1, ← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hbl, hcl]); intro i hi _; simp
       have hterm0 : min ((b[0]'(by clear * - hM4 hbl; omega)).deg - 2) (((c)[0]'(by clear * - hM4 hcl; omega)).deg - 2) ≤ _j b c + 1 := by
         rw [hzip]; exact Finset.single_le_sum (f := fun i : Fin M => min ((b[i.val]'(by clear * - i hbl; omega)).deg - 2) (((c)[i.val]'(by clear * - i hcl; omega)).deg - 2)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨0, by clear * - hM4; omega⟩)
       have hc0_ge4 : 4 ≤ ((c)[0]'(by clear * - hM4 hcl; omega)).deg := by
         have hle : ((c)[hc.val]'(by clear * - hc hcl; omega)).deg ≤ ((c)[0]'(by clear * - hM4 hcl; omega)).deg := by
           exact _Y hcpw _ _
         clear * - hle hbm_lt_hc hbm_ge3; omega
       clear * - hterm0 hb0 hc0_ge4 hover hbm_le4; omega
     let c0' : _a := ⟨((c)[hc.val]'(by clear * - hc hcl; omega)).deg - ((b[M - 1]'(by clear * - hM4 hbl; omega)).deg - 2),
       S5Op.pairC (b[M - 1]'(by clear * - hM4 hbl; omega)).deg 2 [] [] :: ((c)[hc.val]'(by clear * - hc hcl; omega)).ops⟩
     rcases _a3 (jb := M - 1) (hc := hc.val) (jc := M - 1) b c hM4 hbl hcl hb_all hc_all
         (by clear * - hM4; omega) hc.isLt (by clear * - hM4; omega) hjc_ne
         ⟨0, by clear * - hM4; omega, by clear * - hM4; omega, by clear * - hb0; omega⟩
         (Or.inl (by rw [hc_last.1]; clear * - hbm_lt_hc hbm_ge3; omega))
         (by rw [hc_last.1]; clear * - hbm_ge3; omega)
         (by rw [hc_last.1]; clear * - hbm_lt_hc hbm_ge3; omega) hsr_ge hs1 hs2 hsrc hsrb with
       ⟨bn, cn, hbnl, hcnl, hbnlex, hbn_all, hbn0_3, hcnlex, hcn_all, hcn0_3, hc0'_in,
        hbn_ms, hcn_ms, hs1n, hs2n, hwm, hcm, hds, hdf, hsrcn, hsrbn⟩
     have hbn_sub : ∀ it ∈ bn, it ∈ b := fun it hit => by
       have hm : it ∈ ((b[M - 1]'(by clear * - hM4 hbl; omega)) ::ₘ (bn : Multiset _a)) := by simp [hit]
       rw [hbn_ms] at hm; exact Multiset.mem_coe.mp hm
     have hcn_ms' : (((c)[M - 1]'(by clear * - hM4 hcl; omega)) ::ₘ ((c)[hc.val]'(by clear * - hc hcl; omega)) ::ₘ (cn : Multiset _a)) =
         (c0' ::ₘ (c : Multiset _a)) := by
       simpa [c0', hc_last.1, hc_last.2, hbm_nil] using hcn_ms
     have hcn_mem : ∀ it ∈ cn, it = c0' ∨ it ∈ c := fun it hit => by
       have hm : it ∈ (((c)[M - 1]'(by clear * - hM4 hcl; omega)) ::ₘ ((c)[hc.val]'(by clear * - hc hcl; omega)) ::ₘ (cn : Multiset _a)) := by simp [hit]
       rw [hcn_ms'] at hm; rcases Multiset.mem_cons.mp hm with rfl | hin; exact Or.inl rfl; exact Or.inr (Multiset.mem_coe.mp hin)
     have hc0'_ge3 : 3 ≤ c0'.deg := by dsimp only [c0']; clear * - hbm_lt_hc hbm_ge3; omega
     have hbn0_ge4 : 4 ≤ (bn[0]'(by clear * - hM4 hbnl; omega)).deg := by
       have hmem0 : b[0]'(by clear * - hM4 hbl; omega) ∈ bn := by
         have h1 := congrArg (fun m : Multiset _a => m.count (b[0]'(by clear * - hM4 hbl; omega))) hbn_ms
         have hcnt : 1 ≤ b.count (b[0]'(by clear * - hM4 hbl; omega)) := List.count_pos_iff.mpr (List.getElem_mem _)
         by_cases he : b[0]'(by clear * - hM4 hbl; omega) = b[M - 1]'(by clear * - hM4 hbl; omega)
         · have h2 : 2 ≤ b.count (b[0]'(by clear * - hM4 hbl; omega)) := by
             have hnod : (0 : ℕ) ≠ M - 1 := by clear * - hM4; omega
             have hsum_c : b.count (b[0]'(by clear * - hM4 hbl; omega)) =
                 (Finset.univ.filter (fun p : Fin M => b[p.val]'(by clear * - p hbl; omega) = b[0]'(by clear * - hM4 hbl; omega))).card := by
               rw [List.count_eq_length_filter]
               have hlen : (b.filter (fun x => x == b[0]'(by clear * - hM4 hbl; omega))).length =
                   ∑ p : Fin M, if b[p.val]'(by clear * - p hbl; omega) = b[0]'(by clear * - hM4 hbl; omega) then 1 else 0 := by
                 have haux : ∀ L : List _a, (L.filter (fun x => x == b[0]'(by clear * - hM4 hbl; omega))).length =
                     (L.map (fun x => if x = b[0]'(by clear * - hM4 hbl; omega) then 1 else 0)).sum := by
                   intro L; induction L with | nil => simp | cons a r ihr =>
                     simp only [List.filter_cons, List.map_cons, List.sum_cons, beq_iff_eq]
                     by_cases h : a = b[0]'(by clear * - hM4 hbl; omega) <;> simp [h] <;> omega
                 rw [haux b, ← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hbl]); intro i hi _; simp
               rw [hlen, Finset.sum_boole, Nat.cast_id]
             rw [hsum_c]
             have hsub : ({⟨0, by clear * - hM4; omega⟩, ⟨M - 1, by clear * - hM4; omega⟩} : Finset (Fin M)) ⊆
                 Finset.univ.filter (fun p : Fin M => b[p.val]'(by clear * - p hbl; omega) = b[0]'(by clear * - hM4 hbl; omega)) := by
               intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
               refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
               rcases hp with rfl | rfl; { rfl }; { exact he.symm }
             have hcard := Finset.card_le_card hsub
             rw [Finset.card_pair (by intro h; have := congrArg Fin.val h; simp at this; clear * - this hM4; omega)] at hcard; exact hcard
           simp only [he, Multiset.count_cons_self, Multiset.coe_count] at h1
           rw [he] at h2; exact List.count_pos_iff.mp (by rw [he]; clear * - h1 h2; omega)
         · simp only [Multiset.count_cons_of_ne he, Multiset.coe_count] at h1
           exact List.count_pos_iff.mp (by clear * - h1 hcnt; omega)
       rcases List.getElem_of_mem hmem0 with ⟨i, hi, heq⟩
       have hle : (bn[i]'hi).deg ≤ (bn[0]'(by clear * - hM4 hbnl; omega)).deg := by
         cases i with | zero => exact le_rfl | succ m =>
           exact _e (hbnlex.imp (fun {x y} h => (by clear * - h; dsimp only [_g] at h; omega : x.deg ≥ y.deg))) (i := 0) (j := m + 1) (Nat.zero_lt_succ m) hi
       rw [heq] at hle; clear * - hle hb0; omega
     have hdrop := _a8 b c bn cn hM4 (by omega) hbl hcl hbnl hcnl hbpw hcpw
       (hbnlex.imp (fun {x y} h => (by clear * - h; dsimp only [_g] at h; omega : x.deg ≥ y.deg)))
       (hcnlex.imp (fun {x y} h => (by clear * - h; dsimp only [_g] at h; omega : x.deg ≥ y.deg)))
       hb_ge3 hc2 (fun it hit => hb_ge3 it (hbn_sub it hit)) (fun it hit => (hcn_all it hit).1)
       hbn0_3 hcn0_3 hc.isLt hbhc_lt (fun j hj hdeg => hhc_last j hj (by rw [← hhc_deg]; exact hdeg))
       hbn_ms (by simpa [hc_last.1] using hcn_ms) hc_last.1 (by clear * - hbm_lt_hc hbm_ge3; omega) hs1 hs2 hs1n hs2n hover
     have hk2_drop : (cn.filter (fun z => decide (z.deg = 2 ∧ z.ops = []))).length + 1 =
         (c.filter (fun z => decide (z.deg = 2 ∧ z.ops = []))).length := by
       have h1 := congrArg (fun m : Multiset _a => (m.filter (fun z => decide (z.deg = 2 ∧ z.ops = []))).card) hcn_ms'
       have hch_ne2 : ((c)[hc.val]'(by clear * - hc hcl; omega)).deg ≠ 2 := by clear * - hbm_lt_hc hbm_ge3; omega
       have hc0'_ne2 : c0'.deg ≠ 2 := by clear * - hc0'_ge3; omega
       simp only [Multiset.filter_cons, Multiset.filter_coe, Multiset.coe_card, decide_eq_true_eq,
         hc_last.1, hc_last.2, hch_ne2, hc0'_ne2, false_and, and_self, ↓reduceIte, Multiset.card_add, Multiset.card_singleton, zero_add] at h1
       clear * - h1; omega
     have hub_bn_of : 3 + sr + _b b ≤ M + b₁ →
         3 + (sr - ((b[M - 1]'(by clear * - hM4 hbl; omega)).deg - 2)) + _b bn ≤ M - 1 + b₁ := fun hub_b => by
       have h1 := congrArg (fun m : Multiset _a => (m.map _a.dF).sum) hbn_ms
       simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at h1
       dsimp only [_b] at hub_b ⊢; clear * - hub_b h1 hbm_ge3 hsr_ge; omega
     have hw_u0n : ∃ w ∈ cn, 3 ≤ w.deg ∧ u0 ≤ w.dF := by
       rcases hw_u0 with ⟨w, hw_in, hw3, hwdf⟩
       by_cases hwhc : w = (c)[hc.val]'(by clear * - hc hcl; omega)
       · subst hwhc
         refine ⟨c0', by simpa [c0', hc_last.1, hc_last.2, hbm_nil] using hc0'_in, hc0'_ge3, ?_⟩
         have : c0'.dF = ((c)[hc.val]'(by clear * - hc hcl; omega)).dF + 2 := by
           simp [c0', _a.dF, _t, _q]; omega
         clear * - this hwdf; omega
       · have hw_ne_m : w ≠ (c)[M - 1]'(by clear * - hM4 hcl; omega) := fun h => by
           rw [h] at hw3; clear * - hw3 hc_last; omega
         have hw_cn : w ∈ cn := by
           have hcnt := congrArg (fun m : Multiset _a => m.count w) hcn_ms'
           simp only [Multiset.count_cons, hw_ne_m, hwhc, ↓reduceIte, Multiset.coe_count] at hcnt
           have hpos : 0 < c.count w := List.count_pos_iff.mpr hw_in
           exact List.count_pos_iff.mp (by split_ifs at hcnt <;> clear * - hcnt hpos <;> omega)
         exact ⟨w, hw_cn, hw3, hwdf⟩
     rcases ih bn cn (by clear * - hMk hM4; omega) (by clear * - hM4; omega) hb1 hc1 hbnl hcnl
         hbnlex hcnlex hbn_all hcn_all (fun it hit => hb_ge3 it (hbn_sub it hit)) hbn0_ge4
         (fun it hit h3 => hb_3cl it (hbn_sub it hit) h3) hcn0_3
         (fun it hit => by rcases hcn_mem it hit with rfl | hin; { dsimp only [c0']; have := hc_le5 _ (List.getElem_mem (l := c) (n := hc.val) (by clear * - hc hcl; omega)); clear * - this; omega }; { exact hc_le5 it hin })
         (fun it hit => hb_op2 it (hbn_sub it hit))
         (hb_op1_or_c1.imp (fun h => ⟨fun it hit => h.1 it (hbn_sub it hit), hub_bn_of h.2⟩) (fun hc1 i hi h1 => by
                                                                                                         
                                                                                         
           have hcn_c5 : (cn.filter (fun z => decide (5 ≤ z.deg))).length ≤ 1 := by
             have h1m := congrArg (fun m : Multiset _a => (m.filter (fun z => decide (5 ≤ z.deg))).card) hcn_ms'
             have hc_c5 : (c.filter (fun z => decide (5 ≤ z.deg))).length ≤ 1 := by
               have haux : ∀ (L : List _a), (∀ j (hj : j < L.length), 1 ≤ j → (L[j]'hj).deg ≤ 4) →
                   (L.filter (fun z => decide (5 ≤ z.deg))).length ≤ 1 := by
                 intro L hL; cases L with | nil => simp | cons a r =>
                   have hr0 : (r.filter (fun z => decide (5 ≤ z.deg))).length = 0 := by
                     rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]; intro z hz
                     rcases List.getElem_of_mem hz with ⟨j, hj, rfl⟩
                     have := hL (j + 1) (by simp; exact hj) (by omega); simp only [List.getElem_cons_succ] at this; simp; clear * - this; omega
                   simp only [List.filter_cons, decide_eq_true_eq]; split_ifs <;> simp [hr0]
               exact haux c (fun j hj => hc1 j (by rw [← hcl]; exact hj))
             have hc0'_le4 : ¬ 5 ≤ c0'.deg := by
               dsimp only [c0']; have := hc_le5 _ (List.getElem_mem (l := c) (n := hc.val) (by clear * - hc hcl; omega))
               clear * - this hbm_ge3; omega
             simp only [Multiset.filter_cons, Multiset.filter_coe, decide_eq_true_eq, hc0'_le4, ↓reduceIte] at h1m
             split_ifs at h1m <;> simp only [Multiset.card_add, Multiset.card_singleton, Multiset.coe_card, zero_add] at h1m <;> clear * - h1m hc_c5 <;> omega
           by_contra h5
           have h0ge5 : 5 ≤ (cn[0]'(by clear * - hM4 hcnl; omega)).deg := by
             have := _e (hcnlex.imp (fun {x y} h => (by clear * - h; dsimp only [_g] at h; omega : x.deg ≥ y.deg))) (i := 0) (j := i) (by clear * - h1; omega) (by clear * - hi hcnl; omega)
             clear * - this h5; omega
           have h2c : 2 ≤ (cn.filter (fun z => decide (5 ≤ z.deg))).length := by
             have haux : ∀ L : List _a, (L.filter (fun z => decide (5 ≤ z.deg))).length =
                 (L.map (fun z => if 5 ≤ z.deg then 1 else 0)).sum := by
               intro L; induction L with | nil => simp | cons a r ihr =>
                 simp only [List.filter_cons, List.map_cons, List.sum_cons, decide_eq_true_eq]
                 split_ifs <;> (try simp only [List.length_cons]) <;> omega
             rw [haux cn, show List.map (fun z : _a => if 5 ≤ z.deg then 1 else 0) cn =
                 List.ofFn (fun p : Fin (M - 1) => if 5 ≤ (cn[p.val]'(by clear * - p hcnl; omega)).deg then 1 else 0) by
               apply List.ext_getElem (by simp [hcnl]); intro p hp _; simp, List.sum_ofFn]
             have hsub := Finset.sum_le_sum_of_subset (f := fun p : Fin (M - 1) => if 5 ≤ (cn[p.val]'(by clear * - p hcnl; omega)).deg then 1 else 0)
               (Finset.subset_univ ({⟨0, by clear * - hM4; omega⟩, ⟨i, hi⟩} : Finset (Fin (M - 1))))
             rw [Finset.sum_pair (by intro h; have := congrArg Fin.val h; simp at this; clear * - this h1; omega)] at hsub
             simp only [h0ge5, show 5 ≤ (cn[i]'(by clear * - hi hcnl; omega)).deg by clear * - h5; omega, ↓reduceIte] at hsub
             clear * - hsub; omega
           clear * - h2c hcn_c5; omega))
         (fun it hit op hop => by
           rcases hcn_mem it hit with rfl | hin
           · rcases List.mem_cons.mp hop with rfl | hr
             · simp [_q, _t]
             · exact hc_ops _ (List.getElem_mem _) op hr
           · exact hc_ops it hin op hop)
         (fun z hz hz2 => by
           rcases hcn_mem z hz with rfl | hin
           · exfalso; clear * - hc0'_ge3 hz2; omega
           · exact hc_d2 z hin hz2)
         hw_u0n hs1n hs2n hsrcn hsrbn (by clear * - hdrop hk2cl hk2_drop; omega) with
       ⟨bf, cf, srf, hbf3, hcf_eq, hbf_le, hbflex, hcflex, hbf_all, hcf_all, hbf_ge3, hbf0, hcf0,
        hbf_op1, hcf_ops, hcf_d2, hwf, hs1f, hs2f, hwmf, hcmf, hdsf, hdff, hsrcf, hsrbf, hstopf⟩
     exact ⟨bf, cf, srf, hbf3, hcf_eq, by clear * - hbf_le hM4; omega, hbflex, hcflex, hbf_all, hcf_all,
       hbf_ge3, hbf0, hcf0, hbf_op1, hcf_ops, hcf_d2, hwf, hs1f, hs2f, hwmf.trans hwm, hcmf.trans hcm,
       hdsf.trans hds, hdff.trans hdf, hsrcf, hsrbf, hstopf⟩

private lemma _aa :
   ∀ (n : ℕ) (b c c_perm : List ℕ)
     (hbl : b.length = n) (hcl : c.length = n) (hpl : c_perm.length = n),
     List.Pairwise (· ≥ ·) b → List.Pairwise (· ≥ ·) c →
     (c_perm : Multiset ℕ) = (c : Multiset ℕ) →
     (∑ i : Fin n, ((c)[i.val]'(by clear * - i hcl; omega) - b[i.val]'(by clear * - i hbl; omega))) ≤
       (∑ i : Fin n, (c_perm[i.val]'(by clear * - i hpl; omega) - b[i.val]'(by clear * - i hbl; omega))) := by
 intro n; induction n with
 | zero => intro _ _ _ _ _ _ _ _ _; simp
 | succ m ih =>
   intro b c c_perm hbl hcl hpl hbpw hcpw hms
   cases b with
   | nil => simp at hbl
   | cons b0 bt =>
     cases c with
     | nil => simp at hcl
     | cons c0 ct =>
       have hbtl : bt.length = m := by simpa using hbl
       have hctl : ct.length = m := by simpa using hcl
       have hb0_ge : ∀ x ∈ bt, b0 ≥ x := (List.pairwise_cons.mp hbpw).1
       have hbtpw : List.Pairwise (· ≥ ·) bt := (List.pairwise_cons.mp hbpw).2
       have hc0_ge : ∀ x ∈ ct, c0 ≥ x := (List.pairwise_cons.mp hcpw).1
       have hctpw : List.Pairwise (· ≥ ·) ct := (List.pairwise_cons.mp hcpw).2
       have hc0_mem : c0 ∈ c_perm := Multiset.mem_coe.mp (by rw [hms]; simp)
       rcases List.getElem_of_mem hc0_mem with ⟨k, hk, hck⟩
       have hsum_cons : ∀ (L1 L2 : List ℕ) (h1 : L1.length = m + 1) (h2 : L2.length = m + 1),
           (∑ i : Fin (m + 1), (L1[i.val]'(by omega) - L2[i.val]'(by omega))) =
             (L1[0]'(by omega) - L2[0]'(by omega)) +
             (∑ i : Fin m, (L1[i.val + 1]'(by omega) - L2[i.val + 1]'(by omega))) := fun L1 L2 h1 h2 => by
         rw [Fin.sum_univ_succ]; rfl
       by_cases hk0 : k = 0
       · cases c_perm with
         | nil => simp at hpl
         | cons p0 pt =>
           subst hk0; simp at hck; subst hck
           have hptl : pt.length = m := by simpa using hpl
           have hptms : (pt : Multiset ℕ) = (ct : Multiset ℕ) := (Multiset.cons_inj_right p0).mp (by simpa using hms)
           rw [hsum_cons (p0 :: ct) (b0 :: bt) hcl hbl, hsum_cons (p0 :: pt) (b0 :: bt) hpl hbl]
           simp only [List.getElem_cons_zero, List.getElem_cons_succ]
           have hrec := ih bt ct pt hbtl hctl hptl hbtpw hctpw hptms
           clear * - hrec; omega
       · have hkpos : 0 < k := by clear * - hk0; omega
         let p0 := c_perm[0]'(by clear * - hpl; omega)
         let c_sw := (c_perm.set 0 c0).set k p0
         have hswl : c_sw.length = m + 1 := by simp [c_sw, hpl]
         have hsw0 : c_sw[0]'(by clear * - hswl; omega) = c0 := by
           dsimp only [c_sw]; rw [List.getElem_set_ne (by clear * - hk0; omega), List.getElem_set_self]
         have hswk : c_sw[k]'(by clear * - hk hpl hswl; omega) = p0 := by
           dsimp only [c_sw]; rw [List.getElem_set_self]
         have hswo : ∀ j (hj : j < m + 1), j ≠ 0 → j ≠ k →
             c_sw[j]'(by clear * - hj hswl; omega) = c_perm[j]'(by clear * - hj hpl; omega) := fun j hj h0 hne => by
           dsimp only [c_sw]; rw [List.getElem_set_ne (Ne.symm hne), List.getElem_set_ne (Ne.symm h0)]
         have hsw_ms : (c_sw : Multiset ℕ) = (c_perm : Multiset ℕ) := by
           have h1 := List.swap_perm c_perm 0 k
           have hsw_eq : c_sw = c_perm.swap 0 k := by
             have h0lt : 0 < c_perm.length := by clear * - hpl; omega
             apply List.ext_getElem (by simp [c_sw, List.length_swap])
             intro j hj _
             by_cases h0 : j = 0
             · subst h0; rw [hsw0, List.getElem_swap_left]; simp [hk, hck]
             · by_cases hkj : j = k
               · subst hkj; rw [hswk, List.getElem_swap_right]; simp [h0lt, p0]
               · rw [hswo j (by clear * - hj hswl; omega) h0 hkj, List.getElem_swap_of_ne] <;> assumption
           rw [hsw_eq]; exact Multiset.coe_eq_coe.mpr h1
         have hsw_le : (∑ i : Fin (m + 1), (c_sw[i.val]'(by omega) - (b0 :: bt)[i.val]'(by omega))) ≤
             (∑ i : Fin (m + 1), (c_perm[i.val]'(by omega) - (b0 :: bt)[i.val]'(by omega))) := by
           let i0 : Fin (m + 1) := ⟨0, by omega⟩
           let ik : Fin (m + 1) := ⟨k, by clear * - hk hpl; omega⟩
           have hne0k : i0 ≠ ik := fun h => hk0 (congrArg Fin.val h).symm
           have hpair_le : (c_sw[0]'(by clear * - hswl; omega) - b0) + (c_sw[k]'(by clear * - hk hpl hswl; omega) - (b0 :: bt)[k]'(by clear * - hk hpl hbl; omega)) ≤
               (c_perm[0]'(by clear * - hpl; omega) - b0) + (c_perm[k]'hk - (b0 :: bt)[k]'(by clear * - hk hpl hbl; omega)) := by
             rw [hsw0, hswk, hck]
             have hp0_le_c0 : p0 ≤ c0 := by
               have hp0m : p0 ∈ c0 :: ct := Multiset.mem_coe.mp (by rw [← hms]; exact Multiset.mem_coe.mpr (List.getElem_mem _))
               rcases List.mem_cons.mp hp0m with rfl | htl; { exact le_rfl }; { exact hc0_ge p0 htl }
             have hbk_le_b0 : (b0 :: bt)[k]'(by clear * - hk hpl hbl; omega) ≤ b0 := by
               cases k with | zero => exact absurd rfl hk0 | succ j =>
                 simpa using hb0_ge _ (List.getElem_mem (l := bt) (n := j) (by clear * - hk hpl hbtl; omega))
             dsimp only [p0]; clear * - hp0_le_c0 hbk_le_b0; omega
           have hsplit : ∀ (f : Fin (m + 1) → ℕ), (∑ i : Fin (m + 1), f i) = f i0 + f ik + ∑ i ∈ (Finset.univ.erase i0).erase ik, f i := fun f => by
             rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
               ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne0k.symm, Finset.mem_univ ik⟩)]; omega
           rw [hsplit, hsplit]
           have hrest_eq : ∑ i ∈ (Finset.univ.erase i0).erase ik, (c_sw[i.val]'(by omega) - (b0 :: bt)[i.val]'(by omega)) =
               ∑ i ∈ (Finset.univ.erase i0).erase ik, (c_perm[i.val]'(by omega) - (b0 :: bt)[i.val]'(by omega)) :=
             Finset.sum_congr rfl fun i hi => by
               have hne_k : i.val ≠ k := fun h => Finset.ne_of_mem_erase hi (Fin.ext h)
               have hne_0 : i.val ≠ 0 := fun h => Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi) (Fin.ext h)
               rw [hswo i.val i.isLt hne_0 hne_k]
           rw [hrest_eq]; dsimp only [i0, ik] at *; simp only [List.getElem_cons_zero] at *; clear * - hpair_le; omega
         have hsw_tl : c_sw = c0 :: c_sw.tail := by
           cases h : c_sw with
           | nil => simp [h] at hswl
           | cons a r => simp [h] at hsw0; subst hsw0; rfl
         have htl_len : c_sw.tail.length = m := by simp [hswl]
         have htl_ms : (c_sw.tail : Multiset ℕ) = (ct : Multiset ℕ) := by
           have h1 : (c_sw : Multiset ℕ) = (c0 :: ct : Multiset ℕ) := hsw_ms.trans hms
           rw [hsw_tl] at h1; exact (Multiset.cons_inj_right c0).mp (by simpa using h1)
         have hrec := ih bt ct c_sw.tail hbtl hctl htl_len hbtpw hctpw htl_ms
         have hsw_eq_sum : (∑ i : Fin (m + 1), ((c0 :: ct)[i.val]'(by omega) - (b0 :: bt)[i.val]'(by omega))) ≤
             (∑ i : Fin (m + 1), (c_sw[i.val]'(by omega) - (b0 :: bt)[i.val]'(by omega))) := by
           rw [hsum_cons (c0 :: ct) (b0 :: bt) hcl hbl, hsum_cons c_sw (b0 :: bt) hswl hbl, hsw0]
           simp only [List.getElem_cons_zero, List.getElem_cons_succ]
           have htl_idx : ∑ i : Fin m, (c_sw[i.val + 1]'(by omega) - bt[i.val]'(by omega)) =
               ∑ i : Fin m, (c_sw.tail[i.val]'(by omega) - bt[i.val]'(by omega)) :=
             Finset.sum_congr rfl fun i _ => by simp [List.getElem_tail]
           rw [htl_idx]; clear * - hrec; omega
         exact le_trans hsw_eq_sum hsw_le

private lemma _aB {M sr b₁ c₁ xb : ℕ}
   (b c bn cn : List _a) (hM4 : 4 ≤ M) (hxb3 : 3 ≤ xb) (_hb1 : 1 ≤ b₁)
   (hbl : b.length = M) (hcl : c.length = M) (hbnl : bn.length = M - 1) (hcnl : cn.length = M - 1)
   (hbpw : List.Pairwise (fun a x => a.deg ≥ x.deg) b)
   (hcpw : List.Pairwise (fun a x => a.deg ≥ x.deg) c)
   (hbnpw : List.Pairwise (fun a x => a.deg ≥ x.deg) bn)
   (hcnpw : List.Pairwise (fun a x => a.deg ≥ x.deg) cn)
   (hb_rng : ∀ it ∈ b, xb ≤ it.deg ∧ it.deg ≤ xb + 2)
   (hb_m2 : xb + 1 ≤ (b[M - 2]'(by clear * - hM4 hbl; omega)).deg)
   (hb_last : (b[M - 1]'(by clear * - hM4 hbl; omega)).deg = xb)
   (hc2 : ∀ it ∈ c, 2 ≤ it.deg) (hcn2 : ∀ it ∈ cn, 2 ≤ it.deg)
   (hbn0 : 3 ≤ (bn[0]'(by clear * - hM4 hbnl; omega)).deg) (hcn0 : 3 ≤ (cn[0]'(by clear * - hM4 hcnl; omega)).deg)
   (hc_last : ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg = 2)
   (hc : Fin M) (hbhc_lt : (b[hc.val]'(by clear * - hc hbl; omega)).deg < ((c)[hc.val]'(by clear * - hc hcl; omega)).deg)
   (_hhc_max : ∀ p : Fin M, (b[p.val]'(by clear * - p hbl; omega)).deg < ((c)[p.val]'(by clear * - p hcl; omega)).deg →
     ((c)[p.val]'(by clear * - p hcl; omega)).deg ≤ ((c)[hc.val]'(by clear * - hc hcl; omega)).deg)
   (_hhc_last : ∀ j (hj : j < M), ((c)[j]'(by clear * - hj hcl; omega)).deg = ((c)[hc.val]'(by clear * - hc hcl; omega)).deg → j ≤ hc.val)
   (c0' : _a) (hc0'_deg : c0'.deg = ((c)[hc.val]'(by clear * - hc hcl; omega)).deg - ((b[M - 2]'(by clear * - hM4 hbl; omega)).deg - 2))
   (hbn_ms : ((b[M - 2]'(by clear * - hM4 hbl; omega)) ::ₘ (bn : Multiset _a)) = (b : Multiset _a))
   (hcn_ms : (((c)[M - 1]'(by clear * - hM4 hcl; omega)) ::ₘ ((c)[hc.val]'(by clear * - hc hcl; omega)) ::ₘ (cn : Multiset _a)) =
     (c0' ::ₘ (c : Multiset _a)))
   (hs1 : (b.map _a.deg).sum = (2 * M + 1) + sr + c₁)
   (hs2 : (b.map _a.deg).sum + b₁ = (c.map _a.deg).sum + c₁)
   (hs1n : (bn.map _a.deg).sum = (2 * (M - 1) + 1) + (sr - ((b[M - 2]'(by clear * - hM4 hbl; omega)).deg - 2)) + c₁)
   (hs2n : (bn.map _a.deg).sum + b₁ = (cn.map _a.deg).sum + c₁)
   (hsrc : sr + 3 ≤ M + c₁)
   (hover : _j b c < sr) :
   (sr - ((b[M - 2]'(by clear * - hM4 hbl; omega)).deg - 2)) - _j bn cn + 1 ≤ sr - _j b c := by
 let dpop := (b[M - 2]'(by clear * - hM4 hbl; omega)).deg
 have hdpop_rng : xb + 1 ≤ dpop ∧ dpop ≤ xb + 2 := ⟨hb_m2, (hb_rng _ (List.getElem_mem _)).2⟩
 have hb2 : ∀ it ∈ b, 2 ≤ it.deg := fun it hit => by have := (hb_rng it hit).1; clear * - this hxb3; omega
 have hbn2 : ∀ it ∈ bn, 2 ≤ it.deg := fun it hit => by
   have hm : it ∈ ((b[M - 2]'(by clear * - hM4 hbl; omega)) ::ₘ (bn : Multiset _a)) := by simp [hit]
   rw [hbn_ms] at hm; exact hb2 it (Multiset.mem_coe.mp hm)
 have hb0 : 3 ≤ (b[0]'(by clear * - hM4 hbl; omega)).deg := by have := (hb_rng (b[0]'(by clear * - hM4 hbl; omega)) (List.getElem_mem _)).1; clear * - this hxb3; omega
 have hhc_ltM1 : hc.val < M - 1 := by
   by_contra hge; have heq : hc.val = M - 1 := by clear * - hc hge; omega
   have h1 : (b[hc.val]'(by clear * - hc hbl; omega)).deg = xb := by simpa [heq] using hb_last
   have h2 : ((c)[hc.val]'(by clear * - hc hcl; omega)).deg = 2 := by simpa [heq] using hc_last
   clear * - hbhc_lt h1 h2 hxb3; omega
 have hbhc_ge_dpop : dpop ≤ (b[hc.val]'(by clear * - hc hbl; omega)).deg := by
   exact _m hbpw (by clear * - hhc_ltM1 ; omega) _ _
 have hD_ge : dpop + 1 ≤ ((c)[hc.val]'(by clear * - hc hcl; omega)).deg := by clear * - hbhc_ge_dpop hbhc_lt; omega
 have hc0 : 3 ≤ ((c)[0]'(by clear * - hM4 hcl; omega)).deg := by
   have hle : ((c)[hc.val]'(by clear * - hc hcl; omega)).deg ≤ ((c)[0]'(by clear * - hM4 hcl; omega)).deg := by
     exact _Y hcpw _ _
   clear * - hle hD_ge hdpop_rng hxb3; omega
 have hpos_old := _s b c (by clear * - hM4; omega) hbl hcl hb2 hc2 hb0 hc0
 have hpos_new := _s bn cn (by clear * - hM4; omega) hbnl hcnl hbn2 hcn2 hbn0 hcn0
 have hsc_old : (c.map _a.deg).sum - 2 * M = 1 + sr + b₁ := by clear * - hs1 hs2 hM4; omega
 have hsc_new : (cn.map _a.deg).sum - 2 * (M - 1) = 1 + (sr - (dpop - 2)) + b₁ := by clear * - hs1n hs2n hM4; omega
 rw [hsc_old] at hpos_old; rw [hsc_new] at hpos_new
                                                                              
 have hbn_deg : ∀ i (hi : i < M - 1),
     (bn[i]'(by clear * - hi hbnl; omega)).deg =
       if hlt : i < M - 2 then (b[i]'(by clear * - hlt hbl; omega)).deg else xb := by
   let target : List ℕ := (b.take (M - 2)).map _a.deg ++ [xb]
   have htl : target.length = M - 1 := by simp [target, hbl]; clear * - hM4; omega
   have htpw : List.Pairwise (· ≥ ·) target := by
     dsimp only [target]; rw [List.pairwise_append]
     refine ⟨List.pairwise_map.mpr (hbpw.sublist (List.take_sublist _ _)), List.pairwise_singleton _ _, fun x hx y hy => ?_⟩
     simp only [List.mem_singleton] at hy; subst hy
     rcases List.mem_map.mp hx with ⟨a, ha, rfl⟩
     exact (hb_rng a (List.mem_of_mem_take ha)).1
   have hb_eq_split : b = b.take (M - 2) ++ [b[M - 2]'(by clear * - hM4 hbl; omega), b[M - 1]'(by clear * - hM4 hbl; omega)] := by
     apply List.ext_getElem (by simp [hbl]; clear * - hM4; omega)
     intro i hi _
     by_cases h1 : i < M - 2
     · rw [List.getElem_append_left (by simp [hbl]; exact h1), List.getElem_take]
     · rw [List.getElem_append_right (by simp [hbl]; clear * - h1; omega)]
       simp only [List.length_take, hbl, show min (M - 2) M = M - 2 by clear * - hM4; omega]
       by_cases h2 : i = M - 2
       · subst h2; simp
       · have h3 : i = M - 1 := by clear * - hi hbl h1 h2; omega
         subst h3; simp [show M - 1 - (M - 2) = 1 by clear * - hM4; omega]
   have hms_eq : ((bn.map _a.deg : List ℕ) : Multiset ℕ) = (target : Multiset ℕ) := by
     have h1 := congrArg (Multiset.map _a.deg) hbn_ms
     simp only [Multiset.map_cons, Multiset.map_coe] at h1
     have h2 : ((b.map _a.deg : List ℕ) : Multiset ℕ) = dpop ::ₘ (target : Multiset ℕ) := by
       conv_lhs => rw [hb_eq_split]
       dsimp only [target, dpop]
       simp only [List.map_append, List.map_cons, List.map_nil, hb_last, ← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add]
       ac_rfl
     rw [h2] at h1; exact (Multiset.cons_inj_right _).mp h1
   have hbn_eq := _aj (List.pairwise_map.mpr hbnpw) htpw hms_eq
   intro i hi
   have hget := congrArg (fun L : List ℕ => L[i]?) hbn_eq
   rw [List.getElem?_eq_getElem (by simp [hbnl]; exact hi), List.getElem?_eq_getElem (by rw [htl]; exact hi)] at hget
   injection hget with heq; rw [List.getElem_map] at heq; rw [heq]
   dsimp only [target]
   by_cases hlt : i < M - 2
   · rw [dif_pos hlt, List.getElem_append_left (by simp [hbl]; exact hlt),
       List.getElem_map, List.getElem_take]
   · rw [dif_neg hlt, List.getElem_append_right (by simp [hbl]; clear * - hlt; omega)]
     simp [hbl, show i - (M - 2) = 0 by clear * - hi hlt; omega]
 have hfrom_perm : ∀ (c_perm : List ℕ) (hpl : c_perm.length = M - 1)
     (hpms : (c_perm : Multiset ℕ) = ((cn.map _a.deg : List ℕ) : Multiset ℕ))
     (hdrop_sum : (∑ i : Fin (M - 1), (c_perm[i.val]'(by clear * - i hpl; omega) - (bn[i.val]'(by clear * - i hbnl; omega)).deg)) + 1 ≤
       ∑ i : Fin M, (((c)[i.val]'(by clear * - i hcl; omega)).deg - (b[i.val]'(by clear * - i hbl; omega)).deg)),
     (sr - (dpop - 2)) - _j bn cn + 1 ≤ sr - _j b c := fun c_perm hpl hpms hdrop_sum => by
   have hrearr := _aa (M - 1) (bn.map _a.deg) (cn.map _a.deg) c_perm
     (by simp [hbnl]) (by simp [hcnl]) hpl (List.pairwise_map.mpr hbnpw) (List.pairwise_map.mpr hcnpw) hpms
   have hle1 : (∑ i : Fin (M - 1), ((cn[i.val]'(by clear * - i hcnl; omega)).deg - (bn[i.val]'(by clear * - i hbnl; omega)).deg)) ≤
       ∑ i : Fin (M - 1), (c_perm[i.val]'(by clear * - i hpl; omega) - (bn[i.val]'(by clear * - i hbnl; omega)).deg) := by
     simpa only [List.getElem_map] using hrearr
   clear * - hpos_old hpos_new hle1 hdrop_sum hover; omega
                                                                                               
 let c_sh_items : List _a := c.take hc.val ++ (c.drop (hc.val + 1)).take (M - 2 - hc.val) ++ [c0']
 have hcsh_len : c_sh_items.length = M - 1 := by
   simp [c_sh_items, hcl, 
     show min (M - 2 - hc.val) (M - (hc.val + 1)) = M - 2 - hc.val by clear * - hhc_ltM1; omega]
   clear * - hhc_ltM1 hM4; omega
 have hcsh_ms : (c_sh_items : Multiset _a) = (cn : Multiset _a) := by
   have hsplit_c : (c : Multiset _a) =
       ((c.take hc.val ++ (c.drop (hc.val + 1)).take (M - 2 - hc.val) : List _a) : Multiset _a) +
       (((c)[hc.val]'(by clear * - hc hcl; omega)) ::ₘ ((c)[M - 1]'(by clear * - hM4 hcl; omega)) ::ₘ 0) := by
     have hc_eq : c = c.take hc.val ++ [(c)[hc.val]'(by clear * - hc hcl; omega)] ++
         (c.drop (hc.val + 1)).take (M - 2 - hc.val) ++ [(c)[M - 1]'(by clear * - hM4 hcl; omega)] := by
       apply List.ext_getElem (by
         simp [hcl, 
           show min (M - 2 - hc.val) (M - (hc.val + 1)) = M - 2 - hc.val by clear * - hhc_ltM1; omega]
         clear * - hhc_ltM1 hM4; omega)
       intro i hi _
       by_cases h1 : i < hc.val
       · rw [List.getElem_append_left (by simp [hcl]; clear * - h1 hhc_ltM1 hM4; omega),
           List.getElem_append_left (by simp [hcl]; clear * - h1 hc; omega),
           List.getElem_append_left (by simp [hcl]; exact h1),
           List.getElem_take]
       · by_cases h2 : i = hc.val
         · subst h2
           rw [List.getElem_append_left (by simp [hcl]; clear * - hhc_ltM1 hM4; omega),
             List.getElem_append_left (by simp [hcl]),
             List.getElem_append_right (by simp [hcl])]
           simp [hcl]
         · by_cases h3 : i < M - 1
           · rw [List.getElem_append_left (by simp [hcl, 
               show min (M - 2 - hc.val) (M - (hc.val + 1)) = M - 2 - hc.val by clear * - hhc_ltM1; omega]; clear * - h3 hhc_ltM1 hM4; omega),
               List.getElem_append_right (by simp [hcl]; clear * - h1 h2; omega)]
             simp [List.getElem_take, List.getElem_drop, hcl, 
               show hc.val + 1 + (i - (hc.val + 1)) = i by clear * - h1 h2; omega]
           · have hm1 : i = M - 1 := by clear * - hi hcl h3; omega
             subst hm1
             rw [List.getElem_append_right (by simp [hcl, 
               show min (M - 2 - hc.val) (M - (hc.val + 1)) = M - 2 - hc.val by clear * - hhc_ltM1; omega]; clear * - hhc_ltM1 hM4; omega)]
             simp [hcl, 
               show min (M - 2 - hc.val) (M - (hc.val + 1)) = M - 2 - hc.val by clear * - hhc_ltM1; omega,
               show M - 1 - (hc.val + 1 + (M - 2 - hc.val)) = 0 by clear * - hhc_ltM1 hM4; omega]
     conv_lhs => rw [hc_eq]
     simp only [List.append_assoc, ← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add, Multiset.coe_nil, add_zero]
     ac_rfl
   have h1 := hcn_ms; rw [hsplit_c] at h1
   have h2 : (((c)[M - 1]'(by clear * - hM4 hcl; omega)) ::ₘ ((c)[hc.val]'(by clear * - hc hcl; omega)) ::ₘ (cn : Multiset _a)) =
       (((c)[M - 1]'(by clear * - hM4 hcl; omega)) ::ₘ ((c)[hc.val]'(by clear * - hc hcl; omega)) ::ₘ (c_sh_items : Multiset _a)) := by
     rw [h1]; dsimp only [c_sh_items]
     simp only [← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add, Multiset.coe_nil, add_zero]
     ac_rfl
   exact ((Multiset.cons_inj_right _).mp ((Multiset.cons_inj_right _).mp h2)).symm
 have hcsh_get : ∀ i (hi : i < M - 1),
     (c_sh_items[i]'(by clear * - hi hcsh_len; omega)).deg =
       if i < hc.val then ((c)[i]'(by clear * - hi hcl; omega)).deg
       else if i < M - 2 then ((c)[i + 1]'(by clear * - hi hcl; omega)).deg
       else c0'.deg := fun i hi => by
   dsimp only [c_sh_items]
   by_cases h1 : i < hc.val
   · rw [if_pos h1, List.getElem_append_left (by simp [hcl, 
       show min (M - 2 - hc.val) (M - (hc.val + 1)) = M - 2 - hc.val by clear * - hhc_ltM1; omega]; clear * - h1 hhc_ltM1 hM4; omega),
       List.getElem_append_left (by simp [hcl]; exact h1), List.getElem_take]
   · by_cases h2 : i < M - 2
     · rw [if_neg h1, if_pos h2, List.getElem_append_left (by simp [hcl, 
         show min (M - 2 - hc.val) (M - (hc.val + 1)) = M - 2 - hc.val by clear * - hhc_ltM1; omega]; clear * - h2 hhc_ltM1 hM4; omega),
         List.getElem_append_right (by simp [hcl]; clear * - h1; omega)]
       simp [List.getElem_take, List.getElem_drop, hcl, 
         show hc.val + 1 + (i - hc.val) = i + 1 by clear * - h1; omega]
     · rw [if_neg h1, if_neg h2, List.getElem_append_right (by simp [hcl, 
         show min (M - 2 - hc.val) (M - (hc.val + 1)) = M - 2 - hc.val by clear * - hhc_ltM1; omega]; clear * - h2 hhc_ltM1 hM4; omega)]
       simp [hcl, 
         show min (M - 2 - hc.val) (M - (hc.val + 1)) = M - 2 - hc.val by clear * - hhc_ltM1; omega,
         show i - (hc.val + (M - 2 - hc.val)) = 0 by clear * - hi h2 hhc_ltM1 hM4; omega]
 by_cases hspec : xb = 3 ∧ dpop = 4 ∧ (b[hc.val]'(by clear * - hc hbl; omega)).deg = 5 ∧
     (∀ j (hj : j < M), (b[j]'(by clear * - hj hbl; omega)).deg = 4 → ((c)[j]'(by clear * - hj hcl; omega)).deg ≤ 4)
 ·                                                                               
                                                                  
   rcases hspec with ⟨rfl, hdpop4, hbhc5, hc_le4_at4⟩
   have hc_m2_le4 : ((c)[M - 2]'(by clear * - hM4 hcl; omega)).deg ≤ 4 :=
     hc_le4_at4 (M - 2) (by clear * - hM4; omega) hdpop4
   have hchc_ge6 : 6 ≤ ((c)[hc.val]'(by clear * - hc hcl; omega)).deg := by clear * - hbhc5 hbhc_lt; omega
                                                                                                    
   have hnot64 : ¬ (((c)[hc.val]'(by clear * - hc hcl; omega)).deg = 6 ∧ ((c)[M - 2]'(by clear * - hM4 hcl; omega)).deg = 4) := by
     rintro ⟨hchc6, hcm2_4⟩
     have hc_ge4 : ∀ i (hi : i < M - 1), 4 ≤ ((c)[i]'(by clear * - hi hcl; omega)).deg := fun i hi => by
       have h1 := _m hcpw (i := i) (j := M - 2) (by clear * - hi; omega) (by clear * - hi hcl; omega) (by clear * - hM4 hcl; omega)
       clear * - h1 hcm2_4; omega
     have hzip : _j b c + 1 = ∑ i : Fin M, min ((b[i.val]'(by clear * - i hbl; omega)).deg - 2) (((c)[i.val]'(by clear * - i hcl; omega)).deg - 2) := by
       rw [_p b c (by clear * - hM4; omega) hbl hcl hb0 hc0, ← List.sum_ofFn]
       congr 1; apply List.ext_getElem (by simp [hbl, hcl]); intro i hi _; simp
     have hsum_b : (b.map _a.deg).sum - M = ∑ i : Fin M, ((b[i.val]'(by clear * - i hbl; omega)).deg - 1) := by
       have h1 : (b.map _a.deg).sum = ∑ i : Fin M, (b[i.val]'(by clear * - i hbl; omega)).deg := by
         rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hbl]); intro i hi _; simp
       have h2 : ∑ i : Fin M, (b[i.val]'(by clear * - i hbl; omega)).deg =
           (∑ i : Fin M, ((b[i.val]'(by clear * - i hbl; omega)).deg - 1)) + M := by
         have := (Finset.sum_add_distrib (s := Finset.univ) (f := fun i : Fin M => (b[i.val]'(by clear * - i hbl; omega)).deg - 1) (g := fun _ => (1 : ℕ))).symm
         simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at this
         rw [this]; apply Finset.sum_congr rfl; intro i _; have := (hb_rng _ (List.getElem_mem (l := b) (n := i.val) (by clear * - i hbl; omega))).1; clear * - this; omega
       clear * - h1 h2; omega
     have hpt : ∀ i : Fin M, (b[i.val]'(by clear * - i hbl; omega)).deg - 1 ≤
         2 * min ((b[i.val]'(by clear * - i hbl; omega)).deg - 2) (((c)[i.val]'(by clear * - i hcl; omega)).deg - 2) +
           (if i.val = M - 1 then 2 else 0) := fun i => by
       by_cases hm1 : i.val = M - 1
       · rw [if_pos hm1]
         have h1 : (b[i.val]'(by clear * - i hbl; omega)).deg = 3 := by simpa [hm1] using hb_last
         have h2 : ((c)[i.val]'(by clear * - i hcl; omega)).deg = 2 := by simpa [hm1] using hc_last
         rw [h1, h2]; decide
       · rw [if_neg hm1]; have hci4 := hc_ge4 i.val (by clear * - i hm1; omega)
         have hbi := hb_rng _ (List.getElem_mem (l := b) (n := i.val) (by clear * - i hbl; omega))
         have hbi4 : 4 ≤ (b[i.val]'(by clear * - i hbl; omega)).deg := by
           have := _m hbpw (i := i.val) (j := M - 2) (by clear * - i hm1; omega) (by clear * - i hbl; omega) (by clear * - hM4 hbl; omega)
           dsimp only [dpop] at hdpop4; clear * - this hdpop4; omega
         clear * - hci4 hbi hbi4; omega
     have hhc_plus : (b[hc.val]'(by clear * - hc hbl; omega)).deg - 1 + 2 ≤
         2 * min ((b[hc.val]'(by clear * - hc hbl; omega)).deg - 2) (((c)[hc.val]'(by clear * - hc hcl; omega)).deg - 2) := by
       rw [hbhc5, hchc6]; decide
     have hm2_plus : (b[M - 2]'(by clear * - hM4 hbl; omega)).deg - 1 + 1 ≤
         2 * min ((b[M - 2]'(by clear * - hM4 hbl; omega)).deg - 2) (((c)[M - 2]'(by clear * - hM4 hcl; omega)).deg - 2) := by
       dsimp only [dpop] at hdpop4; rw [hdpop4, hcm2_4]; decide
     let fm2 : Fin M := ⟨M - 2, by clear * - hM4; omega⟩
     have hne_hc_m2 : hc ≠ fm2 := fun h => by
       have hdeg := congrArg (fun k : Fin M => (b[k.val]'(by clear * - k hbl; omega)).deg) h
       dsimp only [fm2, dpop] at hdeg hdpop4; clear * - hdeg hbhc5 hdpop4; omega
     have hsum_all : (∑ i : Fin M, ((b[i.val]'(by clear * - i hbl; omega)).deg - 1)) + 3 ≤
         (∑ i : Fin M, (2 * min ((b[i.val]'(by clear * - i hbl; omega)).deg - 2) (((c)[i.val]'(by clear * - i hcl; omega)).deg - 2) +
           (if i.val = M - 1 then 2 else 0))) := by
       rw [← Finset.add_sum_erase _ _ (Finset.mem_univ hc), ← Finset.add_sum_erase _ _ (Finset.mem_univ hc),
         ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne_hc_m2.symm, Finset.mem_univ fm2⟩),
         ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne_hc_m2.symm, Finset.mem_univ fm2⟩)]
       have hrest := Finset.sum_le_sum (s := (Finset.univ.erase hc).erase fm2) (fun i _ => hpt i)
       have hne1 : hc.val ≠ M - 1 := by clear * - hhc_ltM1; omega
       have hne2 : fm2.val ≠ M - 1 := by dsimp only [fm2]; clear * - hM4; omega
       simp only [if_neg hne1, if_neg hne2, add_zero]
       dsimp only [fm2] at hm2_plus hrest ⊢; clear * - hhc_plus hm2_plus hrest; omega
     have hsum_ite : (∑ i : Fin M, (if i.val = M - 1 then (2 : ℕ) else 0)) = 2 := by
       have h1 : ∀ i : Fin M, (if i.val = M - 1 then (2 : ℕ) else 0) = if (⟨M - 1, by clear * - hM4; omega⟩ : Fin M) = i then 2 else 0 := fun i => by
         by_cases h : i.val = M - 1; · rw [if_pos h, if_pos (Fin.ext h.symm)]
         · rw [if_neg h, if_neg (fun he => h (congrArg Fin.val he).symm)]
       simp_rw [h1]; rw [Finset.sum_ite_eq]; simp
     rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_ite, ← hzip, ← hsum_b] at hsum_all
     clear * - hsum_all hs1 hsrc hover hM4; omega
   let c_pre : List ℕ := (c.take hc.val ++ [c0'] ++ (c.drop (hc.val + 1)).take (M - 2 - hc.val)).map _a.deg
   have hpl : c_pre.length = M - 1 := by
     simp [c_pre, hcl, 
       show min (M - 2 - hc.val) (M - (hc.val + 1)) = M - 2 - hc.val by clear * - hhc_ltM1; omega]
     clear * - hhc_ltM1 hM4; omega
   have hpms : (c_pre : Multiset ℕ) = ((cn.map _a.deg : List ℕ) : Multiset ℕ) := by
     have h1 := congrArg (Multiset.map _a.deg) hcsh_ms
     simp only [Multiset.map_coe, c_sh_items, List.map_append, List.map_singleton] at h1
     have h1' : ((c_sh_items.map _a.deg : List ℕ) : Multiset ℕ) = ((cn.map _a.deg : List ℕ) : Multiset ℕ) := by
       simpa [Multiset.map_coe] using congrArg (Multiset.map _a.deg) hcsh_ms
     dsimp only [c_sh_items] at h1'
     simp only [List.map_append, List.map_singleton, ← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add, Multiset.coe_nil, add_zero] at h1'
     dsimp only [c_pre]; simp only [List.map_append, List.map_singleton, ← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add, Multiset.coe_nil, add_zero]
     rw [← h1']; ac_rfl
   have hcpre_get : ∀ i (hi : i < M - 1), c_pre[i]'(by clear * - hi hpl; omega) =
       if i = hc.val then c0'.deg else ((c)[i]'(by clear * - hi hcl; omega)).deg := fun i hi => by
     dsimp only [c_pre]; rw [List.getElem_map]
     by_cases h1 : i < hc.val
     · rw [if_neg (by clear * - h1; omega),
         List.getElem_append_left (by simp [hcl]; clear * - h1; omega),
         List.getElem_append_left (by simp [hcl]; exact h1), List.getElem_take]
     · by_cases h2 : i = hc.val
       · rw [if_pos h2]; subst h2
         rw [List.getElem_append_left (by simp [hcl]),
           List.getElem_append_right (by simp [hcl])]
         simp [hcl]
       · rw [if_neg h2, List.getElem_append_right (by simp [hcl]; clear * - h1 h2; omega)]
         simp [List.getElem_take, List.getElem_drop, hcl, 
           show hc.val + 1 + (i - (hc.val + 1)) = i by clear * - h1 h2; omega]
   apply hfrom_perm c_pre hpl hpms
                                                                                     
   have hsum_old_m1 : ∑ i : Fin M, (((c)[i.val]'(by clear * - i hcl; omega)).deg - (b[i.val]'(by clear * - i hbl; omega)).deg) =
       ∑ i : Fin (M - 1), (((c)[i.val]'(by clear * - i hcl; omega)).deg - (b[i.val]'(by clear * - i hbl; omega)).deg) := by
     let fm1 : Fin M := ⟨M - 1, by clear * - hM4; omega⟩
     rw [← Finset.add_sum_erase _ _ (Finset.mem_univ fm1)]
     have hm1_0 : ((c)[fm1.val]'(by clear * - fm1 hcl; omega)).deg - (b[fm1.val]'(by clear * - fm1 hbl; omega)).deg = 0 := by
       dsimp only [fm1]; rw [hc_last, hb_last]
     rw [hm1_0, Nat.zero_add]
     let emb : Fin (M - 1) ↪ Fin M := ⟨fun i => ⟨i.val, by clear * - i; omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
     have hmap : Finset.univ.map emb = Finset.univ.erase fm1 := by
       ext x; simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_erase, and_true, emb]
       exact ⟨fun ⟨i, hi⟩ => by subst hi; intro h; have := congrArg Fin.val h; change i.val = M - 1 at this; have hi' := i.isLt; clear * - this hi'; omega,
         fun hne => ⟨⟨x.val, by have : x.val ≠ M - 1 := fun h => hne (Fin.ext h); clear * - x this; omega⟩, rfl⟩⟩
     rw [← hmap, Finset.sum_map]; rfl
   rw [hsum_old_m1]
   let fhc : Fin (M - 1) := ⟨hc.val, hhc_ltM1⟩
   let fm2 : Fin (M - 1) := ⟨M - 2, by clear * - hM4; omega⟩
   have hne_f : fhc ≠ fm2 := fun h => by
     have hv := congrArg Fin.val h; dsimp only [fhc, fm2] at hv
     have h1 : (b[hc.val]'(by clear * - hc hbl; omega)).deg = (b[M - 2]'(by clear * - hM4 hbl; omega)).deg := by congr 2
     dsimp only [dpop] at hdpop4; clear * - h1 hbhc5 hdpop4; omega
   rw [← Finset.add_sum_erase _ _ (Finset.mem_univ fhc), ← Finset.add_sum_erase _ _ (Finset.mem_univ fhc),
     ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne_f.symm, Finset.mem_univ fm2⟩),
     ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne_f.symm, Finset.mem_univ fm2⟩)]
   have hrest_eq : ∑ i ∈ (Finset.univ.erase fhc).erase fm2, (c_pre[i.val]'(by clear * - i hpl; omega) - (bn[i.val]'(by clear * - i hbnl; omega)).deg) =
       ∑ i ∈ (Finset.univ.erase fhc).erase fm2, (((c)[i.val]'(by clear * - i hcl; omega)).deg - (b[i.val]'(by clear * - i hbl; omega)).deg) := by
     apply Finset.sum_congr rfl; intro i hi
     have hne1 : i.val ≠ hc.val := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Fin.ext h)
     have hne2 : i.val ≠ M - 2 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
     rw [hcpre_get i.val i.isLt, if_neg hne1, hbn_deg i.val i.isLt, dif_pos (by clear * - i hne2; omega)]
   have hfhc_eq : c_pre[fhc.val]'(by clear * - fhc hpl; omega) - (bn[fhc.val]'(by clear * - fhc hbnl; omega)).deg =
       ((c)[hc.val]'(by clear * - hc hcl; omega)).deg - 7 := by
     have hlt : fhc.val < M - 2 := by dsimp only [fhc]; have : hc.val ≠ M - 2 := fun h => hne_f (Fin.ext h); clear * - hhc_ltM1 this; omega
     rw [hcpre_get fhc.val fhc.isLt, if_pos rfl, hbn_deg fhc.val fhc.isLt, dif_pos hlt]
     dsimp only [fhc]; dsimp only [dpop] at hdpop4; rw [hc0'_deg, hdpop4, hbhc5]; clear * -; omega
   have hfm2_eq : c_pre[fm2.val]'(by clear * - fm2 hpl; omega) - (bn[fm2.val]'(by clear * - fm2 hbnl; omega)).deg =
       ((c)[M - 2]'(by clear * - hM4 hcl; omega)).deg - 3 := by
     rw [hcpre_get fm2.val fm2.isLt, if_neg (fun h => hne_f (Fin.ext h.symm)), hbn_deg fm2.val fm2.isLt, dif_neg (Nat.lt_irrefl (M - 2))]
   have hold_fhc : ((c)[fhc.val]'(by clear * - fhc hcl; omega)).deg - (b[fhc.val]'(by clear * - fhc hbl; omega)).deg =
       ((c)[hc.val]'(by clear * - hc hcl; omega)).deg - 5 := by dsimp only [fhc]; rw [hbhc5]
   rw [hrest_eq, hfhc_eq, hfm2_eq, hold_fhc]
   by_cases hc6 : ((c)[hc.val]'(by clear * - hc hcl; omega)).deg = 6
   · have hcm2_le3 : ((c)[M - 2]'(by clear * - hM4 hcl; omega)).deg ≤ 3 := by
       by_contra hgt; exact hnot64 ⟨hc6, by clear * - hc_m2_le4 hgt; omega⟩
     clear * - hc6 hcm2_le3; omega
   · clear * - hchc_ge6 hc6 hc_m2_le4; omega
 ·                                                              
   apply hfrom_perm (c_sh_items.map _a.deg) (by simp [hcsh_len]) (by simpa using congrArg (Multiset.map _a.deg) hcsh_ms)
                                                                                      
   have hsum_old_eq : ∑ i : Fin M, (((c)[i.val]'(by clear * - i hcl; omega)).deg - (b[i.val]'(by clear * - i hbl; omega)).deg) =
       (((c)[hc.val]'(by clear * - hc hcl; omega)).deg - (b[hc.val]'(by clear * - hc hbl; omega)).deg) +
       ∑ i : Fin (M - 2), (if i.val < hc.val then ((c)[i.val]'(by clear * - i hcl; omega)).deg - (b[i.val]'(by clear * - i hbl; omega)).deg
         else ((c)[i.val + 1]'(by clear * - i hcl; omega)).deg - (b[i.val + 1]'(by clear * - i hbl; omega)).deg) := by
     have hm1_0 : ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg - (b[M - 1]'(by clear * - hM4 hbl; omega)).deg = 0 := by
       rw [hc_last, hb_last]; clear * - hxb3; omega
     let emb : Fin (M - 2) ↪ Fin M := ⟨fun i => if i.val < hc.val then ⟨i.val, by clear * - i; omega⟩ else ⟨i.val + 1, by clear * - i; omega⟩, by
       intro a b hab; by_cases ha : a.val < hc.val <;> by_cases hb : b.val < hc.val
       · simp only [ha, hb, ↓reduceIte, Fin.mk.injEq] at hab; exact Fin.ext hab
       · simp only [ha, hb, ↓reduceIte, Fin.mk.injEq] at hab; clear * - ha hb hab; omega
       · simp only [ha, hb, ↓reduceIte, Fin.mk.injEq] at hab; clear * - ha hb hab; omega
       · simp only [ha, hb, ↓reduceIte, Fin.mk.injEq] at hab; exact Fin.ext (Nat.succ.inj hab)⟩
     let fm1 : Fin M := ⟨M - 1, by clear * - hM4; omega⟩
     have hne_hc : hc ≠ fm1 := fun h => by have := congrArg Fin.val h; dsimp only [fm1] at this; clear * - this hhc_ltM1; omega
     have hemb : ∀ i : Fin (M - 2), emb i = if i.val < hc.val then ⟨i.val, by clear * - i; omega⟩ else ⟨i.val + 1, by clear * - i; omega⟩ := fun _ => rfl
     have hmap_eq : Finset.univ.map emb = (Finset.univ.erase fm1).erase hc := by
       ext x; simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
       constructor
       · rintro ⟨i, rfl⟩; rw [hemb i]
         by_cases hi : i.val < hc.val
         · rw [if_pos hi]; exact ⟨fun h => by have := congrArg Fin.val h; dsimp at this; clear * - this hi; omega,
             fun h => by have := congrArg Fin.val h; simp only [fm1] at this; have hi' := i.isLt; clear * - this hi'; omega⟩
         · rw [if_neg hi]; exact ⟨fun h => by have := congrArg Fin.val h; dsimp at this; clear * - this hi; omega,
             fun h => by have := congrArg Fin.val h; simp only [fm1] at this; have hi' := i.isLt; clear * - this hi'; omega⟩
       · rintro ⟨hxhc, hxm1⟩
         have hxlt : x.val < M - 1 := by have : x.val ≠ M - 1 := fun h => hxm1 (Fin.ext h); clear * - x this; omega
         by_cases hx : x.val < hc.val
         · refine ⟨⟨x.val, by clear * - hx hhc_ltM1; omega⟩, ?_⟩; rw [hemb, if_pos hx]
         · have hxgt : hc.val < x.val := by have : x.val ≠ hc.val := fun h => hxhc (Fin.ext h); clear * - hx this; omega
           refine ⟨⟨x.val - 1, by clear * - hxlt hxgt; omega⟩, ?_⟩
           rw [hemb, if_neg (by dsimp only; clear * - hxgt; omega)]; exact Fin.ext (by dsimp only; clear * - hxgt; omega)
     rw [← Finset.add_sum_erase _ _ (Finset.mem_univ fm1),
       ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne_hc, Finset.mem_univ hc⟩),
       ← hmap_eq, Finset.sum_map]
     simp only [fm1, hm1_0, Nat.zero_add]; congr 1; apply Finset.sum_congr rfl; intro i _
     simp only [hemb i]; by_cases hi : i.val < hc.val <;> simp only [hi, ↓reduceIte]
   have hsum_new_eq : ∑ i : Fin (M - 1), ((c_sh_items.map _a.deg)[i.val]'(by simp [hcsh_len]) - (bn[i.val]'(by clear * - i hbnl; omega)).deg) =
       (c0'.deg - xb) + ∑ i : Fin (M - 2),
         ((if i.val < hc.val then ((c)[i.val]'(by clear * - i hcl; omega)).deg else ((c)[i.val + 1]'(by clear * - i hcl; omega)).deg) -
           (bn[i.val]'(by clear * - i hbnl; omega)).deg) := by
     let fm2 : Fin (M - 1) := ⟨M - 2, by clear * - hM4; omega⟩
     rw [← Finset.add_sum_erase _ _ (Finset.mem_univ fm2)]
     have hfm2 : (c_sh_items.map _a.deg)[M - 2]'(by simp [hcsh_len]; clear * - hM4; omega) - (bn[M - 2]'(by clear * - hM4 hbnl; omega)).deg = c0'.deg - xb := by
       rw [List.getElem_map, hcsh_get (M - 2) (by clear * - hM4; omega), if_neg (by clear * - hhc_ltM1; omega), if_neg (Nat.lt_irrefl _),
         hbn_deg (M - 2) (by clear * - hM4; omega), dif_neg (Nat.lt_irrefl _)]
     rw [show (c_sh_items.map _a.deg)[fm2.val]'(by simp [hcsh_len]) - (bn[fm2.val]'(by clear * - fm2 hbnl; omega)).deg = c0'.deg - xb from hfm2]
     congr 1
     let emb : Fin (M - 2) ↪ Fin (M - 1) := ⟨fun i => ⟨i.val, by clear * - i; omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
     have hmap : Finset.univ.map emb = Finset.univ.erase fm2 := by
       ext x; simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_erase, and_true, emb]
       exact ⟨fun ⟨i, hi⟩ => by subst hi; intro h; have := congrArg Fin.val h; change i.val = M - 2 at this; have hi' := i.isLt; clear * - this hi'; omega,
         fun hne => ⟨⟨x.val, by have : x.val ≠ M - 2 := fun h => hne (Fin.ext h); clear * - x this; omega⟩, rfl⟩⟩
     rw [← hmap, Finset.sum_map]; apply Finset.sum_congr rfl; intro i _
     change (c_sh_items.map _a.deg)[i.val]'(by simp [hcsh_len]; clear * - i; omega) - (bn[i.val]'(by clear * - i hbnl; omega)).deg = _
     rw [List.getElem_map, hcsh_get i.val (by clear * - i; omega)]
     by_cases hi : i.val < hc.val
     · rw [if_pos hi, if_pos hi]
     · rw [if_neg hi, if_neg hi, if_pos i.isLt]
   rw [hsum_old_eq, hsum_new_eq]
                                                                  
   have hpt_le : ∀ i : Fin (M - 2),
       ((if i.val < hc.val then ((c)[i.val]'(by clear * - i hcl; omega)).deg else ((c)[i.val + 1]'(by clear * - i hcl; omega)).deg) -
         (bn[i.val]'(by clear * - i hbnl; omega)).deg) ≤
       (if i.val < hc.val then ((c)[i.val]'(by clear * - i hcl; omega)).deg - (b[i.val]'(by clear * - i hbl; omega)).deg
         else ((c)[i.val + 1]'(by clear * - i hcl; omega)).deg - (b[i.val + 1]'(by clear * - i hbl; omega)).deg) := fun i => by
     rw [hbn_deg i.val (by clear * - i; omega), dif_pos i.isLt]
     by_cases hi : i.val < hc.val
     · rw [if_pos hi, if_pos hi]
     · rw [if_neg hi, if_neg hi]
       have hge := _e hbpw (i := i.val) (j := i.val + 1) (by omega) (by clear * - i hbl; omega)
       clear * - hge; omega
   by_cases hmain_drop : (c0'.deg - xb) + 1 ≤ ((c)[hc.val]'(by clear * - hc hcl; omega)).deg - (b[hc.val]'(by clear * - hc hbl; omega)).deg
   · have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpt_le i); clear * - hmain_drop hs; omega
   ·                                                                                          
     have hxb_eq3 : xb = 3 := by
       have hbr := (hb_rng _ (List.getElem_mem (l := b) (n := hc.val) (by clear * - hc hbl; omega))).2
       dsimp only [dpop] at hdpop_rng hD_ge hc0'_deg; rw [hc0'_deg] at hmain_drop; clear * - hmain_drop hbr hdpop_rng hbhc_lt hxb3; omega
     have hdpop4 : dpop = 4 := by
       have hbr := (hb_rng _ (List.getElem_mem (l := b) (n := hc.val) (by clear * - hc hbl; omega))).2
       rw [hc0'_deg] at hmain_drop; clear * - hmain_drop hbr hdpop_rng hD_ge hxb_eq3; omega
     have hbhc5 : (b[hc.val]'(by clear * - hc hbl; omega)).deg = 5 := by
       have hbr := (hb_rng _ (List.getElem_mem (l := b) (n := hc.val) (by clear * - hc hbl; omega))).2
       rw [hc0'_deg] at hmain_drop; clear * - hmain_drop hbr hdpop4 hD_ge hxb_eq3; omega
                                                                                                     
     have hex4 : ∃ j : Fin M, (b[j.val]'(by clear * - j hbl; omega)).deg = 4 :=
       ⟨⟨M - 2, by clear * - hM4; omega⟩, hdpop4⟩
     have hex54 : ∃ j, ∃ hj : j < M, (b[j]'(by clear * - hj hbl; omega)).deg = 4 ∧ 5 ≤ ((c)[j]'(by clear * - hj hcl; omega)).deg := by
       by_contra hno; push Not at hno
       exact hspec ⟨hxb_eq3, hdpop4, hbhc5, fun j hj hb4 => by have h := hno j hj hb4; clear * - h; omega⟩
     rcases hex54 with ⟨j1, hj1, hbj1_4, hcj1_5⟩
     let S4 := Finset.univ.filter (fun p : Fin M => (b[p.val]'(by clear * - p hbl; omega)).deg = 4)
     have hS4ne : S4.Nonempty := ⟨⟨j1, hj1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbj1_4⟩⟩
     let k0 := S4.min' hS4ne
     have hk0_in : k0 ∈ S4 := Finset.min'_mem S4 hS4ne
     have hbk0_4 : (b[k0.val]'(by clear * - k0 hbl; omega)).deg = 4 := (Finset.mem_filter.mp hk0_in).2
     have hk0_le_j1 : k0.val ≤ j1 := Finset.min'_le S4 ⟨j1, hj1⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbj1_4⟩)
     have hck0_5 : 5 ≤ ((c)[k0.val]'(by clear * - k0 hcl; omega)).deg := by
       by_cases he : k0.val = j1; · simpa [he] using hcj1_5
       · have := _e hcpw (i := k0.val) (j := j1) (by clear * - hk0_le_j1 he; omega) (by clear * - hj1 hcl; omega)
         clear * - this hcj1_5; omega
     have hhc_lt_k0 : hc.val < k0.val := by
       by_contra hge
       have hle : (b[hc.val]'(by clear * - hc hbl; omega)).deg ≤ (b[k0.val]'(by clear * - k0 hbl; omega)).deg := by
         exact _m hbpw (by clear * - hge ; omega) _ _
       clear * - hle hbhc5 hbk0_4; omega
     have hk0_lt_m1 : k0.val < M - 1 := by
       by_contra hge; have hm1 : k0.val = M - 1 := by clear * - k0 hge; omega
       have h1 : (b[k0.val]'(by clear * - k0 hbl; omega)).deg = xb := by simpa [hm1] using hb_last
       clear * - hbk0_4 h1 hxb_eq3; omega
     have hbk0m1_5 : (b[k0.val - 1]'(by clear * - k0 hbl; omega)).deg = 5 := by
       have hhi := (hb_rng _ (List.getElem_mem (l := b) (n := k0.val - 1) (by clear * - k0 hbl; omega))).2
       have hlo := _e hbpw (i := k0.val - 1) (j := k0.val) (by clear * - hhc_lt_k0; omega) (by clear * - k0 hbl; omega)
       have hne4 : (b[k0.val - 1]'(by clear * - k0 hbl; omega)).deg ≠ 4 := fun h => by
         have hle := Finset.min'_le S4 ⟨k0.val - 1, by clear * - k0; omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
         have hv : k0.val ≤ k0.val - 1 := hle; clear * - hv hhc_lt_k0; omega
       clear * - hhi hlo hne4 hbk0_4 hxb_eq3; omega
     let i0 : Fin (M - 2) := ⟨k0.val - 1, by clear * - hhc_lt_k0 hk0_lt_m1; omega⟩
     have hi0_drop : ((if i0.val < hc.val then ((c)[i0.val]'(by clear * - i0 hcl; omega)).deg else ((c)[i0.val + 1]'(by clear * - i0 hcl; omega)).deg) -
         (bn[i0.val]'(by clear * - i0 hbnl; omega)).deg) + 1 ≤
         (if i0.val < hc.val then ((c)[i0.val]'(by clear * - i0 hcl; omega)).deg - (b[i0.val]'(by clear * - i0 hbl; omega)).deg
           else ((c)[i0.val + 1]'(by clear * - i0 hcl; omega)).deg - (b[i0.val + 1]'(by clear * - i0 hbl; omega)).deg) := by
       have hnotlt : ¬ i0.val < hc.val := by dsimp only [i0]; clear * - hhc_lt_k0; omega
       rw [if_neg hnotlt, if_neg hnotlt, hbn_deg i0.val (by clear * - i0; omega), dif_pos i0.isLt]
       dsimp only [i0]
       have hidx : k0.val - 1 + 1 = k0.val := by clear * - hhc_lt_k0; omega
       simp only [hidx, hbk0m1_5, hbk0_4]; clear * - hck0_5; omega
     have hterm_le : c0'.deg - xb ≤ ((c)[hc.val]'(by clear * - hc hcl; omega)).deg - (b[hc.val]'(by clear * - hc hbl; omega)).deg := by
       dsimp only [dpop] at hdpop4 hD_ge; rw [hc0'_deg, hdpop4, hbhc5, hxb_eq3]; clear * - hD_ge hdpop4 hxb_eq3; omega
     have hs_lt : (∑ i : Fin (M - 2), ((if i.val < hc.val then ((c)[i.val]'(by clear * - i hcl; omega)).deg else ((c)[i.val + 1]'(by clear * - i hcl; omega)).deg) -
           (bn[i.val]'(by clear * - i hbnl; omega)).deg)) + 1 ≤
         ∑ i : Fin (M - 2), (if i.val < hc.val then ((c)[i.val]'(by clear * - i hcl; omega)).deg - (b[i.val]'(by clear * - i hbl; omega)).deg
           else ((c)[i.val + 1]'(by clear * - i hcl; omega)).deg - (b[i.val + 1]'(by clear * - i hbl; omega)).deg) := by
       rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0), ← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
       have hrest := Finset.sum_le_sum (s := Finset.univ.erase i0) (fun i _ => hpt_le i)
       clear * - hi0_drop hrest; omega
     clear * - hterm_le hs_lt; omega

private lemma _ar :
   ∀ (k_steps : ℕ) {M sr b₁ c₁ xb Dm : ℕ} (b c : List _a)
     (_ : M ≤ k_steps) (_ : 3 ≤ M) (_ : 1 ≤ b₁) (_ : 1 ≤ c₁) (_ : 3 ≤ xb) (_ : 1 ≤ Dm)
     (_ : b.length = M) (_ : c.length = M),
     List.Pairwise _g b → List.Pairwise _g c →
     (∀ it ∈ b, it.valid true) → (∀ it ∈ c, it.valid false) →
     (∀ it ∈ b, xb ≤ it.deg ∧ it.deg ≤ xb + 2) →
     (5 ≤ (b[0]'(by omega)).deg) →
     (3 ≤ ((c)[0]'(by omega)).deg) →
     (∀ it ∈ b, ∀ op ∈ it.ops, _q op = 1) →
     (∀ it ∈ c, ∀ op ∈ it.ops, 1 ≤ _q op ∧ _q op ≤ Dm) →
     (∀ z ∈ c, z.deg = 2 → z.ops = []) →
     (∀ it ∈ c, it.ops ≠ [] → ((c)[0]'(by omega)).deg ≤ it.deg + xb) →
     (3 ≤ Dm → ∃ w ∈ b, 3 ≤ w.deg ∧ Dm - 2 ≤ w.dF) →
     (3 ≤ Dm → ∃ y ∈ c, Dm ≤ _G y) →
     (b.map _a.deg).sum = (2 * M + 1) + sr + c₁ →
     (b.map _a.deg).sum + b₁ = (c.map _a.deg).sum + c₁ →
     sr + 3 ≤ M + c₁ → sr + 3 ≤ M + b₁ →
     3 + sr + _b b ≤ M + b₁ →
     sr - _j b c ≤ (c.filter (fun z => decide (z.deg = 2))).length →
     ∃ (bf cf : List _a) (srf Dmf : ℕ) (_ : 3 ≤ bf.length) (_ : cf.length = bf.length),
       bf.length ≤ M ∧ 1 ≤ Dmf ∧
       List.Pairwise _g bf ∧ List.Pairwise _g cf ∧
       (∀ it ∈ bf, it.valid true) ∧ (∀ it ∈ cf, it.valid false) ∧
       (∀ it ∈ bf, xb ≤ it.deg ∧ it.deg ≤ xb + 2) ∧
       (5 ≤ (bf[0]'(by omega)).deg) ∧
       (3 ≤ (cf[0]'(by omega)).deg) ∧
       (∀ it ∈ bf, ∀ op ∈ it.ops, _q op = 1) ∧
       (∀ it ∈ cf, ∀ op ∈ it.ops, 1 ≤ _q op ∧ _q op ≤ Dmf) ∧
       (∀ z ∈ cf, z.deg = 2 → z.ops = []) ∧
       (∀ it ∈ cf, it.ops ≠ [] → (cf[0]'(by omega)).deg ≤ it.deg + xb) ∧
       (3 ≤ Dmf → ∃ w ∈ bf, 3 ≤ w.deg ∧ Dmf - 2 ≤ w.dF) ∧
       (3 ≤ Dmf → ∃ y ∈ cf, Dmf ≤ _G y) ∧
       (bf.map _a.deg).sum = (2 * bf.length + 1) + srf + c₁ ∧
       (bf.map _a.deg).sum + b₁ = (cf.map _a.deg).sum + c₁ ∧
       _n bf + _c bf + _c cf = _n b + _c b + _c c ∧
       _o cf + _d bf + _d cf = _o c + _d b + _d c ∧
       srf + _i bf + _i cf = sr + _i b + _i c ∧
       (2 * bf.length + 1) + _b bf + _b cf = (2 * M + 1) + _b b + _b c ∧
       srf + 3 ≤ bf.length + c₁ ∧ srf + 3 ≤ bf.length + b₁ ∧
       3 + srf + _b bf ≤ bf.length + b₁ ∧
       (srf ≤ _j bf cf ∨ bf.length = 3) := by
 intro k_steps; induction k_steps with
 | zero => intro M _ _ _ _ _ _ _ hMk hM3; exfalso; clear * - hMk hM3; omega
 | succ k ih =>
   intro M sr b₁ c₁ xb Dm b c hMk hM3 hb1 hc1 hxb3 hDm1 hbl hcl hblex hclex hb_all hc_all
     hb_rng hb0 hc0 hb_op1 hc_ops hc_2cl hc_gap hDm_b hDm_O hs1 hs2 hsrc hsrb hub_b hk2
   by_cases hstop : sr ≤ _j b c ∨ M = 3
   · exact ⟨b, c, sr, Dm, by clear * - hM3 hbl; omega, by clear * - hbl hcl; omega, by clear * - hbl; omega, hDm1,
       hblex, hclex, hb_all, hc_all, hb_rng, hb0, hc0, hb_op1, hc_ops, hc_2cl, hc_gap, hDm_b, hDm_O,
       by rw [hbl]; exact hs1, hs2, rfl, rfl, rfl, by rw [hbl],
       by rw [hbl]; exact hsrc, by rw [hbl]; exact hsrb, by rw [hbl]; exact hub_b, by rw [hbl]; exact hstop⟩
   · have hM4 : 4 ≤ M := by clear * - hM3 hstop; omega
     have hover : _j b c < sr := by clear * - hstop; omega
     have hbpw := hblex.imp (fun {a x} h => (by clear * - h; dsimp only [_g] at h; omega : a.deg ≥ x.deg))
     have hcpw := hclex.imp (fun {a x} h => (by clear * - h; dsimp only [_g] at h; omega : a.deg ≥ x.deg))
     have hc2 : ∀ it ∈ c, 2 ≤ it.deg := fun it hit => (hc_all it hit).1
     have hc_last : ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg = 2 ∧
         ((c)[M - 1]'(by clear * - hM4 hcl; omega)).ops = [] := by
       have hpos : 0 < (c.filter (fun z => decide (z.deg = 2))).length := by clear * - hk2 hover; omega
       rcases List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos hpos) with ⟨z, hz⟩
       rcases List.getElem_of_mem (List.mem_filter.mp hz).1 with ⟨i, hi, rfl⟩
       have hz2 : ((c)[i]'hi).deg = 2 := by simpa using (List.mem_filter.mp hz).2
       have hm2 : ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg = 2 := by
         have hlo := hc2 _ (List.getElem_mem (l := c) (n := M - 1) (by clear * - hM4 hcl; omega))
         have hle : ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg ≤ ((c)[i]'hi).deg := by
           exact _m hcpw (by clear * - hi hcl; omega) _ _
         clear * - hlo hle hz2; omega
       exact ⟨hm2, hc_2cl _ (List.getElem_mem _) hm2⟩
     have hex_lt : ∃ p : Fin M, (b[p.val]'(by clear * - p hbl; omega)).deg < ((c)[p.val]'(by clear * - p hcl; omega)).deg := by
       by_contra hno; push Not at hno
       have hle := _aE b c (by clear * - hM4; omega) hbl hcl hc2
         (by clear * - hb0; omega) hc0 hb1 hs1 hs2 (fun i hi => hno ⟨i, hi⟩)
       clear * - hle hover; omega
     let S_lt := Finset.univ.filter (fun p : Fin M => (b[p.val]'(by clear * - p hbl; omega)).deg < ((c)[p.val]'(by clear * - p hcl; omega)).deg)
     have hSne : S_lt.Nonempty := by rcases hex_lt with ⟨p, hp⟩; exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩⟩
     rcases Finset.exists_max_image S_lt (fun p : Fin M => ((c)[p.val]'(by clear * - p hcl; omega)).deg) hSne with ⟨p0, hp0_in, hp0_max⟩
     have hp0_lt : (b[p0.val]'(by clear * - p0 hbl; omega)).deg < ((c)[p0.val]'(by clear * - p0 hcl; omega)).deg := (Finset.mem_filter.mp hp0_in).2
     rcases _a7 c hcl ⟨p0, rfl⟩ with ⟨hc, hhc_deg, hhc_last⟩
     have hp0_le_hc : p0.val ≤ hc.val := hhc_last p0.val p0.isLt rfl
     have hbhc_lt : (b[hc.val]'(by clear * - hc hbl; omega)).deg < ((c)[hc.val]'(by clear * - hc hcl; omega)).deg := by
       have h1 : (b[hc.val]'(by clear * - hc hbl; omega)).deg ≤ (b[p0.val]'(by clear * - p0 hbl; omega)).deg := by
         exact _m hbpw (by clear * - hp0_le_hc ; omega) _ _
       rw [hhc_deg]; clear * - h1 hp0_lt; omega
     have hjc_ne : M - 1 ≠ hc.val := fun h => by
       have h1 : ((c)[hc.val]'(by clear * - hc hcl; omega)).deg = 2 := by simpa [← h] using hc_last.1
       have h2 := (hb_rng _ (List.getElem_mem (l := b) (n := hc.val) (by clear * - hc hbl; omega))).1
       clear * - h1 h2 hbhc_lt hxb3; omega
                                                   
     have hrun_jb : ∀ (jb : ℕ) (hjbM : jb < M) (hjb_pos : 1 < jb)
         (hjb_lt_hc : (b[jb]'(by clear * - hjbM hbl; omega)).deg < ((c)[hc.val]'(by clear * - hc hcl; omega)).deg)
         (hjb_surv : (b[jb]'(by clear * - hjbM hbl; omega)).ops = [] ∨
           ∃ kb : Fin M, kb.val ≠ jb ∧ (b[jb]'(by clear * - hjbM hbl; omega)).dF ≤ (b[kb.val]'(by clear * - kb hbl; omega)).dF)
         (hdrop_cb : ∀ (bn cn : List _a) (hbnl : bn.length = M - 1) (hcnl : cn.length = M - 1)
             (hbnlex : List.Pairwise _g bn) (hcnlex : List.Pairwise _g cn)
             (hbn_all : ∀ it ∈ bn, it.valid true) (hcn_all : ∀ it ∈ cn, it.valid false)
             (hbn0 : 3 ≤ (bn[0]'(by clear * - hM4 hbnl; omega)).deg) (hcn0 : 3 ≤ (cn[0]'(by clear * - hM4 hcnl; omega)).deg)
             (hbn_ms : ((b[jb]'(by clear * - hjbM hbl; omega)) ::ₘ (bn : Multiset _a)) = (b : Multiset _a))
             (hcn_ms : (((c)[M - 1]'(by clear * - hM4 hcl; omega)) ::ₘ ((c)[hc.val]'(by clear * - hc hcl; omega)) ::ₘ (cn : Multiset _a)) =
               (⟨((c)[hc.val]'(by clear * - hc hcl; omega)).deg - ((b[jb]'(by clear * - hjbM hbl; omega)).deg - 2),
                 S5Op.pairC (b[jb]'(by clear * - hjbM hbl; omega)).deg 2 (b[jb]'(by clear * - hjbM hbl; omega)).ops [] ::
                   ((c)[hc.val]'(by clear * - hc hcl; omega)).ops⟩ ::ₘ (c : Multiset _a)))
             (hs1n : (bn.map _a.deg).sum = (2 * (M - 1) + 1) + (sr - ((b[jb]'(by clear * - hjbM hbl; omega)).deg - 2)) + c₁)
             (hs2n : (bn.map _a.deg).sum + b₁ = (cn.map _a.deg).sum + c₁),
             (sr - ((b[jb]'(by clear * - hjbM hbl; omega)).deg - 2)) - _j bn cn + 1 ≤ sr - _j b c),
         ∃ (bf cf : List _a) (srf Dmf : ℕ) (_ : 3 ≤ bf.length) (_ : cf.length = bf.length),
           bf.length ≤ M ∧ 1 ≤ Dmf ∧
           List.Pairwise _g bf ∧ List.Pairwise _g cf ∧
           (∀ it ∈ bf, it.valid true) ∧ (∀ it ∈ cf, it.valid false) ∧
           (∀ it ∈ bf, xb ≤ it.deg ∧ it.deg ≤ xb + 2) ∧
           (5 ≤ (bf[0]'(by omega)).deg) ∧ (3 ≤ (cf[0]'(by omega)).deg) ∧
           (∀ it ∈ bf, ∀ op ∈ it.ops, _q op = 1) ∧
           (∀ it ∈ cf, ∀ op ∈ it.ops, 1 ≤ _q op ∧ _q op ≤ Dmf) ∧
           (∀ z ∈ cf, z.deg = 2 → z.ops = []) ∧
           (∀ it ∈ cf, it.ops ≠ [] → (cf[0]'(by omega)).deg ≤ it.deg + xb) ∧
           (3 ≤ Dmf → ∃ w ∈ bf, 3 ≤ w.deg ∧ Dmf - 2 ≤ w.dF) ∧
           (3 ≤ Dmf → ∃ y ∈ cf, Dmf ≤ _G y) ∧
           (bf.map _a.deg).sum = (2 * bf.length + 1) + srf + c₁ ∧
           (bf.map _a.deg).sum + b₁ = (cf.map _a.deg).sum + c₁ ∧
           _n bf + _c bf + _c cf = _n b + _c b + _c c ∧
           _o cf + _d bf + _d cf = _o c + _d b + _d c ∧
           srf + _i bf + _i cf = sr + _i b + _i c ∧
           (2 * bf.length + 1) + _b bf + _b cf = (2 * M + 1) + _b b + _b c ∧
           srf + 3 ≤ bf.length + c₁ ∧ srf + 3 ≤ bf.length + b₁ ∧
           3 + srf + _b bf ≤ bf.length + b₁ ∧
           (srf ≤ _j bf cf ∨ bf.length = 3) := by
       intro jb hjbM hjb_pos hjb_lt_hc hjb_surv hdrop_cb
       have hjb_ge : xb ≤ (b[jb]'(by clear * - hjbM hbl; omega)).deg := (hb_rng _ (List.getElem_mem _)).1
       have hjb_le : (b[jb]'(by clear * - hjbM hbl; omega)).deg ≤ xb + 2 := (hb_rng _ (List.getElem_mem _)).2
       have hsr_ge : (b[jb]'(by clear * - hjbM hbl; omega)).deg - 2 ≤ sr := by
         have h1 := _p b c (by clear * - hM4; omega) hbl hcl (by clear * - hb0; omega) hc0
         have hzip : _j b c + 1 = ∑ i : Fin M, min ((b[i.val]'(by clear * - i hbl; omega)).deg - 2) (((c)[i.val]'(by clear * - i hcl; omega)).deg - 2) := by
           rw [h1, ← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hbl, hcl]); intro i hi _; simp
         have hterm0 : min ((b[0]'(by clear * - hM4 hbl; omega)).deg - 2) (((c)[0]'(by clear * - hM4 hcl; omega)).deg - 2) ≤ _j b c + 1 := by
           rw [hzip]; exact Finset.single_le_sum (f := fun i : Fin M => min ((b[i.val]'(by clear * - i hbl; omega)).deg - 2) (((c)[i.val]'(by clear * - i hcl; omega)).deg - 2)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨0, by clear * - hM4; omega⟩)
         have hle0 : ((c)[hc.val]'(by clear * - hc hcl; omega)).deg ≤ ((c)[0]'(by clear * - hM4 hcl; omega)).deg := by
           exact _Y hcpw _ _
         have hle_b0 : (b[jb]'(by clear * - hjbM hbl; omega)).deg ≤ (b[0]'(by clear * - hM4 hbl; omega)).deg :=
           _e hbpw (i := 0) (j := jb) (by clear * - hjb_pos; omega) (by clear * - hjbM hbl; omega)
         clear * - hterm0 hle0 hle_b0 hjb_lt_hc hover; omega
       let bj := b[jb]'(by clear * - hjbM hbl; omega)
       let op := S5Op.pairC bj.deg 2 bj.ops []
       let c0' : _a := ⟨((c)[hc.val]'(by clear * - hc hcl; omega)).deg - (bj.deg - 2), op :: ((c)[hc.val]'(by clear * - hc hcl; omega)).ops⟩
       rcases _a3 (jb := jb) (hc := hc.val) (jc := M - 1) b c hM4 hbl hcl hb_all hc_all
           hjbM hc.isLt (by clear * - hM4; omega) hjc_ne
           ⟨0, by clear * - hM4; omega, by clear * - hjb_pos; omega, by clear * - hb0; omega⟩
           (Or.inl (by rw [hc_last.1]; clear * - hjb_lt_hc hjb_ge hxb3; omega))
           (by rw [hc_last.1]; clear * - hjb_ge hxb3; omega)
           (by rw [hc_last.1]; clear * - hjb_lt_hc hjb_ge hxb3; omega) hsr_ge hs1 hs2 hsrc hsrb with
         ⟨bn, cn, hbnl, hcnl, hbnlex, hbn_all, hbn0_3, hcnlex, hcn_all, hcn0_3, hc0'_in,
          hbn_ms, hcn_ms, hs1n, hs2n, hwm, hcm, hds, hdf, hsrcn, hsrbn⟩
       have hcn_ms' : (((c)[M - 1]'(by clear * - hM4 hcl; omega)) ::ₘ ((c)[hc.val]'(by clear * - hc hcl; omega)) ::ₘ (cn : Multiset _a)) =
           (c0' ::ₘ (c : Multiset _a)) := by simpa [c0', op, bj, hc_last.1, hc_last.2] using hcn_ms
       have hc0'_in' : c0' ∈ cn := by simpa [c0', op, bj, hc_last.1, hc_last.2] using hc0'_in
       change (bj ::ₘ (bn : Multiset _a)) = (b : Multiset _a) at hbn_ms
       have hbn_sub : ∀ it ∈ bn, it ∈ b := fun it hit => by
         have hm : it ∈ (bj ::ₘ (bn : Multiset _a)) := by simp [hit]
         rw [hbn_ms] at hm; exact Multiset.mem_coe.mp hm
       have hcn_mem : ∀ it ∈ cn, it = c0' ∨ it ∈ c := fun it hit => by
         have hm : it ∈ (((c)[M - 1]'(by clear * - hM4 hcl; omega)) ::ₘ ((c)[hc.val]'(by clear * - hc hcl; omega)) ::ₘ (cn : Multiset _a)) := by simp [hit]
         rw [hcn_ms'] at hm; rcases Multiset.mem_cons.mp hm with rfl | hin; exact Or.inl rfl; exact Or.inr (Multiset.mem_coe.mp hin)
                                            
       have hbn0_eq : (bn[0]'(by clear * - hM4 hbnl; omega)).deg = (b[0]'(by clear * - hM4 hbl; omega)).deg := by
         have h0_mem : b[0]'(by clear * - hM4 hbl; omega) ∈ bn := by
           have hcnt := congrArg (fun m : Multiset _a => m.count (b[0]'(by clear * - hM4 hbl; omega))) hbn_ms
           by_cases he : b[0]'(by clear * - hM4 hbl; omega) = bj
           · have h2 : 2 ≤ b.count bj := by
               have haux : ∀ L : List _a, L.count bj = (L.map (fun x => if x = bj then 1 else 0)).sum := by
                 intro L; induction L with | nil => simp | cons a r ihr =>
                   simp only [List.count_cons, List.map_cons, List.sum_cons, beq_iff_eq]
                   by_cases h : a = bj <;> simp [h] <;> omega
               have hsum_c : b.count bj = (Finset.univ.filter (fun p : Fin M => b[p.val]'(by clear * - p hbl; omega) = bj)).card := by
                 rw [Finset.card_filter, haux b, ← List.sum_ofFn]
                 congr 1; apply List.ext_getElem (by simp [hbl]); intro i hi _; simp
               rw [hsum_c]
               have hsub : ({⟨0, by clear * - hM4; omega⟩, ⟨jb, hjbM⟩} : Finset (Fin M)) ⊆
                   Finset.univ.filter (fun p : Fin M => b[p.val]'(by clear * - p hbl; omega) = bj) := by
                 intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
                 refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                 rcases hp with rfl | rfl; { exact he }; { rfl }
               have hcard := Finset.card_le_card hsub
               rw [Finset.card_pair (by intro h; have := congrArg Fin.val h; simp at this; clear * - this hjb_pos; omega)] at hcard; exact hcard
             simp only [he, Multiset.count_cons_self, Multiset.coe_count] at hcnt
             exact List.count_pos_iff.mp (by rw [he]; clear * - hcnt h2; omega)
           · simp only [Multiset.count_cons_of_ne he, Multiset.coe_count] at hcnt
             have hpos : 0 < b.count (b[0]'(by clear * - hM4 hbl; omega)) := List.count_pos_iff.mpr (List.getElem_mem _)
             exact List.count_pos_iff.mp (by clear * - hcnt hpos; omega)
         have h0_ge : (b[0]'(by clear * - hM4 hbl; omega)).deg ≤ (bn[0]'(by clear * - hM4 hbnl; omega)).deg := by
           rcases List.getElem_of_mem h0_mem with ⟨i, hi, heq⟩
           have hle : (bn[i]'hi).deg ≤ (bn[0]'(by clear * - hM4 hbnl; omega)).deg := by
             cases i with | zero => exact le_rfl | succ m =>
               exact _e (hbnlex.imp (fun {x y} h => (by clear * - h; dsimp only [_g] at h; omega : x.deg ≥ y.deg))) (i := 0) (j := m + 1) (Nat.zero_lt_succ m) hi
           rw [heq] at hle; exact hle
         have h0_le : (bn[0]'(by clear * - hM4 hbnl; omega)).deg ≤ (b[0]'(by clear * - hM4 hbl; omega)).deg := by
           rcases List.getElem_of_mem (hbn_sub _ (List.getElem_mem (l := bn) (n := 0) (by clear * - hM4 hbnl; omega))) with ⟨i, hi, heq⟩
           rw [← heq]; cases i with | zero => exact le_rfl | succ m =>
             exact _e hbpw (i := 0) (j := m + 1) (Nat.zero_lt_succ m) hi
         clear * - h0_ge h0_le; omega
       have hbn_rep : ∃ w ∈ bn, 3 ≤ w.deg ∧ bj.dF ≤ w.dF := by
         rcases hjb_surv with hnil | ⟨kb, hne_kb, hle_kb⟩
         · exact ⟨bn[0]'(by clear * - hM4 hbnl; omega), List.getElem_mem _, hbn0_3, by simp [bj, _a.dF, _t, hnil]⟩
         · have hkb_in : b[kb.val]'(by clear * - kb hbl; omega) ∈ bn := by
             have hcnt := congrArg (fun m : Multiset _a => m.count (b[kb.val]'(by clear * - kb hbl; omega))) hbn_ms
             by_cases he : b[kb.val]'(by clear * - kb hbl; omega) = bj
             · have h2 : 2 ≤ b.count bj := by
                 have haux : ∀ L : List _a, L.count bj = (L.map (fun x => if x = bj then 1 else 0)).sum := by
                   intro L; induction L with | nil => simp | cons a r ihr =>
                     simp only [List.count_cons, List.map_cons, List.sum_cons, beq_iff_eq]
                     by_cases h : a = bj <;> simp [h] <;> omega
                 have hsum_c : b.count bj = (Finset.univ.filter (fun p : Fin M => b[p.val]'(by clear * - p hbl; omega) = bj)).card := by
                   rw [Finset.card_filter, haux b, ← List.sum_ofFn]
                   congr 1; apply List.ext_getElem (by simp [hbl]); intro i hi _; simp
                 rw [hsum_c]
                 have hsub : ({kb, ⟨jb, hjbM⟩} : Finset (Fin M)) ⊆ Finset.univ.filter (fun p : Fin M => b[p.val]'(by clear * - p hbl; omega) = bj) := by
                   intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
                   refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩; rcases hp with rfl | rfl; exact he; rfl
                 have hcard := Finset.card_le_card hsub
                 rw [Finset.card_pair (by intro h; exact hne_kb (congrArg Fin.val h))] at hcard; exact hcard
               simp only [he, Multiset.count_cons_self, Multiset.coe_count] at hcnt
               exact List.count_pos_iff.mp (by rw [he]; clear * - hcnt h2; omega)
             · simp only [Multiset.count_cons_of_ne he, Multiset.coe_count] at hcnt
               have hpos : 0 < b.count (b[kb.val]'(by clear * - kb hbl; omega)) := List.count_pos_iff.mpr (List.getElem_mem _)
               exact List.count_pos_iff.mp (by clear * - hcnt hpos; omega)
           exact ⟨b[kb.val]'(by clear * - kb hbl; omega), hkb_in, by have := (hb_rng (b[kb.val]'(by clear * - kb hbl; omega)) (List.getElem_mem _)).1; clear * - this hxb3; omega, hle_kb⟩
       rcases _ay b c bn cn hM4 hbl hcl hbnl hcnl hblex hclex hbnlex hcnlex
           hjbM hc.isLt (by clear * - hM4; omega) (by clear * - hjb_ge hxb3; omega) hsr_ge hDm1
           hb_op1 hc_ops (fun op hop => by simp [hc_last.2] at hop)
           (fun z hz hz2 => by exfalso; have := (hb_rng z hz).1; clear * - this hz2 hxb3; omega)
           hbn_rep hub_b hDm_O hbn_ms hcn_ms hc0'_in with
         ⟨_, _, hop_df, hc0'_O, _, hbn_op1, hcn_ops, _, hub_bn, _, hcn0_le, hDm1_O⟩
       let Dm1 := max Dm (2 + bj.u1 + ((c)[M - 1]'(by clear * - hM4 hcl; omega)).u1)
       have hcj_u1 : ((c)[M - 1]'(by clear * - hM4 hcl; omega)).u1 = 0 := by simp [_a.u1, _al, hc_last.2]
       have hbj_df_u1 : bj.dF = bj.u1 := by
         have h1 := _B bj (fun op hop => by rw [hb_op1 _ (List.getElem_mem _) op hop])
         have h2 := _F bj (hb_op1 _ (List.getElem_mem _)); clear * - h1 h2; omega
       have hDm1_b : 3 ≤ Dm1 → ∃ w ∈ bn, 3 ≤ w.deg ∧ Dm1 - 2 ≤ w.dF := fun h3 => by
         dsimp only [Dm1] at h3 ⊢
         by_cases hle : Dm ≤ 2 + bj.u1 + ((c)[M - 1]'(by clear * - hM4 hcl; omega)).u1
         · rcases hbn_rep with ⟨w, hwin, hw3, hwdf⟩
           exact ⟨w, hwin, hw3, by rw [max_eq_right hle, hcj_u1]; clear * - hwdf hbj_df_u1; omega⟩
         · have hmax : max Dm (2 + bj.u1 + ((c)[M - 1]'(by clear * - hM4 hcl; omega)).u1) = Dm := max_eq_left (by clear * - hle; omega)
           rw [hmax] at h3 ⊢
           rcases hDm_b h3 with ⟨w, hwin, hw3, hwdf⟩
           by_cases hwbj : w = bj
           · rcases hbn_rep with ⟨w', hw'in, hw'3, hw'df⟩
             exact ⟨w', hw'in, hw'3, by rw [hwbj] at hwdf; clear * - hwdf hw'df; omega⟩
           · have hw_bn : w ∈ bn := by
               have hcnt := congrArg (fun m : Multiset _a => m.count w) hbn_ms
               simp only [Multiset.count_cons_of_ne hwbj, Multiset.coe_count] at hcnt
               have hpos : 0 < b.count w := List.count_pos_iff.mpr hwin
               exact List.count_pos_iff.mp (by clear * - hcnt hpos; omega)
             exact ⟨w, hw_bn, hw3, hwdf⟩
       have hc0'_ge3 : 3 ≤ c0'.deg := by dsimp only [c0', bj]; clear * - hjb_lt_hc hjb_ge hxb3; omega
       have hcn_gap : ∀ it ∈ cn, it.ops ≠ [] → (cn[0]'(by clear * - hM4 hcnl; omega)).deg ≤ it.deg + xb := fun it hit hne => by
         rcases hcn_mem it hit with rfl | hin
         ·                                                                                                                                         
           by_cases hc0_hi : xb + 3 ≤ ((c)[0]'(by clear * - hM4 hcl; omega)).deg
           · have hhc_eq_c0 : ((c)[hc.val]'(by clear * - hc hcl; omega)).deg = ((c)[0]'(by clear * - hM4 hcl; omega)).deg := by
               have h0_lt : (b[0]'(by clear * - hM4 hbl; omega)).deg < ((c)[0]'(by clear * - hM4 hcl; omega)).deg := by
                 have := (hb_rng _ (List.getElem_mem (l := b) (n := 0) (by clear * - hM4 hbl; omega))).2; clear * - this hc0_hi; omega
               have hge := hp0_max ⟨0, by clear * - hM4; omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0_lt⟩)
               dsimp only at hge
               have hle : ((c)[hc.val]'(by clear * - hc hcl; omega)).deg ≤ ((c)[0]'(by clear * - hM4 hcl; omega)).deg := by
                 exact _Y hcpw _ _
               clear * - hge hle hhc_deg; omega
             dsimp only [c0', bj]; clear * - hcn0_le hhc_eq_c0 hjb_le; omega
           · clear * - hcn0_le hc0_hi hc0'_ge3; omega
         · exact le_trans hcn0_le (hc_gap it hin hne)
       have hk2_drop : (cn.filter (fun z => decide (z.deg = 2))).length + 1 = (c.filter (fun z => decide (z.deg = 2))).length := by
         have h1 := congrArg (fun m : Multiset _a => (m.filter (fun z => decide (z.deg = 2))).card) hcn_ms'
         have hch_ne2 : ((c)[hc.val]'(by clear * - hc hcl; omega)).deg ≠ 2 := by clear * - hjb_lt_hc hjb_ge hxb3; omega
         have hc0'_ne2 : c0'.deg ≠ 2 := by clear * - hc0'_ge3; omega
         simp only [Multiset.filter_cons, Multiset.filter_coe, Multiset.coe_card, decide_eq_true_eq,
           hc_last.1, hch_ne2, hc0'_ne2, ↓reduceIte, Multiset.card_add, Multiset.card_singleton, zero_add] at h1
         clear * - h1; omega
       have hdrop := hdrop_cb bn cn hbnl hcnl hbnlex hcnlex hbn_all hcn_all hbn0_3 hcn0_3 hbn_ms hcn_ms' hs1n hs2n
       rcases ih bn cn (by clear * - hMk hM4; omega) (by clear * - hM4; omega) hb1 hc1 hxb3
           (le_trans hDm1 (le_max_left _ _)) hbnl hcnl hbnlex hcnlex hbn_all hcn_all
           (fun it hit => hb_rng it (hbn_sub it hit)) (by rw [hbn0_eq]; exact hb0) hcn0_3
           hbn_op1 hcn_ops
           (fun z hz hz2 => by rcases hcn_mem z hz with rfl | hin; { exfalso; clear * - hc0'_ge3 hz2; omega }; { exact hc_2cl z hin hz2 })
           hcn_gap hDm1_b hDm1_O hs1n hs2n hsrcn hsrbn hub_bn (by clear * - hdrop hk2 hk2_drop; omega) with
         ⟨bf, cf, srf, Dmf, hbf3, hcf_eq, hbf_le, hDmf1, hbflex, hcflex, hbf_all, hcf_all, hbf_rng, hbf0, hcf0,
          hbf_op1, hcf_ops, hcf_2cl, hcf_gap, hDmf_b, hDmf_O, hs1f, hs2f, hwmf, hcmf, hdsf, hdff,
          hsrcf, hsrbf, hub_bf, hstopf⟩
       exact ⟨bf, cf, srf, Dmf, hbf3, hcf_eq, by clear * - hbf_le hM4; omega, hDmf1, hbflex, hcflex,
         hbf_all, hcf_all, hbf_rng, hbf0, hcf0, hbf_op1, hcf_ops, hcf_2cl, hcf_gap, hDmf_b, hDmf_O,
         hs1f, hs2f, hwmf.trans hwm, hcmf.trans hcm, hdsf.trans hds, hdff.trans hdf,
         hsrcf, hsrbf, hub_bf, hstopf⟩
     by_cases hbm_surv : (b[M - 1]'(by clear * - hM4 hbl; omega)).ops = [] ∨
         ∃ kb : Fin M, kb.val ≠ M - 1 ∧ (b[M - 1]'(by clear * - hM4 hbl; omega)).dF ≤ (b[kb.val]'(by clear * - kb hbl; omega)).dF
     ·                   
       have hbm_lt : (b[M - 1]'(by clear * - hM4 hbl; omega)).deg < ((c)[hc.val]'(by clear * - hc hcl; omega)).deg := by
         have h1 : (b[M - 1]'(by clear * - hM4 hbl; omega)).deg ≤ (b[hc.val]'(by clear * - hc hbl; omega)).deg := by
           exact _m hbpw (by clear * - hc ; omega) _ _
         clear * - h1 hbhc_lt; omega
       exact hrun_jb (M - 1) (by clear * - hM4; omega) (by clear * - hM4; omega) hbm_lt hbm_surv
         (fun bn cn hbnl hcnl hbnlex hcnlex hbn_all hcn_all hbn0 hcn0 hbn_ms hcn_ms hs1n hs2n =>
           _a8 b c bn cn hM4 hxb3 hbl hcl hbnl hcnl hbpw hcpw
             (hbnlex.imp (fun {x y} h => (by clear * - h; dsimp only [_g] at h; omega : x.deg ≥ y.deg)))
             (hcnlex.imp (fun {x y} h => (by clear * - h; dsimp only [_g] at h; omega : x.deg ≥ y.deg)))
             (fun it hit => (hb_rng it hit).1) hc2
             (fun it hit => by
               have hm : it ∈ ((b[M - 1]'(by clear * - hM4 hbl; omega)) ::ₘ (bn : Multiset _a)) := by simp [hit]
               rw [hbn_ms] at hm; exact (hb_rng it (Multiset.mem_coe.mp hm)).1)
             (fun it hit => (hcn_all it hit).1) hbn0 hcn0 hc.isLt hbhc_lt
             (fun j hj hdeg => hhc_last j hj (by rw [← hhc_deg]; exact hdeg))
             hbn_ms (by simpa [hc_last.2] using hcn_ms) hc_last.1
             (by have := (hb_rng _ (List.getElem_mem (l := b) (n := M - 1) (by clear * - hM4 hbl; omega))).1; clear * - hbm_lt this hxb3; omega)
             hs1 hs2 hs1n hs2n hover)
     ·                                                                                                
       push Not at hbm_surv
       have hbm2_df_lt : (b[M - 2]'(by clear * - hM4 hbl; omega)).dF < (b[M - 1]'(by clear * - hM4 hbl; omega)).dF :=
         hbm_surv.2 ⟨M - 2, by clear * - hM4; omega⟩ (by dsimp only; clear * - hM4; omega)
       have hbm2_gt : (b[M - 1]'(by clear * - hM4 hbl; omega)).deg < (b[M - 2]'(by clear * - hM4 hbl; omega)).deg := by
         have hrel := List.pairwise_iff_getElem.mp hblex (M - 2) (M - 1) (by clear * - hM4 hbl; omega) (by clear * - hM4 hbl; omega) (by clear * - hM4; omega)
         dsimp only [_g] at hrel; clear * - hrel hbm2_df_lt; omega
       have hbm1_ge := (hb_rng _ (List.getElem_mem (l := b) (n := M - 1) (by clear * - hM4 hbl; omega))).1
       have hbm2_le := (hb_rng _ (List.getElem_mem (l := b) (n := M - 2) (by clear * - hM4 hbl; omega))).2
       have hbm2_ge : xb + 1 ≤ (b[M - 2]'(by clear * - hM4 hbl; omega)).deg := by clear * - hbm1_ge hbm2_gt; omega
       have hbm2_lt : (b[M - 2]'(by clear * - hM4 hbl; omega)).deg < ((c)[hc.val]'(by clear * - hc hcl; omega)).deg := by
         have hbhc_ge : (b[M - 2]'(by clear * - hM4 hbl; omega)).deg ≤ (b[hc.val]'(by clear * - hc hbl; omega)).deg := by
           by_cases hm1 : hc.val = M - 1
           · exfalso; have h1 : ((c)[hc.val]'(by clear * - hc hcl; omega)).deg = 2 := by simpa [hm1] using hc_last.1
             have h2 := (hb_rng _ (List.getElem_mem (l := b) (n := hc.val) (by clear * - hc hbl; omega))).1; clear * - hbhc_lt h1 h2 hxb3; omega
           · exact _m hbpw (by clear * - hc hm1 ; omega) _ _
         clear * - hbhc_ge hbhc_lt; omega
       have hbm1_eq : (b[M - 1]'(by clear * - hM4 hbl; omega)).deg = xb ∨ (b[M - 1]'(by clear * - hM4 hbl; omega)).deg = xb + 1 := by
         clear * - hbm1_ge hbm2_gt hbm2_le; omega
       have hsurv2 : (b[M - 2]'(by clear * - hM4 hbl; omega)).ops = [] ∨
           ∃ kb : Fin M, kb.val ≠ M - 2 ∧ (b[M - 2]'(by clear * - hM4 hbl; omega)).dF ≤ (b[kb.val]'(by clear * - kb hbl; omega)).dF :=
         Or.inr ⟨⟨M - 1, by clear * - hM4; omega⟩, by dsimp only; clear * - hM4; omega, by dsimp only; clear * - hbm2_df_lt; omega⟩
       have hxb_eff : 3 ≤ (b[M - 1]'(by clear * - hM4 hbl; omega)).deg := by clear * - hbm1_ge hxb3; omega
       exact hrun_jb (M - 2) (by clear * - hM4; omega) (by clear * - hM4; omega) hbm2_lt hsurv2
         (fun bn cn hbnl hcnl hbnlex hcnlex hbn_all hcn_all hbn0 hcn0 hbn_ms hcn_ms hs1n hs2n =>
           _aB (xb := (b[M - 1]'(by clear * - hM4 hbl; omega)).deg) b c bn cn hM4 hxb_eff hb1
             hbl hcl hbnl hcnl hbpw hcpw
             (hbnlex.imp (fun {x y} h => (by clear * - h; dsimp only [_g] at h; omega : x.deg ≥ y.deg)))
             (hcnlex.imp (fun {x y} h => (by clear * - h; dsimp only [_g] at h; omega : x.deg ≥ y.deg)))
             (fun it hit => ⟨by rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩; exact _m hbpw (by clear * - hi hbl; omega) hi (by clear * - hM4 hbl; omega),
               by have := (hb_rng it hit).2; clear * - this hbm1_ge; omega⟩)
             (by clear * - hbm2_gt; omega) rfl hc2 (fun it hit => (hcn_all it hit).1) hbn0 hcn0 hc_last.1
             hc hbhc_lt (fun p hp => by rw [hhc_deg]; exact hp0_max p (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩))
             (fun j hj hdeg => hhc_last j hj (by rw [← hhc_deg]; exact hdeg))
             ⟨((c)[hc.val]'(by clear * - hc hcl; omega)).deg - ((b[M - 2]'(by clear * - hM4 hbl; omega)).deg - 2),
               S5Op.pairC (b[M - 2]'(by clear * - hM4 hbl; omega)).deg 2 (b[M - 2]'(by clear * - hM4 hbl; omega)).ops [] ::
                 ((c)[hc.val]'(by clear * - hc hcl; omega)).ops⟩
             rfl hbn_ms hcn_ms hs1 hs2 hs1n hs2n hsrc hover)

private lemma _aY {M jb : ℕ} (b c bn cn : List _a) (c0' : _a)
   (hM4 : 4 ≤ M) (hbl : b.length = M) (hcl : c.length = M) (hbnl : bn.length = M - 1) (hcnl : cn.length = M - 1)
   (hbpw : List.Pairwise (fun a x => a.deg ≥ x.deg) b)
   (hcpw : List.Pairwise (fun a x => a.deg ≥ x.deg) c)
   (hbnpw : List.Pairwise (fun a x => a.deg ≥ x.deg) bn)
   (_hcnpw : List.Pairwise (fun a x => a.deg ≥ x.deg) cn)
   (hb2 : ∀ it ∈ b, 2 ≤ it.deg) (hc2 : ∀ it ∈ c, 2 ≤ it.deg)
   (hbn2 : ∀ it ∈ bn, 2 ≤ it.deg) (hcn2 : ∀ it ∈ cn, 2 ≤ it.deg)
   (hb0 : 3 ≤ (b[0]'(by clear * - hM4 hbl; omega)).deg)
   (hc0 : 3 ≤ ((c)[0]'(by clear * - hM4 hcl; omega)).deg)
   (hbn0 : 3 ≤ (bn[0]'(by clear * - hM4 hbnl; omega)).deg)
   (hcn0 : 3 ≤ (cn[0]'(by clear * - hM4 hcnl; omega)).deg)
   (hjbM : jb < M)
   (hlt : ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg < (b[jb]'(by clear * - hjbM hbl; omega)).deg)
   (hle : (b[jb]'(by clear * - hjbM hbl; omega)).deg ≤ ((c)[0]'(by clear * - hM4 hcl; omega)).deg)
   (hc0'_deg : c0'.deg = ((c)[0]'(by clear * - hM4 hcl; omega)).deg - ((b[jb]'(by clear * - hjbM hbl; omega)).deg - ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg))
   (hc0'_in : c0' ∈ cn)
   (hbn_ms : ((b[jb]'(by clear * - hjbM hbl; omega)) ::ₘ (bn : Multiset _a)) = (b : Multiset _a))
   (hcn_ms : (((c)[M - 1]'(by clear * - hM4 hcl; omega)) ::ₘ ((c)[0]'(by clear * - hM4 hcl; omega)) ::ₘ (cn : Multiset _a)) =
     (c0' ::ₘ (c : Multiset _a))) :
   _j bn cn + (((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg - 2) ≤ _j b c := by
 let yc := ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg
 let db := (b[jb]'(by clear * - hjbM hbl; omega)).deg
 have hpos_old := _s b c (by clear * - hM4; omega) hbl hcl hb2 hc2 hb0 hc0
 have hpos_new := _s bn cn (by clear * - hM4; omega) hbnl hcnl hbn2 hcn2 hbn0 hcn0
 have hsum_c_rel : (cn.map _a.deg).sum + db = (c.map _a.deg).sum := by
   have h1 := congrArg (fun m : Multiset _a => (m.map _a.deg).sum) hcn_ms
   simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at h1
   dsimp only [db, yc] at hlt hle hc0'_deg ⊢; clear * - h1 hlt hle hc0'_deg; omega
 have hsum_c_ge : 2 * M ≤ (c.map _a.deg).sum := by
   have haux : ∀ L : List _a, (∀ it ∈ L, 2 ≤ it.deg) → 2 * L.length ≤ (L.map _a.deg).sum := by
     intro L hL; induction L with | nil => simp | cons a r ih =>
       have ha := hL a (by simp); have ihr := ih (fun x hx => hL x (by simp [hx]))
       simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
   simpa [hcl] using haux c hc2
 have hsum_cn_ge : 2 * (M - 1) ≤ (cn.map _a.deg).sum := by
   have haux : ∀ L : List _a, (∀ it ∈ L, 2 ≤ it.deg) → 2 * L.length ≤ (L.map _a.deg).sum := by
     intro L hL; induction L with | nil => simp | cons a r ih =>
       have ha := hL a (by simp); have ihr := ih (fun x hx => hL x (by simp [hx]))
       simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
   simpa [hcnl] using haux cn hcn2
                                                                                   
 rcases List.getElem_of_mem hc0'_in with ⟨k0, hk0, hk0_eq⟩
 have hk0_lt : k0 < M - 1 := by clear * - hk0 hcnl; omega
                                                                                           
 have hbn_deg : ∀ i (hi : i < M - 1),
     (bn[i]'(by clear * - hi hbnl; omega)).deg =
       if hlti : i < jb then (b[i]'(by clear * - hlti hjbM hbl; omega)).deg
       else (b[i + 1]'(by clear * - hi hbl; omega)).deg := by
   let target : List ℕ := (b.take jb).map _a.deg ++ (b.drop (jb + 1)).map _a.deg
   have htl : target.length = M - 1 := by
     simp [target, hbl, show min jb M = jb by clear * - hjbM; omega]; clear * - hjbM hM4; omega
   have htpw : List.Pairwise (· ≥ ·) target := by
     dsimp only [target]; rw [← List.map_append]; apply List.pairwise_map.mpr
     have hsub : (b.take jb ++ b.drop (jb + 1)).Sublist b := by
       conv_rhs => rw [← List.take_append_drop jb b, List.drop_eq_getElem_cons (by clear * - hjbM hbl; omega)]
       exact List.Sublist.append_left (List.sublist_cons_self _ _) _
     exact hbpw.sublist hsub
   have hms_eq : ((bn.map _a.deg : List ℕ) : Multiset ℕ) = (target : Multiset ℕ) := by
     have h1 := congrArg (Multiset.map _a.deg) hbn_ms
     simp only [Multiset.map_cons, Multiset.map_coe] at h1
     have hbe : b = b.take jb ++ b[jb]'(by clear * - hjbM hbl; omega) :: b.drop (jb + 1) := by
       rw [← List.drop_eq_getElem_cons (by clear * - hjbM hbl; omega), List.take_append_drop]
     have h2 : ((b.map _a.deg : List ℕ) : Multiset ℕ) = db ::ₘ (target : Multiset ℕ) := by
       conv_lhs => rw [hbe]
       dsimp only [target, db]; simp only [List.map_append, List.map_cons, ← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add]
       ac_rfl
     rw [h2] at h1; exact (Multiset.cons_inj_right _).mp h1
   have hbn_eq := _aj (List.pairwise_map.mpr hbnpw) htpw hms_eq
   intro i hi
   have hget := congrArg (fun L : List ℕ => L[i]?) hbn_eq
   rw [List.getElem?_eq_getElem (by simp [hbnl]; exact hi), List.getElem?_eq_getElem (by rw [htl]; exact hi)] at hget
   injection hget with heq; rw [List.getElem_map] at heq; rw [heq]; dsimp only [target]
   by_cases hlti : i < jb
   · rw [dif_pos hlti, List.getElem_append_left (by simp [hbl, show min jb M = jb by clear * - hjbM; omega]; exact hlti),
       List.getElem_map, List.getElem_take]
   · rw [dif_neg hlti, List.getElem_append_right (by simp [hbl, show min jb M = jb by clear * - hjbM; omega]; clear * - hlti; omega)]
     simp [List.getElem_drop, hbl, show min jb M = jb by clear * - hjbM; omega, show jb + 1 + (i - jb) = i + 1 by clear * - hlti; omega]
                                                                                             
 let cn_bump : List ℕ := List.ofFn fun i : Fin (M - 1) =>
   if i.val = k0 then ((c)[0]'(by clear * - hM4 hcl; omega)).deg else (cn[i.val]'(by clear * - i hcnl; omega)).deg
 let c_perm : List ℕ := cn_bump.take jb ++ [yc] ++ cn_bump.drop jb
 have hcb_len : cn_bump.length = M - 1 := by simp [cn_bump]
 have hcp_len : c_perm.length = M := by
   simp [c_perm, hcb_len]
   by_cases h1 : jb ≤ M - 1
   · rw [min_eq_left h1]; clear * - h1 hM4; omega
   · clear * - h1 hjbM; omega
 have hcb_ms : ((c0'.deg ::ₘ (cn_bump : Multiset ℕ)) : Multiset ℕ) = (((c)[0]'(by clear * - hM4 hcl; omega)).deg ::ₘ ((cn.map _a.deg : List ℕ) : Multiset ℕ)) := by
   have hsplit_cn : cn.map _a.deg = (cn.take k0).map _a.deg ++ [c0'.deg] ++ (cn.drop (k0 + 1)).map _a.deg := by
     have h1 : cn = cn.take k0 ++ cn[k0]'hk0 :: cn.drop (k0 + 1) := by
       rw [← List.drop_eq_getElem_cons hk0, List.take_append_drop]
     conv_lhs => rw [h1, hk0_eq]
     simp [List.append_assoc]
   have hsplit_cb : cn_bump = (cn.take k0).map _a.deg ++ [((c)[0]'(by clear * - hM4 hcl; omega)).deg] ++ (cn.drop (k0 + 1)).map _a.deg := by
     apply List.ext_getElem (by simp [hcb_len, hcnl, show min k0 (M - 1) = k0 by clear * - hk0_lt; omega]; clear * - hk0_lt hM4; omega)
     intro i hi _
     simp only [cn_bump, List.getElem_ofFn]
     by_cases h1 : i < k0
     · rw [if_neg (by clear * - h1; omega),
         List.getElem_append_left (by simp [hcnl, show min k0 (M - 1) = k0 by clear * - hk0_lt; omega]; clear * - h1; omega),
         List.getElem_append_left (by simp [hcnl, show min k0 (M - 1) = k0 by clear * - hk0_lt; omega]; exact h1),
         List.getElem_map, List.getElem_take]
     · by_cases h2 : i = k0
       · rw [if_pos h2]; subst i
         rw [List.getElem_append_left (by simp [hcnl, show min k0 (M - 1) = k0 by clear * - hk0_lt; omega]),
           List.getElem_append_right (by simp [hcnl, show min k0 (M - 1) = k0 by clear * - hk0_lt; omega])]
         simp [hcnl, show min k0 (M - 1) = k0 by clear * - hk0_lt; omega]
       · rw [if_neg h2, List.getElem_append_right (by simp [hcnl, show min k0 (M - 1) = k0 by clear * - hk0_lt; omega]; clear * - h1 h2; omega)]
         simp [List.getElem_drop, hcnl, show min k0 (M - 1) = k0 by clear * - hk0_lt; omega, show k0 + 1 + (i - (k0 + 1)) = i by clear * - h1 h2; omega]
   rw [hsplit_cb, hsplit_cn]
   simp only [← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add, Multiset.coe_nil, add_zero]; ac_rfl
 have hcp_ms : (c_perm : Multiset ℕ) = ((c.map _a.deg : List ℕ) : Multiset ℕ) := by
   have h1 := congrArg (Multiset.map _a.deg) hcn_ms
   simp only [Multiset.map_cons, Multiset.map_coe] at h1
   have h2 : (c_perm : Multiset ℕ) = yc ::ₘ (cn_bump : Multiset ℕ) := by
     dsimp only [c_perm]
     have h3 : cn_bump = cn_bump.take jb ++ cn_bump.drop jb := (List.take_append_drop jb cn_bump).symm
     simp only [← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add, Multiset.coe_nil, add_zero]
     have h4' : (cn_bump.take jb : Multiset ℕ) + (cn_bump.drop jb : Multiset ℕ) = (cn_bump : Multiset ℕ) := by
       rw [Multiset.coe_add, ← h3]
     rw [← h4']; ac_rfl
   have h4 : c0'.deg ::ₘ (c_perm : Multiset ℕ) = c0'.deg ::ₘ ((c.map _a.deg : List ℕ) : Multiset ℕ) := by
     rw [h2, Multiset.cons_swap, hcb_ms]
     simpa [yc] using h1
   exact (Multiset.cons_inj_right _).mp h4
 have hrearr := _aa M (b.map _a.deg) (c.map _a.deg) c_perm
   (by simp [hbl]) (by simp [hcl]) hcp_len (List.pairwise_map.mpr hbpw) (List.pairwise_map.mpr hcpw) hcp_ms
 have hcp_sum : ∑ i : Fin M, (c_perm[i.val]'(by clear * - i hcp_len; omega) - (b[i.val]'(by clear * - i hbl; omega)).deg) ≤
     (∑ i : Fin (M - 1), ((cn[i.val]'(by clear * - i hcnl; omega)).deg - (bn[i.val]'(by clear * - i hbnl; omega)).deg)) + (db - yc) := by
   let fjb : Fin M := ⟨jb, hjbM⟩
   rw [← Finset.add_sum_erase _ _ (Finset.mem_univ fjb)]
   have hfjb_0 : c_perm[fjb.val]'(by clear * - fjb hcp_len; omega) - (b[fjb.val]'(by clear * - fjb hbl; omega)).deg = 0 := by
     dsimp only [fjb, c_perm]
     have htk : (cn_bump.take jb).length = jb := by simp [hcb_len]; clear * - hjbM; omega
     rw [List.getElem_append_left (by simp [htk]), List.getElem_append_right (by simp [htk])]
     simp only [htk, Nat.sub_self, List.getElem_singleton]
     dsimp only [yc, db] at hlt ⊢; clear * - hlt; omega
   rw [hfjb_0, Nat.zero_add]
   let emb : Fin (M - 1) ↪ Fin M := ⟨fun i => if i.val < jb then ⟨i.val, by clear * - i; omega⟩ else ⟨i.val + 1, by clear * - i; omega⟩, by
     intro x y hxy; by_cases hx : x.val < jb <;> by_cases hy : y.val < jb
     · simp only [hx, hy, ↓reduceIte, Fin.mk.injEq] at hxy; exact Fin.ext hxy
     · simp only [hx, hy, ↓reduceIte, Fin.mk.injEq] at hxy; clear * - hx hy hxy; omega
     · simp only [hx, hy, ↓reduceIte, Fin.mk.injEq] at hxy; clear * - hx hy hxy; omega
     · simp only [hx, hy, ↓reduceIte, Fin.mk.injEq] at hxy; exact Fin.ext (by omega)⟩
   have hemb : ∀ i : Fin (M - 1), emb i = if i.val < jb then ⟨i.val, by clear * - i; omega⟩ else ⟨i.val + 1, by clear * - i; omega⟩ := fun _ => rfl
   have hmap : Finset.univ.map emb = Finset.univ.erase fjb := by
     ext x; simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
     constructor
     · rintro ⟨i, rfl⟩; rw [hemb i]; by_cases hi : i.val < jb
       · rw [if_pos hi]; intro h; have := congrArg Fin.val h; dsimp only [fjb] at this; clear * - this hi; omega
       · rw [if_neg hi]; intro h; have := congrArg Fin.val h; dsimp only [fjb] at this; clear * - this hi; omega
     · intro hne
       have hne' : x.val ≠ jb := fun h => hne (Fin.ext h)
       by_cases hx : x.val < jb
       · exact ⟨⟨x.val, by clear * - hx hjbM; omega⟩, by rw [hemb, if_pos hx]⟩
       · exact ⟨⟨x.val - 1, by clear * - x hx hne'; omega⟩, by rw [hemb, if_neg (by dsimp only; clear * - hx hne'; omega)]; exact Fin.ext (by dsimp only; clear * - hx hne'; omega)⟩
   rw [← hmap, Finset.sum_map]
   have hterm : ∀ i : Fin (M - 1),
       c_perm[(emb i).val]'(by clear * - i hcp_len; omega) - (b[(emb i).val]'(by clear * - i hbl; omega)).deg ≤
       ((cn[i.val]'(by clear * - i hcnl; omega)).deg - (bn[i.val]'(by clear * - i hbnl; omega)).deg) +
         (if i.val = k0 then db - yc else 0) := fun i => by
     have htk : (cn_bump.take jb).length = jb := by simp [hcb_len]; clear * - hjbM; omega
     have hcb_i : c_perm[(emb i).val]'(by clear * - i hcp_len; omega) = cn_bump[i.val]'(by clear * - i hcb_len; omega) := by
       simp only [hemb i]; dsimp only [c_perm]
       by_cases hi : i.val < jb
       · simp only [hi, ↓reduceIte]
         rw [List.getElem_append_left (by simp [htk]; clear * - hi; omega),
           List.getElem_append_left (by simp [htk]; exact hi), List.getElem_take]
       · simp only [hi, ↓reduceIte]
         rw [List.getElem_append_right (by simp [htk]; clear * - hi; omega)]
         simp only [List.length_append, List.length_singleton, htk, List.getElem_drop]
         congr 1; clear * - hi; omega
     have hbn_i : (b[(emb i).val]'(by clear * - i hbl; omega)).deg = (bn[i.val]'(by clear * - i hbnl; omega)).deg := by
       rw [hbn_deg i.val i.isLt]; simp only [hemb i]
       by_cases hi : i.val < jb <;> simp only [hi, ↓reduceIte, ↓reduceDIte]
     rw [hcb_i, hbn_i]; dsimp only [cn_bump]; rw [List.getElem_ofFn]
     by_cases hik : i.val = k0
     · rw [if_pos hik, if_pos hik]
       have hcnk : (cn[i.val]'(by clear * - i hcnl; omega)).deg = c0'.deg := by simp only [hik, hk0_eq]
       rw [hcnk, hc0'_deg]; dsimp only [db, yc] at hlt hle ⊢; clear * - hlt hle; omega
     · rw [if_neg hik, if_neg hik, add_zero]
   have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hterm i)
   rw [Finset.sum_add_distrib] at hs
   have hite : (∑ i : Fin (M - 1), (if i.val = k0 then db - yc else 0)) = db - yc := by
     have h1 : ∀ i : Fin (M - 1), (if i.val = k0 then db - yc else 0) = if (⟨k0, hk0_lt⟩ : Fin (M - 1)) = i then db - yc else 0 := fun i => by
       by_cases h : i.val = k0; · rw [if_pos h, if_pos (Fin.ext h.symm)]
       · rw [if_neg h, if_neg (fun he => h (congrArg Fin.val he).symm)]
     simp_rw [h1]; rw [Finset.sum_ite_eq]; simp
   rw [hite] at hs; exact hs
 have hrearr' : ∑ i : Fin M, (((c)[i.val]'(by clear * - i hcl; omega)).deg - (b[i.val]'(by clear * - i hbl; omega)).deg) ≤
     (∑ i : Fin (M - 1), ((cn[i.val]'(by clear * - i hcnl; omega)).deg - (bn[i.val]'(by clear * - i hbnl; omega)).deg)) + (db - yc) :=
   le_trans (by simpa only [List.getElem_map] using hrearr) hcp_sum
 have hyc2 : 2 ≤ yc := hc2 _ (List.getElem_mem _)
 clear * - hpos_old hpos_new hsum_c_rel hsum_c_ge hsum_cn_ge hrearr' hlt hyc2; omega

private lemma _b8 {M sr b₁ c₁ Dm jb : ℕ} (b c : List _a)
   (hM4 : 4 ≤ M) (hDm1 : 1 ≤ Dm) (hbl : b.length = M) (hcl : c.length = M)
   (hblex : List.Pairwise _g b) (hclex : List.Pairwise _g c)
   (hb_all : ∀ it ∈ b, it.valid true) (hc_all : ∀ it ∈ c, it.valid false)
   (hb_op1 : ∀ it ∈ b, ∀ op ∈ it.ops, _q op = 1)
   (hc_ops : ∀ it ∈ c, ∀ op ∈ it.ops, 1 ≤ _q op ∧ _q op ≤ Dm)
   (hb_d2 : ∀ z ∈ b, z.deg = 2 → z.dF = 0 ∨ ∃ w ∈ b.erase z, z.dF ≤ w.dF + 1)
   (hjbM : jb < M)
   (hkeep_b : ∃ kb, ∃ hkbM : kb < M, kb ≠ jb ∧ 3 ≤ (b[kb]'(by clear * - hkbM hbl; omega)).deg)
   (hlt : ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg < (b[jb]'(by clear * - hjbM hbl; omega)).deg)
   (hle : (b[jb]'(by clear * - hjbM hbl; omega)).deg ≤ ((c)[0]'(by clear * - hM4 hcl; omega)).deg)
   (hc0'_ge3 : 3 ≤ ((c)[0]'(by clear * - hM4 hcl; omega)).deg - ((b[jb]'(by clear * - hjbM hbl; omega)).deg - ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg))
   (hcm_nil : ((c)[M - 1]'(by clear * - hM4 hcl; omega)).ops = [])
   (hjb_surv : (b[jb]'(by clear * - hjbM hbl; omega)).ops = [] ∨
     ∃ kb : Fin M, kb.val ≠ jb ∧ 3 ≤ (b[kb.val]'(by clear * - kb hbl; omega)).deg ∧
       (b[jb]'(by clear * - hjbM hbl; omega)).dF ≤ (b[kb.val]'(by clear * - kb hbl; omega)).dF)
   (hDm_b : 3 ≤ Dm → ∃ w ∈ b, 3 ≤ w.deg ∧ Dm - 2 ≤ w.dF ∧ (4 ≤ w.deg ∨ (∀ it ∈ b, 3 ≤ it.deg)))
   (hDm_O : 3 ≤ Dm → ∃ y ∈ c, Dm ≤ _G y)
   (hsr_ge : (b[jb]'(by clear * - hjbM hbl; omega)).deg - 2 ≤ sr)
   (hs1 : (b.map _a.deg).sum = (2 * M + 1) + sr + c₁)
   (hs2 : (b.map _a.deg).sum + b₁ = (c.map _a.deg).sum + c₁)
   (hsrc : sr + 3 ≤ M + c₁) (hsrb : sr + 3 ≤ M + b₁)
   (hub_b : 3 + sr + _b b ≤ M + b₁) :
   let bj := b[jb]'(by clear * - hjbM hbl; omega)
   let cm := (c)[M - 1]'(by clear * - hM4 hcl; omega)
   let c0 := (c)[0]'(by clear * - hM4 hcl; omega)
   let op := S5Op.pairC bj.deg cm.deg bj.ops []
   let c0' : _a := ⟨c0.deg - (bj.deg - cm.deg), op :: c0.ops⟩
   let Dm1 := max Dm (2 + bj.u1)
   ∃ (bn cn : List _a) (hbnl : bn.length = M - 1) (hcnl : cn.length = M - 1),

     List.Pairwise _g bn ∧ List.Pairwise _g cn ∧
     (∀ it ∈ bn, it.valid true) ∧ (∀ it ∈ cn, it.valid false) ∧
     3 ≤ (bn[0]'(by clear * - hM4 hbnl; omega)).deg ∧ 3 ≤ (cn[0]'(by clear * - hM4 hcnl; omega)).deg ∧
     c0' ∈ cn ∧ (∀ it ∈ bn, it ∈ b) ∧ (∀ it ∈ cn, it = c0' ∨ it ∈ c) ∧
     (bj ::ₘ (bn : Multiset _a)) = (b : Multiset _a) ∧
     (cm ::ₘ c0 ::ₘ (cn : Multiset _a)) = (c0' ::ₘ (c : Multiset _a)) ∧
     (∀ it ∈ bn, ∀ op ∈ it.ops, _q op = 1) ∧
     (∀ it ∈ cn, ∀ op ∈ it.ops, 1 ≤ _q op ∧ _q op ≤ Dm1) ∧
     (cn[0]'(by clear * - hM4 hcnl; omega)).deg ≤ c0.deg ∧
     (3 ≤ Dm1 → ∃ w ∈ bn, 3 ≤ w.deg ∧ Dm1 - 2 ≤ w.dF) ∧
     (3 ≤ Dm1 → ∃ y ∈ cn, Dm1 ≤ _G y) ∧
     (bn.map _a.deg).sum = (2 * (M - 1) + 1) + (sr - (bj.deg - 2)) + c₁ ∧
     (bn.map _a.deg).sum + b₁ = (cn.map _a.deg).sum + c₁ ∧
     _n bn + _c bn + _c cn = _n b + _c b + _c c ∧
     _o cn + _d bn + _d cn = _o c + _d b + _d c ∧
     (sr - (bj.deg - 2)) + _i bn + _i cn = sr + _i b + _i c ∧
     (2 * (M - 1) + 1) + _b bn + _b cn = (2 * M + 1) + _b b + _b c ∧
     (sr - (bj.deg - 2)) + 3 ≤ (M - 1) + c₁ ∧ (sr - (bj.deg - 2)) + 3 ≤ (M - 1) + b₁ ∧
     3 + (sr - (bj.deg - 2)) + _b bn ≤ (M - 1) + b₁ ∧
     _j bn cn + (cm.deg - 2) ≤ _j b c := by
 intro bj cm c0 op c0' Dm1
 have hcm2 : 2 ≤ cm.deg := (hc_all _ (List.getElem_mem _)).1
 have hbj3 : 3 ≤ bj.deg := by dsimp only [bj, cm] at hcm2 ⊢; clear * - hlt hcm2; omega
 have hb0_3 : 3 ≤ (b[0]'(by clear * - hM4 hbl; omega)).deg := by
   rcases hkeep_b with ⟨kb, hkbM, _, hkb3⟩
   cases kb with | zero => exact hkb3 | succ m =>
     have := _e (hblex.imp (fun {x y} h => (by clear * - h; dsimp only [_g] at h; omega : x.deg ≥ y.deg))) (i := 0) (j := m + 1) (Nat.zero_lt_succ m) (by clear * - hkbM hbl; omega)
     clear * - this hkb3; omega
 have hc0_3 : 3 ≤ c0.deg := by dsimp only [bj, c0] at hbj3 ⊢; clear * - hbj3 hle; omega
 rcases _a3 (jb := jb) (hc := 0) (jc := M - 1) b c hM4 hbl hcl hb_all hc_all
     hjbM (by clear * - hM4; omega) (by clear * - hM4; omega) (by clear * - hM4; omega)
     hkeep_b (Or.inl hc0'_ge3) hlt (by clear * - hc0'_ge3; omega) hsr_ge hs1 hs2 hsrc hsrb with
   ⟨bn, cn, hbnl, hcnl, hbnlex, hbn_all, hbn0_3, hcnlex, hcn_all, hcn0_3, hc0'_in,
    hbn_ms, hcn_ms, hs1n, hs2n, hwm, hcm, hds, hdf, hsrcn, hsrbn⟩
 have hc0'_in' : c0' ∈ cn := by simpa [c0', op, bj, cm, c0, hcm_nil] using hc0'_in
 have hcn_ms' : (cm ::ₘ c0 ::ₘ (cn : Multiset _a)) = (c0' ::ₘ (c : Multiset _a)) := by
   simpa [c0', op, bj, cm, c0, hcm_nil] using hcn_ms
 change (bj ::ₘ (bn : Multiset _a)) = (b : Multiset _a) at hbn_ms
 have hbn_sub : ∀ it ∈ bn, it ∈ b := fun it hit => by
   have hm : it ∈ (bj ::ₘ (bn : Multiset _a)) := by simp [hit]
   rw [hbn_ms] at hm; exact Multiset.mem_coe.mp hm
 have hcn_mem : ∀ it ∈ cn, it = c0' ∨ it ∈ c := fun it hit => by
   have hm : it ∈ (cm ::ₘ c0 ::ₘ (cn : Multiset _a)) := by simp [hit]
   rw [hcn_ms'] at hm; rcases Multiset.mem_cons.mp hm with rfl | hin; exact Or.inl rfl; exact Or.inr (Multiset.mem_coe.mp hin)
 have hbn_rep : ∃ w ∈ bn, 3 ≤ w.deg ∧ bj.dF ≤ w.dF := by
   rcases hjb_surv with hnil | ⟨kb, hne_kb, hkb3, hle_kb⟩
   · exact ⟨bn[0]'(by clear * - hM4 hbnl; omega), List.getElem_mem _, hbn0_3, by simp [bj, _a.dF, _t, hnil]⟩
   · have hkb_in : b[kb.val]'(by clear * - kb hbl; omega) ∈ bn := by
       have hcnt := congrArg (fun m : Multiset _a => m.count (b[kb.val]'(by clear * - kb hbl; omega))) hbn_ms
       by_cases he : b[kb.val]'(by clear * - kb hbl; omega) = bj
       · have h2 : 2 ≤ b.count bj := by
           have haux : ∀ L : List _a, L.count bj = (L.map (fun x => if x = bj then 1 else 0)).sum := by
             intro L; induction L with | nil => simp | cons a r ihr =>
               simp only [List.count_cons, List.map_cons, List.sum_cons, beq_iff_eq]
               by_cases h : a = bj <;> simp [h] <;> omega
           have hsum_c : b.count bj = (Finset.univ.filter (fun p : Fin M => b[p.val]'(by clear * - p hbl; omega) = bj)).card := by
             rw [Finset.card_filter, haux b, ← List.sum_ofFn]
             congr 1; apply List.ext_getElem (by simp [hbl]); intro i hi _; simp
           rw [hsum_c]
           have hsub : ({kb, ⟨jb, hjbM⟩} : Finset (Fin M)) ⊆ Finset.univ.filter (fun p : Fin M => b[p.val]'(by clear * - p hbl; omega) = bj) := by
             intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
             refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩; rcases hp with rfl | rfl; exact he; rfl
           have hcard := Finset.card_le_card hsub
           rw [Finset.card_pair (by intro h; exact hne_kb (congrArg Fin.val h))] at hcard; exact hcard
         simp only [he, Multiset.count_cons_self, Multiset.coe_count] at hcnt
         exact List.count_pos_iff.mp (by rw [he]; clear * - hcnt h2; omega)
       · simp only [Multiset.count_cons_of_ne he, Multiset.coe_count] at hcnt
         have hpos : 0 < b.count (b[kb.val]'(by clear * - kb hbl; omega)) := List.count_pos_iff.mpr (List.getElem_mem _)
         exact List.count_pos_iff.mp (by clear * - hcnt hpos; omega)
     exact ⟨b[kb.val]'(by clear * - kb hbl; omega), hkb_in, hkb3, hle_kb⟩
 rcases _ay b c bn cn hM4 hbl hcl hbnl hcnl hblex hclex hbnlex hcnlex
     hjbM (by clear * - hM4; omega) (by clear * - hM4; omega) hbj3 hsr_ge hDm1
     hb_op1 hc_ops (fun p hp => by simp [hcm_nil] at hp) hb_d2 hbn_rep hub_b hDm_O hbn_ms hcn_ms hc0'_in with
   ⟨_, _, _, _, _, hbn_op1, hcn_ops, _, hub_bn, _, hcn0_le, hDm1_O⟩
 have hcm_u1 : cm.u1 = 0 := by simp [_a.u1, _al, cm, hcm_nil]
 have hbj_df_u1 : bj.dF = bj.u1 := by
   have h1 := _B bj (fun q hq => by rw [hb_op1 _ (List.getElem_mem _) q hq])
   have h2 := _F bj (hb_op1 _ (List.getElem_mem _)); clear * - h1 h2; omega
 have hDm1_eq : max Dm (2 + bj.u1 + cm.u1) = Dm1 := by dsimp only [Dm1]; rw [hcm_u1, add_zero]
 rw [hDm1_eq] at hcn_ops hDm1_O
 have hDm1_b : 3 ≤ Dm1 → ∃ w ∈ bn, 3 ≤ w.deg ∧ Dm1 - 2 ≤ w.dF := fun h3 => by
   dsimp only [Dm1] at h3 ⊢
   by_cases hle' : Dm ≤ 2 + bj.u1
   · rcases hbn_rep with ⟨w, hwin, hw3, hwdf⟩
     exact ⟨w, hwin, hw3, by rw [max_eq_right hle']; clear * - hwdf hbj_df_u1; omega⟩
   · have hmax : max Dm (2 + bj.u1) = Dm := max_eq_left (by clear * - hle'; omega)
     rw [hmax] at h3 ⊢
     rcases hDm_b h3 with ⟨w, hwin, hw3, hwdf, _⟩
     by_cases hwbj : w = bj
     · rcases hbn_rep with ⟨w', hw'in, hw'3, hw'df⟩
       exact ⟨w', hw'in, hw'3, by rw [hwbj] at hwdf; clear * - hwdf hw'df; omega⟩
     · have hw_bn : w ∈ bn := by
         have hcnt := congrArg (fun m : Multiset _a => m.count w) hbn_ms
         simp only [Multiset.count_cons_of_ne hwbj, Multiset.coe_count] at hcnt
         have hpos : 0 < b.count w := List.count_pos_iff.mpr hwin
         exact List.count_pos_iff.mp (by clear * - hcnt hpos; omega)
       exact ⟨w, hw_bn, hw3, hwdf⟩
 have hdcap_drop := _aY b c bn cn c0' hM4 hbl hcl hbnl hcnl
   (hblex.imp (fun {x y} h => (by clear * - h; dsimp only [_g] at h; omega : x.deg ≥ y.deg)))
   (hclex.imp (fun {x y} h => (by clear * - h; dsimp only [_g] at h; omega : x.deg ≥ y.deg)))
   (hbnlex.imp (fun {x y} h => (by clear * - h; dsimp only [_g] at h; omega : x.deg ≥ y.deg)))
   (hcnlex.imp (fun {x y} h => (by clear * - h; dsimp only [_g] at h; omega : x.deg ≥ y.deg)))
   (fun it hit => (hb_all it hit).1) (fun it hit => (hc_all it hit).1)
   (fun it hit => (hbn_all it hit).1) (fun it hit => (hcn_all it hit).1)
   hb0_3 hc0_3 hbn0_3 hcn0_3 hjbM hlt hle rfl hc0'_in' hbn_ms hcn_ms'
 exact ⟨bn, cn, hbnl, hcnl, hbnlex, hcnlex, hbn_all, hcn_all, hbn0_3, hcn0_3, hc0'_in', hbn_sub, hcn_mem,
   hbn_ms, hcn_ms', hbn_op1, hcn_ops, hcn0_le, hDm1_b, hDm1_O, hs1n, hs2n, hwm, hcm, hds, hdf,
   hsrcn, hsrbn, hub_bn, hdcap_drop⟩

private lemma _bb {M sr b₁ c₁ : ℕ} (b c bn : List _a) (bj wb : _a)
   (hcl : c.length = M) (hc_ge3 : ∀ it ∈ c, 3 ≤ it.deg)
   (hb_op1 : ∀ it ∈ b, ∀ op ∈ it.ops, _q op = 1)
   (hbn_ms : (bj ::ₘ (bn : Multiset _a)) = (b : Multiset _a))
   (hwb_in : wb ∈ bn) (hle : bj.dF ≤ wb.dF)
   (hs1 : (b.map _a.deg).sum = (2 * M + 1) + sr + c₁)
   (hs2 : (b.map _a.deg).sum + b₁ = (c.map _a.deg).sum + c₁)
   (hub_b : 3 + sr + _b b ≤ M + b₁) :
   2 + bj.u1 ≤ b₁ + 1 := by
 have hcsum : 3 * M ≤ (c.map _a.deg).sum := by
   have haux : ∀ L : List _a, (∀ it ∈ L, 3 ≤ it.deg) → 3 * L.length ≤ (L.map _a.deg).sum := by
     intro L hL; induction L with | nil => simp | cons a r ih =>
       have ha := hL a (by simp); have ihr := ih (fun x hx => hL x (by simp [hx]))
       simp only [List.length_cons, List.map_cons, List.sum_cons]; clear * - ha ihr; omega
   simpa [hcl] using haux c hc_ge3
 have hbj_in : bj ∈ b := by
   have : bj ∈ (bj ::ₘ (bn : Multiset _a)) := by simp
   rw [hbn_ms] at this; exact Multiset.mem_coe.mp this
 have hbj_df : bj.dF = bj.u1 := by
   have h1 := _B bj (fun q hq => by rw [hb_op1 bj hbj_in q hq])
   have h2 := _F bj (hb_op1 bj hbj_in); clear * - h1 h2; omega
 have hsum_df : bj.dF + wb.dF ≤ _b b := by
   have h1 := congrArg (fun m : Multiset _a => (m.map _a.dF).sum) hbn_ms
   simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at h1
   have hwb_le : wb.dF ≤ (bn.map _a.dF).sum := List.le_sum_of_mem (List.mem_map_of_mem (f := _a.dF) hwb_in)
   dsimp only [_b]; clear * - h1 hwb_le; omega
 clear * - hcsum hs1 hs2 hub_b hbj_df hsum_df hle; omega

private lemma _b4 {M sr c₁ yc : ℕ} (b c : List _a)
   (hM4 : 4 ≤ M) (hyc5 : 5 ≤ yc) (hbl : b.length = M) (hcl : c.length = M)
   (hb2 : ∀ it ∈ b, 2 ≤ it.deg) (hb0_ge3 : 3 ≤ (b[0]'(by clear * - hM4 hbl; omega)).deg)
   (hb0_ub : (b[0]'(by clear * - hM4 hbl; omega)).deg ≤ yc + 2)
   (hb1_ub : ∀ i (hi : i < M), 1 ≤ i → (b[i]'(by clear * - hi hbl; omega)).deg ≤ yc + 1)
   (hc_ge : ∀ it ∈ c, yc ≤ it.deg)
   (hs1 : (b.map _a.deg).sum = (2 * M + 1) + sr + c₁)
   (hsrc : sr + 3 ≤ M + c₁)
   (hno_drain : M + (b.filter (fun z => decide (z.deg = 2))).length * (yc - 3) ≤ sr)
   (hover : _j b c < sr) : False := by
 let k2 := (b.filter (fun z => decide (z.deg = 2))).length
 have hc0 : 3 ≤ ((c)[0]'(by clear * - hM4 hcl; omega)).deg := by have := hc_ge ((c)[0]'(by clear * - hM4 hcl; omega)) (List.getElem_mem _); clear * - this hyc5; omega
 have hzip : _j b c + 1 = ∑ i : Fin M, min ((b[i.val]'(by clear * - i hbl; omega)).deg - 2) (((c)[i.val]'(by clear * - i hcl; omega)).deg - 2) := by
   rw [_p b c (by clear * - hM4; omega) hbl hcl hb0_ge3 hc0, ← List.sum_ofFn]
   congr 1; apply List.ext_getElem (by simp [hbl, hcl]); intro i hi _; simp
 have hk2_sum : k2 = ∑ i : Fin M, if (b[i.val]'(by clear * - i hbl; omega)).deg = 2 then 1 else 0 := by
   dsimp only [k2]
   have haux : ∀ L : List _a, (L.filter (fun z => decide (z.deg = 2))).length =
       (L.map (fun z => if z.deg = 2 then 1 else 0)).sum := by
     intro L; induction L with | nil => simp | cons a r ih =>
       simp only [List.filter_cons, List.map_cons, List.sum_cons, decide_eq_true_eq]
       by_cases h : a.deg = 2 <;> (simp [h, ih]; try omega)
   rw [haux b, ← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hbl]); intro i hi _; simp
 have hsb : 1 + sr + c₁ = ∑ i : Fin M, ((b[i.val]'(by clear * - i hbl; omega)).deg - 2) := by
   have h1 : (b.map _a.deg).sum = ∑ i : Fin M, (b[i.val]'(by clear * - i hbl; omega)).deg := by
     rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hbl]); intro i hi _; simp
   have h2 : ∑ i : Fin M, (b[i.val]'(by clear * - i hbl; omega)).deg =
       (∑ i : Fin M, ((b[i.val]'(by clear * - i hbl; omega)).deg - 2)) + 2 * M := by
     rw [show 2 * M = ∑ _ : Fin M, (2 : ℕ) by simp [mul_comm], ← Finset.sum_add_distrib]
     congr 1; ext i; have := hb2 _ (List.getElem_mem (l := b) (n := i.val) (by clear * - i hbl; omega)); clear * - this; omega
   clear * - hs1 h1 h2; omega
 have hpt : ∀ i : Fin M,
     1 + 2 * ((b[i.val]'(by clear * - i hbl; omega)).deg - 2) ≤
     3 * min ((b[i.val]'(by clear * - i hbl; omega)).deg - 2) (((c)[i.val]'(by clear * - i hcl; omega)).deg - 2) +
       2 * (if (b[i.val]'(by clear * - i hbl; omega)).deg = 2 then 1 else 0) +
       (if i.val = 0 then 2 else 0) := fun i => by
   have hbi := hb2 _ (List.getElem_mem (l := b) (n := i.val) (by clear * - i hbl; omega))
   have hci := hc_ge _ (List.getElem_mem (l := c) (n := i.val) (by clear * - i hcl; omega))
   by_cases hi0 : i.val = 0
   · rw [if_pos hi0]; have hbu : (b[i.val]'(by clear * - i hbl; omega)).deg ≤ yc + 2 := by simpa [hi0] using hb0_ub
     clear * - hbi hci hbu hyc5; split_ifs <;> omega
   · rw [if_neg hi0]; have hbu := hb1_ub i.val i.isLt (by clear * - hi0; omega)
     clear * - hbi hci hbu hyc5; split_ifs <;> omega
 have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpt i)
 simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hsum
 have h0sum : (∑ i : Fin M, if i.val = 0 then 2 else 0) = 2 := by
   have h1 : ∀ i : Fin M, (if i.val = 0 then 2 else 0) = if (⟨0, by clear * - hM4; omega⟩ : Fin M) = i then 2 else 0 := fun i => by
     by_cases h : i.val = 0; · rw [if_pos h, if_pos (Fin.ext h.symm)]
     · rw [if_neg h, if_neg (fun he => h (congrArg Fin.val he).symm)]
   simp_rw [h1]; rw [Finset.sum_ite_eq]; simp
 rw [h0sum, ← hsb, ← hzip, ← hk2_sum] at hsum
 have h2k2 : M + 2 * k2 ≤ sr := by
   have : 2 * k2 ≤ k2 * (yc - 3) := by rw [mul_comm 2 k2]; exact Nat.mul_le_mul_left k2 (by clear * - hyc5; omega)
   dsimp only [k2] at this ⊢; clear * - hno_drain this; omega
 clear * - hsum hsrc h2k2 hover; omega

private lemma _aT {M sr c₁ : ℕ} (b c : List _a)
   (hM4 : 4 ≤ M) (hbl : b.length = M) (hcl : c.length = M)
   (hb2 : ∀ it ∈ b, 2 ≤ it.deg) (hb0_ge3 : 3 ≤ (b[0]'(by clear * - hM4 hbl; omega)).deg)
   (hb0_ub : (b[0]'(by clear * - hM4 hbl; omega)).deg ≤ 6)
   (hb1_ub : ∀ i (hi : i < M), 1 ≤ i → (b[i]'(by clear * - hi hbl; omega)).deg ≤ 5)
   (hc_ge4 : ∀ it ∈ c, 4 ≤ it.deg)
   (hs1 : (b.map _a.deg).sum = (2 * M + 1) + sr + c₁)
   (hsrc : sr + 3 ≤ M + c₁) :
   sr - _j b c < (b.filter (fun z => decide (z.deg = 2))).length ∨ sr ≤ _j b c := by
 let k2 := (b.filter (fun z => decide (z.deg = 2))).length
 have hc0 : 3 ≤ ((c)[0]'(by clear * - hM4 hcl; omega)).deg := by have := hc_ge4 ((c)[0]'(by clear * - hM4 hcl; omega)) (List.getElem_mem _); omega
 have hzip : _j b c + 1 = ∑ i : Fin M, min ((b[i.val]'(by clear * - i hbl; omega)).deg - 2) (((c)[i.val]'(by clear * - i hcl; omega)).deg - 2) := by
   rw [_p b c (by clear * - hM4; omega) hbl hcl hb0_ge3 hc0, ← List.sum_ofFn]
   congr 1; apply List.ext_getElem (by simp [hbl, hcl]); intro i hi _; simp
 have hk2_sum : k2 = ∑ i : Fin M, if (b[i.val]'(by clear * - i hbl; omega)).deg = 2 then 1 else 0 := by
   dsimp only [k2]
   have haux : ∀ L : List _a, (L.filter (fun z => decide (z.deg = 2))).length =
       (L.map (fun z => if z.deg = 2 then 1 else 0)).sum := by
     intro L; induction L with | nil => simp | cons a r ih =>
       simp only [List.filter_cons, List.map_cons, List.sum_cons, decide_eq_true_eq]
       by_cases h : a.deg = 2 <;> (simp [h, ih]; try omega)
   rw [haux b, ← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hbl]); intro i hi _; simp
 have hsb : 1 + sr + c₁ = ∑ i : Fin M, ((b[i.val]'(by clear * - i hbl; omega)).deg - 2) := by
   have h1 : (b.map _a.deg).sum = ∑ i : Fin M, (b[i.val]'(by clear * - i hbl; omega)).deg := by
     rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hbl]); intro i hi _; simp
   have h2 : ∑ i : Fin M, (b[i.val]'(by clear * - i hbl; omega)).deg =
       (∑ i : Fin M, ((b[i.val]'(by clear * - i hbl; omega)).deg - 2)) + 2 * M := by
     rw [show 2 * M = ∑ _ : Fin M, (2 : ℕ) by simp [mul_comm], ← Finset.sum_add_distrib]
     congr 1; ext i; have := hb2 _ (List.getElem_mem (l := b) (n := i.val) (by clear * - i hbl; omega)); clear * - this; omega
   clear * - hs1 h1 h2; omega
 have hpt : ∀ i : Fin M,
     1 + ((b[i.val]'(by clear * - i hbl; omega)).deg - 2) ≤
     2 * min ((b[i.val]'(by clear * - i hbl; omega)).deg - 2) (((c)[i.val]'(by clear * - i hcl; omega)).deg - 2) +
       2 * (if (b[i.val]'(by clear * - i hbl; omega)).deg = 2 then 1 else 0) +
       (if i.val = 0 then 1 else 0) := fun i => by
   have hbi := hb2 _ (List.getElem_mem (l := b) (n := i.val) (by clear * - i hbl; omega))
   have hci := hc_ge4 _ (List.getElem_mem (l := c) (n := i.val) (by clear * - i hcl; omega))
   by_cases hi0 : i.val = 0
   · rw [if_pos hi0]; have hbu : (b[i.val]'(by clear * - i hbl; omega)).deg ≤ 6 := by simpa [hi0] using hb0_ub
     clear * - hbi hci hbu; split_ifs <;> omega
   · rw [if_neg hi0]; have hbu := hb1_ub i.val i.isLt (by clear * - hi0; omega)
     clear * - hbi hci hbu; split_ifs <;> omega
 have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpt i)
 simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hsum
 have h0sum : (∑ i : Fin M, if i.val = 0 then 1 else 0) = 1 := by
   have h1 : ∀ i : Fin M, (if i.val = 0 then 1 else 0) = if (⟨0, by clear * - hM4; omega⟩ : Fin M) = i then 1 else 0 := fun i => by
     by_cases h : i.val = 0; · rw [if_pos h, if_pos (Fin.ext h.symm)]
     · rw [if_neg h, if_neg (fun he => h (congrArg Fin.val he).symm)]
   simp_rw [h1]; rw [Finset.sum_ite_eq]; simp
 rw [h0sum, ← hsb, ← hzip, ← hk2_sum] at hsum
 by_cases hle : sr ≤ _j b c; · exact Or.inr hle
 · exact Or.inl (by clear * - hsum hsrc hle; omega)

private lemma _av :
   ∀ (k_steps : ℕ) {M sr b₁ c₁ : ℕ} (b c : List _a)
     (_ : M ≤ k_steps) (_ : 3 ≤ M) (_ : 1 ≤ b₁) (_ : 1 ≤ c₁)
     (_ : b.length = M) (_ : c.length = M),
     List.Pairwise _g b → List.Pairwise _g c →
     (∀ it ∈ b, it.valid true) → (∀ it ∈ c, it.valid false) →
     (3 ≤ (b[0]'(by omega)).deg) → ((b[0]'(by omega)).deg ≤ 6) →
     (∀ i (hi : i < M), 1 ≤ i → (b[i]'(by omega)).deg ≤ 5) →
     (∀ z ∈ b, z.deg = 2 → z.ops = []) →
     (∀ it ∈ c, 4 ≤ it.deg) → (7 ≤ ((c)[0]'(by omega)).deg) →
     (∀ it ∈ c, it.deg = 4 → it.ops = []) →
     (∀ it ∈ b, ∀ op ∈ it.ops, _q op ≤ 2) →
     (∀ it ∈ c, ∀ op ∈ it.ops, _q op = 1) →
     (b.map _a.deg).sum = (2 * M + 1) + sr + c₁ →
     (b.map _a.deg).sum + b₁ = (c.map _a.deg).sum + c₁ →
     sr + 3 ≤ M + c₁ → sr + 3 ≤ M + b₁ →
     sr - _j b c ≤ (b.filter (fun z => decide (z.deg = 2))).length →
     ∃ (bf cf : List _a) (srf : ℕ) (_ : 3 ≤ bf.length) (_ : cf.length = bf.length),
       bf.length ≤ M ∧
       List.Pairwise _g bf ∧ List.Pairwise _g cf ∧
       (∀ it ∈ bf, it.valid true) ∧ (∀ it ∈ cf, it.valid false) ∧
       (3 ≤ (bf[0]'(by omega)).deg) ∧ (∀ it ∈ bf, it.deg = 2 → it.ops = []) ∧
       (∀ it ∈ cf, 4 ≤ it.deg) ∧ (7 ≤ (cf[0]'(by omega)).deg) ∧
       (∀ it ∈ bf, ∀ op ∈ it.ops, _q op ≤ 2) ∧
       (∀ it ∈ cf, ∀ op ∈ it.ops, _q op = 1) ∧
       (bf.map _a.deg).sum = (2 * bf.length + 1) + srf + c₁ ∧
       (bf.map _a.deg).sum + b₁ = (cf.map _a.deg).sum + c₁ ∧
       _n bf + _c bf + _c cf = _n b + _c b + _c c ∧
       _o cf + _d bf + _d cf = _o c + _d b + _d c ∧
       srf + _i bf + _i cf = sr + _i b + _i c ∧
       (2 * bf.length + 1) + _b bf + _b cf = (2 * M + 1) + _b b + _b c ∧
       srf + 3 ≤ bf.length + c₁ ∧ srf + 3 ≤ bf.length + b₁ ∧
       (srf ≤ _j bf cf ∨ bf.length = 3) := by
 intro k_steps; induction k_steps with
 | zero => intro M _ _ _ _ _ hMk hM3; exfalso; clear * - hMk hM3; omega
 | succ k ih =>
   intro M sr b₁ c₁ b c hMk hM3 hb1 hc1 hbl hcl hblex hclex hb_all hc_all hb0 hb0_6 hb1_5 hb_2cl
     hc_ge4 hc0_7 hc_4cl hb_op2 hc_op1 hs1 hs2 hsrc hsrb hk2
   by_cases hstop : sr ≤ _j b c ∨ M = 3
   · exact ⟨b, c, sr, by clear * - hM3 hbl; omega, by clear * - hbl hcl; omega, by clear * - hbl; omega,
       hblex, hclex, hb_all, hc_all, hb0, hb_2cl, hc_ge4, hc0_7, hb_op2, hc_op1,
       by rw [hbl]; exact hs1, hs2, rfl, rfl, rfl, by rw [hbl],
       by rw [hbl]; exact hsrc, by rw [hbl]; exact hsrb, by rw [hbl]; exact hstop⟩
   · have hM4 : 4 ≤ M := by clear * - hM3 hstop; omega
     have hover : _j b c < sr := by clear * - hstop; omega
     have hbpw := hblex.imp (fun {a x} h => (by clear * - h; dsimp only [_g] at h; omega : a.deg ≥ x.deg))
     have hcpw := hclex.imp (fun {a x} h => (by clear * - h; dsimp only [_g] at h; omega : a.deg ≥ x.deg))
     have hb2 : ∀ it ∈ b, 2 ≤ it.deg := fun it hit => (hb_all it hit).1
     have hbm2 : (b[M - 1]'(by clear * - hM4 hbl; omega)).deg = 2 := by
       have hpos : 0 < (b.filter (fun z => decide (z.deg = 2))).length := by clear * - hk2 hover; omega
       rcases List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos hpos) with ⟨z, hz⟩
       have hz2 : z.deg = 2 := by simpa using (List.mem_filter.mp hz).2
       rcases List.getElem_of_mem (List.mem_filter.mp hz).1 with ⟨i, hi, rfl⟩
       have hlo := hb2 _ (List.getElem_mem (l := b) (n := M - 1) (by clear * - hM4 hbl; omega))
       have hle : (b[M - 1]'(by clear * - hM4 hbl; omega)).deg ≤ (b[i]'hi).deg := by
         exact _m hbpw (by clear * - hi hbl; omega) _ _
       clear * - hlo hle hz2; omega
     have hbm_nil : (b[M - 1]'(by clear * - hM4 hbl; omega)).ops = [] := hb_2cl _ (List.getElem_mem _) hbm2
     have hcm4 : ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg = 4 := by
       by_contra hne4
       have hc_ge5 : ∀ it ∈ c, 5 ≤ it.deg := fun it hit => by
         rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
         have hcm5 : 5 ≤ ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg := by
           have := hc_ge4 _ (List.getElem_mem (l := c) (n := M - 1) (by clear * - hM4 hcl; omega)); clear * - this hne4; omega
         by_cases he : i = M - 1; · simpa [he] using hcm5
         · have := _e hcpw (i := i) (j := M - 1) (by clear * - hi he hcl; omega) (by clear * - hM4 hcl; omega)
           clear * - this hcm5; omega
       have hble : ∀ i (hi : i < M), (b[i]'(by clear * - hi hbl; omega)).deg ≤ ((c)[i]'(by clear * - hi hcl; omega)).deg := fun i hi => by
         cases i with
         | zero => clear * - hb0_6 hc0_7; omega
         | succ m =>
           have h1 := hb1_5 (m + 1) hi (by omega)
           have h2 := hc_ge5 _ (List.getElem_mem (l := c) (n := m + 1) (by clear * - hi hcl; omega))
           clear * - h1 h2; omega
       have hlt := _Z b c (by clear * - hM4; omega) hbl hcl hb2 hb0 (by clear * - hc0_7; omega) hc1 hs1 hble
       clear * - hlt hover; omega
     have hcm_nil : ((c)[M - 1]'(by clear * - hM4 hcl; omega)).ops = [] := hc_4cl _ (List.getElem_mem _) hcm4
                                                                                      
     have hex5 : ∃ p : Fin M, 1 ≤ p.val ∧ (b[p.val]'(by clear * - p hbl; omega)).deg = 5 := by
       by_contra hno; push Not at hno
       have hble : ∀ i (hi : i < M), (b[i]'(by clear * - hi hbl; omega)).deg ≤ ((c)[i]'(by clear * - hi hcl; omega)).deg := fun i hi => by
         cases i with
         | zero => clear * - hb0_6 hc0_7; omega
         | succ m =>
           have h1 := hb1_5 (m + 1) hi (by omega)
           have hne := hno ⟨m + 1, hi⟩ (by dsimp; omega)
           dsimp only at hne
           have h2 := hc_ge4 _ (List.getElem_mem (l := c) (n := m + 1) (by clear * - hi hcl; omega))
           clear * - h1 hne h2; omega
       have hlt := _Z b c (by clear * - hM4; omega) hbl hcl hb2 hb0 (by clear * - hc0_7; omega) hc1 hs1 hble
       clear * - hlt hover; omega
     rcases hex5 with ⟨p0, hp0_1, hp0_5⟩
     rcases _a7 b hbl ⟨p0, rfl⟩ with ⟨hb, hhb_eq, hhb_last⟩
     have hhb5 : (b[hb.val]'(by clear * - hb hbl; omega)).deg = 5 := by rw [hhb_eq, hp0_5]
     have hhb_pos : 1 ≤ hb.val := by have := hhb_last p0.val p0.isLt rfl; clear * - this hp0_1; omega
     have hhb_ne_m : M - 1 ≠ hb.val := fun h => by
       have : (b[hb.val]'(by clear * - hb hbl; omega)).deg = 2 := by simpa [← h] using hbm2
       clear * - this hhb5; omega
     have hchb4 : ((c)[hb.val]'(by clear * - hb hcl; omega)).deg = 4 := by
       by_contra hne4
       have hchb5 : 5 ≤ ((c)[hb.val]'(by clear * - hb hcl; omega)).deg := by
         have := hc_ge4 _ (List.getElem_mem (l := c) (n := hb.val) (by clear * - hb hcl; omega)); clear * - this hne4; omega
       have hble : ∀ i (hi : i < M), (b[i]'(by clear * - hi hbl; omega)).deg ≤ ((c)[i]'(by clear * - hi hcl; omega)).deg := fun i hi => by
         cases i with
         | zero => clear * - hb0_6 hc0_7; omega
         | succ m =>
           by_cases hle : m + 1 ≤ hb.val
           · have h1 := hb1_5 (m + 1) hi (by omega)
             have h2 : ((c)[hb.val]'(by clear * - hb hcl; omega)).deg ≤ ((c)[m + 1]'(by clear * - hi hcl; omega)).deg := by
               exact _m hcpw (by clear * - hle ; omega) _ _
             clear * - h1 h2 hchb5; omega
           · have h1 := hb1_5 (m + 1) hi (by omega)
             have hne5 : (b[m + 1]'(by clear * - hi hbl; omega)).deg ≠ 5 := fun h5 => by
               have := hhb_last (m + 1) hi (by rw [h5, hp0_5]); clear * - this hle; omega
             have h2 := hc_ge4 _ (List.getElem_mem (l := c) (n := m + 1) (by clear * - hi hcl; omega))
             clear * - h1 hne5 h2; omega
       have hlt := _Z b c (by clear * - hM4; omega) hbl hcl hb2 hb0 (by clear * - hc0_7; omega) hc1 hs1 hble
       clear * - hlt hover; omega
     have hsr_ge : ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg - 2 ≤ sr := by
       have h1 := _p b c (by clear * - hM4; omega) hbl hcl hb0 (by clear * - hc0_7; omega)
       have hzip : _j b c + 1 = ∑ i : Fin M, min ((b[i.val]'(by clear * - i hbl; omega)).deg - 2) (((c)[i.val]'(by clear * - i hcl; omega)).deg - 2) := by
         rw [h1, ← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hbl, hcl]); intro i hi _; simp
       have hterm : min ((b[hb.val]'(by clear * - hb hbl; omega)).deg - 2) (((c)[hb.val]'(by clear * - hb hcl; omega)).deg - 2) ≤ _j b c + 1 := by
         rw [hzip]; exact Finset.single_le_sum (f := fun i : Fin M => min ((b[i.val]'(by clear * - i hbl; omega)).deg - 2) (((c)[i.val]'(by clear * - i hcl; omega)).deg - 2)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ hb)
       rw [hcm4]; rw [hhb5, hchb4] at hterm; clear * - hterm hover; omega
     let b0' : _a := ⟨3, S5Op.pairW 2 4 [] [] :: (b[hb.val]'(by clear * - hb hbl; omega)).ops⟩
     rcases _b1 (hb := hb.val) (jb := M - 1) (jc := M - 1) b c hM4 hbl hcl hb_all hc_all
         hb.isLt (by clear * - hM4; omega) hhb_ne_m (by clear * - hM4; omega)
         (Or.inl (by clear * - hhb5 hcm4 hbm2; omega))
         ⟨0, by clear * - hM4; omega, by clear * - hM4; omega, by clear * - hc0_7; omega⟩
         (by rw [hbm2, hcm4]; omega) (by rw [hhb5, hcm4, hbm2]; omega) hsr_ge hs1 hs2 hsrc hsrb with
       ⟨bn, cn, hbnl, hcnl, hbnlex, hbn_all, hbn0, hcnlex, hcn_all, hcn0, hb0'_in,
        hbn_ms, hcn_ms, hs1n, hs2n, hwm, hcm, hds, hdf, hsrcn, hsrbn⟩
     have hbn_ms' : ((b[M - 1]'(by clear * - hM4 hbl; omega)) ::ₘ (b[hb.val]'(by clear * - hb hbl; omega)) ::ₘ (bn : Multiset _a)) =
         (b0' ::ₘ (b : Multiset _a)) := by
       simpa [b0', hhb5, hbm2, hcm4, hbm_nil, hcm_nil] using hbn_ms
     have hbn_mem : ∀ it ∈ bn, it = b0' ∨ it ∈ b := fun it hit => by
       have hm : it ∈ ((b[M - 1]'(by clear * - hM4 hbl; omega)) ::ₘ (b[hb.val]'(by clear * - hb hbl; omega)) ::ₘ (bn : Multiset _a)) := by simp [hit]
       rw [hbn_ms'] at hm; rcases Multiset.mem_cons.mp hm with rfl | hin; exact Or.inl rfl; exact Or.inr (Multiset.mem_coe.mp hin)
     have hcn_sub : ∀ it ∈ cn, it ∈ c := fun it hit => by
       have hm : it ∈ (((c)[M - 1]'(by clear * - hM4 hcl; omega)) ::ₘ (cn : Multiset _a)) := by simp [hit]
       rw [hcn_ms] at hm; exact Multiset.mem_coe.mp hm
     have hcn_eq_take : ∀ i (hi : i < M - 1), (cn[i]'(by clear * - hi hcnl; omega)).deg = ((c)[i]'(by clear * - hi hcl; omega)).deg := by
       have hms_eq : ((cn.map _a.deg : List ℕ) : Multiset ℕ) = (((c.take (M - 1)).map _a.deg : List ℕ) : Multiset ℕ) := by
         have h1 := congrArg (Multiset.map _a.deg) hcn_ms
         simp only [Multiset.map_cons, Multiset.map_coe] at h1
         have hc_eq : c = c.take (M - 1) ++ [(c)[M - 1]'(by clear * - hM4 hcl; omega)] := by
           have := List.take_append_drop (M - 1) c
           have hdrop : c.drop (M - 1) = [(c)[M - 1]'(by clear * - hM4 hcl; omega)] := by
             rw [List.drop_eq_getElem_cons (by clear * - hM4 hcl; omega)]
             have hnil : c.drop M = [] := List.drop_eq_nil_of_le (by clear * - hcl; omega)
             rw [show M - 1 + 1 = M by clear * - hM4; omega, hnil]
           rw [← hdrop]; exact this.symm
         have h2 : ((c.map _a.deg : List ℕ) : Multiset ℕ) =
             ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg ::ₘ (((c.take (M - 1)).map _a.deg : List ℕ) : Multiset ℕ) := by
           conv_lhs => rw [hc_eq]
           simp only [List.map_append, List.map_singleton, ← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add, Multiset.coe_nil, add_zero]; ac_rfl
         rw [h2] at h1; exact (Multiset.cons_inj_right _).mp h1
       have hcn_eq := _aj
         (List.pairwise_map.mpr (hcnlex.imp (fun {x y} h => (by clear * - h; dsimp only [_g] at h; omega : x.deg ≥ y.deg))))
         (List.pairwise_map.mpr (hcpw.sublist (List.take_sublist _ _))) hms_eq
       intro i hi
       have hget := congrArg (fun L : List ℕ => L[i]?) hcn_eq
       rw [List.getElem?_eq_getElem (by simp [hcnl]; exact hi), List.getElem?_eq_getElem (by simp [hcl]; exact hi)] at hget
       injection hget with heq; simpa [List.getElem_take] using heq
                                                                                                                                     
     have hdef_drop : (sr - 2) - _j bn cn + 1 ≤ sr - _j b c := by
       let b_perm : List ℕ := List.ofFn fun i : Fin (M - 1) =>
         if i.val = hb.val then 3 else (b[i.val]'(by clear * - i hbl; omega)).deg
       have hbp_len : b_perm.length = M - 1 := by simp [b_perm]
       have hhb_lt_m1 : hb.val < M - 1 := by clear * - hb hhb_ne_m; omega
       have hbp_ms : (b_perm : Multiset ℕ) = ((bn.map _a.deg : List ℕ) : Multiset ℕ) := by
         have h1 := congrArg (Multiset.map _a.deg) hbn_ms'
         simp only [Multiset.map_cons, Multiset.map_coe, hbm2, hhb5] at h1
         have hb_eq : b = (b.take hb.val) ++ [b[hb.val]'(by clear * - hb hbl; omega)] ++ ((b.drop (hb.val + 1)).take (M - 2 - hb.val)) ++ [b[M - 1]'(by clear * - hM4 hbl; omega)] := by
           apply List.ext_getElem (by
             simp [hbl, 
               show min (M - 2 - hb.val) (M - (hb.val + 1)) = M - 2 - hb.val by clear * - hhb_lt_m1; omega]
             clear * - hhb_lt_m1 hM4; omega)
           intro i hi _
           have htk : (b.take hb.val).length = hb.val := by rw [List.length_take, hbl]; clear * - hb; omega
           have hmid : ((b.drop (hb.val + 1)).take (M - 2 - hb.val)).length = M - 2 - hb.val := by
             rw [List.length_take, List.length_drop, hbl]; clear * - hhb_lt_m1; omega
           by_cases h1i : i < hb.val
           · rw [List.getElem_append_left (by simp only [List.length_append, List.length_singleton, htk, hmid]; clear * - h1i hhb_lt_m1; omega),
               List.getElem_append_left (by simp only [List.length_append, List.length_singleton, htk]; clear * - h1i; omega),
               List.getElem_append_left (by rw [htk]; exact h1i), List.getElem_take]
           · by_cases h2i : i = hb.val
             · subst h2i
               rw [List.getElem_append_left (by simp only [List.length_append, List.length_singleton, htk, hmid]; clear * - hhb_lt_m1; omega),
                 List.getElem_append_left (by simp only [List.length_append, List.length_singleton, htk]; omega),
                 List.getElem_append_right (by rw [htk])]
               simp only [htk, Nat.sub_self, List.getElem_cons_zero]
             · by_cases h3i : i < M - 1
               · rw [List.getElem_append_left (by simp only [List.length_append, List.length_singleton, htk, hmid]; clear * - h3i hhb_lt_m1; omega),
                   List.getElem_append_right (by simp only [List.length_append, List.length_singleton, htk]; clear * - h1i h2i; omega)]
                 simp only [List.length_append, List.length_singleton, htk, List.getElem_take, List.getElem_drop]
                 congr 1; clear * - h1i h2i; omega
               · have hm1 : i = M - 1 := by clear * - hi hbl h3i; omega
                 subst hm1
                 rw [List.getElem_append_right (by simp only [List.length_append, List.length_singleton, htk, hmid]; clear * - hhb_lt_m1 hM4; omega)]
                 simp only [List.length_append, List.length_singleton, htk, hmid, show M - 1 - (hb.val + 1 + (M - 2 - hb.val)) = 0 by clear * - hhb_lt_m1 hM4; omega, List.getElem_cons_zero]
         have hbp_eq : b_perm = (b.take hb.val).map _a.deg ++ [3] ++ ((b.drop (hb.val + 1)).take (M - 2 - hb.val)).map _a.deg := by
           have htk : (b.take hb.val).length = hb.val := by rw [List.length_take, hbl]; clear * - hb; omega
           have hmid : ((b.drop (hb.val + 1)).take (M - 2 - hb.val)).length = M - 2 - hb.val := by
             rw [List.length_take, List.length_drop, hbl]; clear * - hhb_lt_m1; omega
           apply List.ext_getElem (by simp only [List.length_append, List.length_singleton, List.length_map, hbp_len, htk, hmid]; clear * - hhb_lt_m1 hM4; omega)
           intro i hi _; simp only [b_perm, List.getElem_ofFn]
           by_cases h1i : i < hb.val
           · rw [if_neg (by clear * - h1i; omega),
               List.getElem_append_left (by simp only [List.length_append, List.length_singleton, List.length_map, htk]; clear * - h1i; omega),
               List.getElem_append_left (by rw [List.length_map, htk]; exact h1i), List.getElem_map, List.getElem_take]
           · by_cases h2i : i = hb.val
             · rw [if_pos h2i]; subst h2i
               rw [List.getElem_append_left (by simp only [List.length_append, List.length_singleton, List.length_map, htk]; omega),
                 List.getElem_append_right (by rw [List.length_map, htk])]
               simp only [List.length_map, htk, Nat.sub_self, List.getElem_cons_zero]
             · rw [if_neg h2i, List.getElem_append_right (by simp only [List.length_append, List.length_singleton, List.length_map, htk]; clear * - h1i h2i; omega)]
               simp only [List.length_append, List.length_singleton, List.length_map, htk, List.getElem_map, List.getElem_take, List.getElem_drop]
               congr 1; congr 1; clear * - h1i h2i; omega
         have h2 : ((b.map _a.deg : List ℕ) : Multiset ℕ) =
             2 ::ₘ 5 ::ₘ (((b.take hb.val).map _a.deg : List ℕ) : Multiset ℕ) +
               (((b.drop (hb.val + 1)).take (M - 2 - hb.val)).map _a.deg : List ℕ) := by
           conv_lhs => rw [hb_eq]
           simp only [List.map_append, List.map_singleton, hbm2, hhb5, ← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add, Multiset.coe_nil, add_zero]; ac_rfl
         have h3 : (b_perm : Multiset ℕ) = 3 ::ₘ (((b.take hb.val).map _a.deg : List ℕ) : Multiset ℕ) +
             (((b.drop (hb.val + 1)).take (M - 2 - hb.val)).map _a.deg : List ℕ) := by
           rw [hbp_eq]; simp only [← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add, Multiset.coe_nil, add_zero]; ac_rfl
         rw [h2] at h1; dsimp only [b0'] at h1
         have h4 : 2 ::ₘ 5 ::ₘ ((bn.map _a.deg : List ℕ) : Multiset ℕ) = 2 ::ₘ 5 ::ₘ (b_perm : Multiset ℕ) := by
           rw [h1, h3]; simp only [← Multiset.singleton_add]; ac_rfl
         exact ((Multiset.cons_inj_right _).mp ((Multiset.cons_inj_right _).mp h4)).symm
       have hpos_old := _s c b (by clear * - hM4; omega) hcl hbl (fun it hit => by have := hc_ge4 it hit; omega) hb2 (by clear * - hc0_7; omega) hb0
       have hpos_new := _s cn bn (by clear * - hM4; omega) hcnl hbnl (fun it hit => by have := hc_ge4 it (hcn_sub it hit); omega) (fun it hit => (hbn_all it hit).1) hcn0 hbn0
       rw [_O c b (by clear * - hM4; omega) hcl hbl (by clear * - hc0_7; omega) hb0] at hpos_old
       rw [_O cn bn (by clear * - hM4; omega) hcnl hbnl hcn0 hbn0] at hpos_new
       have hrearr := _aa (M - 1) (cn.map _a.deg) (bn.map _a.deg) b_perm
         (by simp [hcnl]) (by simp [hbnl]) hbp_len
         (List.pairwise_map.mpr (hcnlex.imp (fun {x y} h => (by clear * - h; dsimp only [_g] at h; omega : x.deg ≥ y.deg))))
         (List.pairwise_map.mpr (hbnlex.imp (fun {x y} h => (by clear * - h; dsimp only [_g] at h; omega : x.deg ≥ y.deg)))) hbp_ms
       simp only [List.getElem_map] at hrearr
       have hsum_bp_le : (∑ i : Fin (M - 1), (b_perm[i.val]'(by clear * - i hbp_len; omega) - (cn[i.val]'(by clear * - i hcnl; omega)).deg)) + 1 ≤
           ∑ j : Fin M, ((b[j.val]'(by clear * - j hbl; omega)).deg - ((c)[j.val]'(by clear * - j hcl; omega)).deg) := by
         have hsplit : ∑ j : Fin M, ((b[j.val]'(by clear * - j hbl; omega)).deg - ((c)[j.val]'(by clear * - j hcl; omega)).deg) =
             ∑ i : Fin (M - 1), ((b[i.val]'(by clear * - i hbl; omega)).deg - ((c)[i.val]'(by clear * - i hcl; omega)).deg) := by
           have hM_eq : M = (M - 1) + 1 := by clear * - hM4; omega
           obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
           rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
           have hlast : (b[m]'(by clear * - hbl; omega)).deg - ((c)[m]'(by clear * - hcl; omega)).deg = 0 := by
             have h1 : (b[m]'(by clear * - hbl; omega)).deg = 2 := by simpa using hbm2
             have h2 : ((c)[m]'(by clear * - hcl; omega)).deg = 4 := by simpa using hcm4
             omega
           rw [hlast, add_zero]; rfl
         rw [hsplit]
         let fhb : Fin (M - 1) := ⟨hb.val, hhb_lt_m1⟩
         rw [← Finset.add_sum_erase _ _ (Finset.mem_univ fhb), ← Finset.add_sum_erase _ _ (Finset.mem_univ fhb)]
         have hrest : ∑ i ∈ Finset.univ.erase fhb, (b_perm[i.val]'(by clear * - i hbp_len; omega) - (cn[i.val]'(by clear * - i hcnl; omega)).deg) =
             ∑ i ∈ Finset.univ.erase fhb, ((b[i.val]'(by clear * - i hbl; omega)).deg - ((c)[i.val]'(by clear * - i hcl; omega)).deg) := by
           apply Finset.sum_congr rfl; intro i hi
           have hne : i.val ≠ hb.val := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
           rw [hcn_eq_take i.val i.isLt]; simp only [b_perm, List.getElem_ofFn, if_neg hne]
         have hfhb_lt : (b_perm[fhb.val]'(by clear * - fhb hbp_len; omega) - (cn[fhb.val]'(by clear * - fhb hcnl; omega)).deg) + 1 ≤
             (b[fhb.val]'(by clear * - fhb hbl; omega)).deg - ((c)[fhb.val]'(by clear * - fhb hcl; omega)).deg := by
           rw [hcn_eq_take fhb.val fhb.isLt]; simp only [b_perm, List.getElem_ofFn, fhb, ↓reduceIte, hhb5, hchb4]; omega
         rw [hrest]; clear * - hfhb_lt; omega
       have hsb_old : (b.map _a.deg).sum - 2 * M = 1 + sr + c₁ := by clear * - hs1 hM4; omega
       have hsb_new : (bn.map _a.deg).sum - 2 * (M - 1) = 1 + (sr - 2) + c₁ := by rw [hcm4] at hs1n; clear * - hs1n hM4; omega
       rw [hsb_old] at hpos_old; rw [hsb_new] at hpos_new
       clear * - hpos_old hpos_new hrearr hsum_bp_le hover; omega
     have hk2_drop : (bn.filter (fun z => decide (z.deg = 2))).length + 1 = (b.filter (fun z => decide (z.deg = 2))).length := by
       have h1 := congrArg (fun m : Multiset _a => (m.filter (fun z => decide (z.deg = 2))).card) hbn_ms'
       have h5ne2 : (b[hb.val]'(by clear * - hb hbl; omega)).deg ≠ 2 := by clear * - hhb5; omega
       simp only [Multiset.filter_cons, Multiset.filter_coe, Multiset.coe_card, decide_eq_true_eq, hbm2, h5ne2, b0', show (3 : ℕ) ≠ 2 by omega, ↓reduceIte, Multiset.card_add, Multiset.card_singleton, zero_add] at h1
       clear * - h1; omega
     have hbn0_6 : (bn[0]'(by clear * - hM4 hbnl; omega)).deg ≤ 6 := by
       rcases hbn_mem _ (List.getElem_mem (l := bn) (n := 0) (by clear * - hM4 hbnl; omega)) with h | hin
       · rw [h]; dsimp only [b0']; omega
       · rcases List.getElem_of_mem hin with ⟨i, hi, heq⟩
         rw [← heq]; cases i with
         | zero => exact hb0_6
         | succ m => have := hb1_5 (m + 1) (by clear * - hi hbl; omega) (by omega); omega
     have hbn1_5 : ∀ i (hi : i < M - 1), 1 ≤ i → (bn[i]'(by clear * - hi hbnl; omega)).deg ≤ 5 := fun i hi h1 => by
       have hbn_c6 : (bn.filter (fun z => decide (6 ≤ z.deg))).length ≤ 1 := by
         have h1m := congrArg (fun m : Multiset _a => (m.filter (fun z => decide (6 ≤ z.deg))).card) hbn_ms'
         have hb_c6 : (b.filter (fun z => decide (6 ≤ z.deg))).length ≤ 1 := by
           have haux : ∀ (L : List _a), (∀ j (hj : j < L.length), 1 ≤ j → (L[j]'hj).deg ≤ 5) →
               (L.filter (fun z => decide (6 ≤ z.deg))).length ≤ 1 := by
             intro L hL; cases L with | nil => simp | cons a r =>
               have hr0 : (r.filter (fun z => decide (6 ≤ z.deg))).length = 0 := by
                 rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]; intro z hz
                 rcases List.getElem_of_mem hz with ⟨j, hj, rfl⟩
                 have := hL (j + 1) (by simp; exact hj) (by omega); simp only [List.getElem_cons_succ] at this; simp; clear * - this; omega
               simp only [List.filter_cons, decide_eq_true_eq]; split_ifs <;> simp [hr0]
           exact haux b (fun j hj => hb1_5 j (by rw [← hbl]; exact hj))
         simp only [Multiset.filter_cons, Multiset.filter_coe, Multiset.coe_card, decide_eq_true_eq, hbm2, hhb5, b0', show ¬ (6 ≤ 2) by omega, show ¬ (6 ≤ 5) by omega, show ¬ (6 ≤ 3) by omega, ↓reduceIte, zero_add] at h1m
         clear * - h1m hb_c6; omega
       by_contra h6
       have h0ge6 : 6 ≤ (bn[0]'(by clear * - hM4 hbnl; omega)).deg := by
         have := _e (hbnlex.imp (fun {x y} h => (by clear * - h; dsimp only [_g] at h; omega : x.deg ≥ y.deg))) (i := 0) (j := i) (by clear * - h1; omega) (by clear * - hi hbnl; omega)
         clear * - this h6; omega
       have h2c : 2 ≤ (bn.filter (fun z => decide (6 ≤ z.deg))).length := by
         have haux : ∀ L : List _a, (L.filter (fun z => decide (6 ≤ z.deg))).length =
             (L.map (fun z => if 6 ≤ z.deg then 1 else 0)).sum := by
           intro L; induction L with | nil => simp | cons a r ihr =>
             simp only [List.filter_cons, List.map_cons, List.sum_cons, decide_eq_true_eq]
             split_ifs with h1 <;> (try simp only [List.length_cons]) <;> (clear * - ihr; omega)
         rw [haux bn]
         have hfn : (List.ofFn (fun p : Fin (M - 1) => if 6 ≤ (bn[p.val]'(by clear * - p hbnl; omega)).deg then 1 else 0)).sum =
             ∑ p : Fin (M - 1), if 6 ≤ (bn[p.val]'(by clear * - p hbnl; omega)).deg then 1 else 0 := by simp [List.sum_ofFn]
         rw [show List.map (fun z : _a => if 6 ≤ z.deg then 1 else 0) bn =
             List.ofFn (fun p : Fin (M - 1) => if 6 ≤ (bn[p.val]'(by clear * - p hbnl; omega)).deg then 1 else 0) by
           apply List.ext_getElem (by simp [hbnl]); intro p hp _; simp, hfn]
         have hsub := Finset.sum_le_sum_of_subset (f := fun p : Fin (M - 1) => if 6 ≤ (bn[p.val]'(by clear * - p hbnl; omega)).deg then 1 else 0)
           (Finset.subset_univ ({⟨0, by clear * - hM4; omega⟩, ⟨i, hi⟩} : Finset (Fin (M - 1))))
         rw [Finset.sum_pair (by intro h; have := congrArg Fin.val h; simp at this; clear * - this h1; omega)] at hsub
         simp only [h0ge6, show 6 ≤ (bn[i]'(by clear * - hi hbnl; omega)).deg by clear * - h6; omega, ↓reduceIte] at hsub
         clear * - hsub; omega
       clear * - h2c hbn_c6; omega
     rw [hcm4] at hs1n hds hsrcn hsrbn
     rcases ih bn cn (by clear * - hMk hM4; omega) (by clear * - hM4; omega) hb1 hc1 hbnl hcnl
         hbnlex hcnlex hbn_all hcn_all hbn0 hbn0_6 hbn1_5
         (fun z hz hz2 => by rcases hbn_mem z hz with rfl | hin; { simp [b0'] at hz2 }; { exact hb_2cl z hin hz2 })
         (fun it hit => hc_ge4 it (hcn_sub it hit)) (by rw [hcn_eq_take 0 (by clear * - hM4; omega)]; exact hc0_7)
         (fun it hit => hc_4cl it (hcn_sub it hit))
         (fun it hit op hop => by
           rcases hbn_mem it hit with rfl | hin
           · rcases List.mem_cons.mp hop with rfl | hr
             · simp [_q, _t]
             · exact hb_op2 _ (List.getElem_mem _) op hr
           · exact hb_op2 it hin op hop)
         (fun it hit => hc_op1 it (hcn_sub it hit))
         hs1n hs2n hsrcn hsrbn (by clear * - hdef_drop hk2 hk2_drop; omega) with
       ⟨bf, cf, srf, hbf3, hcf_eq, hbf_le, hbflex, hcflex, hbf_all, hcf_all, hbf0, hbf_2cl,
        hcf_ge4, hcf0_7, hbf_op2, hcf_op1, hs1f, hs2f, hwmf, hcmf, hdsf, hdff, hsrcf, hsrbf, hstopf⟩
     exact ⟨bf, cf, srf, hbf3, hcf_eq, by clear * - hbf_le hM4; omega, hbflex, hcflex, hbf_all, hcf_all,
       hbf0, hbf_2cl, hcf_ge4, hcf0_7, hbf_op2, hcf_op1, hs1f, hs2f, hwmf.trans hwm, hcmf.trans hcm,
       hdsf.trans hds, hdff.trans hdf, hsrcf, hsrbf, hstopf⟩

private lemma _az {M sr b₁ c₁ : ℕ} (b c : List _a)
   (hM4 : 4 ≤ M) (hbl : b.length = M) (hcl : c.length = M)
   (hbpw : List.Pairwise (fun a x => a.deg ≥ x.deg) b)
   (hcpw : List.Pairwise (fun a x => a.deg ≥ x.deg) c)
   (hb_rng : ∀ it ∈ b, 2 ≤ it.deg ∧ it.deg ≤ 5) (hb0 : 3 ≤ (b[0]'(by clear * - hM4 hbl; omega)).deg)
   (hc_ge3 : ∀ it ∈ c, 3 ≤ it.deg) (hc0_le5 : ((c)[0]'(by clear * - hM4 hcl; omega)).deg ≤ 5)
   (hs1 : (b.map _a.deg).sum = (2 * M + 1) + sr + c₁)
   (hs2 : (b.map _a.deg).sum + b₁ = (c.map _a.deg).sum + c₁)
   (hsrc : sr + 3 ≤ M + c₁) (hsrb : sr + 3 ≤ M + b₁) :
   sr - _j b c < (b.filter (fun z => decide (z.deg = 2))).length ∨ sr ≤ _j b c := by
 let k2 := (b.filter (fun z => decide (z.deg = 2))).length
 have hc0 : 3 ≤ ((c)[0]'(by clear * - hM4 hcl; omega)).deg := hc_ge3 _ (List.getElem_mem _)
 have hc_le5 : ∀ i (hi : i < M), ((c)[i]'(by clear * - hi hcl; omega)).deg ≤ 5 := fun i hi => by
   have h1 : ((c)[i]'(by clear * - hi hcl; omega)).deg ≤ ((c)[0]'(by clear * - hM4 hcl; omega)).deg := by
     cases i with | zero => exact le_rfl | succ m => exact _e hcpw (i := 0) (j := m + 1) (Nat.zero_lt_succ m) (by clear * - hi hcl; omega)
   clear * - h1 hc0_le5; omega
 have hzip : _j b c + 1 = ∑ i : Fin M, min ((b[i.val]'(by clear * - i hbl; omega)).deg - 2) (((c)[i.val]'(by clear * - i hcl; omega)).deg - 2) := by
   rw [_p b c (by clear * - hM4; omega) hbl hcl hb0 hc0, ← List.sum_ofFn]
   congr 1; apply List.ext_getElem (by simp [hbl, hcl]); intro i hi _; simp
 have hk2_sum : k2 = ∑ i : Fin M, if (b[i.val]'(by clear * - i hbl; omega)).deg = 2 then 1 else 0 := by
   dsimp only [k2]
   have haux : ∀ L : List _a, (L.filter (fun z => decide (z.deg = 2))).length =
       (L.map (fun z => if z.deg = 2 then 1 else 0)).sum := by
     intro L; induction L with | nil => simp | cons a r ih =>
       simp only [List.filter_cons, List.map_cons, List.sum_cons, decide_eq_true_eq]
       by_cases h : a.deg = 2 <;> (simp [h, ih]; try omega)
   rw [haux b, ← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hbl]); intro i hi _; simp
 have hsb : 1 + sr + c₁ = ∑ i : Fin M, ((b[i.val]'(by clear * - i hbl; omega)).deg - 2) := by
   have h1 : (b.map _a.deg).sum = ∑ i : Fin M, (b[i.val]'(by clear * - i hbl; omega)).deg := by
     rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hbl]); intro i hi _; simp
   have h2 : ∑ i : Fin M, (b[i.val]'(by clear * - i hbl; omega)).deg =
       (∑ i : Fin M, ((b[i.val]'(by clear * - i hbl; omega)).deg - 2)) + 2 * M := by
     rw [show 2 * M = ∑ _ : Fin M, (2 : ℕ) by simp [mul_comm], ← Finset.sum_add_distrib]
     congr 1; ext i; have := (hb_rng _ (List.getElem_mem (l := b) (n := i.val) (by clear * - i hbl; omega))).1; clear * - this; omega
   clear * - hs1 h1 h2; omega
 have hsc : 1 + sr + b₁ = ∑ i : Fin M, (((c)[i.val]'(by clear * - i hcl; omega)).deg - 2) := by
   have h1 : (c.map _a.deg).sum = ∑ i : Fin M, ((c)[i.val]'(by clear * - i hcl; omega)).deg := by
     rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hcl]); intro i hi _; simp
   have h2 : ∑ i : Fin M, ((c)[i.val]'(by clear * - i hcl; omega)).deg =
       (∑ i : Fin M, (((c)[i.val]'(by clear * - i hcl; omega)).deg - 2)) + 2 * M := by
     rw [show 2 * M = ∑ _ : Fin M, (2 : ℕ) by simp [mul_comm], ← Finset.sum_add_distrib]
     congr 1; ext i; have := hc_ge3 _ (List.getElem_mem (l := c) (n := i.val) (by clear * - i hcl; omega)); clear * - this; omega
   clear * - hs1 hs2 h1 h2; omega
 by_cases hle : sr ≤ _j b c; · exact Or.inr hle
 · left
   by_cases hcross : ∃ i : Fin M, 4 ≤ (b[i.val]'(by clear * - i hbl; omega)).deg ∧ ((c)[i.val]'(by clear * - i hcl; omega)).deg = 3
   · rcases hcross with ⟨i0, hbi0, hci0⟩
     have hpt2 : ∀ i : Fin M,
         1 + (((c)[i.val]'(by clear * - i hcl; omega)).deg - 2) ≤
         2 * min ((b[i.val]'(by clear * - i hbl; omega)).deg - 2) (((c)[i.val]'(by clear * - i hcl; omega)).deg - 2) +
           2 * (if (b[i.val]'(by clear * - i hbl; omega)).deg = 2 then 1 else 0) := fun i => by
       have hbi := hb_rng _ (List.getElem_mem (l := b) (n := i.val) (by clear * - i hbl; omega))
       have hci3 := hc_ge3 _ (List.getElem_mem (l := c) (n := i.val) (by clear * - i hcl; omega))
       have hci5 := hc_le5 i.val i.isLt
       by_cases hle0 : i.val ≤ i0.val
       · have hbi4 : 4 ≤ (b[i.val]'(by clear * - i hbl; omega)).deg := by
           by_cases he : i.val = i0.val; · simpa [he] using hbi0
           · have := _e hbpw (i := i.val) (j := i0.val) (by clear * - hle0 he; omega) (by clear * - i0 hbl; omega)
             clear * - this hbi0; omega
         rw [if_neg (by clear * - hbi4; omega)]; clear * - hbi hbi4 hci3 hci5; omega
       · have hci3' : ((c)[i.val]'(by clear * - i hcl; omega)).deg = 3 := by
           have := _e hcpw (i := i0.val) (j := i.val) (by clear * - hle0; omega) (by clear * - i hcl; omega)
           clear * - this hci0 hci3; omega
         clear * - hbi hci3'; split_ifs <;> omega
     have hsum2 := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpt2 i)
     simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hsum2
     rw [← hsc, ← hzip, ← hk2_sum] at hsum2
     clear * - hsum2 hsrb hle; omega
   · push Not at hcross
     have hpt1 : ∀ i : Fin M,
         1 + ((b[i.val]'(by clear * - i hbl; omega)).deg - 2) ≤
         2 * min ((b[i.val]'(by clear * - i hbl; omega)).deg - 2) (((c)[i.val]'(by clear * - i hcl; omega)).deg - 2) +
           2 * (if (b[i.val]'(by clear * - i hbl; omega)).deg = 2 then 1 else 0) := fun i => by
       have hbi := hb_rng _ (List.getElem_mem (l := b) (n := i.val) (by clear * - i hbl; omega))
       have hci3 := hc_ge3 _ (List.getElem_mem (l := c) (n := i.val) (by clear * - i hcl; omega))
       by_cases h4 : 4 ≤ (b[i.val]'(by clear * - i hbl; omega)).deg
       · have hci4 : 4 ≤ ((c)[i.val]'(by clear * - i hcl; omega)).deg := by have := hcross i h4; clear * - this hci3; omega
         rw [if_neg (by clear * - h4; omega)]; clear * - hbi h4 hci4; omega
       · clear * - hbi h4 hci3; split_ifs <;> omega
     have hsum1 := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpt1 i)
     simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hsum1
     rw [← hsb, ← hzip, ← hk2_sum] at hsum1
     clear * - hsum1 hsrc hle; omega

private lemma _aC :
   ∀ (k_steps : ℕ) {M sr b₁ c₁ Dm : ℕ} (b c : List _a)
     (_ : M ≤ k_steps) (_ : 3 ≤ M) (_ : 1 ≤ b₁) (_ : 1 ≤ c₁) (_ : 1 ≤ Dm)
     (_ : b.length = M) (_ : c.length = M),
     List.Pairwise _g b → List.Pairwise _g c →
     (∀ it ∈ b, it.valid true) → (∀ it ∈ c, it.valid false) →
     (3 ≤ (b[0]'(by omega)).deg) → ((b[0]'(by omega)).deg ≤ 5) →
     (∀ i (hi : i < M), 1 ≤ i → (b[i]'(by omega)).deg ≤ 4) →
     (∀ it ∈ c, 3 ≤ it.deg) → (4 ≤ ((c)[0]'(by omega)).deg) →
     (∀ it ∈ c, it.deg = 3 → it.ops = []) →
     (∀ it ∈ b, ∀ op ∈ it.ops, _q op = 1) →
     (∀ it ∈ c, ∀ op ∈ it.ops, 1 ≤ _q op ∧ _q op ≤ Dm) →
     (∀ z ∈ b, z.deg = 2 → z.dF = 0 ∨ ∃ w ∈ b.erase z, z.dF ≤ w.dF + 1) →
     (∀ it ∈ c, it.ops ≠ [] → ((c)[0]'(by omega)).deg ≤ it.deg + 2) →
     (3 ≤ Dm → Dm ≤ b₁ + 1) →
     (3 ≤ Dm → ∃ w ∈ b, 4 ≤ w.deg ∧ Dm - 2 ≤ w.dF) →
     (3 ≤ Dm → ∃ y ∈ c, Dm ≤ _G y) →
     (b.map _a.deg).sum = (2 * M + 1) + sr + c₁ →
     (b.map _a.deg).sum + b₁ = (c.map _a.deg).sum + c₁ →
     sr + 3 ≤ M + c₁ → sr + 3 ≤ M + b₁ →
     3 + sr + _b b ≤ M + b₁ →
     (b.filter (fun z => decide (z.deg = 2))).length ≤ b₁ →
     ∃ (bf cf : List _a) (srf Dmf : ℕ) (_ : 3 ≤ bf.length) (_ : cf.length = bf.length),
       bf.length ≤ M ∧ 1 ≤ Dmf ∧
       List.Pairwise _g bf ∧ List.Pairwise _g cf ∧
       (∀ it ∈ bf, it.valid true) ∧ (∀ it ∈ cf, it.valid false) ∧
       (3 ≤ (bf[0]'(by omega)).deg) ∧ ((bf[0]'(by omega)).deg ≤ 5) ∧
       (∀ it ∈ cf, 3 ≤ it.deg) ∧ (4 ≤ (cf[0]'(by omega)).deg) ∧
       (∀ it ∈ bf, ∀ op ∈ it.ops, _q op = 1) ∧
       (∀ it ∈ cf, ∀ op ∈ it.ops, 1 ≤ _q op ∧ _q op ≤ Dmf) ∧
       (∀ z ∈ bf, z.deg = 2 → z.dF = 0 ∨ ∃ w ∈ bf.erase z, z.dF ≤ w.dF + 1) ∧
       (∀ it ∈ cf, it.ops ≠ [] → (cf[0]'(by omega)).deg ≤ it.deg + 2) ∧
       (3 ≤ Dmf → Dmf ≤ b₁ + 1) ∧
       (3 ≤ Dmf → ∃ w ∈ bf, 4 ≤ w.deg ∧ Dmf - 2 ≤ w.dF) ∧
       (3 ≤ Dmf → ∃ y ∈ cf, Dmf ≤ _G y) ∧
       (bf.map _a.deg).sum = (2 * bf.length + 1) + srf + c₁ ∧
       (bf.map _a.deg).sum + b₁ = (cf.map _a.deg).sum + c₁ ∧
       _n bf + _c bf + _c cf = _n b + _c b + _c c ∧
       _o cf + _d bf + _d cf = _o c + _d b + _d c ∧
       srf + _i bf + _i cf = sr + _i b + _i c ∧
       (2 * bf.length + 1) + _b bf + _b cf = (2 * M + 1) + _b b + _b c ∧
       srf + 3 ≤ bf.length + c₁ ∧ srf + 3 ≤ bf.length + b₁ ∧
       3 + srf + _b bf ≤ bf.length + b₁ ∧
       (srf ≤ _j bf cf ∨ bf.length = 3) := by
 intro k_steps; induction k_steps with
 | zero => intro M _ _ _ _ _ _ hMk hM3; exfalso; clear * - hMk hM3; omega
 | succ k ih =>
   intro M sr b₁ c₁ Dm b c hMk hM3 hb1 hc1 hDm1 hbl hcl hblex hclex hb_all hc_all hb0 hb0_5 hb1_4
     hc_ge3 hc0_4 hc_3cl hb_op1 hc_ops hb_d2 hc_gap hDm_b1 hDm_b hDm_O hs1 hs2 hsrc hsrb hub_b hk2_le_b1
   by_cases hstop : sr ≤ _j b c ∨ M = 3
   · exact ⟨b, c, sr, Dm, by clear * - hM3 hbl; omega, by clear * - hbl hcl; omega, by clear * - hbl; omega,
       hDm1, hblex, hclex, hb_all, hc_all, hb0, hb0_5, hc_ge3, hc0_4, hb_op1, hc_ops, hb_d2, hc_gap,
       hDm_b1, hDm_b, hDm_O, by rw [hbl]; exact hs1, hs2, rfl, rfl, rfl, by rw [hbl],
       by rw [hbl]; exact hsrc, by rw [hbl]; exact hsrb, by rw [hbl]; exact hub_b, by rw [hbl]; exact hstop⟩
   · have hM4 : 4 ≤ M := by clear * - hM3 hstop; omega
     have hover : _j b c < sr := by clear * - hstop; omega
     have hbpw := hblex.imp (fun {a x} h => (by clear * - h; dsimp only [_g] at h; omega : a.deg ≥ x.deg))
     have hcpw := hclex.imp (fun {a x} h => (by clear * - h; dsimp only [_g] at h; omega : a.deg ≥ x.deg))
     have hb2 : ∀ it ∈ b, 2 ≤ it.deg := fun it hit => (hb_all it hit).1
                                                                                                                            
     have hc0_5 : 5 ≤ ((c)[0]'(by clear * - hM4 hcl; omega)).deg := by
       by_contra hlt5
       have hc0_eq4 : ((c)[0]'(by clear * - hM4 hcl; omega)).deg = 4 := by clear * - hc0_4 hlt5; omega
       have hc_le4 : ∀ i (hi : i < M), ((c)[i]'(by clear * - hi hcl; omega)).deg ≤ 4 := fun i hi => by
         have h1 : ((c)[i]'(by clear * - hi hcl; omega)).deg ≤ ((c)[0]'(by clear * - hM4 hcl; omega)).deg := by
           cases i with | zero => exact le_rfl | succ m => exact _e hcpw (i := 0) (j := m + 1) (Nat.zero_lt_succ m) (by clear * - hi hcl; omega)
         clear * - h1 hc0_eq4; omega
       by_cases hcross : ∃ i : Fin M, (b[i.val]'(by clear * - i hbl; omega)).deg ≤ 3 ∧ ((c)[i.val]'(by clear * - i hcl; omega)).deg = 4
       · rcases hcross with ⟨i0, hbi0, hci0⟩
         have hpos := _s c b (by clear * - hM4; omega) hcl hbl
           (fun it hit => by have := hc_ge3 it hit; omega) hb2 (by clear * - hc0_4; omega) hb0
         rw [_O c b (by clear * - hM4; omega) hcl hbl (by clear * - hc0_4; omega) hb0] at hpos
         have hsum_le1 : ∑ i : Fin M, ((b[i.val]'(by clear * - i hbl; omega)).deg - ((c)[i.val]'(by clear * - i hcl; omega)).deg) ≤ 1 := by
           obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
           rw [Fin.sum_univ_succ]; simp only [Fin.val_zero, Fin.val_succ]
           have h0 : (b[0]'(by clear * - hbl; omega)).deg - ((c)[0]'(by clear * - hcl; omega)).deg ≤ 1 := by
             have h1 : (b[0]'(by clear * - hbl; omega)).deg ≤ 5 := hb0_5
             have h2 : ((c)[0]'(by clear * - hcl; omega)).deg = 4 := hc0_eq4
             clear * - h1 h2; omega
           have htl : ∑ i : Fin m, ((b[i.val + 1]'(by clear * - i hbl; omega)).deg - ((c)[i.val + 1]'(by clear * - i hcl; omega)).deg) = 0 := by
             apply Finset.sum_eq_zero; intro i _
             by_cases hle0 : i.val + 1 ≤ i0.val
             · have hci4 : ((c)[i.val + 1]'(by clear * - i hcl; omega)).deg = 4 := by
                 have hlo : ((c)[i0.val]'(by clear * - i0 hcl; omega)).deg ≤ ((c)[i.val + 1]'(by clear * - i hcl; omega)).deg := by
                   exact _m hcpw (by clear * - hle0 ; omega) _ _
                 have hhi := hc_le4 (i.val + 1) (by clear * - i; omega)
                 clear * - hlo hhi hci0; omega
               have hbi := hb1_4 (i.val + 1) (by clear * - i; omega) (by omega)
               clear * - hbi hci4; omega
             · have hbi3 : (b[i.val + 1]'(by clear * - i hbl; omega)).deg ≤ 3 := by
                 have := _e hbpw (i := i0.val) (j := i.val + 1) (by clear * - hle0; omega) (by clear * - i hbl; omega)
                 clear * - this hbi0; omega
               have hci3 := hc_ge3 _ (List.getElem_mem (l := c) (n := i.val + 1) (by clear * - i hcl; omega))
               clear * - hbi3 hci3; omega
           rw [htl, add_zero]; exact h0
         clear * - hpos hsum_le1 hs1 hc1 hover hM4; omega
       · push Not at hcross
         have hpos := _s b c (by clear * - hM4; omega) hbl hcl hb2 (fun it hit => by have := hc_ge3 it hit; omega) hb0 (by clear * - hc0_4; omega)
         have hpt : ∀ i : Fin M, ((c)[i.val]'(by clear * - i hcl; omega)).deg - (b[i.val]'(by clear * - i hbl; omega)).deg ≤
             if (b[i.val]'(by clear * - i hbl; omega)).deg = 2 then 1 else 0 := fun i => by
           have hbi := hb2 _ (List.getElem_mem (l := b) (n := i.val) (by clear * - i hbl; omega))
           have hci3 := hc_ge3 _ (List.getElem_mem (l := c) (n := i.val) (by clear * - i hcl; omega))
           have hci4 := hc_le4 i.val i.isLt
           have hno := hcross i
           split_ifs with h2
           · have hc3 : ((c)[i.val]'(by clear * - i hcl; omega)).deg = 3 := by have := hno (by omega); clear * - this hci3 hci4; omega
             clear * - h2 hc3; omega
           · by_cases hle3 : (b[i.val]'(by clear * - i hbl; omega)).deg ≤ 3
             · have hc3 : ((c)[i.val]'(by clear * - i hcl; omega)).deg = 3 := by have := hno hle3; clear * - this hci3 hci4; omega
               clear * - hbi h2 hc3; omega
             · clear * - hle3 hci4; omega
         have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpt i)
         have hk2_eq : (b.filter (fun z => decide (z.deg = 2))).length =
             ∑ i : Fin M, if (b[i.val]'(by clear * - i hbl; omega)).deg = 2 then 1 else 0 := by
           have haux : ∀ L : List _a, (L.filter (fun z => decide (z.deg = 2))).length =
               (L.map (fun z => if z.deg = 2 then 1 else 0)).sum := by
             intro L; induction L with | nil => simp | cons a r ihr =>
               simp only [List.filter_cons, List.map_cons, List.sum_cons, decide_eq_true_eq]; split_ifs <;> (try simp only [List.length_cons]) <;> (clear * - ihr; omega)
           rw [haux b, ← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hbl]); intro i hi _; simp
         rw [← hk2_eq] at hsum
         clear * - hpos hsum hs1 hs2 hk2_le_b1 hover hM4; omega
                                                                              
     have hcm3 : ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg = 3 := by
       by_contra hne3
       have hc_ge4 : ∀ it ∈ c, 4 ≤ it.deg := fun it hit => by
         rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
         have h4 : 4 ≤ ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg := by
           have := hc_ge3 _ (List.getElem_mem (l := c) (n := M - 1) (by clear * - hM4 hcl; omega)); clear * - this hne3; omega
         by_cases he : i = M - 1; · simpa [he] using h4
         · have := _e hcpw (i := i) (j := M - 1) (by clear * - hi he hcl; omega) (by clear * - hM4 hcl; omega)
           clear * - this h4; omega
       have hble : ∀ i (hi : i < M), (b[i]'(by clear * - hi hbl; omega)).deg ≤ ((c)[i]'(by clear * - hi hcl; omega)).deg := fun i hi => by
         cases i with
         | zero => clear * - hb0_5 hc0_5; omega
         | succ m =>
           have h1 := hb1_4 (m + 1) hi (by omega)
           have h2 := hc_ge4 _ (List.getElem_mem (l := c) (n := m + 1) (by clear * - hi hcl; omega))
           clear * - h1 h2; omega
       have hlt := _Z b c (by clear * - hM4; omega) hbl hcl hb2 hb0 (by clear * - hc0_5; omega) hc1 hs1 hble
       clear * - hlt hover; omega
     have hcm_nil : ((c)[M - 1]'(by clear * - hM4 hcl; omega)).ops = [] := hc_3cl _ (List.getElem_mem _) hcm3
                                                                                      
     have hpos := _s c b (by clear * - hM4; omega) hcl hbl
       (fun it hit => by have := hc_ge3 it hit; omega) hb2 (by clear * - hc0_5; omega) hb0
     rw [_O c b (by clear * - hM4; omega) hcl hbl (by clear * - hc0_5; omega) hb0] at hpos
     have hsum_ge2 : 2 ≤ ∑ i : Fin M, ((b[i.val]'(by clear * - i hbl; omega)).deg - ((c)[i.val]'(by clear * - i hcl; omega)).deg) := by
       clear * - hpos hs1 hc1 hover hM4; omega
     have hterm_le : ∀ i : Fin M, (b[i.val]'(by clear * - i hbl; omega)).deg - ((c)[i.val]'(by clear * - i hcl; omega)).deg ≤
         if 1 ≤ i.val ∧ (b[i.val]'(by clear * - i hbl; omega)).deg = 4 then 1 else 0 := fun i => by
       by_cases hi0 : i.val = 0
       · simp only [hi0]; clear * - hb0_5 hc0_5; omega
       · have hbi := hb1_4 i.val i.isLt (by clear * - hi0; omega)
         have hci := hc_ge3 _ (List.getElem_mem (l := c) (n := i.val) (by clear * - i hcl; omega))
         clear * - hbi hci hi0; split_ifs <;> omega
     have hcard2 : 2 ≤ (Finset.univ.filter (fun i : Fin M => 1 ≤ i.val ∧ (b[i.val]'(by clear * - i hbl; omega)).deg = 4)).card := by
       have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hterm_le i)
       simp only [Finset.sum_boole, Nat.cast_id] at hs; clear * - hs hsum_ge2; omega
     rcases Finset.one_lt_card.mp (lt_of_lt_of_le (by omega) hcard2) with ⟨p1, hp1, p2, hp2, hne12⟩
     have hp1_1 : 1 ≤ p1.val := (Finset.mem_filter.mp hp1).2.1
     have hp1_4 : (b[p1.val]'(by clear * - p1 hbl; omega)).deg = 4 := (Finset.mem_filter.mp hp1).2.2
     have hp2_1 : 1 ≤ p2.val := (Finset.mem_filter.mp hp2).2.1
     have hp2_4 : (b[p2.val]'(by clear * - p2 hbl; omega)).deg = 4 := (Finset.mem_filter.mp hp2).2.2
     rcases _a7 b hbl ⟨p1, rfl⟩ with ⟨jb, hjb_eq, hjb_last⟩
     have hjb4 : (b[jb.val]'(by clear * - jb hbl; omega)).deg = 4 := by rw [hjb_eq, hp1_4]
     have hp1_le : p1.val ≤ jb.val := hjb_last p1.val p1.isLt rfl
     have hp2_le : p2.val ≤ jb.val := hjb_last p2.val p2.isLt (by rw [hp2_4, hp1_4])
     have hjb_ge2 : 2 ≤ jb.val := by
       have hne' : p1.val ≠ p2.val := fun h => hne12 (Fin.ext h)
       clear * - hp1_1 hp2_1 hp1_le hp2_le hne'; omega
     let kb : Fin M := ⟨jb.val - 1, by clear * - jb; omega⟩
     have hkb_pos : 1 ≤ kb.val := by dsimp only [kb]; clear * - hjb_ge2; omega
     have hkb4 : (b[kb.val]'(by clear * - kb hbl; omega)).deg = 4 := by
       have hlo : 4 ≤ (b[kb.val]'(by clear * - kb hbl; omega)).deg := by
         have := _e hbpw (i := kb.val) (j := jb.val) (by dsimp only [kb]; clear * - hjb_ge2; omega) (by clear * - jb hbl; omega)
         clear * - this hjb4; omega
       have hhi := hb1_4 kb.val kb.isLt hkb_pos
       clear * - hlo hhi; omega
     have hdf_jk : (b[jb.val]'(by clear * - jb hbl; omega)).dF ≤ (b[kb.val]'(by clear * - kb hbl; omega)).dF := by
       have hrel := List.pairwise_iff_getElem.mp hblex kb.val jb.val (by clear * - kb hbl; omega) (by clear * - jb hbl; omega) (by dsimp only [kb]; clear * - hjb_ge2; omega)
       dsimp only [_g] at hrel; clear * - hrel hkb4 hjb4; omega
     have hne_jk : jb ≠ kb := fun h => by have := congrArg Fin.val h; dsimp only [kb] at this; clear * - this hjb_ge2; omega
     have hsr_ge : (b[jb.val]'(by clear * - jb hbl; omega)).deg - 2 ≤ sr := by
       have h1 := _p b c (by clear * - hM4; omega) hbl hcl hb0 (by clear * - hc0_5; omega)
       have hzip : _j b c + 1 = ∑ i : Fin M, min ((b[i.val]'(by clear * - i hbl; omega)).deg - 2) (((c)[i.val]'(by clear * - i hcl; omega)).deg - 2) := by
         rw [h1, ← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hbl, hcl]); intro i hi _; simp
       have h2 : min ((b[jb.val]'(by clear * - jb hbl; omega)).deg - 2) (((c)[jb.val]'(by clear * - jb hcl; omega)).deg - 2) +
           min ((b[kb.val]'(by clear * - kb hbl; omega)).deg - 2) (((c)[kb.val]'(by clear * - kb hcl; omega)).deg - 2) ≤ _j b c + 1 := by
         rw [hzip]; have hsub := Finset.sum_le_sum_of_subset (f := fun i : Fin M => min ((b[i.val]'(by clear * - i hbl; omega)).deg - 2) (((c)[i.val]'(by clear * - i hcl; omega)).deg - 2))
           (Finset.subset_univ ({jb, kb} : Finset (Fin M)))
         rw [Finset.sum_pair hne_jk] at hsub; exact hsub
       have hcj := hc_ge3 _ (List.getElem_mem (l := c) (n := jb.val) (by clear * - jb hcl; omega))
       have hck := hc_ge3 _ (List.getElem_mem (l := c) (n := kb.val) (by clear * - kb hcl; omega))
       clear * - h2 hjb4 hkb4 hcj hck hover; omega
     let bj := b[jb.val]'(by clear * - jb hbl; omega)
     let cm := (c)[M - 1]'(by clear * - hM4 hcl; omega)
     let c0 := (c)[0]'(by clear * - hM4 hcl; omega)
     let op := S5Op.pairC bj.deg cm.deg bj.ops []
     let c0' : _a := ⟨c0.deg - (bj.deg - cm.deg), op :: c0.ops⟩
     let Dm1 := max Dm (2 + bj.u1)
     rcases _b8 (jb := jb.val) b c hM4 hDm1 hbl hcl hblex hclex hb_all hc_all hb_op1 hc_ops hb_d2
         jb.isLt ⟨kb.val, kb.isLt, fun h => hne_jk (Fin.ext h.symm), by clear * - hkb4; omega⟩
         (by rw [hcm3, hjb4]; omega) (by rw [hjb4]; clear * - hc0_5; omega)
         (by rw [hcm3, hjb4]; clear * - hc0_5; omega) hcm_nil
         (Or.inr ⟨kb, fun h => hne_jk (Fin.ext h.symm), by clear * - hkb4; omega, hdf_jk⟩)
         (fun h3 => by rcases hDm_b h3 with ⟨w, hwin, hw4, hwdf⟩; exact ⟨w, hwin, by omega, hwdf, Or.inl hw4⟩)
         hDm_O hsr_ge hs1 hs2 hsrc hsrb hub_b with
       ⟨bn, cn, hbnl, hcnl, hbnlex, hcnlex, hbn_all, hcn_all, hbn0, hcn0, hc0'_in, hbn_sub, hcn_mem,
        hbn_ms, hcn_ms, hbn_op1, hcn_ops, hcn0_le, _, hDm1_O, hs1n, hs2n, hwm, hcm, hds, hdf,
        hsrcn, hsrbn, hub_bn, _⟩
     change (bj ::ₘ (bn : Multiset _a)) = (b : Multiset _a) at hbn_ms
     change (cm ::ₘ c0 ::ₘ (cn : Multiset _a)) = (c0' ::ₘ (c : Multiset _a)) at hcn_ms
     change c0' ∈ cn at hc0'_in
     have hkb_in : b[kb.val]'(by clear * - kb hbl; omega) ∈ bn := by
       have hcnt := congrArg (fun m : Multiset _a => m.count (b[kb.val]'(by clear * - kb hbl; omega))) hbn_ms
       by_cases he : b[kb.val]'(by clear * - kb hbl; omega) = bj
       · have h2 : 2 ≤ b.count bj := by
           have haux : ∀ L : List _a, L.count bj = (L.map (fun x => if x = bj then 1 else 0)).sum := by
             intro L; induction L with | nil => simp | cons a r ihr =>
               simp only [List.count_cons, List.map_cons, List.sum_cons, beq_iff_eq]; by_cases h : a = bj <;> simp [h] <;> (clear * - ihr; omega)
           rw [haux b]
           have hfn : (List.ofFn (fun p : Fin M => if b[p.val]'(by clear * - p hbl; omega) = bj then 1 else 0)).sum =
               ∑ p : Fin M, if b[p.val]'(by clear * - p hbl; omega) = bj then 1 else 0 := by simp [List.sum_ofFn]
           rw [show List.map (fun x : _a => if x = bj then 1 else 0) b =
               List.ofFn (fun p : Fin M => if b[p.val]'(by clear * - p hbl; omega) = bj then 1 else 0) by
             apply List.ext_getElem (by simp [hbl]); intro i hi _; simp, hfn]
           have hsub := Finset.sum_le_sum_of_subset (f := fun p : Fin M => if b[p.val]'(by clear * - p hbl; omega) = bj then 1 else 0)
             (Finset.subset_univ ({jb, kb} : Finset (Fin M)))
           rw [Finset.sum_pair hne_jk] at hsub; simp only [he, ↓reduceIte] at hsub
           have hjr : b[jb.val]'(by clear * - jb hbl; omega) = bj := rfl
           rw [if_pos hjr] at hsub; clear * - hsub; omega
         simp only [he, Multiset.count_cons_self, Multiset.coe_count] at hcnt
         exact List.count_pos_iff.mp (by rw [he]; clear * - hcnt h2; omega)
       · simp only [Multiset.count_cons_of_ne he, Multiset.coe_count] at hcnt
         have hpos : 0 < b.count (b[kb.val]'(by clear * - kb hbl; omega)) := List.count_pos_iff.mpr (List.getElem_mem _)
         exact List.count_pos_iff.mp (by clear * - hcnt hpos; omega)
     have hDm1_b1 : 3 ≤ Dm1 → Dm1 ≤ b₁ + 1 := fun h3 => by
       dsimp only [Dm1] at h3 ⊢
       have hle2 := _bb b c bn bj (b[kb.val]'(by clear * - kb hbl; omega)) hcl hc_ge3 hb_op1 hbn_ms hkb_in hdf_jk hs1 hs2 hub_b
       by_cases hle' : Dm ≤ 2 + bj.u1
       · rw [max_eq_right hle']; exact hle2
       · rw [max_eq_left (by clear * - hle'; omega)] at h3 ⊢; exact hDm_b1 h3
     have hDm1_b4 : 3 ≤ Dm1 → ∃ w ∈ bn, 4 ≤ w.deg ∧ Dm1 - 2 ≤ w.dF := fun h3 => by
       dsimp only [Dm1] at h3 ⊢
       by_cases hle' : Dm ≤ 2 + bj.u1
       · have hbj_df : bj.dF = bj.u1 := by
           have h1 := _B bj (fun q hq => by rw [hb_op1 _ (List.getElem_mem _) q hq])
           have h2 := _F bj (hb_op1 _ (List.getElem_mem _)); clear * - h1 h2; omega
         exact ⟨b[kb.val]'(by clear * - kb hbl; omega), hkb_in, by omega, by rw [max_eq_right hle']; dsimp only [bj] at hbj_df ⊢; clear * - hdf_jk hbj_df; omega⟩
       · rw [max_eq_left (by clear * - hle'; omega)] at h3 ⊢
         rcases hDm_b h3 with ⟨w, hwin, hw4, hwdf⟩
         by_cases hwbj : w = bj
         · exact ⟨b[kb.val]'(by clear * - kb hbl; omega), hkb_in, by omega, by rw [hwbj] at hwdf; dsimp only [bj] at hwdf; clear * - hwdf hdf_jk; omega⟩
         · have hw_bn : w ∈ bn := by
             have hcnt := congrArg (fun m : Multiset _a => m.count w) hbn_ms
             simp only [Multiset.count_cons_of_ne hwbj, Multiset.coe_count] at hcnt
             have hpos : 0 < b.count w := List.count_pos_iff.mpr hwin
             exact List.count_pos_iff.mp (by clear * - hcnt hpos; omega)
           exact ⟨w, hw_bn, hw4, hwdf⟩
     have hbn_d2 : ∀ z ∈ bn, z.deg = 2 → z.dF = 0 ∨ ∃ w ∈ bn.erase z, z.dF ≤ w.dF + 1 := fun z hz hz2 => by
       rcases hb_d2 z (hbn_sub z hz) hz2 with h0 | ⟨w, hwin, hwle⟩
       · exact Or.inl h0
       · by_cases hwbj : w = bj
         · refine Or.inr ⟨b[kb.val]'(by clear * - kb hbl; omega), ?_, by rw [hwbj] at hwle; dsimp only [bj] at hwle; clear * - hwle hdf_jk; omega⟩
           exact (List.mem_erase_of_ne (fun h => by rw [h] at hkb4; clear * - hkb4 hz2; omega)).mpr hkb_in
         · have hcnt := congrArg (fun m : Multiset _a => m.count w) hbn_ms
           simp only [Multiset.count_cons_of_ne hwbj, Multiset.coe_count] at hcnt
           have hwin_er : w ∈ bn.erase z := by
             by_cases hwz : w = z
             · subst hwz
               have h2c : 2 ≤ b.count w := by
                 have h1 := List.count_erase_self (a := w) (l := b)
                 have hpos : 0 < (b.erase w).count w := List.count_pos_iff.mpr hwin; clear * - h1 hpos; omega
               exact List.count_pos_iff.mp (by rw [List.count_erase_self, hcnt]; clear * - h2c; omega)
             · exact (List.mem_erase_of_ne hwz).mpr (List.count_pos_iff.mp (by rw [hcnt]; exact List.count_pos_iff.mpr (List.mem_of_mem_erase hwin)))
           exact Or.inr ⟨w, hwin_er, hwle⟩
     have hc0'_ge4 : 4 ≤ c0'.deg := by dsimp only [c0', c0, bj, cm]; rw [hcm3, hjb4]; clear * - hc0_5; omega
     have hcn0_4 : 4 ≤ (cn[0]'(by clear * - hM4 hcnl; omega)).deg := by
       rcases List.getElem_of_mem hc0'_in with ⟨k0, hk0, hk0_eq⟩
       have hle : (cn[k0]'hk0).deg ≤ (cn[0]'(by clear * - hM4 hcnl; omega)).deg := by
         cases k0 with | zero => exact le_rfl | succ m => exact _e (hcnlex.imp (fun {x y} h => (by clear * - h; dsimp only [_g] at h; omega : x.deg ≥ y.deg))) (i := 0) (j := m + 1) (Nat.zero_lt_succ m) hk0
       rw [hk0_eq] at hle; clear * - hle hc0'_ge4; omega
     have hk2_eq : (bn.filter (fun z => decide (z.deg = 2))).length = (b.filter (fun z => decide (z.deg = 2))).length := by
       have h1 := congrArg (fun m : Multiset _a => (m.filter (fun z => decide (z.deg = 2))).card) hbn_ms
       have hne2 : bj.deg ≠ 2 := by dsimp only [bj]; rw [hjb4]; omega
       simp only [Multiset.filter_cons, Multiset.filter_coe, Multiset.coe_card, decide_eq_true_eq, hne2, ↓reduceIte, zero_add] at h1; exact h1
     have hbn0_5 : (bn[0]'(by clear * - hM4 hbnl; omega)).deg ≤ 5 := by
       rcases List.getElem_of_mem (hbn_sub _ (List.getElem_mem (l := bn) (n := 0) (by clear * - hM4 hbnl; omega))) with ⟨i, hi, heq⟩
       rw [← heq]; cases i with | zero => exact hb0_5 | succ m => have := hb1_4 (m + 1) (by clear * - hi hbl; omega) (by omega); omega
     have hbn1_4 : ∀ i (hi : i < M - 1), 1 ≤ i → (bn[i]'(by clear * - hi hbnl; omega)).deg ≤ 4 := fun i hi h1 => by
       have hbn_c5 : (bn.filter (fun z => decide (5 ≤ z.deg))).length ≤ 1 := by
         have h1m := congrArg (fun m : Multiset _a => (m.filter (fun z => decide (5 ≤ z.deg))).card) hbn_ms
         have hb_c5 : (b.filter (fun z => decide (5 ≤ z.deg))).length ≤ 1 := by
           have haux : ∀ (L : List _a), (∀ j (hj : j < L.length), 1 ≤ j → (L[j]'hj).deg ≤ 4) →
               (L.filter (fun z => decide (5 ≤ z.deg))).length ≤ 1 := by
             intro L hL; cases L with | nil => simp | cons a r =>
               have hr0 : (r.filter (fun z => decide (5 ≤ z.deg))).length = 0 := by
                 rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]; intro z hz
                 rcases List.getElem_of_mem hz with ⟨j, hj, rfl⟩
                 have := hL (j + 1) (by simp; exact hj) (by omega); simp only [List.getElem_cons_succ] at this; simp; clear * - this; omega
               simp only [List.filter_cons, decide_eq_true_eq]; split_ifs <;> simp [hr0]
           exact haux b (fun j hj => hb1_4 j (by rw [← hbl]; exact hj))
         simp only [Multiset.filter_cons, Multiset.filter_coe, Multiset.coe_card, decide_eq_true_eq, bj, hjb4, Multiset.card_add] at h1m
         clear * - h1m hb_c5; omega
       by_contra h5
       have h0ge5 : 5 ≤ (bn[0]'(by clear * - hM4 hbnl; omega)).deg := by
         have := _e (hbnlex.imp (fun {x y} h => (by clear * - h; dsimp only [_g] at h; omega : x.deg ≥ y.deg))) (i := 0) (j := i) (by clear * - h1; omega) (by clear * - hi hbnl; omega)
         clear * - this h5; omega
       have h2c : 2 ≤ (bn.filter (fun z => decide (5 ≤ z.deg))).length := by
         have haux : ∀ L : List _a, (L.filter (fun z => decide (5 ≤ z.deg))).length =
             (L.map (fun z => if 5 ≤ z.deg then 1 else 0)).sum := by
           intro L; induction L with | nil => simp | cons a r ihr =>
             simp only [List.filter_cons, List.map_cons, List.sum_cons, decide_eq_true_eq]
             split_ifs with h1 <;> (try simp only [List.length_cons]) <;> (clear * - ihr; omega)
         rw [haux bn]
         have hfn : (List.ofFn (fun p : Fin (M - 1) => if 5 ≤ (bn[p.val]'(by clear * - p hbnl; omega)).deg then 1 else 0)).sum =
             ∑ p : Fin (M - 1), if 5 ≤ (bn[p.val]'(by clear * - p hbnl; omega)).deg then 1 else 0 := by simp [List.sum_ofFn]
         rw [show List.map (fun z : _a => if 5 ≤ z.deg then 1 else 0) bn =
             List.ofFn (fun p : Fin (M - 1) => if 5 ≤ (bn[p.val]'(by clear * - p hbnl; omega)).deg then 1 else 0) by
           apply List.ext_getElem (by simp [hbnl]); intro p hp _; simp, hfn]
         have hsub := Finset.sum_le_sum_of_subset (f := fun p : Fin (M - 1) => if 5 ≤ (bn[p.val]'(by clear * - p hbnl; omega)).deg then 1 else 0)
           (Finset.subset_univ ({⟨0, by clear * - hM4; omega⟩, ⟨i, hi⟩} : Finset (Fin (M - 1))))
         rw [Finset.sum_pair (by intro h; have := congrArg Fin.val h; simp at this; clear * - this h1; omega)] at hsub
         simp only [h0ge5, show 5 ≤ (bn[i]'(by clear * - hi hbnl; omega)).deg by clear * - h5; omega, ↓reduceIte] at hsub
         clear * - hsub; omega
       clear * - h2c hbn_c5; omega
     rcases ih bn cn (by clear * - hMk hM4; omega) (by clear * - hM4; omega) hb1 hc1 (le_trans hDm1 (le_max_left _ _))
         hbnl hcnl hbnlex hcnlex hbn_all hcn_all hbn0 hbn0_5 hbn1_4
         (fun it hit => by rcases hcn_mem it hit with rfl | hin; { change 3 ≤ c0'.deg; clear * - hc0'_ge4; omega }; { exact hc_ge3 it hin })
         hcn0_4
         (fun it hit h3 => by rcases hcn_mem it hit with rfl | hin; { exfalso; change c0'.deg = 3 at h3; clear * - hc0'_ge4 h3; omega }; { exact hc_3cl it hin h3 })
         hbn_op1 hcn_ops hbn_d2
         (fun it hit hne => by
           rcases hcn_mem it hit with rfl | hin
           · dsimp only [c0', c0, bj, cm]; rw [hcm3, hjb4]; clear * - hcn0_le hc0_5; omega
           · have := hc_gap it hin hne; clear * - this hcn0_le; omega)
         hDm1_b1 hDm1_b4 hDm1_O hs1n hs2n hsrcn hsrbn hub_bn (by rw [hk2_eq]; exact hk2_le_b1) with
       ⟨bf, cf, srf, Dmf, hbf3, hcf_eq, hbf_le, hDmf1, hbflex, hcflex, hbf_all, hcf_all, hbf0, hbf0_5,
        hcf_ge3, hcf0_4, hbf_op1, hcf_ops, hbf_d2, hcf_gap, hDmf_b1, hDmf_b4, hDmf_O, hs1f, hs2f, hwmf, hcmf,
        hdsf, hdff, hsrcf, hsrbf, hub_bf, hstopf⟩
     exact ⟨bf, cf, srf, Dmf, hbf3, hcf_eq, by clear * - hbf_le hM4; omega, hDmf1, hbflex, hcflex, hbf_all, hcf_all,
       hbf0, hbf0_5, hcf_ge3, hcf0_4, hbf_op1, hcf_ops, hbf_d2, hcf_gap, hDmf_b1, hDmf_b4, hDmf_O, hs1f, hs2f,
       hwmf.trans hwm, hcmf.trans hcm, hdsf.trans hds, hdff.trans hdf, hsrcf, hsrbf, hub_bf, hstopf⟩

private lemma _ak :
   ∀ (k_steps : ℕ) {M sr b₁ c₁ : ℕ} (b c : List _a)
     (_ : M ≤ k_steps) (_ : 3 ≤ M) (_ : 1 ≤ b₁) (_ : 1 ≤ c₁)
     (_ : b.length = M) (_ : c.length = M),
     List.Pairwise _g b → List.Pairwise _g c →
     (∀ it ∈ b, it.valid true) → (∀ it ∈ c, it.valid false) →
     (∀ it ∈ b, _I it.ops) → (∀ it ∈ c, _I it.ops) →
     ((b[0]'(by omega)).deg = 5) →
     (∀ i (hi : i < M), 1 ≤ i → (b[i]'(by omega)).deg ≤ 4) →
     (∀ it ∈ c, 3 ≤ it.deg) → (4 ≤ ((c)[0]'(by omega)).deg) →
     (∀ it ∈ c, it.deg = 3 → it.ops = []) →
     (∀ it ∈ b, ∀ op ∈ it.ops, _q op = 1) →
     (∀ it ∈ c, ∀ op ∈ it.ops, 1 ≤ _q op ∧ _q op ≤ 2) →
     (∀ z ∈ b, z.deg = 2 → z.dF ≤ (b[0]'(by omega)).dF + 1) →
     (b.map _a.deg).sum = (2 * M + 1) + sr + c₁ →
     (b.map _a.deg).sum + b₁ = (c.map _a.deg).sum + c₁ →
     sr + 3 ≤ M + c₁ → sr + 3 ≤ M + b₁ →
     5 + (b.filter (fun z => decide (z.deg = 4 ∧ z.ops ≠ []))).length +
       (b.filter (fun z => decide (z.deg = 2 ∧ z.ops ≠ []))).length ≤ b₁ →
     b₁ < (b.filter (fun z => decide (z.deg = 2))).length →
     ∃ (bf cf : List _a) (srf : ℕ) (_ : 3 ≤ bf.length) (_ : cf.length = bf.length),
       bf.length ≤ M ∧
       List.Pairwise _g bf ∧ List.Pairwise _g cf ∧
       (∀ it ∈ bf, it.valid true) ∧ (∀ it ∈ cf, it.valid false) ∧
       (∀ it ∈ bf, _I it.ops) ∧ (∀ it ∈ cf, _I it.ops) ∧
       ((bf[0]'(by omega)).deg = 5) ∧
       (∀ i (hi : i < bf.length), 1 ≤ i → (bf[i]'hi).deg ≤ 4) ∧
       (∀ it ∈ cf, 3 ≤ it.deg) ∧ (4 ≤ (cf[0]'(by omega)).deg) ∧
       (∀ it ∈ cf, it.deg = 3 → it.ops = []) ∧
       (∀ it ∈ bf, ∀ op ∈ it.ops, _q op = 1) ∧
       (∀ it ∈ cf, ∀ op ∈ it.ops, 1 ≤ _q op ∧ _q op ≤ 2) ∧
       (∀ z ∈ bf, z.deg = 2 → z.dF ≤ (bf[0]'(by omega)).dF + 1) ∧
       (bf.map _a.deg).sum = (2 * bf.length + 1) + srf + c₁ ∧
       (bf.map _a.deg).sum + b₁ = (cf.map _a.deg).sum + c₁ ∧
       _n bf + _c bf + _c cf = _n b + _c b + _c c ∧
       _o cf + _d bf + _d cf = _o c + _d b + _d c ∧
       srf + _i bf + _i cf = sr + _i b + _i c ∧
       (2 * bf.length + 1) + _b bf + _b cf = (2 * M + 1) + _b b + _b c ∧
       srf + 3 ≤ bf.length + c₁ ∧ srf + 3 ≤ bf.length + b₁ ∧
       (srf ≤ _j bf cf ∨ bf.length = 3 ∨
         srf - _j bf cf ≤ (bf.filter (fun z => decide (z.deg = 2 ∧ z.ops = []))).length) := by
 intro k_steps; induction k_steps with
 | zero => intro M _ _ _ _ _ hMk hM3; exfalso; clear * - hMk hM3; omega
 | succ k ih =>
   intro M sr b₁ c₁ b c hMk hM3 hb1 hc1 hbl hcl hblex hclex hb_all hc_all hb_sym hc_sym
     hb0_5 hb1_4 hc_ge3 hc0_4 hc_3cl hb_op1 hc_ops hb_d2t hs1 hs2 hsrc hsrb hdirty_le hb1_lt_k2
   by_cases hstop : sr ≤ _j b c ∨ M = 3 ∨
       sr - _j b c ≤ (b.filter (fun z => decide (z.deg = 2 ∧ z.ops = []))).length
   · exact ⟨b, c, sr, by clear * - hM3 hbl; omega, by clear * - hbl hcl; omega, by clear * - hbl; omega,
       hblex, hclex, hb_all, hc_all, hb_sym, hc_sym, hb0_5, fun i hi => hb1_4 i (by rw [← hbl]; exact hi),
       hc_ge3, hc0_4, hc_3cl, hb_op1, hc_ops, hb_d2t, by rw [hbl]; exact hs1, hs2, rfl, rfl, rfl, by rw [hbl],
       by rw [hbl]; exact hsrc, by rw [hbl]; exact hsrb, by rw [hbl]; exact hstop⟩
   · have hM4 : 4 ≤ M := by clear * - hM3 hstop; omega
     have hover : _j b c < sr := by clear * - hstop; omega
     have hk2c_lt : (b.filter (fun z => decide (z.deg = 2 ∧ z.ops = []))).length < sr - _j b c := by
       clear * - hstop; omega
     have hbpw := hblex.imp (fun {a x} h => (by clear * - h; dsimp only [_g] at h; omega : a.deg ≥ x.deg))
     have hcpw := hclex.imp (fun {a x} h => (by clear * - h; dsimp only [_g] at h; omega : a.deg ≥ x.deg))
     have hb2 : ∀ it ∈ b, 2 ≤ it.deg := fun it hit => (hb_all it hit).1
     have hk2_split : (b.filter (fun z => decide (z.deg = 2 ∧ z.ops = []))).length +
         (b.filter (fun z => decide (z.deg = 2 ∧ z.ops ≠ []))).length =
         (b.filter (fun z => decide (z.deg = 2))).length := by
       have haux : ∀ L : List _a, (L.filter (fun z => decide (z.deg = 2 ∧ z.ops = []))).length +
           (L.filter (fun z => decide (z.deg = 2 ∧ z.ops ≠ []))).length =
           (L.filter (fun z => decide (z.deg = 2))).length := by
         intro L; induction L with | nil => simp | cons a r ihr =>
           simp only [List.filter_cons, decide_eq_true_eq, ne_eq] at ihr ⊢
           by_cases h2 : a.deg = 2 <;> by_cases hnil : a.ops = [] <;>
             simp only [h2, hnil, not_true_eq_false, not_false_eq_true,
               and_true, and_false, ite_true, ite_false, List.length_cons] <;> (clear * - ihr; omega)
       exact haux b
                                                                                                                             
     have hc0_5 : 5 ≤ ((c)[0]'(by clear * - hM4 hcl; omega)).deg := by
       by_contra hlt5
       have hc0_eq4 : ((c)[0]'(by clear * - hM4 hcl; omega)).deg = 4 := by clear * - hc0_4 hlt5; omega
       have hc_le4 : ∀ i (hi : i < M), ((c)[i]'(by clear * - hi hcl; omega)).deg ≤ 4 := fun i hi => by
         have h1 : ((c)[i]'(by clear * - hi hcl; omega)).deg ≤ ((c)[0]'(by clear * - hM4 hcl; omega)).deg := by
           cases i with | zero => exact le_rfl | succ m => exact _e hcpw (i := 0) (j := m + 1) (Nat.zero_lt_succ m) (by clear * - hi hcl; omega)
         clear * - h1 hc0_eq4; omega
       by_cases hcross : ∃ i : Fin M, (b[i.val]'(by clear * - i hbl; omega)).deg ≤ 3 ∧ ((c)[i.val]'(by clear * - i hcl; omega)).deg = 4
       · rcases hcross with ⟨i0, hbi0, hci0⟩
         have hpos := _s c b (by clear * - hM4; omega) hcl hbl
           (fun it hit => by have := hc_ge3 it hit; omega) hb2 (by clear * - hc0_4; omega) (by clear * - hb0_5; omega)
         rw [_O c b (by clear * - hM4; omega) hcl hbl (by clear * - hc0_4; omega) (by clear * - hb0_5; omega)] at hpos
         have hsum_le1 : ∑ i : Fin M, ((b[i.val]'(by clear * - i hbl; omega)).deg - ((c)[i.val]'(by clear * - i hcl; omega)).deg) ≤ 1 := by
           obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
           rw [Fin.sum_univ_succ]; simp only [Fin.val_zero, Fin.val_succ]
           have h0 : (b[0]'(by clear * - hbl; omega)).deg - ((c)[0]'(by clear * - hcl; omega)).deg ≤ 1 := by
             have h1 : (b[0]'(by clear * - hbl; omega)).deg = 5 := hb0_5
             have h2 : ((c)[0]'(by clear * - hcl; omega)).deg = 4 := hc0_eq4
             omega
           have htl : ∑ i : Fin m, ((b[i.val + 1]'(by clear * - i hbl; omega)).deg - ((c)[i.val + 1]'(by clear * - i hcl; omega)).deg) = 0 := by
             apply Finset.sum_eq_zero; intro i _
             by_cases hle0 : i.val + 1 ≤ i0.val
             · have hci4 : ((c)[i.val + 1]'(by clear * - i hcl; omega)).deg = 4 := by
                 have hlo : ((c)[i0.val]'(by clear * - i0 hcl; omega)).deg ≤ ((c)[i.val + 1]'(by clear * - i hcl; omega)).deg := by
                   exact _m hcpw (by clear * - hle0 ; omega) _ _
                 have hhi := hc_le4 (i.val + 1) (by clear * - i; omega)
                 clear * - hlo hhi hci0; omega
               have hbi := hb1_4 (i.val + 1) (by clear * - i; omega) (by omega)
               clear * - hbi hci4; omega
             · have hbi3 : (b[i.val + 1]'(by clear * - i hbl; omega)).deg ≤ 3 := by
                 have := _e hbpw (i := i0.val) (j := i.val + 1) (by clear * - hle0; omega) (by clear * - i hbl; omega)
                 clear * - this hbi0; omega
               have hci3 := hc_ge3 _ (List.getElem_mem (l := c) (n := i.val + 1) (by clear * - i hcl; omega))
               clear * - hbi3 hci3; omega
           rw [htl, add_zero]; exact h0
         clear * - hpos hsum_le1 hs1 hc1 hover hM4; omega
       · push Not at hcross
         have hpos := _s b c (by clear * - hM4; omega) hbl hcl hb2 (fun it hit => by have := hc_ge3 it hit; omega) (by clear * - hb0_5; omega) (by clear * - hc0_4; omega)
         have hpt : ∀ i : Fin M, ((c)[i.val]'(by clear * - i hcl; omega)).deg - (b[i.val]'(by clear * - i hbl; omega)).deg ≤
             if (b[i.val]'(by clear * - i hbl; omega)).deg = 2 then 1 else 0 := fun i => by
           have hbi := hb2 _ (List.getElem_mem (l := b) (n := i.val) (by clear * - i hbl; omega))
           have hci3 := hc_ge3 _ (List.getElem_mem (l := c) (n := i.val) (by clear * - i hcl; omega))
           have hci4 := hc_le4 i.val i.isLt
           have hno := hcross i
           split_ifs with h2
           · have hc3 : ((c)[i.val]'(by clear * - i hcl; omega)).deg = 3 := by have := hno (by omega); clear * - this hci3 hci4; omega
             clear * - h2 hc3; omega
           · by_cases hle3 : (b[i.val]'(by clear * - i hbl; omega)).deg ≤ 3
             · have hc3 : ((c)[i.val]'(by clear * - i hcl; omega)).deg = 3 := by have := hno hle3; clear * - this hci3 hci4; omega
               clear * - hbi h2 hc3; omega
             · clear * - hle3 hci4; omega
         have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpt i)
         have hk2_eq : (b.filter (fun z => decide (z.deg = 2))).length =
             ∑ i : Fin M, if (b[i.val]'(by clear * - i hbl; omega)).deg = 2 then 1 else 0 := by
           have haux : ∀ L : List _a, (L.filter (fun z => decide (z.deg = 2))).length =
               (L.map (fun z => if z.deg = 2 then 1 else 0)).sum := by
             intro L; induction L with | nil => simp | cons a r ihr =>
               simp only [List.filter_cons, List.map_cons, List.sum_cons, decide_eq_true_eq]; split_ifs <;> (try simp only [List.length_cons]) <;> (clear * - ihr; omega)
           rw [haux b, ← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hbl]); intro i hi _; simp
         rw [← hk2_eq] at hsum
         clear * - hpos hsum hs1 hs2 hk2_split hdirty_le hk2c_lt hover hM4; omega
                                        
     have hcm3 : ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg = 3 := by
       by_contra hne3
       have hc_ge4 : ∀ it ∈ c, 4 ≤ it.deg := fun it hit => by
         rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
         have h4 : 4 ≤ ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg := by
           have := hc_ge3 _ (List.getElem_mem (l := c) (n := M - 1) (by clear * - hM4 hcl; omega)); clear * - this hne3; omega
         by_cases he : i = M - 1; · simpa [he] using h4
         · have := _e hcpw (i := i) (j := M - 1) (by clear * - hi he hcl; omega) (by clear * - hM4 hcl; omega)
           clear * - this h4; omega
       have hble : ∀ i (hi : i < M), (b[i]'(by clear * - hi hbl; omega)).deg ≤ ((c)[i]'(by clear * - hi hcl; omega)).deg := fun i hi => by
         cases i with
         | zero => clear * - hb0_5 hc0_5; omega
         | succ m =>
           have h1 := hb1_4 (m + 1) hi (by omega)
           have h2 := hc_ge4 _ (List.getElem_mem (l := c) (n := m + 1) (by clear * - hi hcl; omega))
           clear * - h1 h2; omega
       have hlt := _Z b c (by clear * - hM4; omega) hbl hcl hb2 (by clear * - hb0_5; omega) (by clear * - hc0_5; omega) hc1 hs1 hble
       clear * - hlt hover; omega
     have hcm_nil : ((c)[M - 1]'(by clear * - hM4 hcl; omega)).ops = [] := hc_3cl _ (List.getElem_mem _) hcm3
                                                                                  
     have hpos := _s c b (by clear * - hM4; omega) hcl hbl
       (fun it hit => by have := hc_ge3 it hit; omega) hb2 (by clear * - hc0_5; omega) (by clear * - hb0_5; omega)
     rw [_O c b (by clear * - hM4; omega) hcl hbl (by clear * - hc0_5; omega) (by clear * - hb0_5; omega)] at hpos
     have hk4_ge : (sr - _j b c) + c₁ ≤ (b.filter (fun z => decide (z.deg = 4))).length := by
       have hpt : ∀ i : Fin M, (b[i.val]'(by clear * - i hbl; omega)).deg - ((c)[i.val]'(by clear * - i hcl; omega)).deg ≤
           if (b[i.val]'(by clear * - i hbl; omega)).deg = 4 then 1 else 0 := fun i => by
         by_cases hi0 : i.val = 0
         · simp only [hi0, hb0_5, show (5 : ℕ) ≠ 4 by omega, ↓reduceIte]; clear * - hb0_5 hc0_5; omega
         · have hbi := hb1_4 i.val i.isLt (by clear * - hi0; omega)
           have hci := hc_ge3 _ (List.getElem_mem (l := c) (n := i.val) (by clear * - i hcl; omega))
           clear * - hbi hci hi0; split_ifs <;> omega
       have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpt i)
       have hk4_eq : (b.filter (fun z => decide (z.deg = 4))).length =
           ∑ i : Fin M, if (b[i.val]'(by clear * - i hbl; omega)).deg = 4 then 1 else 0 := by
         have haux : ∀ L : List _a, (L.filter (fun z => decide (z.deg = 4))).length =
             (L.map (fun z => if z.deg = 4 then 1 else 0)).sum := by
           intro L; induction L with | nil => simp | cons a r ihr =>
             simp only [List.filter_cons, List.map_cons, List.sum_cons, decide_eq_true_eq]
             split_ifs with h1 <;> (try simp only [List.length_cons]) <;> (clear * - ihr; omega)
         rw [haux b, ← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hbl]); intro i hi _; simp
       rw [← hk4_eq] at hsum; clear * - hpos hsum hs1 hover hM4; omega
     have hk4_split : (b.filter (fun z => decide (z.deg = 4 ∧ z.ops = []))).length +
         (b.filter (fun z => decide (z.deg = 4 ∧ z.ops ≠ []))).length =
         (b.filter (fun z => decide (z.deg = 4))).length := by
       have haux : ∀ L : List _a, (L.filter (fun z => decide (z.deg = 4 ∧ z.ops = []))).length +
           (L.filter (fun z => decide (z.deg = 4 ∧ z.ops ≠ []))).length =
           (L.filter (fun z => decide (z.deg = 4))).length := by
         intro L; induction L with | nil => simp | cons a r ihr =>
           simp only [List.filter_cons, decide_eq_true_eq, ne_eq] at ihr ⊢
           by_cases h4 : a.deg = 4 <;> by_cases hnil : a.ops = [] <;>
             simp only [h4, hnil, not_true_eq_false, not_false_eq_true,
               and_true, and_false, ite_true, ite_false, List.length_cons] <;> (clear * - ihr; omega)
       exact haux b
     have hcl4_pos : 0 < (b.filter (fun z => decide (z.deg = 4 ∧ z.ops = []))).length := by
       clear * - hk4_ge hk4_split hk2c_lt hk2_split hdirty_le hb1_lt_k2 hc1; omega
     rcases List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos hcl4_pos) with ⟨z4, hz4⟩
     have hz4_in := (List.mem_filter.mp hz4).1
     have hz4_p : z4.deg = 4 ∧ z4.ops = [] := by simpa using (List.mem_filter.mp hz4).2
     rcases List.getElem_of_mem hz4_in with ⟨jb, hjb_lt, hjb_eq⟩
     have hjbM : jb < M := by clear * - hjb_lt hbl; omega
     have hjb4 : (b[jb]'hjb_lt).deg = 4 := by rw [hjb_eq]; exact hz4_p.1
     have hjb_nil : (b[jb]'hjb_lt).ops = [] := by rw [hjb_eq]; exact hz4_p.2
     have hjb_pos : 1 ≤ jb := by
       by_contra h0; have hje : jb = 0 := by omega
       have : (b[0]'(by clear * - hM4 hbl; omega)).deg = 4 := by simpa [hje] using hjb4
       clear * - this hb0_5; omega
     have hsr_ge : (b[jb]'hjb_lt).deg - 2 ≤ sr := by
       have h1 := _p b c (by clear * - hM4; omega) hbl hcl (by clear * - hb0_5; omega) (by clear * - hc0_5; omega)
       have hzip : _j b c + 1 = ∑ i : Fin M, min ((b[i.val]'(by clear * - i hbl; omega)).deg - 2) (((c)[i.val]'(by clear * - i hcl; omega)).deg - 2) := by
         rw [h1, ← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hbl, hcl]); intro i hi _; simp
       have h0 : min ((b[0]'(by clear * - hM4 hbl; omega)).deg - 2) (((c)[0]'(by clear * - hM4 hcl; omega)).deg - 2) ≤ _j b c + 1 := by
         rw [hzip]; exact Finset.single_le_sum (f := fun i : Fin M => min ((b[i.val]'(by clear * - i hbl; omega)).deg - 2) (((c)[i.val]'(by clear * - i hcl; omega)).deg - 2)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨0, by clear * - hM4; omega⟩)
       rw [hjb4]; clear * - h0 hb0_5 hc0_5 hover; omega
     let c0' : _a := ⟨((c)[0]'(by clear * - hM4 hcl; omega)).deg - 1, S5Op.pairC 4 3 [] [] :: ((c)[0]'(by clear * - hM4 hcl; omega)).ops⟩
     rcases _a3 (jb := jb) (hc := 0) (jc := M - 1) b c hM4 hbl hcl hb_all hc_all
         hjbM (by clear * - hM4; omega) (by clear * - hM4; omega) (by clear * - hM4; omega)
         ⟨0, by clear * - hM4; omega, by clear * - hjb_pos; omega, by clear * - hb0_5; omega⟩
         (Or.inl (by rw [hjb4, hcm3]; clear * - hc0_5; omega))
         (by rw [hjb4, hcm3]; omega) (by rw [hjb4, hcm3]; clear * - hc0_5; omega) hsr_ge hs1 hs2 hsrc hsrb with
       ⟨bn, cn, hbnl, hcnl, hbnlex, hbn_all, hbn0, hcnlex, hcn_all, hcn0, hc0'_in,
        hbn_ms, hcn_ms, hs1n, hs2n, hwm, hcm, hds, hdf, hsrcn, hsrbn⟩
     have hcn_ms' : (((c)[M - 1]'(by clear * - hM4 hcl; omega)) ::ₘ ((c)[0]'(by clear * - hM4 hcl; omega)) ::ₘ (cn : Multiset _a)) =
         (c0' ::ₘ (c : Multiset _a)) := by
       simpa [c0', hjb4, hcm3, hjb_nil, hcm_nil] using hcn_ms
     have hbn_sub : ∀ it ∈ bn, it ∈ b := fun it hit => by
       have hm : it ∈ ((b[jb]'hjb_lt) ::ₘ (bn : Multiset _a)) := by simp [hit]
       rw [hbn_ms] at hm; exact Multiset.mem_coe.mp hm
     have hcn_mem : ∀ it ∈ cn, it = c0' ∨ it ∈ c := fun it hit => by
       have hm : it ∈ (((c)[M - 1]'(by clear * - hM4 hcl; omega)) ::ₘ ((c)[0]'(by clear * - hM4 hcl; omega)) ::ₘ (cn : Multiset _a)) := by simp [hit]
       rw [hcn_ms'] at hm; rcases Multiset.mem_cons.mp hm with rfl | hin; exact Or.inl rfl; exact Or.inr (Multiset.mem_coe.mp hin)
     have hb0_in_bn : b[0]'(by clear * - hM4 hbl; omega) ∈ bn := by
       have hne : b[0]'(by clear * - hM4 hbl; omega) ≠ b[jb]'hjb_lt := fun h => by
         have := congrArg _a.deg h; rw [hb0_5, hjb4] at this; omega
       have hcnt := congrArg (fun m : Multiset _a => m.count (b[0]'(by clear * - hM4 hbl; omega))) hbn_ms
       simp only [Multiset.count_cons_of_ne hne, Multiset.coe_count] at hcnt
       have hpos0 : 0 < b.count (b[0]'(by clear * - hM4 hbl; omega)) := List.count_pos_iff.mpr (List.getElem_mem _)
       exact List.count_pos_iff.mp (by rw [hcnt]; exact hpos0)
     have hbn0_eq : bn[0]'(by clear * - hM4 hbnl; omega) = b[0]'(by clear * - hM4 hbl; omega) := by
       have hbn_c5 : (bn.filter (fun z => decide (z.deg = 5))).length = 1 := by
         have h1m := congrArg (fun m : Multiset _a => (m.filter (fun z => decide (z.deg = 5))).card) hbn_ms
         have hb_c5 : (b.filter (fun z => decide (z.deg = 5))).length = 1 := by
           cases hbq : b with | nil => simp [hbq] at hbl; omega | cons a r =>
             have ha5 : a.deg = 5 := by simpa [hbq] using hb0_5
             have hr0 : (r.filter (fun z => decide (z.deg = 5))).length = 0 := by
               rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]; intro z hz
               rcases List.getElem_of_mem hz with ⟨j, hj, rfl⟩
               have := hb1_4 (j + 1) (by rw [← hbl, hbq]; simp; exact hj) (by omega)
               simp [hbq] at this; simp; omega
             simp [ha5, hr0]
         simp only [Multiset.filter_cons, Multiset.filter_coe, Multiset.coe_card, decide_eq_true_eq, hjb4, show (4 : ℕ) ≠ 5 by omega, ↓reduceIte, zero_add] at h1m
         rw [h1m, hb_c5]
       rcases List.getElem_of_mem hb0_in_bn with ⟨k0, hk0, hk0_eq⟩
       cases k0 with
       | zero => exact hk0_eq
       | succ m =>
         exfalso
         have h0_5 : (bn[0]'(by clear * - hM4 hbnl; omega)).deg = 5 := by
           have hge := _e (hbnlex.imp (fun {x y} h => (by clear * - h; dsimp only [_g] at h; omega : x.deg ≥ y.deg))) (i := 0) (j := m + 1) (Nat.zero_lt_succ m) hk0
           have hle : (bn[0]'(by clear * - hM4 hbnl; omega)).deg ≤ 5 := by
             rcases List.getElem_of_mem (hbn_sub _ (List.getElem_mem (l := bn) (n := 0) (by clear * - hM4 hbnl; omega))) with ⟨j, hj, hjq⟩
             rw [← hjq]; cases j with | zero => omega | succ r => have := hb1_4 (r + 1) (by clear * - hj hbl; omega) (by omega); omega
           rw [hk0_eq, hb0_5] at hge; clear * - hge hle; omega
         have h2c : 2 ≤ (bn.filter (fun z => decide (z.deg = 5))).length := by
           have haux : ∀ L : List _a, (L.filter (fun z => decide (z.deg = 5))).length =
               (L.map (fun z => if z.deg = 5 then 1 else 0)).sum := by
             intro L; induction L with | nil => simp | cons a r ihr =>
               simp only [List.filter_cons, List.map_cons, List.sum_cons, decide_eq_true_eq]; split_ifs <;> (try simp only [List.length_cons]) <;> (clear * - ihr; omega)
           rw [haux bn]
           have hfn : (List.ofFn (fun p : Fin (M - 1) => if (bn[p.val]'(by clear * - p hbnl; omega)).deg = 5 then 1 else 0)).sum =
               ∑ p : Fin (M - 1), if (bn[p.val]'(by clear * - p hbnl; omega)).deg = 5 then 1 else 0 := by simp [List.sum_ofFn]
           rw [show List.map (fun z : _a => if z.deg = 5 then 1 else 0) bn =
               List.ofFn (fun p : Fin (M - 1) => if (bn[p.val]'(by clear * - p hbnl; omega)).deg = 5 then 1 else 0) by
             apply List.ext_getElem (by simp [hbnl]); intro p hp _; simp, hfn]
           have hsub := Finset.sum_le_sum_of_subset (f := fun p : Fin (M - 1) => if (bn[p.val]'(by clear * - p hbnl; omega)).deg = 5 then 1 else 0)
             (Finset.subset_univ ({⟨0, by clear * - hM4; omega⟩, ⟨m + 1, by clear * - hk0 hbnl; omega⟩} : Finset (Fin (M - 1))))
           rw [Finset.sum_pair (by intro h; have := congrArg Fin.val h; simp at this)] at hsub
           simp only [h0_5, hk0_eq, hb0_5, ↓reduceIte] at hsub; clear * - hsub; omega
         clear * - h2c hbn_c5; omega
     have hbn1_4 : ∀ i (hi : i < M - 1), 1 ≤ i → (bn[i]'(by clear * - hi hbnl; omega)).deg ≤ 4 := fun i hi h1 => by
       have hbn_c5 : (bn.filter (fun z => decide (5 ≤ z.deg))).length ≤ 1 := by
         have h1m := congrArg (fun m : Multiset _a => (m.filter (fun z => decide (5 ≤ z.deg))).card) hbn_ms
         have hb_c5 : (b.filter (fun z => decide (5 ≤ z.deg))).length ≤ 1 := by
           cases hbq : b with | nil => simp [hbq] at hbl; omega | cons a r =>
             have hr0 : (r.filter (fun z => decide (5 ≤ z.deg))).length = 0 := by
               rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]; intro z hz
               rcases List.getElem_of_mem hz with ⟨j, hj, rfl⟩
               have := hb1_4 (j + 1) (by rw [← hbl, hbq]; simp; exact hj) (by omega)
               simp [hbq] at this; simp; omega
             simp only [List.filter_cons, decide_eq_true_eq]; split_ifs <;> simp [hr0]
         simp only [Multiset.filter_cons, Multiset.filter_coe, Multiset.coe_card, decide_eq_true_eq, hjb4, Multiset.card_add] at h1m
         clear * - h1m hb_c5; omega
       by_contra h5
       have h0ge5 : 5 ≤ (bn[0]'(by clear * - hM4 hbnl; omega)).deg := by rw [hbn0_eq, hb0_5]
       have h2c : 2 ≤ (bn.filter (fun z => decide (5 ≤ z.deg))).length := by
         have haux : ∀ L : List _a, (L.filter (fun z => decide (5 ≤ z.deg))).length =
             (L.map (fun z => if 5 ≤ z.deg then 1 else 0)).sum := by
           intro L; induction L with | nil => simp | cons a r ihr =>
             simp only [List.filter_cons, List.map_cons, List.sum_cons, decide_eq_true_eq]
             split_ifs with h1 <;> (try simp only [List.length_cons]) <;> (clear * - ihr; omega)
         rw [haux bn]
         have hfn : (List.ofFn (fun p : Fin (M - 1) => if 5 ≤ (bn[p.val]'(by clear * - p hbnl; omega)).deg then 1 else 0)).sum =
             ∑ p : Fin (M - 1), if 5 ≤ (bn[p.val]'(by clear * - p hbnl; omega)).deg then 1 else 0 := by simp [List.sum_ofFn]
         rw [show List.map (fun z : _a => if 5 ≤ z.deg then 1 else 0) bn =
             List.ofFn (fun p : Fin (M - 1) => if 5 ≤ (bn[p.val]'(by clear * - p hbnl; omega)).deg then 1 else 0) by
           apply List.ext_getElem (by simp [hbnl]); intro p hp _; simp, hfn]
         have hsub := Finset.sum_le_sum_of_subset (f := fun p : Fin (M - 1) => if 5 ≤ (bn[p.val]'(by clear * - p hbnl; omega)).deg then 1 else 0)
           (Finset.subset_univ ({⟨0, by clear * - hM4; omega⟩, ⟨i, hi⟩} : Finset (Fin (M - 1))))
         rw [Finset.sum_pair (by intro h; have := congrArg Fin.val h; simp at this; clear * - this h1; omega)] at hsub
         simp only [h0ge5, show 5 ≤ (bn[i]'(by clear * - hi hbnl; omega)).deg by clear * - h5; omega, ↓reduceIte] at hsub
         clear * - hsub; omega
       clear * - h2c hbn_c5; omega
     have hc0'_ge4 : 4 ≤ c0'.deg := by dsimp only [c0']; clear * - hc0_5; omega
     have hcn0_4 : 4 ≤ (cn[0]'(by clear * - hM4 hcnl; omega)).deg := by
       rcases List.getElem_of_mem (by simpa [c0', hjb4, hcm3, hjb_nil, hcm_nil] using hc0'_in : c0' ∈ cn) with ⟨k0, hk0, hk0_eq⟩
       have hle : (cn[k0]'hk0).deg ≤ (cn[0]'(by clear * - hM4 hcnl; omega)).deg := by
         cases k0 with | zero => exact le_rfl | succ m => exact _e (hcnlex.imp (fun {x y} h => (by clear * - h; dsimp only [_g] at h; omega : x.deg ≥ y.deg))) (i := 0) (j := m + 1) (Nat.zero_lt_succ m) hk0
       rw [hk0_eq] at hle; clear * - hle hc0'_ge4; omega
     have hd4_eq : (bn.filter (fun z => decide (z.deg = 4 ∧ z.ops ≠ []))).length = (b.filter (fun z => decide (z.deg = 4 ∧ z.ops ≠ []))).length := by
       have h1 := congrArg (fun m : Multiset _a => (m.filter (fun z => decide (z.deg = 4 ∧ z.ops ≠ []))).card) hbn_ms
       simp only [Multiset.filter_cons, Multiset.filter_coe, Multiset.coe_card, decide_eq_true_eq, hjb_nil, ne_eq, not_true_eq_false, and_false, ↓reduceIte, zero_add] at h1; exact h1
     have hd2_eq : (bn.filter (fun z => decide (z.deg = 2 ∧ z.ops ≠ []))).length = (b.filter (fun z => decide (z.deg = 2 ∧ z.ops ≠ []))).length := by
       have h1 := congrArg (fun m : Multiset _a => (m.filter (fun z => decide (z.deg = 2 ∧ z.ops ≠ []))).card) hbn_ms
       simp only [Multiset.filter_cons, Multiset.filter_coe, Multiset.coe_card, decide_eq_true_eq, hjb4, show (4 : ℕ) ≠ 2 by omega, false_and, ↓reduceIte, zero_add] at h1; exact h1
     have hk2_eq : (bn.filter (fun z => decide (z.deg = 2))).length = (b.filter (fun z => decide (z.deg = 2))).length := by
       have h1 := congrArg (fun m : Multiset _a => (m.filter (fun z => decide (z.deg = 2))).card) hbn_ms
       simp only [Multiset.filter_cons, Multiset.filter_coe, Multiset.coe_card, decide_eq_true_eq, hjb4, show (4 : ℕ) ≠ 2 by omega, ↓reduceIte, zero_add] at h1; exact h1
     rcases ih bn cn (by clear * - hMk hM4; omega) (by clear * - hM4; omega) hb1 hc1 hbnl hcnl
         hbnlex hcnlex hbn_all hcn_all (fun it hit => hb_sym it (hbn_sub it hit))
         (fun it hit => by
           rcases hcn_mem it hit with rfl | hin
           · exact ⟨⟨trivial, trivial⟩, hc_sym _ (List.getElem_mem _)⟩
           · exact hc_sym it hin)
         (by rw [hbn0_eq]; exact hb0_5) hbn1_4
         (fun it hit => by rcases hcn_mem it hit with rfl | hin; { clear * - hc0'_ge4; omega }; { exact hc_ge3 it hin })
         hcn0_4
         (fun it hit h3 => by rcases hcn_mem it hit with rfl | hin; { exfalso; clear * - hc0'_ge4 h3; omega }; { exact hc_3cl it hin h3 })
         (fun it hit => hb_op1 it (hbn_sub it hit))
         (fun it hit op hop => by
           rcases hcn_mem it hit with rfl | hin
           · rcases List.mem_cons.mp hop with rfl | hr
             · simp [_q, _t]
             · exact hc_ops _ (List.getElem_mem _) op hr
           · exact hc_ops it hin op hop)
         (fun z hz hz2 => by rw [hbn0_eq]; exact hb_d2t z (hbn_sub z hz) hz2)
         hs1n hs2n hsrcn hsrbn (by rw [hd4_eq, hd2_eq]; exact hdirty_le) (by rw [hk2_eq]; exact hb1_lt_k2) with
       ⟨bf, cf, srf, hbf3, hcf_eq, hbf_le, hbflex, hcflex, hbf_all, hcf_all, hbf_sym, hcf_sym,
        hbf0_5, hbf1_4, hcf_ge3, hcf0_4, hcf_3cl, hbf_op1, hcf_ops, hbf_d2t, hs1f, hs2f, hwmf, hcmf,
        hdsf, hdff, hsrcf, hsrbf, hstopf⟩
     exact ⟨bf, cf, srf, hbf3, hcf_eq, by clear * - hbf_le hM4; omega, hbflex, hcflex, hbf_all, hcf_all,
       hbf_sym, hcf_sym, hbf0_5, hbf1_4, hcf_ge3, hcf0_4, hcf_3cl, hbf_op1, hcf_ops, hbf_d2t, hs1f, hs2f,
       hwmf.trans hwm, hcmf.trans hcm, hdsf.trans hds, hdff.trans hdf, hsrcf, hsrbf, hstopf⟩

private def _k (w : Bool) (r : ℕ × List ℕ) : _a :=
 ⟨r.1, r.2.map (fun x => if w then S5Op.attachC x [] else S5Op.attachW x [])⟩

private lemma _r (w : Bool) (r : ℕ × List ℕ) :
   let it := _k w r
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
     _t ops = xs.length ∧
     (ops.filter (fun op => decide (_q op = 1))).length = xs.length ∧
     _W ops = (xs.map (· - 1)).sum ∧
     (w = true → _J ops = xs.sum ∧ _v ops = 0 ∧ _w ops = (xs : Multiset ℕ)) ∧
     (w = false → _N ops = xs.sum ∧ _v ops = (xs : Multiset ℕ) ∧ _w ops = 0) ∧
     ((∀ x ∈ xs, 2 ≤ x) → _y w ops) ∧
     (∀ op ∈ ops, if w then ∃ x, op = S5Op.attachC x [] else ∃ x, op = S5Op.attachW x []) := by
   intro xs
   cases w
   · induction xs with
     | nil =>
       refine ⟨by simp, rfl, rfl, rfl, (fun h => by cases h), (fun _ => ⟨rfl, rfl, rfl⟩), fun _ => trivial, fun _ h => by simp at h⟩
     | cons x tl ih =>
       rcases ih with ⟨_, h1, h2, h3, _, h5, h6, h7⟩
       refine ⟨by simp,
         by simp only [List.map_cons, Bool.false_eq_true, ↓reduceIte, _t, _q, add_zero, List.length_cons] at h1 ⊢; omega,
         by simp only [List.map_cons, Bool.false_eq_true, ↓reduceIte, List.filter_cons, _q, _t, add_zero, decide_true, List.length_cons] at h2 ⊢; exact congrArg (· + 1) h2,
         by simp only [List.map_cons, Bool.false_eq_true, ↓reduceIte, _W, _aM, add_zero, List.sum_cons] at h3 ⊢; exact congrArg ((x - 1) + ·) h3,
         (fun h => by cases h),
         (fun _ => by
           rcases h5 rfl with ⟨a, b, c⟩
           simp only [Bool.false_eq_true, ↓reduceIte] at a b c
           exact ⟨by simp only [List.map_cons, Bool.false_eq_true, ↓reduceIte, _N, _ae, List.sum_cons, a],
             by simp only [List.map_cons, Bool.false_eq_true, ↓reduceIte, _v, _R, _J, add_zero, b]; simp,
             by simp only [List.map_cons, Bool.false_eq_true, ↓reduceIte, _w, _S, zero_add, c]⟩),
         (fun hall => by
           simp only [List.map_cons, Bool.false_eq_true, ↓reduceIte, _y, S5Op.isW, _a6, true_and]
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
         by simp only [List.map_cons, ↓reduceIte, _t, _q, add_zero, List.length_cons] at h1 ⊢; omega,
         by simp only [List.map_cons, ↓reduceIte, List.filter_cons, _q, _t, add_zero, decide_true, List.length_cons] at h2 ⊢; exact congrArg (· + 1) h2,
         by simp only [List.map_cons, ↓reduceIte, _W, _aM, add_zero, List.sum_cons] at h3 ⊢; exact congrArg ((x - 1) + ·) h3,
         (fun _ => by
           rcases h4 rfl with ⟨a, b, c⟩
           simp only [↓reduceIte] at a b c
           exact ⟨by simp only [List.map_cons, ↓reduceIte, _J, _ad, List.sum_cons, a],
             by simp only [List.map_cons, ↓reduceIte, _v, _R, zero_add, b],
             by simp only [List.map_cons, ↓reduceIte, _w, _S, _N, add_zero, c]; simp⟩),
         (fun h => by cases h),
         (fun hall => by
           simp only [List.map_cons, ↓reduceIte, _y, S5Op.isW, _a6, true_and]
           exact ⟨⟨hall x (by simp), trivial⟩, h6 (fun y hy => hall y (by simp [hy]))⟩),
         (fun op hop => by
           simp only [List.map_cons, ↓reduceIte, List.mem_cons] at hop
           rcases hop with rfl | htl
           · exact ⟨x, rfl⟩
           · exact h7 op htl)⟩
 rcases hops r.2 with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
 exact ⟨rfl, h0, h1, h2, h3, fun hw => by rcases h4 hw with ⟨a, b, c⟩; exact ⟨by simp [_k, _a.dbw, a], b, c⟩,
   fun hw => by rcases h5 hw with ⟨a, b, c⟩; exact ⟨by simp [_k, _a.dbc, a], b, c⟩,
   fun h2r hall => ⟨h2r, h6 hall⟩, h7⟩

private lemma _aP (w : Bool) (L : List (ℕ × List ℕ)) :
   let I := L.map (_k w)
   I.length = L.length ∧
   I.map _a.deg = L.map (·.1) ∧
   _b I = (L.map (·.2.length)).sum ∧
   _A I = (L.map (·.2.length)).sum ∧
   _i I = (L.map (fun r => (r.2.map (· - 1)).sum)).sum ∧
   (w = true → _n I = (L.map (fun r => r.1 + r.2.sum) : Multiset ℕ) ∧ _c I = 0 ∧
     _d I = (L.map (fun r => (r.2 : Multiset ℕ))).sum) ∧
   (w = false → _o I = (L.map (fun r => r.1 + r.2.sum) : Multiset ℕ) ∧
     _c I = (L.map (fun r => (r.2 : Multiset ℕ))).sum ∧ _d I = 0) := by
 induction L with
 | nil =>
   refine ⟨rfl, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl, rfl⟩, fun _ => ⟨rfl, rfl, rfl⟩⟩
 | cons a r ih =>
   rcases ih with ⟨h1, h2, h3, hu, h4, h5, h6⟩
   rcases _r w a with ⟨pa1, _, pa2, pau, pa4, pa5, pa6, _, _⟩
   refine ⟨by simp only [List.length_map],
     by simp only [List.map_cons, pa1]; exact congrArg (a.1 :: ·) h2,
     by simp only [List.map_cons, _b, List.sum_cons, pa2]; exact congrArg (a.2.length + ·) h3,
     by simp only [List.map_cons, _A, List.sum_cons, pau]; exact congrArg (a.2.length + ·) hu,
     by simp only [List.map_cons, _i, List.sum_cons, pa4]; exact congrArg ((a.2.map (· - 1)).sum + ·) h4,
     fun hw => by
       rcases h5 hw with ⟨a1, a2, a3⟩; rcases pa5 hw with ⟨b1, b2, b3⟩
       exact ⟨by simp only [List.map_cons, _n, b1]; exact congrArg ((a.1 + a.2.sum) ::ₘ ·) a1,
         by simp only [List.map_cons, _c, List.sum_cons, b2, zero_add]; exact a2,
         by simp only [List.map_cons, _d, List.sum_cons, b3]; exact congrArg ((a.2 : Multiset ℕ) + ·) a3⟩,
     fun hw => by
       rcases h6 hw with ⟨a1, a2, a3⟩; rcases pa6 hw with ⟨b1, b2, b3⟩
       exact ⟨by simp only [List.map_cons, _o, b1]; exact congrArg ((a.1 + a.2.sum) ::ₘ ·) a1,
         by simp only [List.map_cons, _c, List.sum_cons, b2]; exact congrArg ((a.2 : Multiset ℕ) + ·) a2,
         by simp only [List.map_cons, _d, List.sum_cons, b3, zero_add]; exact a3⟩⟩

private lemma _bc {α : Type*} (L : List α) (d : α) (h : 0 < L.length) :
   L.headD d = L[0]'h := by cases L with | nil => simp at h | cons _ _ => rfl

private lemma _b3 {α : Type*} (L : List α) (d : α) (h : 0 < L.length) :
   L.getLastD d = L[L.length - 1]'(by omega) := by
 induction L with
 | nil => simp at h
 | cons a tl ih => cases tl with | nil => rfl | cons b tl2 => simpa using ih (by simp)

private lemma _aQ {α : Type*} (L : List α) (d : α) (h : 1 < L.length) :
   L.tail.headD d = L[1]'h := by
 cases L with | nil => simp at h | cons _ tl => cases tl with | nil => simp at h | cons _ _ => rfl

private lemma _bo (w : Bool) (L : List (ℕ × List ℕ)) :
   ((L.map (_k w)).filter (fun z => decide (z.deg = 2 ∧ z.ops ≠ []))).length =
   L.countP (fun z => z.1 == 2 && !z.2.isEmpty) := by
 induction L with
 | nil => rfl
 | cons a r ih =>
   have hp := (_r w a).2.1
   have heq : decide ((_k w a).deg = 2 ∧ (_k w a).ops ≠ []) = (a.1 == 2 && !a.2.isEmpty) := by
     cases ha2 : a.2 with
     | nil => have h0 : (_k w a).ops = [] := hp.mpr ha2; simp [h0]
     | cons x xs =>
       by_cases h2 : a.1 = 2
       · simp [_k, h2, ha2]
       · simp [_k, h2]
   simp only [List.map_cons, List.filter_cons, List.countP_cons, heq]
   cases (a.1 == 2 && !a.2.isEmpty)
   · simp only [Bool.false_eq_true, ↓reduceIte, add_zero, ih]
   · simp only [↓reduceIte, List.length_cons, ih]

private lemma _b9 {α β γ δ ε ζ : Type*} {a₁ a₂ : α} {b₁ b₂ : β} {c₁ c₂ : γ}
   {d₁ d₂ : δ} {e₁ e₂ : ε} {f₁ f₂ : ζ}
   (h1 : a₁ = a₂) (h2 : b₁ = b₂) (h3 : c₁ = c₂) (h4 : d₁ = d₂) (h5 : e₁ = e₂) (h6 : f₁ = f₂) :
   (a₁, b₁, c₁, d₁, e₁, f₁) = (a₂, b₂, c₂, d₂, e₂, f₂) := by
 subst h1 h2 h3 h4 h5 h6; rfl

private def _a1 (st : List (Bool × ℕ × ℕ × ℕ × Multiset ℕ × Multiset ℕ)) (c : Bool × ℕ × ℕ) : List (Bool × ℕ × ℕ × ℕ × Multiset ℕ × Multiset ℕ) :=
 match c, st with
 | (b, 0, 0), _ => (b, 0, 0, 0, 0, 0) :: st
 | (b, x, y), (sc, f2, s2, w2, b2, e2) :: (sw, f1, s1, w1, b1, e1) :: (s, f, d, w, be, ce) :: tl =>
   let (u, v, f0) := if b then (x, y, f1) else (y, x, f2); let a := if u = 0 then 1 else 2
   if s = b ∧ sw = true ∧ sc = false ∧ (u = 0 ∧ 2 ≤ v ∧ f0 = 0 ∨ 2 ≤ u ∧ u < v) then
     (s, f + a + f1 + f2, d + (v - a) + s1 + s2, w + (v - u),
      be + (if x = 0 then 0 else {x + w1}) + b1 + b2, ce + (if y = 0 then 0 else {y + w2}) + e1 + e2) :: tl else []
 | _, _ => []

private lemma _aF (b : Bool) (x y : ℕ) (hxy : ¬(x = 0 ∧ y = 0))
   (sc sw s : Bool) (f2 s2 w2 f1 s1 w1 f d w : ℕ) (b2 e2 b1 e1 be ce : Multiset ℕ)
   (tl : List (Bool × ℕ × ℕ × ℕ × Multiset ℕ × Multiset ℕ)) :
   _a1 ((sc, f2, s2, w2, b2, e2) :: (sw, f1, s1, w1, b1, e1) :: (s, f, d, w, be, ce) :: tl) (b, x, y) =
     let (u, v, f0) := if b then (x, y, f1) else (y, x, f2); let a := if u = 0 then 1 else 2
     if s = b ∧ sw = true ∧ sc = false ∧ (u = 0 ∧ 2 ≤ v ∧ f0 = 0 ∨ 2 ≤ u ∧ u < v) then
       (s, f + a + f1 + f2, d + (v - a) + s1 + s2, w + (v - u),
        be + (if x = 0 then 0 else {x + w1}) + b1 + b2, ce + (if y = 0 then 0 else {y + w2}) + e1 + e2) :: tl else [] := by
 cases x <;> cases y
 · exact (hxy ⟨rfl, rfl⟩).elim
 · rfl
 · rfl
 · rfl

private lemma _aG (op : S5Op) : 1 ≤ _q op := by
 cases op <;> simp [_q] <;> omega

private lemma _a5 {α : Type*} {m : ℕ} (σ : Perm (Fin m)) (f : Fin m → α) :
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

private lemma _V {α : Type*} {m : ℕ} (L : List α) (hL : L.length = m) (p : α → Bool) :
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
 private def _an : S5Op → List (Bool × ℕ × ℕ)
   | .attachC x cs => [(true, 0, 0)] ++ _aw false cs ++ [(true, 0, x)]
   | .attachW x ws => _aw true ws ++ [(false, 0, 0)] ++ [(false, x, 0)]
   | .pairW x y ws cs => _aw true ws ++ _aw false cs ++ [(true, x, y)]
   | .pairC x y ws cs => _aw true ws ++ _aw false cs ++ [(false, x, y)]

 private def _ao : List S5Op → List (Bool × ℕ × ℕ)
   | [] => []
   | op :: rest => _ao rest ++ _an op

 private def _aw (sd : Bool) (ops : List S5Op) : List (Bool × ℕ × ℕ) :=
   (sd, 0, 0) :: _ao ops
end

private lemma _be :
   ∀ (k : ℕ),
     (∀ op, _Q op ≤ k → _a6 op →
       ∀ (st : List (Bool × ℕ × ℕ × ℕ × Multiset ℕ × Multiset ℕ)) (f d w : ℕ) (be ce : Multiset ℕ),
         (_an op).foldl _a1 ((op.isW, f, d, w, be, ce) :: st) =
           (op.isW, f + _q op, d + _aM op,
            w + (if op.isW then _ad op else _ae op),
            be + _R op, ce + _S op) :: st) ∧
     (∀ ops, _E ops ≤ k → ∀ sd, _y sd ops →
       ∀ (st : List (Bool × ℕ × ℕ × ℕ × Multiset ℕ × Multiset ℕ)) (f d w : ℕ) (be ce : Multiset ℕ),
         (_ao ops).foldl _a1 ((sd, f, d, w, be, ce) :: st) =
           (sd, f + _t ops, d + _W ops,
            w + (if sd then _J ops else _N ops),
            be + _v ops, ce + _w ops) :: st) := by
 intro k
 induction k with
 | zero =>
   refine ⟨fun op hn => by cases op <;> simp [_Q] at hn,
     fun ops hn sd _ st f d w be ce => by
       cases ops with
       | nil => simp [_ao, _t, _W, _J, _N, _v, _w]
       | cons op tl => simp [_E] at hn; cases op <;> simp [_Q] at hn⟩
 | succ k ih =>
   rcases ih with ⟨_, ihs⟩
   have h_enc : ∀ ops, _E ops ≤ k → ∀ sd, _y sd ops →
       ∀ st, (_aw sd ops).foldl _a1 st =
         (sd, _t ops, _W ops, if sd then _J ops else _N ops,
          _v ops, _w ops) :: st := fun ops hn sd hv st => by
     simp only [_aw, List.foldl_cons, _a1]
     simpa using ihs ops hn sd hv st 0 0 0 0 0
   have hop : ∀ op, _Q op ≤ k + 1 → _a6 op →
       ∀ (st : List (Bool × ℕ × ℕ × ℕ × Multiset ℕ × Multiset ℕ)) (f d w : ℕ) (be ce : Multiset ℕ),
         (_an op).foldl _a1 ((op.isW, f, d, w, be, ce) :: st) =
           (op.isW, f + _q op, d + _aM op,
            w + (if op.isW then _ad op else _ae op),
            be + _R op, ce + _S op) :: st := by
     intro op hn hv st f d w be ce
     cases op with
     | attachC x cs =>
       simp only [_Q] at hn; simp only [_a6] at hv
       simp only [_an, List.foldl_append, List.foldl_cons, List.foldl_nil, S5Op.isW]
       have hpush : _a1 ((true, f, d, w, be, ce) :: st) (true, 0, 0) = (true, 0, 0, 0, 0, 0) :: (true, f, d, w, be, ce) :: st := rfl
       rw [hpush, h_enc cs (by omega) false hv.2, _aF _ _ _ (by omega)]
       have hx0 : x ≠ 0 := by omega
       simp only [↓reduceIte, Bool.false_eq_true, Nat.sub_zero, if_neg hx0, add_zero, _q, _aM, _ad, _R, _S]
       rw [if_pos ⟨trivial, trivial, trivial, Or.inl ⟨trivial, hv.1, trivial⟩⟩]
       refine congrArg (· :: st) ?_
       refine _b9 rfl (by omega) (by omega) (by omega) rfl ?_
       rw [add_assoc, Multiset.singleton_add]
     | attachW x ws =>
       simp only [_Q] at hn; simp only [_a6] at hv
       simp only [_an, List.foldl_append, List.foldl_cons, List.foldl_nil, S5Op.isW]
       rw [h_enc ws (by omega) true hv.2]
       have hpush : _a1 ((true, _t ws, _W ws, if true = true then _J ws else _N ws, _v ws, _w ws) :: (false, f, d, w, be, ce) :: st) (false, 0, 0) =
           (false, 0, 0, 0, 0, 0) :: (true, _t ws, _W ws, _J ws, _v ws, _w ws) :: (false, f, d, w, be, ce) :: st := rfl
       rw [hpush, _aF _ _ _ (by omega)]
       have hx0 : x ≠ 0 := by omega
       simp only [↓reduceIte, Bool.false_eq_true, Nat.sub_zero, if_neg hx0, add_zero, _q, _aM, _ae, _R, _S]
       rw [if_pos ⟨trivial, trivial, trivial, Or.inl ⟨trivial, hv.1, trivial⟩⟩]
       refine congrArg (· :: st) ?_
       refine _b9 rfl (by omega) (by omega) (by omega) ?_ rfl
       rw [add_assoc, Multiset.singleton_add]
     | pairW x y ws cs =>
       simp only [_Q] at hn; simp only [_a6] at hv
       simp only [_an, List.foldl_append, List.foldl_cons, List.foldl_nil, S5Op.isW]
       rw [h_enc ws (by omega) true hv.2.2.1, h_enc cs (by omega) false hv.2.2.2, _aF _ _ _ (by omega)]
       have hx0 : x ≠ 0 := by omega
       have hy0 : y ≠ 0 := by omega
       simp only [↓reduceIte, Bool.false_eq_true, if_neg hx0, if_neg hy0, _q, _aM, _ad, _R, _S]
       rw [if_pos ⟨trivial, trivial, trivial, Or.inr ⟨hv.1, hv.2.1⟩⟩]
       refine congrArg (· :: st) ?_
       refine _b9 rfl (by omega) (by omega) (by omega) ?_ ?_
       · rw [add_assoc, add_assoc, Multiset.singleton_add]
       · rw [add_assoc, add_assoc, Multiset.singleton_add]
     | pairC x y ws cs =>
       simp only [_Q] at hn; simp only [_a6] at hv
       simp only [_an, List.foldl_append, List.foldl_cons, List.foldl_nil, S5Op.isW]
       rw [h_enc ws (by omega) true hv.2.2.1, h_enc cs (by omega) false hv.2.2.2, _aF _ _ _ (by omega)]
       have hx0 : x ≠ 0 := by omega
       have hy0 : y ≠ 0 := by omega
       simp only [↓reduceIte, Bool.false_eq_true, if_neg hx0, if_neg hy0, _q, _aM, _ae, _R, _S]
       rw [if_pos ⟨trivial, trivial, trivial, Or.inr ⟨hv.1, hv.2.1⟩⟩]
       refine congrArg (· :: st) ?_
       refine _b9 rfl (by omega) (by omega) (by omega) ?_ ?_
       · rw [add_assoc, add_assoc, Multiset.singleton_add]
       · rw [add_assoc, add_assoc, Multiset.singleton_add]
   refine ⟨hop, fun ops hn sd hv st f d w be ce => ?_⟩
   cases ops with
   | nil => simp [_ao, _t, _W, _J, _N, _v, _w]
   | cons op tl =>
     simp only [_E] at hn; simp only [_y] at hv
     rcases hv with ⟨hw, hvop, hvtl⟩
     have hop_ge : 1 ≤ _Q op := by cases op <;> simp [_Q] <;> omega
     simp only [_ao, List.foldl_append]
     rw [ihs tl (by omega) sd hvtl st f d w be ce]
     rw [← hw]
     rw [hop op (by omega) hvop st]
     rw [hw]
     simp only [_t, _W, _J, _N, _v, _w]
     refine congrArg (· :: st) ?_
     refine _b9 rfl (by omega) (by omega) ?_ ?_ ?_
     · cases sd <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
     · ac_rfl
     · ac_rfl

private lemma _bd (sd : Bool) (ops : List S5Op) (hv : _y sd ops) :
   (_aw sd ops).foldl _a1 [] =
     [(sd, _t ops, _W ops, if sd then _J ops else _N ops,
       _v ops, _w ops)] := by
 simp only [_aw, List.foldl_cons, _a1]
 simpa using (_be (_E ops)).2 ops le_rfl sd hv [] 0 0 0 0 0

private lemma _aU (sd : Bool) (L : List (S5Op × Fin 3)) (hv : _y sd (L.map Prod.fst)) :
   let part (k : Fin 3) := (L.filter (fun z => decide (z.2 = k))).map Prod.fst
   (∀ k, _y sd (part k)) ∧
   (∀ k, _t (part k) = (L.map (fun z => if z.2 = k then _q z.1 else 0)).sum) ∧
   (∑ k : Fin 3, _W (part k)) = _W (L.map Prod.fst) ∧
   (∑ k : Fin 3, _J (part k)) = _J (L.map Prod.fst) ∧
   (∑ k : Fin 3, _N (part k)) = _N (L.map Prod.fst) ∧
   (∑ k : Fin 3, _v (part k)) = _v (L.map Prod.fst) ∧
   (∑ k : Fin 3, _w (part k)) = _w (L.map Prod.fst) := by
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
 have hv_df : ∀ (L' : List (S5Op × Fin 3)), _y sd (L'.map Prod.fst) →
     (∀ k, _y sd ((L'.filter (fun z => decide (z.2 = k))).map Prod.fst)) ∧
     (∀ k, _t ((L'.filter (fun z => decide (z.2 = k))).map Prod.fst) =
       (L'.map (fun z => if z.2 = k then _q z.1 else 0)).sum) := by
   intro L' hv'
   induction L' with
   | nil => simp [_y, _t]
   | cons a tl ih =>
     rcases a with ⟨op, c⟩
     simp only [List.map_cons, _y] at hv'
     rcases ih hv'.2.2 with ⟨h1, h2⟩
     refine ⟨fun k => ?_, fun k => ?_⟩
     · simp only [List.filter_cons]
       by_cases hk : c = k
       · simp only [hk, decide_true, ↓reduceIte, List.map_cons, _y]; exact ⟨hv'.1, hv'.2.1, h1 k⟩
       · simp only [hk, decide_false, Bool.false_eq_true, ↓reduceIte]; exact h1 k
     · simp only [List.filter_cons, List.map_cons, List.sum_cons]
       by_cases hk : c = k
       · simp only [hk, decide_true, ↓reduceIte, List.map_cons, _t, h2 k]
       · simp only [hk, decide_false, Bool.false_eq_true, ↓reduceIte, zero_add, h2 k]
 exact ⟨(hv_df L hv).1, (hv_df L hv).2,
   hsum_gen L _aM _W rfl (fun _ _ => rfl),
   hsum_gen L _ad _J rfl (fun _ _ => rfl),
   hsum_gen L _ae _N rfl (fun _ _ => rfl),
   hsum_gen L _R _v rfl (fun _ _ => rfl),
   hsum_gen L _S _w rfl (fun _ _ => rfl)⟩

private lemma _h {α β : Type*} [AddCommMonoid β] (L : List α) {M : ℕ}
   (hL : L.length = M) (f : α → β) :
   (L.map f).sum = ∑ i : Fin M, f (L[i.val]'(hL.symm ▸ i.isLt)) := by
 rw [← List.sum_ofFn]; congr 1
 apply List.ext_getElem (by simp [hL]); intro i hi _; simp only [List.getElem_map, List.getElem_ofFn]

private lemma _L {α : Type*} (L : List α) {M : ℕ} (hL : L.length = M) (f : α → ℕ) :
   (L.map f : Multiset ℕ) = (List.ofFn (fun i : Fin M => f (L[i.val]'(hL.symm ▸ i.isLt))) : Multiset ℕ) := by
 congr 1; apply List.ext_getElem (by simp [hL]); intro i hi _; simp only [List.getElem_map, List.getElem_ofFn]

private lemma _as (w : Bool) (L : List (ℕ × List ℕ)) (D : ℕ) :
   ((L.map (_k w)).filter (fun z => decide (z.deg = D ∧ z.ops ≠ []))).length =
   L.countP (fun z => z.1 == D && !z.2.isEmpty) := by
 induction L with | nil => rfl | cons r tl ih =>
   rcases r with ⟨r1, r2⟩
   simp only [List.map_cons, List.filter_cons, List.countP_cons]
   cases r2 with
   | nil =>
     have hf : decide ((_k w (r1, [])).deg = D ∧ (_k w (r1, [])).ops ≠ []) = false := by simp [_k]
     rw [hf]; simp only [List.isEmpty_nil, Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false]; exact ih
   | cons x xs =>
     by_cases h1 : r1 = D
     · have ht : decide ((_k w (r1, x :: xs)).deg = D ∧ (_k w (r1, x :: xs)).ops ≠ []) = true := by simp [_k, h1]
       have hc : (r1 == D && !(x :: xs).isEmpty) = true := by simp [h1]
       rw [ht, hc]; simp only [ite_true, List.length_cons, ih]
     · have hf : decide ((_k w (r1, x :: xs)).deg = D ∧ (_k w (r1, x :: xs)).ops ≠ []) = false := by simp [_k, h1]
       have hc : (r1 == D && !(x :: xs).isEmpty) = false := by simp [h1]
       rw [hf, hc]; simp only [Bool.false_eq_true, ite_false]; exact ih

private lemma _aZ (w : Bool) (L : List (ℕ × List ℕ)) (D : ℕ) :
   ((L.map (_k w)).filter (fun z => decide (z.deg = D ∧ z.ops = []))).length =
   L.countP (fun z => z.1 == D && z.2.isEmpty) := by
 induction L with | nil => rfl | cons r tl ih =>
   rcases r with ⟨r1, r2⟩
   simp only [List.map_cons, List.filter_cons, List.countP_cons]
   cases r2 with
   | nil =>
     by_cases h1 : r1 = D
     · have ht : decide ((_k w (r1, [])).deg = D ∧ (_k w (r1, [])).ops = []) = true := by simp [_k, h1]
       have hc : (r1 == D && ([] : List ℕ).isEmpty) = true := by simp [h1]
       rw [ht, hc]; simp only [ite_true, List.length_cons, ih]
     · have hf : decide ((_k w (r1, [])).deg = D ∧ (_k w (r1, [])).ops = []) = false := by simp [_k, h1]
       have hc : (r1 == D && ([] : List ℕ).isEmpty) = false := by simp [h1]
       rw [hf, hc]; simp only [Bool.false_eq_true, ite_false]; exact ih
   | cons x xs =>
     have hf : decide ((_k w (r1, x :: xs)).deg = D ∧ (_k w (r1, x :: xs)).ops = []) = false := by simp [_k]
     rw [hf]; simp only [List.isEmpty_cons, Bool.and_false, Bool.false_eq_true, ite_false]; exact ih

private lemma _bl (w : Bool) (L : List (ℕ × List ℕ)) (D : ℕ) :
   ((L.map (_k w)).filter (fun z => decide (z.deg = D))).length =
   L.countP (fun z => z.1 == D) := by
 induction L with | nil => rfl | cons r tl ih =>
   simp only [List.map_cons, List.filter_cons, List.countP_cons, _k]
   by_cases h1 : r.1 = D <;> simp [h1, ih]

private lemma _bm (bF cF : List (ℕ × List ℕ)) {M : ℕ}
   (hbfl : bF.length = M) (hcfl : cF.length = M) :
   (bF.zip cF).countP (fun v => decide (v.1.1 < v.2.1 ∧ 4 ≤ v.2.1)) =
   (Finset.univ.filter (fun p : Fin M =>
     ((bF.map (_k true))[p.val]'(by simp [hbfl])).deg <
       ((cF.map (_k false))[p.val]'(by simp [hcfl])).deg ∧
     4 ≤ ((cF.map (_k false))[p.val]'(by simp [hcfl])).deg)).card := by
 have h1 : (bF.zip cF).countP (fun v => decide (v.1.1 < v.2.1 ∧ 4 ≤ v.2.1)) =
     ((bF.zip cF).filter (fun v => decide (v.1.1 < v.2.1 ∧ 4 ≤ v.2.1))).length := List.countP_eq_length_filter ..
 rw [h1]
 have hzlen : (bF.zip cF).length = M := by simp [hbfl, hcfl]
 have h2 := _V (bF.zip cF) hzlen (fun v => decide (v.1.1 < v.2.1 ∧ 4 ≤ v.2.1))
 rw [← h2]; congr 1; ext p
 simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq, List.getElem_zip, List.getElem_map, _k]

private lemma _ba (w : Bool) (L : List (ℕ × List ℕ))
   (h0 : L.countP (fun z => z.1 == 2 && !z.2.isEmpty) = 0) :
   ∀ z ∈ L.map (_k w), z.deg = 2 → z.ops = [] := by
 intro z hz hz2; rcases List.mem_map.mp hz with ⟨r, hr, rfl⟩
 have hcp := List.countP_eq_zero.mp h0 r hr; have hr2 : r.1 = 2 := hz2
 have hnil : r.2 = [] := by cases hrc : r.2 with | nil => rfl | cons x xs => simp [hr2, hrc] at hcp
 exact (_r w r).2.1.mpr hnil

private lemma _bp (w : Bool) (L : List (ℕ × List ℕ))
   (hpos : 0 < L.countP (fun z => z.1 == 2 && !z.2.isEmpty)) :
   ∃ z ∈ L.map (_k w), z.deg = 2 ∧ z.ops ≠ [] := by
 rw [← _as w L 2] at hpos
 rcases List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos hpos) with ⟨z, hz⟩
 rcases List.mem_filter.mp hz with ⟨hzm, hzp⟩
 exact ⟨z, hzm, by simpa using hzp⟩

                                                                           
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
∀ (n p q t s b c k : ℕ) (B C a : Fin (n+3) → ℕ) (O : Fin (n+3) → List ℕ),
let M:=n+3; let N:=n+2; let f i:=(O i).sum; let A:=∑ i, a i; let F:=∑ i, f i
let u i:=(O i).count 1; let v i:=((O i).filter (2≤·)).sum; let U:=b+c+A+∑ i, u i
let hA:=(∀ i, 3≤B i)∧3≤b+c; let gB x:=x≤a 0∨∃ w, 3≤B w∧x≤a w∧(4≤B w∨hA)
2≤p→p≤q→3≤q→q≤t→M+1≤t→M≤p+q-2→1≤b→1≤c→3≤k→
(∀ i, 2≤B i∧2≤C i∧∀ x∈O i, 1≤x∧x≤k)→
(∀ i j:Fin M, i<j→(B i>B j∨B i=B j∧a i≥a j)∧(C i>C j∨C i=C j∧f i≥f j))→
3≤B 0→3≤C 0→(∀ i, B i=2→a i=0∨∃ j≠i, a i≤a j+1)→
(∀ i, 3≤B i→a 0<a i→B 0≤B i+C (Fin.last N))→
(∀ i, 3≤C i→(f 0+k<f i∨¬(k-2≤a 0)∧f 0<f i)→C 0≤C i+B (Fin.last N))→
(gB (k-2)∨(∃ w, 3≤B w∧(k-1≤a w∨k-2≤a w∧(3≤(univ.filter (1≤a ·)).card∨4≤C 0∧∀ i, C i=3→f i≤f 0)))∨
 (∃ i, k≤v i)∧(∀ i, 0<v i→3≤C i)∧((∀ i, 0<v i→k-2≤a 0+u i)∨∃ x y, k≤2+x+y∧(∀ i, y≤u i)∧gB x))→
2*(k-1)≤U→(∀ i j, k+a i+u j≤U)→3*k-2≤b+c+A+F→k≤F→
(∀ i, C i=2→f i≤f 0+k∨(∃ j, 3≤C j∧f i≤f j)∨v i=0∧2*f i+k≤F+1)→
(∑ i, B i)=2*M+1+s+c→(∑ i, B i)+b=(∑ i, C i)+c→p+q+t=2*M+1+A+F+b+c→
s+3≤M+c→3+s+A≤M+b→¬(s=M-2∧b=1∧c=1∧∀ i, B i=3∧C i=3)→(s≤(∑ i, min (B i-2) (C i-2))-1∨M=3)→
∃ (π σ:Perm (Fin M)) (d eb ec gb gc:ℕ) (m:Fin 3→ℕ) (jb jc:Fin N) (r hb hc:Fin N→ℕ) (P:Fin N→Fin 3) (Q:Fin M→Fin 3→ℕ) (T:Fin M→Fin 3→List ℕ),
 let S x:=univ.filter (P ·=x); let K x:=(S x).card+(S (x+2)).card+1+(∑ i, (Q i x+(T i x).sum))+m x
 (∀ i, (∑ x:Fin 3, Q i x)=a (π i)∧(T i 0++T i 1++T i 2).Perm (O (σ i)))∧(d=0∨∃ x, S x=∅)∧
 (0<eb→0<ec→jb≠jc)∧d+eb+ec+∑ x, r x=s∧gb+∑ x, hb x=c∧gc+∑ x, hc x=b∧
 3+d+eb+gb=B (π 0)∧3+d+ec+gc=C (σ 0)∧
 (∀ x, 2+r x+(if x=jc then ec else 0)+hb x=B (π x.succ)∧
  2+r x+(if x=jb then eb else 0)+hc x=C (σ x.succ)∧Q x.succ (P x+2)=0∧T x.succ (P x+2)=[])∧
 (∑ x, m x)=b+c∧K 0=t∧K 1=p∧K 2=q∧∀ x, (∑ y∈S x, (hb y+hc y))≤ m x+m (x+1)

                                                                                      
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

private lemma _bf (ops : List S5Op) (tg : List (Fin 3)) (hlen : tg.length = ops.length) (k : Fin 3) :
   (((ops.map _q).zip tg).map (fun z => if z.2 = k then z.1 else 0)).sum =
   ((ops.zip tg).map (fun z => if z.2 = k then _q z.1 else 0)).sum := by
 induction ops generalizing tg with
 | nil => simp
 | cons op tl ih =>
   cases tg with
   | nil => simp at hlen
   | cons f ftl =>
     simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
     simp only [List.map_cons, List.zip_cons_cons, List.sum_cons, ih ftl hlen]

private lemma _aV (ops : List S5Op) (tg : List (Fin 3)) (k : Fin 3)
   (hne : ∀ f ∈ tg, f ≠ k) :
   ((ops.zip tg).filter (fun z => decide (z.2 = k))).map Prod.fst = [] := by
 rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
 intro z hz
 have h2 : z.2 ∈ tg := List.of_mem_zip hz |>.2
 simp [hne z.2 h2]

private lemma _aR [Fact H4] {n d p q t sr b₁ c₁ d0 : ℕ}
   (e0 k0 : Bool → ℕ) (m : Fin 3 → ℕ) (j : Bool → Fin (n + 2))
   (di : Fin (n + 2) → ℕ) (ek : Bool → Fin (n + 2) → ℕ) (P : Fin (n + 2) → Fin 3)
   (B C : Fin (n + 3) → _a)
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
     (∑ s : Bool, ∑ i, ((((if s then B i else C i).ops.map _q).zip (tg s i)).map (fun z => if z.2 = 0 then z.1 else 0)).sum) + m 0 = t)
   (hF1 : (univ.filter (P · = 1)).card + (univ.filter (P · = 0)).card + 1 +
     (∑ s : Bool, ∑ i, ((((if s then B i else C i).ops.map _q).zip (tg s i)).map (fun z => if z.2 = 1 then z.1 else 0)).sum) + m 1 = p)
   (hF2 : (univ.filter (P · = 2)).card + (univ.filter (P · = 1)).card + 1 +
     (∑ s : Bool, ∑ i, ((((if s then B i else C i).ops.map _q).zip (tg s i)).map (fun z => if z.2 = 2 then z.1 else 0)).sum) + m 2 = q)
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
 let it (s : Bool) (i : Fin (n + 3)) : _a := if s then B i else C i
 let tagged (s : Bool) (i : Fin (n + 3)) : List (S5Op × Fin 3) := (it s i).ops.zip (tg s i)
 let part (s : Bool) (i : Fin (n + 3)) (k : Fin 3) : List S5Op :=
   ((tagged s i).filter (fun z => decide (z.2 = k))).map Prod.fst
 let E : Bool × Fin (n + 3) × Fin 3 → List (Bool × ℕ × ℕ) := fun q => _aw q.1 (part q.1 q.2.1 q.2.2)
 have hit_v : ∀ s i, _y s (tagged s i |>.map Prod.fst) := fun s i => by
   have hmap : (tagged s i).map Prod.fst = (it s i).ops :=
     List.map_fst_zip (le_of_eq (htg_len s i).symm)
   rw [hmap]; cases s
   · exact (hC_v i).2
   · exact (hB_v i).2
 have hpart_props : ∀ s i,
     (∀ k, _y s (part s i k)) ∧
     (∀ k, _t (part s i k) = (((it s i).ops.map _q).zip (tg s i) |>.map (fun z => if z.2 = k then z.1 else 0)).sum) ∧
     (∑ k : Fin 3, _W (part s i k)) = (it s i).ds ∧
     (∑ k : Fin 3, _J (part s i k)) = (it s i).dbw ∧
     (∑ k : Fin 3, _N (part s i k)) = (it s i).dbc ∧
     (∑ k : Fin 3, _v (part s i k)) = (it s i).bExt ∧
     (∑ k : Fin 3, _w (part s i k)) = (it s i).cExt := fun s i => by
   have hp := _aU s (tagged s i) (hit_v s i)
   have hmap : (tagged s i).map Prod.fst = (it s i).ops :=
     List.map_fst_zip (le_of_eq (htg_len s i).symm)
   refine ⟨hp.1, fun k => ?_, by simpa [_a.ds, hmap] using hp.2.2.1,
     by simpa [_a.dbw, hmap] using hp.2.2.2.1,
     by simpa [_a.dbc, hmap] using hp.2.2.2.2.1,
     by simpa [_a.bExt, hmap] using hp.2.2.2.2.2.1,
     by simpa [_a.cExt, hmap] using hp.2.2.2.2.2.2⟩
   rw [hp.2.1 k, _bf (it s i).ops (tg s i) (htg_len s i) k]
 have hev : ∀ q : Bool × Fin (n + 3) × Fin 3,
     (E q).foldl _a1 [] =
       [(q.1, _t (part q.1 q.2.1 q.2.2), _W (part q.1 q.2.1 q.2.2),
         if q.1 then _J (part q.1 q.2.1 q.2.2) else _N (part q.1 q.2.1 q.2.2),
         _v (part q.1 q.2.1 q.2.2), _w (part q.1 q.2.1 q.2.2))] := fun q =>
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
 have hH4' : P_H4 _a1 := by
   have htr : ∀ f, f = _a1 → P_H4 f → P_H4 _a1 := fun f hf => by subst hf; exact id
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
 have hforb' : ∀ s (u : Fin (n + 2)), _t (part s u.succ (P u + 2)) = 0 := fun s u => by
   have hnil := _aV (it s u.succ).ops (tg s u.succ) (P u + 2) (hforb s u)
   change _t (((tagged s u.succ).filter (fun z => decide (z.2 = P u + 2))).map Prod.fst) = 0
   rw [hnil]; rfl
 have hW' : ∀ k, (∑ u ∈ univ.filter (P · = k), ∑ s : Bool, ek s u) ≤ m k + m (k + 1) := fun k => by
   have h1 : ∀ u, (∑ s : Bool, ek s u) = ek true u + ek false u := fun u => Fintype.sum_bool _
   simpa [h1] using hW k
 rcases hH4' (fun _ => trivial) hd0 hj hforb' (by rw [hm, hsum_K]) hW' with ⟨x, y, z, hx, hy, hz, hxyz, htr⟩
 have hFk : ∀ k : Fin 3, (∑ s : Bool, ∑ i : Fin (n + 3), _t (part s i k)) =
     ∑ s : Bool, ∑ i : Fin (n + 3), ((((if s then B i else C i).ops.map _q).zip (tg s i)).map (fun z => if z.2 = k then z.1 else 0)).sum :=
   fun k => Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun i _ => (hpart_props s i).2.1 k))
 have hF0' : (univ.filter (P · = 0)).card + (univ.filter (P · = (0 : Fin 3) + 2)).card + 1 +
     (∑ s, ∑ i, _t (part s i 0)) + m 0 = t := by
   rw [hFk 0]; exact hF0
 have hF1' : (univ.filter (P · = 1)).card + (univ.filter (P · = (1 : Fin 3) + 2)).card + 1 +
     (∑ s, ∑ i, _t (part s i 1)) + m 1 = p := by
   rw [hFk 1]; simpa using hF1
 have hF2' : (univ.filter (P · = 2)).card + (univ.filter (P · = (2 : Fin 3) + 2)).card + 1 +
     (∑ s, ∑ i, _t (part s i 2)) + m 2 = q := by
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
 have hbExt_eq : (∑ q : Bool × Fin (n + 3) × Fin 3, _v (part q.1 q.2.1 q.2.2)) =
     (∑ i, (B i).bExt) + (∑ i, (C i).bExt) := by
   rw [Fintype.sum_prod_type, Fintype.sum_bool]
   simp only [Fintype.sum_prod_type]
   congr 1
   · exact Finset.sum_congr rfl (fun i _ => (hpart_props true i).2.2.2.2.2.1)
   · exact Finset.sum_congr rfl (fun i _ => (hpart_props false i).2.2.2.2.2.1)
 have hcExt_eq : (∑ q : Bool × Fin (n + 3) × Fin 3, _w (part q.1 q.2.1 q.2.2)) =
     (∑ i, (B i).cExt) + (∑ i, (C i).cExt) := by
   rw [Fintype.sum_prod_type, Fintype.sum_bool]
   simp only [Fintype.sum_prod_type]
   congr 1
   · exact Finset.sum_congr rfl (fun i _ => (hpart_props true i).2.2.2.2.2.2)
   · exact Finset.sum_congr rfl (fun i _ => (hpart_props false i).2.2.2.2.2.2)
 have hdim : (∑ k : Fin 3, ((univ.filter (P · = k)).card + (univ.filter (P · = k + 2)).card + 1 +
     (∑ s : Bool, ∑ i : Fin (n + 3), ((E (s, i, k)).foldl _a1 [] |>.headD (false, 0, 0, 0, 0, 0)).2.1) + m k)) +
     (d0 + (∑ s : Bool, e0 s) + ∑ u : Fin (n + 2), di u) +
     (∑ q : Bool × Fin (n + 3) × Fin 3, ((E q).foldl _a1 [] |>.headD (false, 0, 0, 0, 0, 0)).2.2.1) = d := by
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
private lemma _ab {d M p q t sr b₁ c₁ : ℕ}
   (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
   (hhi : ¬ (M + 1 ≤ t ∧ M ≤ p + q - 2)) (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁)
   (bf cf : List _a) (hbfl : bf.length = M) (hcfl : cf.length = M)
   (hbflex : List.Pairwise _g bf) (hcflex : List.Pairwise _g cf)
   (hbf_all : ∀ it ∈ bf, it.valid true) (hbf0 : 3 ≤ (bf[0]'(_U hbfl hM3)).deg)
   (hcf_all : ∀ it ∈ cf, it.valid false) (hcf0 : 3 ≤ (cf[0]'(_U hcfl hM3)).deg)
   (hnot33_D0 : _b bf + _b cf = 0 →
     ¬ ((bf[0]'(_U hbfl hM3)).deg = 3 ∧ (cf[0]'(_U hcfl hM3)).deg = 3))
   (hsum1 : (bf.map _a.deg).sum = (2 * M + 1) + sr + c₁)
   (hsum2 : (bf.map _a.deg).sum + b₁ = (cf.map _a.deg).sum + c₁)
   (hsum_f : p + q + t = (2 * M + 1) + _b bf + _b cf + b₁ + c₁)
   (hsrc : sr + 3 ≤ M + c₁) (hsrb : sr + 3 ≤ M + b₁)
   (hsr : sr ≤ _j bf cf ∨ M = 3)
   (hd : d = p + q + t + sr + _i bf + _i cf) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x = t ::ₘ p ::ₘ q ::ₘ
       Multiset.replicate (sr + _i bf + _i cf) 1 ∧
     fullCycleType y = _n bf + _c bf + _c cf +
       Multiset.replicate b₁ 1 ∧
     fullCycleType z = _o cf + _d bf + _d cf +
       Multiset.replicate c₁ 1 ∧
     x * y * z = 1 ∧ Transitive x y z := by
 have hH1 : H1 := Fact.out
 dsimp only [H1] at hH1
 set n := M - 3
 have hn3 : n + 3 = M := by clear * - hM3; omega
 let it (s : Bool) (i : Fin (n + 3)) : _a :=
   if s then bf[i.val]'(by clear * - hbfl hn3 i; omega) else cf[i.val]'(by clear * - hcfl hn3 i; omega)
 let D (s : Bool) (i : Fin (n + 3)) : ℕ := (it s i).deg
 let E (s : Bool) (i : Fin (n + 3)) : List (Bool × ℕ × ℕ) := _aw s (it s i).ops
 have hit_v : ∀ s i, (it s i).valid s := fun s i => by
   cases s
   · exact hcf_all _ (List.getElem_mem _)
   · exact hbf_all _ (List.getElem_mem _)
 have hev : ∀ s i, (E s i).foldl _a1 [] =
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
 have hH1' : P_H1 _a1 := by
   have htr : ∀ f, f = _a1 → P_H1 f → P_H1 _a1 := fun f hf => by subst hf; exact id
   refine htr _ ?_ (hH1 n p q t sr b₁ c₁ D E)
   funext st c
   rcases c with ⟨b, _ | x, _ | y⟩ <;>
   rcases st with _ | ⟨⟨_, _, _, _, _, _⟩, _ | ⟨⟨_, _, _, _, _, _⟩, _ | ⟨⟨_, _, _, _, _, _⟩, tl⟩⟩⟩ <;>
   rfl
 dsimp only [P_H1] at hH1'
 simp only [hev, List.length_singleton, List.headD_cons, true_and] at hH1'
 have hds_eq : (∑ s : Bool, ∑ i : Fin (n + 3), (it s i).ds) = _i bf + _i cf := by
   rw [Fintype.sum_bool, _i, _i, _h bf (hbfl.trans hn3.symm),
     _h cf (hcfl.trans hn3.symm)]; rfl
 have hdf_eq : (∑ s : Bool, ∑ i : Fin (n + 3), (it s i).dF) = _b bf + _b cf := by
   rw [Fintype.sum_bool, _b, _b, _h bf (hbfl.trans hn3.symm),
     _h cf (hcfl.trans hn3.symm)]; rfl
 have hsb_eq : (∑ i : Fin (n + 3), D true i) = (bf.map _a.deg).sum := by
   rw [_h bf (hbfl.trans hn3.symm)]; rfl
 have hsc_eq : (∑ i : Fin (n + 3), D false i) = (cf.map _a.deg).sum := by
   rw [_h cf (hcfl.trans hn3.symm)]; rfl
 have hdc_eq : (∑ i : Fin (n + 3), min (D true i - 2) (D false i - 2)) - 1 = _j bf cf := by
   have h1 := _p bf cf (by clear * - hM3; omega) hbfl hcfl hbf0 hcf0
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
 have hdim : p + q + t + sr + (∑ s : Bool, ∑ i : Fin (n + 3), ((E s i).foldl _a1 [] |>.headD (false, 0, 0, 0, 0, 0)).2.2.1) = d := by
   simp only [hev, List.headD_cons]; rw [hds_eq]; clear * - hd; omega
 subst hdim
 refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
 · rw [hx, hds_eq, add_assoc]
 · rw [hy, Fintype.sum_bool]
   have h1 : (List.ofFn (fun i : Fin (n + 3) => D true i + (if True then (it true i).dbw else (it true i).dbc)) : Multiset ℕ) = _n bf := by
     simp only [↓reduceIte]; rw [_n, _L bf (hbfl.trans hn3.symm)]; rfl
   have h2 : (∑ i : Fin (n + 3), (it true i).bExt) = _c bf := by
     rw [_c, _h bf (hbfl.trans hn3.symm)]; rfl
   have h3 : (∑ i : Fin (n + 3), (it false i).bExt) = _c cf := by
     rw [_c, _h cf (hcfl.trans hn3.symm)]; rfl
   rw [h1, h2, h3, ← add_assoc]
 · rw [hz, Fintype.sum_bool]
   have h1 : (List.ofFn (fun i : Fin (n + 3) => D false i + (if false = true then (it false i).dbw else (it false i).dbc)) : Multiset ℕ) = _o cf := by
     simp only [Bool.false_eq_true, ↓reduceIte]; rw [_o, _L cf (hcfl.trans hn3.symm)]; rfl
   have h2 : (∑ i : Fin (n + 3), (it true i).cExt) = _d bf := by
     rw [_d, _h bf (hbfl.trans hn3.symm)]; rfl
   have h3 : (∑ i : Fin (n + 3), (it false i).cExt) = _d cf := by
     rw [_d, _h cf (hcfl.trans hn3.symm)]; rfl
   rw [h1, h2, h3, ← add_assoc]

omit [Fact H3] in
private lemma _u {d M p q t sr b₁ c₁ : ℕ}
   (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
   (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁)
   (bf cf : List _a) (hbfl : bf.length = M) (hcfl : cf.length = M)
   (hbflex : List.Pairwise _g bf) (hcflex : List.Pairwise _g cf)
   (hbf_all : ∀ it ∈ bf, it.valid true) (hbf0 : 3 ≤ (bf[0]'(_U hbfl hM3)).deg)
   (hcf_all : ∀ it ∈ cf, it.valid false) (hcf0 : 3 ≤ (cf[0]'(_U hcfl hM3)).deg)
   (h2_b : ∀ it ∈ bf, ∀ op ∈ it.ops, _q op ≤ 2)
   (h2_c : ∀ it ∈ cf, ∀ op ∈ it.ops, _q op ≤ 2)
   (hsum1 : (bf.map _a.deg).sum = (2 * M + 1) + sr + c₁)
   (hsum2 : (bf.map _a.deg).sum + b₁ = (cf.map _a.deg).sum + c₁)
   (hsum_f : p + q + t = (2 * M + 1) + _b bf + _b cf + b₁ + c₁)
   (hsrc : sr + 3 ≤ M + c₁) (hsrb : sr + 3 ≤ M + b₁)
   (h2D_b2 : ∀ i (hi : i < M), (bf[i]'(hbfl.symm ▸ hi)).deg = 2 →
     2 * (bf[i]'(hbfl.symm ▸ hi)).dF ≤ _b bf + 2)
   (h2D_c2 : ∀ i (hi : i < M), (cf[i]'(hcfl.symm ▸ hi)).deg = 2 →
     2 * (cf[i]'(hcfl.symm ▸ hi)).dF ≤ _b cf + 2)
   (hdeg2_u1z :
     (∀ it ∈ bf, it.deg = 2 → it.u1 = 0 → it.dF = 0) ∨
     (∀ it ∈ cf, it.deg = 2 → it.u1 = 0 → it.dF = 0) ∨
     (bf[0]'(_U hbfl hM3)).deg ≤ 4 ∨
     (cf[0]'(_U hcfl hM3)).deg ≤ 4)
   (hnot33_D0 : _b bf + _b cf = 0 →
     ¬ ((bf[0]'(_U hbfl hM3)).deg = 3 ∧ (cf[0]'(_U hcfl hM3)).deg = 3))
   (hna3 : ¬ ((∀ it ∈ bf, it.deg = 3) ∧ (∀ it ∈ cf, it.deg = 3) ∧ sr = M - 2 ∧ b₁ = 1 ∧ c₁ = 1))
   (hsr : sr ≤ _j bf cf ∨ M = 3)
   (hd : d = p + q + t + sr + _i bf + _i cf) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x = t ::ₘ p ::ₘ q ::ₘ
       Multiset.replicate (sr + _i bf + _i cf) 1 ∧
     fullCycleType y = _n bf + _c bf + _c cf +
       Multiset.replicate b₁ 1 ∧
     fullCycleType z = _o cf + _d bf + _d cf +
       Multiset.replicate c₁ 1 ∧
     x * y * z = 1 ∧ Transitive x y z := by
 by_cases hlow : M + 1 ≤ t ∧ M ≤ p + q - 2
 · have hH2 : H2 := Fact.out
   dsimp only [H2] at hH2
   set n := M - 3
   have hn3 : n + 3 = M := by clear * - hM3; omega
   let it (s : Bool) (i : Fin (n + 3)) : _a :=
     if s then bf[i.val]'(by clear * - hbfl hn3 i; omega) else cf[i.val]'(by clear * - hcfl hn3 i; omega)
   let D (s : Bool) (i : Fin (n + 3)) : ℕ := (it s i).deg
   let O (s : Bool) (i : Fin (n + 3)) : List ℕ := (it s i).ops.map _q
   have hO_sum : ∀ s i, (O s i).sum = (it s i).dF := fun s i => by
     have aux : ∀ ops : List S5Op, (ops.map _q).sum = _t ops := fun ops => by
       induction ops with | nil => rfl | cons a r ih => simp [_t, ih]
     exact aux (it s i).ops
   have hO_cnt1 : ∀ s i, (O s i).count 1 = (it s i).u1 := fun s i => by
     have aux : ∀ ops : List S5Op, (ops.map _q).count 1 = (ops.filter (fun op => decide (_q op = 1))).length := fun ops => by
       induction ops with
       | nil => rfl
       | cons a r ih =>
         simp only [List.map_cons, List.count_cons, List.filter_cons]
         by_cases h1 : _q a = 1 <;> simp [h1, ih]
     exact aux (it s i).ops
   have hdf_s : ∀ s, (∑ i : Fin (n + 3), (O s i).sum) = if s then _b bf else _b cf := fun s => by
     simp_rw [hO_sum]; cases s <;> simp only [ite_true, Bool.false_eq_true, ite_false]
     · rw [_b, _h cf (hcfl.trans hn3.symm)]; rfl
     · rw [_b, _h bf (hbfl.trans hn3.symm)]; rfl
   have hsb_eq : (∑ i : Fin (n + 3), D true i) = (bf.map _a.deg).sum := by
     rw [_h bf (hbfl.trans hn3.symm)]; rfl
   have hsc_eq : (∑ i : Fin (n + 3), D false i) = (cf.map _a.deg).sum := by
     rw [_h cf (hcfl.trans hn3.symm)]; rfl
   have hdc_eq : (∑ i : Fin (n + 3), min (D true i - 2) (D false i - 2)) - 1 = _j bf cf := by
     have h1 := _p bf cf (by clear * - hM3; omega) hbfl hcfl hbf0 hcf0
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
           have hge := _aG op
           simp [O, hops] at h0; omega⟩
     · left; exact ⟨false, fun i h2 hc0 => by
         have h0 := hc _ (List.getElem_mem _) h2 (by change (it false i).u1 = 0; rw [← hO_cnt1 false i]; exact hc0)
         change (it false i).dF = 0 at h0
         rw [← hO_sum false i] at h0
         cases hops : (it false i).ops with
         | nil => simp [O, hops]
         | cons op tl =>
           have hge := _aG op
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
           exact ⟨_aG op, h2_c _ (List.getElem_mem _) op hop⟩
         · refine ⟨(hbf_all _ (List.getElem_mem _)).1, fun x hx => ?_⟩
           rcases List.mem_map.mp hx with ⟨op, hop, rfl⟩
           exact ⟨_aG op, h2_b _ (List.getElem_mem _) op hop⟩)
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
   let B : Fin (n + 3) → _a := fun i => it true (π true i)
   let C : Fin (n + 3) → _a := fun i => it false (π false i)
   have hB_ds : (∑ i, (B i).ds) = _i bf := by
     dsimp only [B]; rw [Equiv.sum_comp (π true) (fun i => (it true i).ds), _i, _h bf (hbfl.trans hn3.symm)]; rfl
   have hC_ds : (∑ i, (C i).ds) = _i cf := by
     dsimp only [C]; rw [Equiv.sum_comp (π false) (fun i => (it false i).ds), _i, _h cf (hcfl.trans hn3.symm)]; rfl
   have hres := _aR (n := n) (d := d) (p := p) (q := q) (t := t) (sr := sr)
     (b₁ := b₁) (c₁ := c₁) (d0 := d0) e0 k0 m j di ek P B C
     (fun i => hbf_all _ (List.getElem_mem _)) (fun i => hcf_all _ (List.getElem_mem _)) tg
     (fun s i => by have h := htg_len s i; cases s <;> simpa [B, C, O] using h)
     hd0 hj hsr_eq hk_t hk_f
     (fun s => by have h := hdeg0 s; cases s <;> simpa [B, C, D] using h)
     (fun s u => by have h := hdegI s u; cases s <;> simpa [B, C, D] using h)
     hforb hm (by simpa [B, C, O] using hF0) (by simpa [B, C, O] using hF1) (by simpa [B, C, O] using hF2)
     hW (by rw [hB_ds, hC_ds]; exact hd)
   have hBy : (List.ofFn (fun i => (B i).deg + (B i).dbw) : Multiset ℕ) = _n bf := by
     dsimp only [B]; rw [_a5 (π true) (fun i => (it true i).deg + (it true i).dbw), _n, _L bf (hbfl.trans hn3.symm)]; rfl
   have hCz : (List.ofFn (fun i => (C i).deg + (C i).dbc) : Multiset ℕ) = _o cf := by
     dsimp only [C]; rw [_a5 (π false) (fun i => (it false i).deg + (it false i).dbc), _o, _L cf (hcfl.trans hn3.symm)]; rfl
   have hBbe : (∑ i, (B i).bExt) = _c bf := by
     dsimp only [B]; rw [Equiv.sum_comp (π true) (fun i => (it true i).bExt), _c, _h bf (hbfl.trans hn3.symm)]; rfl
   have hCbe : (∑ i, (C i).bExt) = _c cf := by
     dsimp only [C]; rw [Equiv.sum_comp (π false) (fun i => (it false i).bExt), _c, _h cf (hcfl.trans hn3.symm)]; rfl
   have hBce : (∑ i, (B i).cExt) = _d bf := by
     dsimp only [B]; rw [Equiv.sum_comp (π true) (fun i => (it true i).cExt), _d, _h bf (hbfl.trans hn3.symm)]; rfl
   have hCce : (∑ i, (C i).cExt) = _d cf := by
     dsimp only [C]; rw [Equiv.sum_comp (π false) (fun i => (it false i).cExt), _d, _h cf (hcfl.trans hn3.symm)]; rfl
   rw [hB_ds, hC_ds, hBy, hCz, hBbe, hCbe, hBce, hCce] at hres
   exact hres
 · exact _ab hM3 hp2 hpq hq3 hqt hlow hb1 hc1 bf cf hbfl hcfl hbflex hcflex
     hbf_all hbf0 hcf_all hcf0 hnot33_D0 hsum1 hsum2 hsum_f hsrc hsrb hsr hd

omit [Fact H3] in
private lemma _bn {d M p q t sr b₁ c₁ : ℕ}
   (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
   (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁)
   (bf cf : List _a) (hbfl : bf.length = M) (hcfl : cf.length = M)
   (hbflex : List.Pairwise _g bf) (hcflex : List.Pairwise _g cf)
   (hbf_all : ∀ it ∈ bf, it.valid true) (hbf0 : 3 ≤ (bf[0]'(_U hbfl hM3)).deg)
   (hcf_all : ∀ it ∈ cf, it.valid false) (hcf0 : 3 ≤ (cf[0]'(_U hcfl hM3)).deg)
   (h2_b : ∀ it ∈ bf, ∀ op ∈ it.ops, _q op ≤ 2)
   (h2_c : ∀ it ∈ cf, ∀ op ∈ it.ops, _q op ≤ 2)
   (hsum1 : (bf.map _a.deg).sum = (2 * M + 1) + sr + c₁)
   (hsum2 : (bf.map _a.deg).sum + b₁ = (cf.map _a.deg).sum + c₁)
   (hsum_f : p + q + t = (2 * M + 1) + _b bf + _b cf + b₁ + c₁)
   (hsrc : sr + 3 ≤ M + c₁) (hsrb : sr + 3 ≤ M + b₁)
   (hdeg2_side :
     ((∀ i (hi : i < M), (bf[i]'(hbfl.symm ▸ hi)).deg = 2 →
         2 * (bf[i]'(hbfl.symm ▸ hi)).dF ≤ _b bf + 2) ∧
       (∀ it ∈ cf, it.deg = 2 → it.dF = 0)) ∨
     ((∀ i (hi : i < M), (cf[i]'(hcfl.symm ▸ hi)).deg = 2 →
         2 * (cf[i]'(hcfl.symm ▸ hi)).dF ≤ _b cf + 2) ∧
       (∀ it ∈ bf, it.deg = 2 → it.dF = 0)))
   (hnot33_D0 : _b bf + _b cf = 0 →
     ¬ ((bf[0]'(_U hbfl hM3)).deg = 3 ∧ (cf[0]'(_U hcfl hM3)).deg = 3))
   (hna3 : ¬ ((∀ it ∈ bf, it.deg = 3) ∧ (∀ it ∈ cf, it.deg = 3) ∧ sr = M - 2 ∧ b₁ = 1 ∧ c₁ = 1))
   (hsr : sr ≤ _j bf cf ∨ M = 3)
   (hd : d = p + q + t + sr + _i bf + _i cf) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x = t ::ₘ p ::ₘ q ::ₘ
       Multiset.replicate (sr + _i bf + _i cf) 1 ∧
     fullCycleType y = _n bf + _c bf + _c cf +
       Multiset.replicate b₁ 1 ∧
     fullCycleType z = _o cf + _d bf + _d cf +
       Multiset.replicate c₁ 1 ∧
     x * y * z = 1 ∧ Transitive x y z := by
 rcases hdeg2_side with ⟨hb2, hc0⟩ | ⟨hc2, hb0⟩
 · exact _u hM3 hp2 hpq hq3 hqt hb1 hc1 bf cf hbfl hcfl hbflex hcflex
     hbf_all hbf0 hcf_all hcf0 h2_b h2_c hsum1 hsum2 hsum_f hsrc hsrb hb2
     (fun i hi h2 => by rw [hc0 _ (List.getElem_mem _) h2]; omega)
     (Or.inr (Or.inl (fun it hit h2 _ => hc0 it hit h2))) hnot33_D0 hna3 hsr hd
 · exact _u hM3 hp2 hpq hq3 hqt hb1 hc1 bf cf hbfl hcfl hbflex hcflex
     hbf_all hbf0 hcf_all hcf0 h2_b h2_c hsum1 hsum2 hsum_f hsrc hsrb
     (fun i hi h2 => by rw [hb0 _ (List.getElem_mem _) h2]; omega) hc2
     (Or.inl (fun it hit h2 _ => hb0 it hit h2)) hnot33_D0 hna3 hsr hd

omit [Fact H1] [Fact H2] [Fact H3] [Fact H4] in
private lemma _aW {α β : Type*} [DecidableEq β]
   (ops : List α) (f : α → ℕ) (L : List (ℕ × β))
   (hp : (L.map Prod.fst).Perm (ops.map f)) :
   ∃ tg : List β, tg.length = ops.length ∧ ((ops.map f).zip tg).Perm L := by
 induction ops generalizing L with
 | nil =>
   have hL : L = [] := List.map_eq_nil_iff.mp (List.Perm.nil_eq hp.symm).symm
   subst hL; exact ⟨[], rfl, List.Perm.refl _⟩
 | cons op tl ih =>
   have hmem : f op ∈ L.map Prod.fst := hp.mem_iff.mpr (by simp)
   rcases List.mem_map.mp hmem with ⟨⟨w, b⟩, hwb, hw⟩
   dsimp only at hw; subst hw
   have hpe : ((f op, b) :: L.erase (f op, b)).Perm L := (List.perm_cons_erase hwb).symm
   have hp' : ((L.erase (f op, b)).map Prod.fst).Perm (tl.map f) := by
     have h1 : (f op :: (L.erase (f op, b)).map Prod.fst).Perm (f op :: tl.map f) :=
       (hpe.map Prod.fst).trans hp
     exact h1.cons_inv
   rcases ih (L.erase (f op, b)) hp' with ⟨tg', hlen', hpt'⟩
   exact ⟨b :: tg', by simp [hlen'], by
     simpa only [List.map_cons, List.zip_cons_cons] using (hpt'.cons (f op, b)).trans hpe⟩

omit [Fact H1] [Fact H2] [Fact H3] [Fact H4] in
private lemma _bg {β : Type*} [DecidableEq β] (xs : List ℕ) (tg : List β)
   (hlen : xs.length = tg.length) (h1 : ∀ x ∈ xs, x = 1) (k : β) :
   ((xs.zip tg).map (fun z => if z.2 = k then z.1 else 0)).sum = tg.count k := by
 induction xs generalizing tg with
 | nil => cases tg with | nil => rfl | cons _ _ => simp at hlen
 | cons x tl ih =>
   cases tg with
   | nil => simp at hlen
   | cons b ftl =>
     simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
     have hx : x = 1 := h1 x (by simp)
     subst hx
     simp only [List.zip_cons_cons, List.map_cons, List.sum_cons, List.count_cons,
       ih ftl hlen (fun y hy => h1 y (by simp [hy]))]
     by_cases hbk : b = k
     · subst hbk; simp [Nat.add_comm]
     · simp [hbk]

omit [Fact H1] [Fact H2] [Fact H3] [Fact H4] in
private lemma _aH (q : Fin 3 → ℕ) (k : Fin 3) :
   (List.replicate (q 0) (0 : Fin 3) ++ List.replicate (q 1) 1 ++ List.replicate (q 2) 2).count k = q k := by
 fin_cases k <;> simp [List.count_append, List.count_replicate]

omit [Fact H1] [Fact H2] [Fact H3] [Fact H4] in
private lemma _bh (T : Fin 3 → List ℕ) (k : Fin 3) :
   (((T 0).map (·, (0 : Fin 3)) ++ (T 1).map (·, 1) ++ (T 2).map (·, 2)).map
     (fun z : ℕ × Fin 3 => if z.2 = k then z.1 else 0)).sum = (T k).sum := by
 have aux : ∀ (a : Fin 3) (L : List ℕ),
     ((L.map (·, a)).map (fun z : ℕ × Fin 3 => if z.2 = k then z.1 else 0)).sum = if a = k then L.sum else 0 := by
   intro a L; induction L with
   | nil => simp
   | cons x tl ih =>
     simp only [List.map_cons, List.sum_cons, ih]
     split_ifs <;> simp
 simp only [List.map_append, List.sum_append, aux]
 fin_cases k <;> simp

omit [Fact H2] in
private lemma _at {d M p q t sr b₁ c₁ Dm : ℕ}
   (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
   (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁) (hDm3 : 3 ≤ Dm)
   (bf cf : List _a) (hbfl : bf.length = M) (hcfl : cf.length = M)
   (hbflex : List.Pairwise _g bf) (hcflex : List.Pairwise _g cf)
   (hbf_all : ∀ it ∈ bf, it.valid true) (hcf_all : ∀ it ∈ cf, it.valid false)
   (hbf0 : 3 ≤ (bf[0]'(_U hbfl hM3)).deg)
   (hcf0 : 3 ≤ (cf[0]'(_U hcfl hM3)).deg)
   (hbf_op1 : ∀ it ∈ bf, ∀ op ∈ it.ops, _q op = 1)
   (hcf_ops : ∀ it ∈ cf, ∀ op ∈ it.ops, 1 ≤ _q op ∧ _q op ≤ Dm)
   (hbf_d2 : ∀ z ∈ bf, z.deg = 2 → z.dF = 0 ∨ ∃ w ∈ bf.erase z, z.dF ≤ w.dF + 1)
   (hbf_gap : ∀ it ∈ bf, 3 ≤ it.deg → (bf[0]'(_U hbfl hM3)).dF < it.dF →
     (bf[0]'(_U hbfl hM3)).deg ≤ it.deg + (cf[M - 1]'(_aA hcfl hM3)).deg)
   (hcf_gap : ∀ it ∈ cf, 3 ≤ it.deg → ((cf[0]'(_U hcfl hM3)).dF + Dm < it.dF ∨
     (¬ (Dm - 2 ≤ (bf[0]'(_U hbfl hM3)).dF) ∧ (cf[0]'(_U hcfl hM3)).dF < it.dF)) →
     (cf[0]'(_U hcfl hM3)).deg ≤ it.deg + (bf[M - 1]'(_aA hbfl hM3)).deg)
   (hhub_all :
     let n := M - 3
     let B (i : Fin (n + 3)) := (bf[i.val]'(by clear * - hbfl hM3 i; omega)).deg
     let C (i : Fin (n + 3)) := (cf[i.val]'(by clear * - hcfl hM3 i; omega)).deg
     let a (i : Fin (n + 3)) := (bf[i.val]'(by clear * - hbfl hM3 i; omega)).dF
     let O (i : Fin (n + 3)) := (cf[i.val]'(by clear * - hcfl hM3 i; omega)).ops.map _q
     let f i := (O i).sum; let u i := (O i).count 1; let v i := ((O i).filter (2 ≤ ·)).sum
     let hA := (∀ i, 3 ≤ B i) ∧ 3 ≤ b₁ + c₁
     let gB x := x ≤ a 0 ∨ ∃ w, 3 ≤ B w ∧ x ≤ a w ∧ (4 ≤ B w ∨ hA)
     gB (Dm - 2) ∨
     (∃ w, 3 ≤ B w ∧ (Dm - 1 ≤ a w ∨ Dm - 2 ≤ a w ∧ (3 ≤ (univ.filter (1 ≤ a ·)).card ∨ 4 ≤ C 0 ∧ ∀ i, C i = 3 → f i ≤ f 0))) ∨
     (∃ i, Dm ≤ v i) ∧ (∀ i, 0 < v i → 3 ≤ C i) ∧ ((∀ i, 0 < v i → Dm - 2 ≤ a 0 + u i) ∨ ∃ x y, Dm ≤ 2 + x + y ∧ (∀ i, y ≤ u i) ∧ gB x))
   (hCap0 : 2 * (Dm - 1) ≤ b₁ + c₁ + _b bf + _A cf ∧
     ∀ it_b ∈ bf, ∀ it_c ∈ cf, Dm + (it_b.dF + it_c.u1) ≤ b₁ + c₁ + _b bf + _A cf)
   (hCap_df : 3 * Dm - 2 ≤ b₁ + c₁ + _b bf + _b cf)
   (hDm_ex : Dm ≤ _b cf)
   (hcf_d2_top : ∀ z ∈ cf, z.deg = 2 → z.dF ≤ (cf[0]'(_U hcfl hM3)).dF + Dm ∨
     (∃ w ∈ cf, 3 ≤ w.deg ∧ z.dF ≤ w.dF) ∨
     (_G z = 0 ∧ 2 * z.dF + Dm ≤ _b cf + 1))
   (hs1 : (bf.map _a.deg).sum = (2 * M + 1) + sr + c₁)
   (hs2 : (bf.map _a.deg).sum + b₁ = (cf.map _a.deg).sum + c₁)
   (hsum_f : p + q + t = (2 * M + 1) + _b bf + _b cf + b₁ + c₁)
   (hsrc : sr + 3 ≤ M + c₁) (hsrb : sr + 3 ≤ M + b₁)
   (hub_b : 3 + sr + _b bf ≤ M + b₁)
   (hna3 : ¬ ((∀ it ∈ bf, it.deg = 3) ∧ (∀ it ∈ cf, it.deg = 3) ∧ sr = M - 2 ∧ b₁ = 1 ∧ c₁ = 1))
   (hsr : sr ≤ _j bf cf ∨ M = 3)
   (hd : d = p + q + t + sr + _i bf + _i cf) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x = t ::ₘ p ::ₘ q ::ₘ
       Multiset.replicate (sr + _i bf + _i cf) 1 ∧
     fullCycleType y = _n bf + _c bf + _c cf +
       Multiset.replicate b₁ 1 ∧
     fullCycleType z = _o cf + _d bf + _d cf +
       Multiset.replicate c₁ 1 ∧
     x * y * z = 1 ∧ Transitive x y z := by
 by_cases hlow : M + 1 ≤ t ∧ M ≤ p + q - 2
 · have hH3 : H3 := Fact.out
   dsimp only [H3] at hH3
   set n := M - 3
   have hn3 : n + 3 = M := by clear * - hM3; omega
   have hn2 : n + 2 = M - 1 := by clear * - hM3; omega
   let bi (i : Fin (n + 3)) : _a := bf[i.val]'(by clear * - hbfl hn3 i; omega)
   let ci (i : Fin (n + 3)) : _a := cf[i.val]'(by clear * - hcfl hn3 i; omega)
   let B (i : Fin (n + 3)) : ℕ := (bi i).deg
   let C (i : Fin (n + 3)) : ℕ := (ci i).deg
   let a (i : Fin (n + 3)) : ℕ := (bi i).dF
   let O (i : Fin (n + 3)) : List ℕ := (ci i).ops.map _q
   have hO_sum : ∀ i, (O i).sum = (ci i).dF := fun i => by
     have aux : ∀ ops : List S5Op, (ops.map _q).sum = _t ops := fun ops => by
       induction ops with | nil => rfl | cons x r ih => simp [_t, ih]
     exact aux (ci i).ops
   have hO_u1 : ∀ i, (O i).count 1 = (ci i).u1 := fun i => by
     have aux : ∀ ops : List S5Op, (ops.map _q).count 1 = (ops.filter (fun op => decide (_q op = 1))).length := fun ops => by
       induction ops with | nil => rfl | cons x r ih =>
         simp only [List.map_cons, List.count_cons, List.filter_cons]
         by_cases h1 : _q x = 1 <;> simp [h1, ih]
     exact aux (ci i).ops
   have hO_o2 : ∀ i, ((O i).filter (2 ≤ ·)).sum = _G (ci i) := fun i => by
     have aux : ∀ ops : List S5Op, ((ops.map _q).filter (fun x => decide (2 ≤ x))).sum =
         ((ops.filter (fun op => decide (2 ≤ _q op))).map _q).sum := fun ops => by
       rw [List.filter_map]; rfl
     exact aux (ci i).ops
   have hA_eq : (∑ i : Fin (n + 3), a i) = _b bf := by
     rw [_b, _h bf (hbfl.trans hn3.symm)]
   have hF_eq : (∑ i : Fin (n + 3), (O i).sum) = _b cf := by
     simp_rw [hO_sum]; rw [_b, _h cf (hcfl.trans hn3.symm)]
   have hU1_eq : (∑ i : Fin (n + 3), (O i).count 1) = _A cf := by
     simp_rw [hO_u1]; rw [_A, _h cf (hcfl.trans hn3.symm)]
   have hSB_eq : (∑ i : Fin (n + 3), B i) = (bf.map _a.deg).sum := by
     rw [_h bf (hbfl.trans hn3.symm)]
   have hSC_eq : (∑ i : Fin (n + 3), C i) = (cf.map _a.deg).sum := by
     rw [_h cf (hcfl.trans hn3.symm)]
   have hdc_eq : (∑ i : Fin (n + 3), min (B i - 2) (C i - 2)) - 1 = _j bf cf := by
     have h1 := _p bf cf (by clear * - hM3; omega) hbfl hcfl hbf0 hcf0
     have h2 : (((bf.map (fun it => it.deg - 2)).zip (cf.map (fun it => it.deg - 2))).map (fun p => min p.1 p.2)).sum =
         ∑ i : Fin (n + 3), min (B i - 2) (C i - 2) := by
       rw [← List.sum_ofFn]; congr 1
       apply List.ext_getElem (by simp [hbfl, hcfl, hn3]); intro i hi _
       simp only [List.getElem_map, List.getElem_zip, List.getElem_ofFn, B, C, bi, ci]
     rw [h2] at h1; clear * - h1; omega
   have hbf_len_eq : ∀ i, (bi i).ops.length = a i := fun i => by
     have h1 := hbf_op1 (bi i) (List.getElem_mem _)
     have aux : ∀ ops, (∀ op ∈ ops, _q op = 1) → ops.length = _t ops := fun ops h => by
       induction ops with | nil => rfl | cons op tl ih =>
         simp only [List.length_cons, _t, h op (by simp), ih (fun q hq => h q (by simp [hq]))]; exact Nat.add_comm _ 1
     exact aux (bi i).ops h1
   have hbf_d2' : ∀ i, B i = 2 → a i = 0 ∨ ∃ j ≠ i, a i ≤ a j + 1 := fun i h2 => by
     rcases hbf_d2 (bi i) (List.getElem_mem _) h2 with h0 | ⟨w, hw, hle⟩
     · exact Or.inl h0
     · have hmem_e : w ∈ bf.erase (bi i) := hw
       have hmem_b : w ∈ bf := List.mem_of_mem_erase hmem_e
       by_cases hweq : w = bi i
       · subst hweq
         have hcnt2 : 2 ≤ bf.count (bi i) := by
           have h1 := List.count_pos_iff.mpr hmem_e
           rw [List.count_erase_self] at h1; clear * - h1; omega
         have h2idx : ∃ j : Fin (n + 3), j ≠ i ∧ bi j = bi i := by
           by_contra hall; push Not at hall
           have hlen : bf.length = n + 3 := hbfl.trans hn3.symm
           have hcf : bf.count (bi i) = (univ.filter (fun j : Fin (n + 3) => bi j = bi i)).card := by
             have haux : ∀ {m : ℕ} (L : List _a) (hL : L.length = m) (x : _a),
                 L.count x = (univ.filter (fun j : Fin m => L[j.val]'(hL.symm ▸ j.isLt) = x)).card := by
               intro m L hL x; induction L generalizing m with
               | nil => subst hL; simp
               | cons a tl ih =>
                 cases m with
                 | zero => simp at hL
                 | succ m' =>
                   simp only [List.length_cons, Nat.add_right_cancel_iff] at hL
                   rw [List.count_cons, Finset.card_filter, Fin.sum_univ_succ]
                   have htl : (∑ j : Fin m', if (a :: tl)[j.succ.val]'(by simp [hL]) = x then 1 else 0) =
                       (univ.filter (fun j : Fin m' => tl[j.val]'(hL.symm ▸ j.isLt) = x)).card := by
                     rw [Finset.card_filter]; rfl
                   rw [htl, ← ih hL]; by_cases hax : a = x <;> simp [hax, Nat.add_comm]
             exact haux bf hlen (bi i)
           have hsub : (univ.filter (fun j : Fin (n + 3) => bi j = bi i)) ⊆ {i} := fun j hj => by
             rw [Finset.mem_singleton]; by_contra hji; exact hall j hji (Finset.mem_filter.mp hj).2
           have hcnt1 : bf.count (bi i) ≤ 1 := hcf.symm ▸ (Finset.card_le_card hsub).trans (by simp)
           clear * - hcnt1 hcnt2; omega
         rcases h2idx with ⟨j, hji, hjeq⟩
         exact Or.inr ⟨j, hji, by dsimp only [a]; rw [hjeq]; clear * -; omega⟩
       · rcases List.getElem_of_mem hmem_b with ⟨j, hj, rfl⟩
         exact Or.inr ⟨⟨j, by clear * - hj hbfl hn3; omega⟩, fun h => hweq (by cases h; rfl), hle⟩
   specialize hH3 n p q t sr b₁ c₁ Dm B C a O
   simp only [hn3] at hH3
   rcases hH3 hp2 hpq hq3 hqt hlow.1 hlow.2 hb1 hc1 hDm3
       (fun i => ⟨(hbf_all _ (List.getElem_mem _)).1, (hcf_all _ (List.getElem_mem _)).1, fun x hx => by
         rcases List.mem_map.mp hx with ⟨op, hop, rfl⟩
         exact hcf_ops _ (List.getElem_mem _) op hop⟩)
       (fun i j hij => ⟨List.pairwise_iff_getElem.mp hbflex i.val j.val (by clear * - hbfl hn3 i; omega) (by clear * - hbfl hn3 j; omega) hij,
         by simp_rw [hO_sum]; exact List.pairwise_iff_getElem.mp hcflex i.val j.val (by clear * - hcfl hn3 i; omega) (by clear * - hcfl hn3 j; omega) hij⟩)
       hbf0 hcf0 hbf_d2'
       (fun i h3 hlt => by
         have h := hbf_gap (bi i) (List.getElem_mem _) h3 hlt
         simpa [B, C, bi, ci, Fin.last, hn2] using h)
       (fun i h3 hor => by
         simp_rw [hO_sum] at hor
         have h := hcf_gap (ci i) (List.getElem_mem _) h3 hor
         simpa [B, C, bi, ci, Fin.last, hn2] using h)
       hhub_all
       (by rw [hA_eq, hU1_eq]; exact hCap0.1)
       (fun i j => by dsimp only [a]; rw [hA_eq, hU1_eq, hO_u1 j]; have := hCap0.2 (bi i) (List.getElem_mem _) (ci j) (List.getElem_mem _); clear * - this; omega)
       (by rw [hA_eq, hF_eq]; exact hCap_df)
       (by rw [hF_eq]; exact hDm_ex)
       (fun i h2 => by
         rw [hO_sum i, hO_sum 0, hO_o2 i, hF_eq]
         rcases hcf_d2_top (ci i) (List.getElem_mem _) h2 with h1 | ⟨w, hw, hw3, hwle⟩ | h3
         · exact Or.inl h1
         · rcases List.getElem_of_mem hw with ⟨j, hj, rfl⟩
           exact Or.inr (Or.inl ⟨⟨j, by clear * - hj hcfl hn3; omega⟩, hw3, by rw [hO_sum]; exact hwle⟩)
         · exact Or.inr (Or.inr h3))
       (by rw [hSB_eq]; exact hs1) (by rw [hSB_eq, hSC_eq]; exact hs2)
       (by rw [hA_eq, hF_eq]; exact hsum_f) hsrc (by rw [hA_eq]; exact hub_b)
       (fun ⟨hsr', hb1', hc1', hall⟩ => hna3 ⟨fun it hit => by
           rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩; exact (hall ⟨i, by clear * - hi hbfl hn3; omega⟩).1,
         fun it hit => by
           rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩; exact (hall ⟨i, by clear * - hi hcfl hn3; omega⟩).2,
         hsr', hb1', hc1'⟩)
       (by rw [hdc_eq]; exact hsr) with
     ⟨π, σ, d0, eb, ec, gb, gc, m, jb, jc, r, hb, hc, P, Q, T,
      hQT, hd0, hj, hsr_eq, hkb, hkc, hB0, hC0, hI, hm, hK0, hK1, hK2, hW⟩
   have htg_c : ∀ i : Fin (n + 3), ∃ tg : List (Fin 3),
       tg.length = (ci (σ i)).ops.length ∧
       (((ci (σ i)).ops.map _q).zip tg).Perm
         ((T i 0).map (·, (0 : Fin 3)) ++ (T i 1).map (·, 1) ++ (T i 2).map (·, 2)) := fun i => by
     refine _aW (ci (σ i)).ops _q _ ?_
     have hmap : (((T i 0).map (·, (0 : Fin 3)) ++ (T i 1).map (·, 1) ++ (T i 2).map (·, 2)).map Prod.fst) =
         T i 0 ++ T i 1 ++ T i 2 := by simp [List.map_append, List.map_map, Function.comp_def]
     rw [hmap]; exact (hQT i).2
   choose tgc htgc_len htgc_perm using htg_c
   let tgb (i : Fin (n + 3)) : List (Fin 3) :=
     List.replicate (Q i 0) 0 ++ List.replicate (Q i 1) 1 ++ List.replicate (Q i 2) 2
   let tg (s : Bool) (i : Fin (n + 3)) : List (Fin 3) := if s then tgb i else tgc i
   let e0 : Bool → ℕ := fun s => if s then eb else ec
   let k0 : Bool → ℕ := fun s => if s then gb else gc
   let j : Bool → Fin (n + 2) := fun s => if s then jb else jc
   let ek : Bool → Fin (n + 2) → ℕ := fun s x => if s then hb x else hc x
   let Bp (i : Fin (n + 3)) : _a := bi (π i)
   let Cp (i : Fin (n + 3)) : _a := ci (σ i)
   have htgb_len : ∀ i, (tgb i).length = (Bp i).ops.length := fun i => by
     have h1 : (tgb i).length = ∑ x : Fin 3, Q i x := by
       simp only [tgb, List.length_append, List.length_replicate, Fin.sum_univ_three]
     rw [h1, (hQT i).1, ← hbf_len_eq (π i)]
   have htgb_sum : ∀ i (k : Fin 3),
       ((((Bp i).ops.map _q).zip (tgb i)).map (fun z => if z.2 = k then z.1 else 0)).sum = Q i k := fun i k => by
     rw [_bg _ _ (by simp [htgb_len i]) (fun x hx => by
       rcases List.mem_map.mp hx with ⟨op, hop, rfl⟩; exact hbf_op1 _ (List.getElem_mem _) op hop) k]
     exact _aH (Q i) k
   have htgc_sum : ∀ i (k : Fin 3),
       ((((Cp i).ops.map _q).zip (tgc i)).map (fun z => if z.2 = k then z.1 else 0)).sum = (T i k).sum := fun i k => by
     rw [((htgc_perm i).map (fun z => if z.2 = k then z.1 else 0)).sum_eq]
     exact _bh (T i) k
   have hsum_face : ∀ k : Fin 3,
       (∑ s : Bool, ∑ i : Fin (n + 3), ((((if s then Bp i else Cp i).ops.map _q).zip (tg s i)).map
         (fun z => if z.2 = k then z.1 else 0)).sum) = ∑ i : Fin (n + 3), (Q i k + (T i k).sum) := fun k => by
     rw [Fintype.sum_bool, ← Finset.sum_add_distrib]
     refine Finset.sum_congr rfl (fun i _ => ?_)
     simp only [tg, ite_true, Bool.false_eq_true, ite_false, htgb_sum i k, htgc_sum i k]
   have hBp_ds : (∑ i, (Bp i).ds) = _i bf := by
     dsimp only [Bp]; rw [Equiv.sum_comp π (fun i => (bi i).ds), _i, _h bf (hbfl.trans hn3.symm)]
   have hCp_ds : (∑ i, (Cp i).ds) = _i cf := by
     dsimp only [Cp]; rw [Equiv.sum_comp σ (fun i => (ci i).ds), _i, _h cf (hcfl.trans hn3.symm)]
   have hres := _aR (n := n) (d := d) (p := p) (q := q) (t := t) (sr := sr) (b₁ := b₁) (c₁ := c₁) (d0 := d0)
     e0 k0 m j r ek P Bp Cp (fun i => hbf_all _ (List.getElem_mem _)) (fun i => hcf_all _ (List.getElem_mem _)) tg
     (fun s i => by cases s; exact htgc_len i; exact htgb_len i)
     (by rcases hd0 with h0 | ⟨x, hx⟩
         · exact Or.inr (Or.inr (Or.inr h0))
         · fin_cases x
           · exact Or.inl (Finset.card_eq_zero.mpr hx)
           · exact Or.inr (Or.inl (Finset.card_eq_zero.mpr hx))
           · exact Or.inr (Or.inr (Or.inl (Finset.card_eq_zero.mpr hx))))
     hj hsr_eq hkb hkc
     (fun s => by cases s; exact hC0; exact hB0)
     (fun s u => by cases s; exact (hI u).2.1; exact (hI u).1)
     (fun s u f hf => by
       cases s
       · dsimp only [tg] at hf; simp only [Bool.false_eq_true, ite_false] at hf
         have hmem_snd : f ∈ (((Cp u.succ).ops.map _q).zip (tgc u.succ)).map Prod.snd := by
           rw [List.map_snd_zip (le_of_eq (by simp [Cp, htgc_len u.succ]))]; exact hf
         have hmem_L := ((htgc_perm u.succ).map Prod.snd).mem_iff.mp hmem_snd
         intro heq; subst heq
         have hnil := (hI u).2.2.2
         simp only [List.map_append, List.map_map, Function.comp_def, List.mem_append, List.mem_map] at hmem_L
         rcases hmem_L with (⟨_, hmem, h0⟩ | ⟨_, hmem, h1⟩) | ⟨_, hmem, h2⟩
         · rw [h0, hnil] at hmem; simp at hmem
         · rw [h1, hnil] at hmem; simp at hmem
         · rw [h2, hnil] at hmem; simp at hmem
       · dsimp only [tg] at hf; simp only [ite_true] at hf
         intro heq; subst heq
         have hpos := List.count_pos_iff.mpr hf
         rw [_aH (Q u.succ), (hI u).2.2.1] at hpos; clear * - hpos; omega)
     hm (by rw [hsum_face 0]; exact hK0) (by rw [hsum_face 1]; simpa only [Fin.reduceAdd] using hK1) (by rw [hsum_face 2]; simpa only [Fin.reduceAdd] using hK2)
     hW (by rw [hBp_ds, hCp_ds]; exact hd)
   have hBy : (List.ofFn (fun i => (Bp i).deg + (Bp i).dbw) : Multiset ℕ) = _n bf := by
     dsimp only [Bp]; rw [_a5 π (fun i => (bi i).deg + (bi i).dbw), _n, _L bf (hbfl.trans hn3.symm)]
   have hCz : (List.ofFn (fun i => (Cp i).deg + (Cp i).dbc) : Multiset ℕ) = _o cf := by
     dsimp only [Cp]; rw [_a5 σ (fun i => (ci i).deg + (ci i).dbc), _o, _L cf (hcfl.trans hn3.symm)]
   have hBbe : (∑ i, (Bp i).bExt) = _c bf := by
     dsimp only [Bp]; rw [Equiv.sum_comp π (fun i => (bi i).bExt), _c, _h bf (hbfl.trans hn3.symm)]
   have hCbe : (∑ i, (Cp i).bExt) = _c cf := by
     dsimp only [Cp]; rw [Equiv.sum_comp σ (fun i => (ci i).bExt), _c, _h cf (hcfl.trans hn3.symm)]
   have hBce : (∑ i, (Bp i).cExt) = _d bf := by
     dsimp only [Bp]; rw [Equiv.sum_comp π (fun i => (bi i).cExt), _d, _h bf (hbfl.trans hn3.symm)]
   have hCce : (∑ i, (Cp i).cExt) = _d cf := by
     dsimp only [Cp]; rw [Equiv.sum_comp σ (fun i => (ci i).cExt), _d, _h cf (hcfl.trans hn3.symm)]
   rw [hBp_ds, hCp_ds, hBy, hCz, hBbe, hCbe, hBce, hCce] at hres
   exact hres
 · refine _ab hM3 hp2 hpq hq3 hqt hlow hb1 hc1 bf cf hbfl hcfl hbflex hcflex
     hbf_all hbf0 hcf_all hcf0 ?_ hs1 hs2 hsum_f hsrc hsrb hsr hd
   intro h0 _; clear * - h0 hDm_ex hDm3; omega

omit [Fact H2] in
private lemma _bj {d M p q t sr b₁ c₁ Dm : ℕ}
   (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
   (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁) (hDm3 : 3 ≤ Dm)
   (bf cf : List _a) (hbfl : bf.length = M) (hcfl : cf.length = M)
   (hbflex : List.Pairwise _g bf) (hcflex : List.Pairwise _g cf)
   (hbf_all : ∀ it ∈ bf, it.valid true) (hcf_all : ∀ it ∈ cf, it.valid false)
   (hbf0 : 3 ≤ (bf[0]'(_U hbfl hM3)).deg)
   (hcf0 : 3 ≤ (cf[0]'(_U hcfl hM3)).deg)
   (hbf_op1 : ∀ it ∈ bf, ∀ op ∈ it.ops, _q op = 1)
   (hcf_ops : ∀ it ∈ cf, ∀ op ∈ it.ops, 1 ≤ _q op ∧ _q op ≤ Dm)
   (hbf_d2 : ∀ z ∈ bf, z.deg = 2 → z.dF = 0 ∨ ∃ w ∈ bf.erase z, z.dF ≤ w.dF + 1)
   (hbf_gap : ∀ it ∈ bf, 3 ≤ it.deg → (bf[0]'(_U hbfl hM3)).dF < it.dF →
     (bf[0]'(_U hbfl hM3)).deg ≤ it.deg + (cf[M - 1]'(_aA hcfl hM3)).deg)
   (hcf_gap : ∀ it ∈ cf, 3 ≤ it.deg → ((cf[0]'(_U hcfl hM3)).dF + Dm < it.dF ∨
     (¬ (Dm - 2 ≤ (bf[0]'(_U hbfl hM3)).dF) ∧ (cf[0]'(_U hcfl hM3)).dF < it.dF)) →
     (cf[0]'(_U hcfl hM3)).deg ≤ it.deg + (bf[M - 1]'(_aA hbfl hM3)).deg)
   (hDm_hub : (Dm - 2 ≤ (bf[0]'(_U hbfl hM3)).dF) ∨
     ((∃ y ∈ cf, Dm ≤ _G y) ∧ (∀ y ∈ cf, 0 < _G y → 3 ≤ y.deg ∧ Dm - 2 ≤ (bf[0]'(_U hbfl hM3)).dF + y.u1)))
   (hCap0 : 2 * (Dm - 1) ≤ b₁ + c₁ + _b bf + _A cf ∧
     ∀ it_b ∈ bf, ∀ it_c ∈ cf, Dm + (it_b.dF + it_c.u1) ≤ b₁ + c₁ + _b bf + _A cf)
   (hCap_df : 3 * Dm - 2 ≤ b₁ + c₁ + _b bf + _b cf)
   (hDm_ex : Dm ≤ _b cf)
   (_hcf_dom_ex : ∀ it ∈ cf, (∃ w ∈ cf, 3 ≤ w.deg ∧ it.dF ≤ w.dF + Dm) ∨
     (it.deg = 2 ∧ _G it = 0 ∧ 2 * it.dF + Dm ≤ _b cf + 1))
   (hcf_d2_top : ∀ z ∈ cf, z.deg = 2 → z.dF ≤ (cf[0]'(_U hcfl hM3)).dF + Dm ∨
     (∃ w ∈ cf, 3 ≤ w.deg ∧ z.dF ≤ w.dF) ∨
     (_G z = 0 ∧ 2 * z.dF + Dm ≤ _b cf + 1))
   (hs1 : (bf.map _a.deg).sum = (2 * M + 1) + sr + c₁)
   (hs2 : (bf.map _a.deg).sum + b₁ = (cf.map _a.deg).sum + c₁)
   (hsum_f : p + q + t = (2 * M + 1) + _b bf + _b cf + b₁ + c₁)
   (hsrc : sr + 3 ≤ M + c₁) (hsrb : sr + 3 ≤ M + b₁)
   (hub_b : 3 + sr + _b bf ≤ M + b₁)
   (hna3 : ¬ ((∀ it ∈ bf, it.deg = 3) ∧ (∀ it ∈ cf, it.deg = 3) ∧ sr = M - 2 ∧ b₁ = 1 ∧ c₁ = 1))
   (hsr : sr ≤ _j bf cf ∨ M = 3)
   (hd : d = p + q + t + sr + _i bf + _i cf) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x = t ::ₘ p ::ₘ q ::ₘ
       Multiset.replicate (sr + _i bf + _i cf) 1 ∧
     fullCycleType y = _n bf + _c bf + _c cf +
       Multiset.replicate b₁ 1 ∧
     fullCycleType z = _o cf + _d bf + _d cf +
       Multiset.replicate c₁ 1 ∧
     x * y * z = 1 ∧ Transitive x y z := by
 have hn3 : (M - 3) + 3 = M := by clear * - hM3; omega
 have hO_o2 : ∀ it : _a, ((it.ops.map _q).filter (fun x => decide (2 ≤ x))).sum = _G it := fun it => by
   rw [List.filter_map]; rfl
 have hO_u1 : ∀ it : _a, (it.ops.map _q).count 1 = it.u1 := fun it => by
   have aux : ∀ ops : List S5Op, (ops.map _q).count 1 = (ops.filter (fun op => decide (_q op = 1))).length := fun ops => by
     induction ops with | nil => rfl | cons x r ih =>
       simp only [List.map_cons, List.count_cons, List.filter_cons]
       by_cases h1 : _q x = 1 <;> simp [h1, ih]
   exact aux it.ops
 refine _at hM3 hp2 hpq hq3 hqt hb1 hc1 hDm3 bf cf hbfl hcfl hbflex hcflex
   hbf_all hcf_all hbf0 hcf0 hbf_op1 hcf_ops hbf_d2 hbf_gap hcf_gap ?_
   hCap0 hCap_df hDm_ex hcf_d2_top hs1 hs2 hsum_f hsrc hsrb hub_b hna3 hsr hd
 rcases hDm_hub with h0 | ⟨⟨y, hy, hyDm⟩, hall⟩
 · exact Or.inl (Or.inl h0)
 · rcases List.getElem_of_mem hy with ⟨j, hj, rfl⟩
   refine Or.inr (Or.inr ⟨⟨⟨j, by clear * - hj hcfl hn3; omega⟩, ?_⟩, fun i hpos => ?_, Or.inl fun i hpos => ?_⟩)
   · dsimp only; simpa only [hO_o2] using hyDm
   · dsimp only at hpos; rw [hO_o2] at hpos; exact (hall _ (List.getElem_mem _) hpos).1
   · dsimp only at hpos ⊢; rw [hO_o2] at hpos; rw [hO_u1]; exact (hall _ (List.getElem_mem _) hpos).2

omit [Fact H2] in
private lemma _a9 {d M p q t sr b₁ c₁ Dm : ℕ}
   (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
   (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁) (hDm3 : 3 ≤ Dm)
   (bf cf : List _a) (hbfl : bf.length = M) (hcfl : cf.length = M)
   (hbflex : List.Pairwise _g bf) (hcflex : List.Pairwise _g cf)
   (hbf_all : ∀ it ∈ bf, it.valid true) (hcf_all : ∀ it ∈ cf, it.valid false)
   (hbf0 : 3 ≤ (bf[0]'(_U hbfl hM3)).deg)
   (hcf0 : 3 ≤ (cf[0]'(_U hcfl hM3)).deg)
   (hbf_op1 : ∀ it ∈ bf, ∀ op ∈ it.ops, _q op = 1)
   (hcf_ops : ∀ it ∈ cf, ∀ op ∈ it.ops, 1 ≤ _q op ∧ _q op ≤ Dm)
   (hbf_d2 : ∀ z ∈ bf, z.deg = 2 → z.dF = 0 ∨ ∃ w ∈ bf.erase z, z.dF ≤ w.dF + 1)
   (hbf_gap : ∀ it ∈ bf, 3 ≤ it.deg → (bf[0]'(_U hbfl hM3)).dF < it.dF →
     (bf[0]'(_U hbfl hM3)).deg ≤ it.deg + (cf[M - 1]'(_aA hcfl hM3)).deg)
   (hcf_gap : ∀ it ∈ cf, 3 ≤ it.deg → ((cf[0]'(_U hcfl hM3)).dF + Dm < it.dF ∨
     (¬ (Dm - 2 ≤ (bf[0]'(_U hbfl hM3)).dF) ∧ (cf[0]'(_U hcfl hM3)).dF < it.dF)) →
     (cf[0]'(_U hcfl hM3)).deg ≤ it.deg + (bf[M - 1]'(_aA hbfl hM3)).deg)
   (hDm_ex_b : (Dm - 2 ≤ (bf[0]'(_U hbfl hM3)).dF) ∨
     (∃ w ∈ bf, (3 ≤ w.deg ∧ Dm - 1 ≤ w.dF) ∨ (4 ≤ w.deg ∧ Dm - 2 ≤ w.dF) ∨
       (3 ≤ w.deg ∧ Dm - 2 ≤ w.dF ∧
         (3 ≤ (bf.filter (fun z => decide (1 ≤ z.dF))).length ∨
           (4 ≤ (cf[0]'(_U hcfl hM3)).deg ∧
             ∀ it ∈ cf, it.deg = 3 → it.dF ≤ (cf[0]'(_U hcfl hM3)).dF) ∨
           ((∀ it ∈ bf, 3 ≤ it.deg) ∧ 3 ≤ b₁ + c₁)))) ∨
     (∃ B_hi C_hi : ℕ, Dm ≤ 2 + B_hi + C_hi ∧
       (∀ y ∈ cf, C_hi ≤ y.u1) ∧ (∀ y ∈ cf, 0 < _G y → 3 ≤ y.deg) ∧
       (∃ y ∈ cf, Dm ≤ _G y) ∧
       (B_hi ≤ (bf[0]'(_U hbfl hM3)).dF ∨
         ∃ w ∈ bf, 3 ≤ w.deg ∧ B_hi ≤ w.dF ∧
           (4 ≤ w.deg ∨ ((∀ it ∈ bf, 3 ≤ it.deg) ∧ 3 ≤ b₁ + c₁)))))
   (hCap0 : 2 * (Dm - 1) ≤ b₁ + c₁ + _b bf + _A cf ∧
     ∀ it_b ∈ bf, ∀ it_c ∈ cf, Dm + (it_b.dF + it_c.u1) ≤ b₁ + c₁ + _b bf + _A cf)
   (hCap_df : 3 * Dm - 2 ≤ b₁ + c₁ + _b bf + _b cf)
   (hDm_ex : Dm ≤ _b cf)
   (_hcf_dom_ex : ∀ it ∈ cf, (∃ w ∈ cf, 3 ≤ w.deg ∧ it.dF ≤ w.dF + Dm) ∨
     (it.deg = 2 ∧ _G it = 0 ∧ 2 * it.dF + Dm ≤ _b cf + 1))
   (hcf_d2_top : ∀ z ∈ cf, z.deg = 2 → z.dF ≤ (cf[0]'(_U hcfl hM3)).dF + Dm ∨
     (∃ w ∈ cf, 3 ≤ w.deg ∧ z.dF ≤ w.dF) ∨
     (_G z = 0 ∧ 2 * z.dF + Dm ≤ _b cf + 1))
   (hs1 : (bf.map _a.deg).sum = (2 * M + 1) + sr + c₁)
   (hs2 : (bf.map _a.deg).sum + b₁ = (cf.map _a.deg).sum + c₁)
   (hsum_f : p + q + t = (2 * M + 1) + _b bf + _b cf + b₁ + c₁)
   (hsrc : sr + 3 ≤ M + c₁) (hsrb : sr + 3 ≤ M + b₁)
   (hub_b : 3 + sr + _b bf ≤ M + b₁)
   (hna3 : ¬ ((∀ it ∈ bf, it.deg = 3) ∧ (∀ it ∈ cf, it.deg = 3) ∧ sr = M - 2 ∧ b₁ = 1 ∧ c₁ = 1))
   (hsr : sr ≤ _j bf cf ∨ M = 3)
   (hd : d = p + q + t + sr + _i bf + _i cf) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x = t ::ₘ p ::ₘ q ::ₘ
       Multiset.replicate (sr + _i bf + _i cf) 1 ∧
     fullCycleType y = _n bf + _c bf + _c cf +
       Multiset.replicate b₁ 1 ∧
     fullCycleType z = _o cf + _d bf + _d cf +
       Multiset.replicate c₁ 1 ∧
     x * y * z = 1 ∧ Transitive x y z := by
 have hn3 : (M - 3) + 3 = M := by clear * - hM3; omega
 have hO_sum : ∀ it : _a, (it.ops.map _q).sum = it.dF := fun it => by
   have aux : ∀ ops, (ops.map _q).sum = _t ops := fun ops => by
     induction ops with | nil => rfl | cons x r ih => simp [_t, ih]
   exact aux it.ops
 have hO_o2 : ∀ it : _a, ((it.ops.map _q).filter (fun x => decide (2 ≤ x))).sum = _G it := fun it => by
   rw [List.filter_map]; rfl
 have hO_u1 : ∀ it : _a, (it.ops.map _q).count 1 = it.u1 := fun it => by
   have aux : ∀ ops : List S5Op, (ops.map _q).count 1 = (ops.filter (fun op => decide (_q op = 1))).length := fun ops => by
     induction ops with | nil => rfl | cons x r ih =>
       simp only [List.map_cons, List.count_cons, List.filter_cons]
       by_cases h1 : _q x = 1 <;> simp [h1, ih]
   exact aux it.ops
 refine _at hM3 hp2 hpq hq3 hqt hb1 hc1 hDm3 bf cf hbfl hcfl hbflex hcflex
   hbf_all hcf_all hbf0 hcf0 hbf_op1 hcf_ops hbf_d2 hbf_gap hcf_gap ?_
   hCap0 hCap_df hDm_ex hcf_d2_top hs1 hs2 hsum_f hsrc hsrb hub_b hna3 hsr hd
 rcases hDm_ex_b with h0 | ⟨w, hw, hbr⟩ | ⟨B_hi, C_hi, hDmle, hChi, hO3, ⟨y, hy, hyDm⟩, hBhi⟩
 · exact Or.inl (Or.inl h0)
 · rcases List.getElem_of_mem hw with ⟨j, hj, rfl⟩
   let jf : Fin ((M - 3) + 3) := ⟨j, by clear * - hj hbfl hn3; omega⟩
   rcases hbr with ⟨h3, hd1⟩ | ⟨h4, hd2⟩ | ⟨h3, hd2, hcnt | ⟨hc4, hc3⟩ | ⟨hall3, hbc3⟩⟩
   · exact Or.inr (Or.inl ⟨jf, h3, Or.inl hd1⟩)
   · exact Or.inl (Or.inr ⟨jf, by dsimp only [jf]; clear * - h4; omega, hd2, Or.inl h4⟩)
   · refine Or.inr (Or.inl ⟨jf, h3, Or.inr ⟨hd2, Or.inl ?_⟩⟩)
     have hcard_eq : (univ.filter (fun i : Fin ((M - 3) + 3) => 1 ≤ (bf[i.val]'(by clear * - hbfl hM3 i; omega)).dF)).card =
         (bf.filter (fun z => decide (1 ≤ z.dF))).length := by
       simpa [decide_eq_true_eq] using _V bf (hbfl.trans hn3.symm) (fun z => decide (1 ≤ z.dF))
     rw [hcard_eq]; exact hcnt
   · exact Or.inr (Or.inl ⟨jf, h3, Or.inr ⟨hd2, Or.inr ⟨hc4, fun i hi3 => by
       dsimp only; rw [hO_sum, hO_sum]; exact hc3 _ (List.getElem_mem _) hi3⟩⟩⟩)
   · exact Or.inl (Or.inr ⟨jf, h3, hd2, Or.inr ⟨fun i => hall3 _ (List.getElem_mem _), hbc3⟩⟩)
 · rcases List.getElem_of_mem hy with ⟨j, hj, rfl⟩
   refine Or.inr (Or.inr ⟨⟨⟨j, by clear * - hj hcfl hn3; omega⟩, by dsimp only; simpa only [hO_o2] using hyDm⟩,
     fun i hpos => by dsimp only at hpos; rw [hO_o2] at hpos; exact hO3 _ (List.getElem_mem _) hpos,
     Or.inr ⟨B_hi, C_hi, hDmle, fun i => by dsimp only; rw [hO_u1]; exact hChi _ (List.getElem_mem _), ?_⟩⟩)
   rcases hBhi with h0 | ⟨w, hw, h3, hBle, h4 | ⟨hall3, hbc3⟩⟩
   · exact Or.inl h0
   · rcases List.getElem_of_mem hw with ⟨k, hk, rfl⟩
     exact Or.inr ⟨⟨k, by clear * - hk hbfl hn3; omega⟩, h3, hBle, Or.inl h4⟩
   · rcases List.getElem_of_mem hw with ⟨k, hk, rfl⟩
     exact Or.inr ⟨⟨k, by clear * - hk hbfl hn3; omega⟩, h3, hBle, Or.inr ⟨fun i => hall3 _ (List.getElem_mem _), hbc3⟩⟩

omit [Fact H3] in
private lemma _a0 {d M p q t sr b₁ c₁ : ℕ}
   (hM4 : 4 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
   (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁)
   (bf cf : List _a) (hbfl : bf.length = M) (hcfl : cf.length = M)
   (hbflex : List.Pairwise _g bf) (hcflex : List.Pairwise _g cf)
   (hbf_all : ∀ it ∈ bf, it.valid true) (hcf_all : ∀ it ∈ cf, it.valid false)
   (hbf_ge3 : ∀ it ∈ bf, 3 ≤ it.deg) (hbf0 : 4 ≤ (bf[0]'(by clear * - hM4 hbfl; omega)).deg)
   (hbf_3cl : ∀ it ∈ bf, it.deg = 3 → it.ops = [])
   (hcf0 : 3 ≤ (cf[0]'(by clear * - hM4 hcfl; omega)).deg) (hcf_le5 : ∀ it ∈ cf, it.deg ≤ 5)
   (hbf_op2 : ∀ it ∈ bf, ∀ op ∈ it.ops, _q op ≤ 2)
   (hbf_op1_or_c1 : ((∀ it ∈ bf, ∀ op ∈ it.ops, _q op = 1) ∧ 3 + sr + _b bf ≤ M + b₁) ∨
     (∀ i (hi : i < M), 1 ≤ i → (cf[i]'(by clear * - hi hcfl; omega)).deg ≤ 4))
   (hcf_op1 : ∀ it ∈ cf, ∀ op ∈ it.ops, _q op = 1)
   (hcf_d2 : ∀ z ∈ cf, z.deg = 2 → z.dF ≤ (cf[0]'(by clear * - hM4 hcfl; omega)).dF + 1)
   (hs1 : (bf.map _a.deg).sum = (2 * M + 1) + sr + c₁)
   (hs2 : (bf.map _a.deg).sum + b₁ = (cf.map _a.deg).sum + c₁)
   (hsum_f : p + q + t = (2 * M + 1) + _b bf + _b cf + b₁ + c₁)
   (hsrc : sr + 3 ≤ M + c₁) (hsrb : sr + 3 ≤ M + b₁)
   (hk2cl : sr - _j bf cf ≤ (cf.filter (fun z => decide (z.deg = 2 ∧ z.ops = []))).length)
   (hd : d = p + q + t + sr + _i bf + _i cf) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x = t ::ₘ p ::ₘ q ::ₘ
       Multiset.replicate (sr + _i bf + _i cf) 1 ∧
     fullCycleType y = _n bf + _c bf + _c cf +
       Multiset.replicate b₁ 1 ∧
     fullCycleType z = _o cf + _d bf + _d cf +
       Multiset.replicate c₁ 1 ∧
     x * y * z = 1 ∧ Transitive x y z := by
 rcases _am M bf cf le_rfl (by clear * - hM4; omega) hb1 hc1 hbfl hcfl
     hbflex hcflex hbf_all hcf_all hbf_ge3 hbf0 hbf_3cl hcf0 hcf_le5 hbf_op2 hbf_op1_or_c1
     (fun it hit op hop => by rw [hcf_op1 it hit op hop]; omega) hcf_d2
     ⟨cf[0]'(by clear * - hM4 hcfl; omega), List.getElem_mem _, hcf0, le_rfl⟩
     hs1 hs2 hsrc hsrb hk2cl with
   ⟨b', c', srf, hb'3, hc'_eq, hb'_le, hb'lex, hc'lex, hb'_all, hc'_all, hb'_ge3, hb'0, hc'0,
    hb'_op2, hc'_ops, hc'_d2, hwf, hs1f, hs2f, hwmf, hcmf, hdsf, hdff, hsrcf, hsrbf, hstopf⟩
 let M' := b'.length
 have hM'3 : 3 ≤ M' := hb'3
 have h2D_b2 : ∀ i (hi : i < M'), (b'[i]'hi).deg = 2 → 2 * (b'[i]'hi).dF ≤ _b b' + 2 := fun i hi h2 => by
   have := hb'_ge3 _ (List.getElem_mem (l := b') (n := i) hi); clear * - this h2; omega
 have h2D_c2 : ∀ i (hi : i < M'), (c'[i]'(by clear * - hi hc'_eq; omega)).deg = 2 →
     2 * (c'[i]'(by clear * - hi hc'_eq; omega)).dF ≤ _b c' + 2 := fun i hi h2 => by
   rcases hwf with ⟨w, hwin, hw3, hwdf⟩
   rcases List.getElem_of_mem hwin with ⟨kw, hkw, rfl⟩
   have hne : (⟨i, hi⟩ : Fin M') ≠ ⟨kw, by clear * - hkw hc'_eq; omega⟩ := fun h => by
     have := congrArg Fin.val h; simp at this; subst this; clear * - h2 hw3; omega
   have hpair : (c'[i]'(by clear * - hi hc'_eq; omega)).dF + (c'[kw]'hkw).dF ≤ _b c' := by
     have h1 : _b c' = ∑ r : Fin M', (c'[r.val]'(by clear * - r hc'_eq; omega)).dF := by
       dsimp only [_b]; rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hc'_eq, M']); intro r hr _; simp
     rw [h1]; have h2' := Finset.sum_le_sum_of_subset (f := fun r : Fin M' => (c'[r.val]'(by clear * - r hc'_eq; omega)).dF)
       (Finset.subset_univ ({⟨i, hi⟩, ⟨kw, by clear * - hkw hc'_eq; omega⟩} : Finset (Fin M')))
     rw [Finset.sum_pair hne] at h2'; exact h2'
   have hle := hc'_d2 (c'[i]'(by clear * - hi hc'_eq; omega)) (List.getElem_mem _) h2
   clear * - hpair hle hwdf; omega
 rcases _u (d := d) hM'3 hp2 hpq hq3 hqt hb1 hc1 b' c' rfl hc'_eq hb'lex hc'lex hb'_all
     (by clear * - hb'0; omega) hc'_all hc'0
     hb'_op2
     (fun it hit op hop => (hc'_ops it hit op hop).2)
     hs1f hs2f (by clear * - hsum_f hdff; omega) hsrcf hsrbf h2D_b2 h2D_c2
     (Or.inl fun it hit h2 => by have := hb'_ge3 it hit; clear * - this h2; omega)
     (fun _ ⟨h3, _⟩ => by clear * - h3 hb'0; omega)
     (fun ⟨h3, _⟩ => by have := h3 _ (List.getElem_mem (l := b') (n := 0) (by clear * - hM'3; omega)); clear * - this hb'0; omega)
     hstopf (by clear * - hd hdsf; omega) with ⟨x, y, z, hx, hy, hz, hxyz, htr⟩
 exact ⟨x, y, z, by rw [hx, hdsf], by rw [hy, hwmf], by rw [hz, hcmf], hxyz, htr⟩

private lemma _a2 {d M p q t sr b₁ c₁ xb : ℕ}
   (hM4 : 4 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
   (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁) (hxb3 : 3 ≤ xb)
   (bf cf : List _a) (hbfl : bf.length = M) (hcfl : cf.length = M)
   (hbflex : List.Pairwise _g bf) (hcflex : List.Pairwise _g cf)
   (hbf_all : ∀ it ∈ bf, it.valid true) (hcf_all : ∀ it ∈ cf, it.valid false)
   (hbf_rng : ∀ it ∈ bf, xb ≤ it.deg ∧ it.deg ≤ xb + 2)
   (hbf0 : 5 ≤ (bf[0]'(by clear * - hM4 hbfl; omega)).deg)
   (hcf0 : 3 ≤ (cf[0]'(by clear * - hM4 hcfl; omega)).deg)
   (hbf_op1 : ∀ it ∈ bf, ∀ op ∈ it.ops, _q op = 1)
   (hcf_op1 : ∀ it ∈ cf, ∀ op ∈ it.ops, _q op = 1)
   (hcf_2cl : ∀ z ∈ cf, z.deg = 2 → z.ops = [])
   (hcf_gap : ∀ it ∈ cf, it.ops ≠ [] → (cf[0]'(by clear * - hM4 hcfl; omega)).deg ≤ it.deg + xb)
   (hs1 : (bf.map _a.deg).sum = (2 * M + 1) + sr + c₁)
   (hs2 : (bf.map _a.deg).sum + b₁ = (cf.map _a.deg).sum + c₁)
   (hsum_f : p + q + t = (2 * M + 1) + _b bf + _b cf + b₁ + c₁)
   (hsrc : sr + 3 ≤ M + c₁) (hsrb : sr + 3 ≤ M + b₁)
   (hub_b : 3 + sr + _b bf ≤ M + b₁)
   (hk2 : sr - _j bf cf ≤ (cf.filter (fun z => decide (z.deg = 2))).length)
   (hd : d = p + q + t + sr + _i bf + _i cf) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x = t ::ₘ p ::ₘ q ::ₘ
       Multiset.replicate (sr + _i bf + _i cf) 1 ∧
     fullCycleType y = _n bf + _c bf + _c cf +
       Multiset.replicate b₁ 1 ∧
     fullCycleType z = _o cf + _d bf + _d cf +
       Multiset.replicate c₁ 1 ∧
     x * y * z = 1 ∧ Transitive x y z := by
 rcases _ar M bf cf le_rfl (by clear * - hM4; omega) hb1 hc1 hxb3 le_rfl hbfl hcfl
     hbflex hcflex hbf_all hcf_all hbf_rng hbf0 hcf0 hbf_op1
     (fun it hit op hop => by rw [hcf_op1 it hit op hop]; omega) hcf_2cl hcf_gap
     (fun h => by omega) (fun h => by omega) hs1 hs2 hsrc hsrb hub_b hk2 with
   ⟨b', c', srf, Dmf, hb'3, hc'_eq, hb'_le, hDmf1, hb'lex, hc'lex, hb'_all, hc'_all, hb'_rng, hb'0, hc'0,
    hb'_op1, hc'_ops, hc'_2cl, hc'_gap, hDmf_b, hDmf_O, hs1f, hs2f, hwmf, hcmf, hdsf, hdff,
    hsrcf, hsrbf, hub_bf, hstopf⟩
 let M' := b'.length
 have hM'3 : 3 ≤ M' := hb'3
 have hb'_ge3 : ∀ it ∈ b', 3 ≤ it.deg := fun it hit => le_trans hxb3 (hb'_rng it hit).1
 have hsum_f' : p + q + t = (2 * M' + 1) + _b b' + _b c' + b₁ + c₁ := by clear * - hsum_f hdff; omega
 have hd' : d = p + q + t + srf + _i b' + _i c' := by clear * - hd hdsf; omega
 have hsol' : ∃ x y z : Perm (Fin d),
     fullCycleType x = t ::ₘ p ::ₘ q ::ₘ Multiset.replicate (srf + _i b' + _i c') 1 ∧
     fullCycleType y = _n b' + _c b' + _c c' + Multiset.replicate b₁ 1 ∧
     fullCycleType z = _o c' + _d b' + _d c' + Multiset.replicate c₁ 1 ∧
     x * y * z = 1 ∧ Transitive x y z := by
   by_cases hDm2 : Dmf ≤ 2
   · exact _u hM'3 hp2 hpq hq3 hqt hb1 hc1 b' c' rfl hc'_eq hb'lex hc'lex hb'_all
       (by clear * - hb'0; omega) hc'_all hc'0
       (fun it hit op hop => by rw [hb'_op1 it hit op hop]; omega)
       (fun it hit op hop => le_trans (hc'_ops it hit op hop).2 hDm2)
       hs1f hs2f hsum_f' hsrcf hsrbf
       (fun i hi h2 => by have := hb'_ge3 _ (List.getElem_mem (l := b') (n := i) hi); clear * - this h2; omega)
       (fun i hi h2 => by have h0 := hc'_2cl _ (List.getElem_mem _) h2; simp [_a.dF, _t, h0])
       (Or.inl fun it hit h2 => by have := hb'_ge3 it hit; clear * - this h2; omega)
       (fun _ ⟨h3, _⟩ => by clear * - h3 hb'0; omega)
       (fun ⟨h3, _⟩ => by have := h3 _ (List.getElem_mem (l := b') (n := 0) (by clear * - hM'3; omega)); clear * - this hb'0; omega)
       hstopf hd'
   · have hDm3 : 3 ≤ Dmf := by clear * - hDm2; omega
                                                                                                                                  
     have hb_sum_ge : 3 * M' + 2 ≤ (b'.map _a.deg).sum := by
       cases hb_eq : b' with
       | nil => simp [hb_eq] at hb'3
       | cons a r =>
         have h1 : 3 * r.length ≤ (r.map _a.deg).sum := by
           have haux : ∀ L : List _a, (∀ it ∈ L, 3 ≤ it.deg) → 3 * L.length ≤ (L.map _a.deg).sum := by
             intro L hL; induction L with | nil => simp | cons x s ih =>
               have hx := hL x (by simp); have ihs := ih (fun z hz => hL z (by simp [hz]))
               simp only [List.length_cons, List.map_cons, List.sum_cons]; clear * - hx ihs; omega
           exact haux r (fun it hit => hb'_ge3 it (by simp [hb_eq, hit]))
         simp only [hb_eq, List.getElem_cons_zero] at hb'0
         have hml : M' = r.length + 1 := by dsimp only [M']; rw [hb_eq]; simp
         simp only [List.map_cons, List.sum_cons]; clear * - h1 hb'0 hml; omega
     have h4_df : 4 + _b b' ≤ b₁ + c₁ := by clear * - hb_sum_ge hs1f hub_bf; omega
     rcases hDmf_b hDm3 with ⟨wb, hwb_in, hwb3, hwb_df⟩
     have hwb_le : wb.dF ≤ _b b' := List.le_sum_of_mem (List.mem_map_of_mem (f := _a.dF) hwb_in)
     have hCap0 : 2 * (Dmf - 1) ≤ b₁ + c₁ + _b b' + _A c' := by
       clear * - h4_df hwb_df hwb_le hDm3; omega
     have hDc_ge := _ah (fun it hit op hop => (hc'_ops it hit op hop).1) (hDmf_O hDm3)
     have hCap_df : 3 * Dmf - 2 ≤ b₁ + c₁ + _b b' + _b c' := by
       clear * - hCap0 hDc_ge hDm3; omega
     exact _a9 hM'3 hp2 hpq hq3 hqt hb1 hc1 hDm3 b' c' rfl hc'_eq hb'lex hc'lex hb'_all hc'_all
       (by clear * - hb'0; omega) hc'0 hb'_op1 hc'_ops
       (fun z hz h2 => by exfalso; have := hb'_ge3 z hz; clear * - this h2; omega)
       (fun it hit _ _ => by
         have h1 := (hb'_rng _ (List.getElem_mem (l := b') (n := 0) (by clear * - hM'3; omega))).2
         have h2 := (hb'_rng it hit).1; have h3 := (hc'_all _ (List.getElem_mem (l := c') (n := M' - 1) (by clear * - hM'3 hc'_eq; omega))).1
         clear * - h1 h2 h3; omega)
       (fun it hit _ hor => by
         have hne : it.ops ≠ [] := by
           intro hnil; have hd0 : it.dF = 0 := by simp [_a.dF, _t, hnil]
           rcases hor with hlt | ⟨_, hlt⟩
           · clear * - hlt hd0; omega
           · clear * - hlt hd0; omega
         have h1 := hc'_gap it hit hne
         have h2 := (hb'_rng _ (List.getElem_mem (l := b') (n := M' - 1) (by clear * - hM'3; omega))).1
         clear * - h1 h2; omega)
       (Or.inr (Or.inl ⟨wb, hwb_in, Or.inr (Or.inr ⟨hwb3, hwb_df, Or.inr (Or.inr ⟨hb'_ge3, by clear * - h4_df; omega⟩)⟩)⟩))
       ⟨hCap0, fun it_b hit_b it_c hit_c => by
         have hb := List.le_sum_of_mem (List.mem_map_of_mem (f := _a.dF) hit_b)
         have hc := List.le_sum_of_mem (List.mem_map_of_mem (f := _al) hit_c)
         dsimp only [_b, _A, _a.u1] at hb hc ⊢; clear * - h4_df hwb_df hwb_le hb hc; omega⟩
       hCap_df (by clear * - hDc_ge; omega)
       (fun it hit => by
         by_cases h3 : 3 ≤ it.deg
         · exact Or.inl ⟨it, hit, h3, by omega⟩
         · have h2 : it.deg = 2 := by have := (hc'_all it hit).1; clear * - this h3; omega
           have h0 := hc'_2cl it hit h2
           exact Or.inl ⟨c'[0]'(by clear * - hM'3 hc'_eq; omega), List.getElem_mem _, hc'0, by simp [_a.dF, _t, h0]⟩)
       (fun z hz h2 => Or.inl (by have h0 := hc'_2cl z hz h2; simp [_a.dF, _t, h0]))
       hs1f hs2f hsum_f' hsrcf hsrbf hub_bf
       (fun ⟨h3, _⟩ => by have := h3 _ (List.getElem_mem (l := b') (n := 0) (by clear * - hM'3; omega)); clear * - this hb'0; omega)
       hstopf hd'
 rcases hsol' with ⟨x, y, z, hx, hy, hz, hxyz, htr⟩
 exact ⟨x, y, z, by rw [hx, hdsf], by rw [hy, hwmf], by rw [hz, hcmf], hxyz, htr⟩

private lemma _aS {d M p q t sr b₁ c₁ Dm : ℕ}
   (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
   (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁) (_hDm1 : 1 ≤ Dm)
   (bf cf : List _a) (hbfl : bf.length = M) (hcfl : cf.length = M)
   (hbflex : List.Pairwise _g bf) (hcflex : List.Pairwise _g cf)
   (hbf_all : ∀ it ∈ bf, it.valid true) (hcf_all : ∀ it ∈ cf, it.valid false)
   (hbf0 : 3 ≤ (bf[0]'(by clear * - hM3 hbfl; omega)).deg)
   (hcf_ge3 : ∀ it ∈ cf, 3 ≤ it.deg)
   (hbf_op1 : ∀ it ∈ bf, ∀ op ∈ it.ops, _q op = 1)
   (hcf_ops : ∀ it ∈ cf, ∀ op ∈ it.ops, 1 ≤ _q op ∧ _q op ≤ Dm)
   (hbf_d2 : ∀ z ∈ bf, z.deg = 2 → z.dF = 0 ∨ ∃ w ∈ bf.erase z, z.dF ≤ w.dF + 1)
   (hbf_gap : ∀ it ∈ bf, 3 ≤ it.deg → (bf[0]'(by clear * - hM3 hbfl; omega)).dF < it.dF →
     (bf[0]'(by clear * - hM3 hbfl; omega)).deg ≤ it.deg + (cf[M - 1]'(by clear * - hM3 hcfl; omega)).deg)
   (hcf_gap : ∀ it ∈ cf, it.ops ≠ [] →
     (cf[0]'(by clear * - hM3 hcfl; omega)).deg ≤ it.deg + (bf[M - 1]'(by clear * - hM3 hbfl; omega)).deg)
   (hDm_le_b1 : 3 ≤ Dm → Dm ≤ b₁ + 1)
   (hDm_b : 3 ≤ Dm → (Dm - 2 ≤ (bf[0]'(by clear * - hM3 hbfl; omega)).dF) ∨
     ∃ w ∈ bf, (3 ≤ w.deg ∧ Dm - 1 ≤ w.dF) ∨ (4 ≤ w.deg ∧ Dm - 2 ≤ w.dF) ∨
       (3 ≤ w.deg ∧ Dm - 2 ≤ w.dF ∧
         ((4 ≤ (cf[0]'(by clear * - hM3 hcfl; omega)).deg ∧
             ∀ it ∈ cf, it.deg = 3 → it.dF ≤ (cf[0]'(by clear * - hM3 hcfl; omega)).dF) ∨
           ((∀ it ∈ bf, 3 ≤ it.deg) ∧ 3 ≤ b₁ + c₁))))
   (hDm_O : 3 ≤ Dm → ∃ y ∈ cf, Dm ≤ _G y)
   (hnot33_D0 : _b bf + _b cf = 0 →
     ¬ ((bf[0]'(by clear * - hM3 hbfl; omega)).deg = 3 ∧ (cf[0]'(by clear * - hM3 hcfl; omega)).deg = 3))
   (hna3 : ¬ ((∀ it ∈ bf, it.deg = 3) ∧ (∀ it ∈ cf, it.deg = 3) ∧ sr = M - 2 ∧ b₁ = 1 ∧ c₁ = 1))
   (hs1 : (bf.map _a.deg).sum = (2 * M + 1) + sr + c₁)
   (hs2 : (bf.map _a.deg).sum + b₁ = (cf.map _a.deg).sum + c₁)
   (hsum_f : p + q + t = (2 * M + 1) + _b bf + _b cf + b₁ + c₁)
   (hsrc : sr + 3 ≤ M + c₁) (hsrb : sr + 3 ≤ M + b₁)
   (hub_b : 3 + sr + _b bf ≤ M + b₁)
   (hsr : sr ≤ _j bf cf ∨ M = 3)
   (hd : d = p + q + t + sr + _i bf + _i cf) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x = t ::ₘ p ::ₘ q ::ₘ
       Multiset.replicate (sr + _i bf + _i cf) 1 ∧
     fullCycleType y = _n bf + _c bf + _c cf +
       Multiset.replicate b₁ 1 ∧
     fullCycleType z = _o cf + _d bf + _d cf +
       Multiset.replicate c₁ 1 ∧
     x * y * z = 1 ∧ Transitive x y z := by
 have hcf0 : 3 ≤ (cf[0]'(by clear * - hM3 hcfl; omega)).deg := hcf_ge3 _ (List.getElem_mem _)
 by_cases hDm2 : Dm ≤ 2
 · have h2D_b2 : ∀ i (hi : i < M), (bf[i]'(by clear * - hi hbfl; omega)).deg = 2 →
       2 * (bf[i]'(by clear * - hi hbfl; omega)).dF ≤ _b bf + 2 := fun i hi h2 => by
     rcases hbf_d2 _ (List.getElem_mem _) h2 with h0 | ⟨w, hwin, hwle⟩
     · clear * - h0; omega
     · have hpair : (bf[i]'(by clear * - hi hbfl; omega)).dF + w.dF ≤ _b bf := by
         have hmem : bf[i]'(by clear * - hi hbfl; omega) ∈ bf := List.getElem_mem _
         have hperm := List.perm_cons_erase hmem
         have hsum := hperm.map _a.dF |>.sum_eq
         have hwle_er : w.dF ≤ ((bf.erase (bf[i]'(by clear * - hi hbfl; omega))).map _a.dF).sum :=
           List.le_sum_of_mem (List.mem_map_of_mem (f := _a.dF) hwin)
         dsimp only [_b]; simp only [List.map_cons, List.sum_cons] at hsum; clear * - hsum hwle_er; omega
       clear * - hpair hwle; omega
   exact _u hM3 hp2 hpq hq3 hqt hb1 hc1 bf cf hbfl hcfl
     hbflex hcflex hbf_all hbf0 hcf_all hcf0
     (fun it hit op hop => by rw [hbf_op1 it hit op hop]; omega)
     (fun it hit op hop => le_trans (hcf_ops it hit op hop).2 hDm2)
     hs1 hs2 hsum_f hsrc hsrb h2D_b2
     (fun i hi h2 => by exfalso; have := hcf_ge3 _ (List.getElem_mem (l := cf) (n := i) (by clear * - hi hcfl; omega)); clear * - this h2; omega)
     (Or.inr (Or.inl fun it hit h2 => by exfalso; have := hcf_ge3 it hit; clear * - this h2; omega))
     hnot33_D0 hna3 hsr hd
 · have hDm3 : 3 ≤ Dm := by clear * - hDm2; omega
   have hDm_ex_b : (Dm - 2 ≤ (bf[0]'(by clear * - hM3 hbfl; omega)).dF) ∨
       (∃ w ∈ bf, (3 ≤ w.deg ∧ Dm - 1 ≤ w.dF) ∨ (4 ≤ w.deg ∧ Dm - 2 ≤ w.dF) ∨
         (3 ≤ w.deg ∧ Dm - 2 ≤ w.dF ∧
           (3 ≤ (bf.filter (fun z => decide (1 ≤ z.dF))).length ∨
             (4 ≤ (cf[0]'(by clear * - hM3 hcfl; omega)).deg ∧
               ∀ it ∈ cf, it.deg = 3 → it.dF ≤ (cf[0]'(by clear * - hM3 hcfl; omega)).dF) ∨
             ((∀ it ∈ bf, 3 ≤ it.deg) ∧ 3 ≤ b₁ + c₁)))) ∨
       (∃ B_hi C_hi : ℕ, Dm ≤ 2 + B_hi + C_hi ∧
         (∀ y ∈ cf, C_hi ≤ y.u1) ∧ (∀ y ∈ cf, 0 < _G y → 3 ≤ y.deg) ∧
         (∃ y ∈ cf, Dm ≤ _G y) ∧
         (B_hi ≤ (bf[0]'(by clear * - hM3 hbfl; omega)).dF ∨
           ∃ w ∈ bf, 3 ≤ w.deg ∧ B_hi ≤ w.dF ∧
             (4 ≤ w.deg ∨ ((∀ it ∈ bf, 3 ≤ it.deg) ∧ 3 ≤ b₁ + c₁)))) := by
     rcases hDm_b hDm3 with h0 | ⟨w, hwin, hw⟩
     · exact Or.inl h0
     · refine Or.inr (Or.inl ⟨w, hwin, ?_⟩)
       rcases hw with h1 | h2 | ⟨hw3, hwdf, h3 | h4⟩
       · exact Or.inl h1
       · exact Or.inr (Or.inl h2)
       · exact Or.inr (Or.inr ⟨hw3, hwdf, Or.inr (Or.inl h3)⟩)
       · exact Or.inr (Or.inr ⟨hw3, hwdf, Or.inr (Or.inr h4)⟩)
   have hdf_b_lb : Dm - 2 ≤ _b bf := by
     rcases hDm_b hDm3 with h0 | ⟨w, hwin, hw⟩
     · have hle : (bf[0]'(by clear * - hM3 hbfl; omega)).dF ≤ _b bf :=
         List.le_sum_of_mem (List.mem_map_of_mem (f := _a.dF) (List.getElem_mem _))
       clear * - h0 hle; omega
     · have hle : w.dF ≤ _b bf := List.le_sum_of_mem (List.mem_map_of_mem (f := _a.dF) hwin)
       rcases hw with ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨_, h1, _⟩ <;> (clear * - h1 hle; omega)
   have hCap0 : 2 * (Dm - 1) ≤ b₁ + c₁ + _b bf + _A cf := by
     have h1 := hDm_le_b1 hDm3; clear * - h1 hdf_b_lb hc1 hDm3; omega
   have hDc_ge := _ah (fun it hit op hop => (hcf_ops it hit op hop).1) (hDm_O hDm3)
   have hCap_df : 3 * Dm - 2 ≤ b₁ + c₁ + _b bf + _b cf := by clear * - hCap0 hDc_ge hDm3; omega
   exact _a9 hM3 hp2 hpq hq3 hqt hb1 hc1 hDm3 bf cf hbfl hcfl
     hbflex hcflex hbf_all hcf_all hbf0 hcf0 hbf_op1 hcf_ops hbf_d2 hbf_gap
     (fun it hit _ hor => by
       have hne : it.ops ≠ [] := by
         intro hnil; have hd0 : it.dF = 0 := by simp [_a.dF, _t, hnil]
         rcases hor with hlt | ⟨_, hlt⟩ <;> (clear * - hlt hd0; omega)
       exact hcf_gap it hit hne)
     hDm_ex_b
     ⟨hCap0, fun it_b hit_b it_c hit_c => by
       have hb := List.le_sum_of_mem (List.mem_map_of_mem (f := _a.dF) hit_b)
       have hc := List.le_sum_of_mem (List.mem_map_of_mem (f := _al) hit_c)
       have h1 := hDm_le_b1 hDm3
       dsimp only [_b, _A, _a.u1] at hb hc ⊢; clear * - h1 hc1 hb hc; omega⟩
     hCap_df (by clear * - hDc_ge; omega)
     (fun it hit => Or.inl ⟨it, hit, hcf_ge3 it hit, by omega⟩)
     (fun z hz h2 => by exfalso; have := hcf_ge3 z hz; clear * - this h2; omega)
     hs1 hs2 hsum_f hsrc hsrb hub_b hna3 hsr hd

private lemma _aK {d M p q t sr b₁ c₁ : ℕ}
   (hM4 : 4 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
   (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁)
   (bf cf : List _a) (hbfl : bf.length = M) (hcfl : cf.length = M)
   (hbflex : List.Pairwise _g bf) (hcflex : List.Pairwise _g cf)
   (hbf_all : ∀ it ∈ bf, it.valid true) (hcf_all : ∀ it ∈ cf, it.valid false)
   (hbf_sym : ∀ it ∈ bf, _I it.ops) (hcf_sym : ∀ it ∈ cf, _I it.ops)
   (hbf0 : 5 ≤ (bf[0]'(by clear * - hM4 hbfl; omega)).deg)
   (hbf0_6 : (bf[0]'(by clear * - hM4 hbfl; omega)).deg ≤ 6)
   (hbf1_5 : ∀ i (hi : i < M), 1 ≤ i → (bf[i]'(by clear * - hi hbfl; omega)).deg ≤ 5)
   (hbf_2cl : ∀ z ∈ bf, z.deg = 2 → z.ops = [])
   (hcf_ge4 : ∀ it ∈ cf, 4 ≤ it.deg) (hcf0_5 : 5 ≤ (cf[0]'(by clear * - hM4 hcfl; omega)).deg)
   (hbf_op1 : ∀ it ∈ bf, ∀ op ∈ it.ops, _q op = 1)
   (hcf_op1 : ∀ it ∈ cf, ∀ op ∈ it.ops, _q op = 1)
   (hcf_gap : ∀ it ∈ cf, it.ops ≠ [] → (cf[0]'(by clear * - hM4 hcfl; omega)).deg ≤ it.deg + 2)
   (hs1 : (bf.map _a.deg).sum = (2 * M + 1) + sr + c₁)
   (hs2 : (bf.map _a.deg).sum + b₁ = (cf.map _a.deg).sum + c₁)
   (hsum_f : p + q + t = (2 * M + 1) + _b bf + _b cf + b₁ + c₁)
   (hsrc : sr + 3 ≤ M + c₁) (hsrb : sr + 3 ≤ M + b₁)
   (hub_c : 3 + sr + _b cf ≤ M + c₁)
   (hover : _j bf cf < sr)
   (hd : d = p + q + t + sr + _i bf + _i cf) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x = t ::ₘ p ::ₘ q ::ₘ Multiset.replicate (sr + _i bf + _i cf) 1 ∧
     fullCycleType y = _n bf + _c bf + _c cf + Multiset.replicate b₁ 1 ∧
     fullCycleType z = _o cf + _d bf + _d cf + Multiset.replicate c₁ 1 ∧
     x * y * z = 1 ∧ Transitive x y z := by
 have hk2_lt : sr - _j bf cf < (bf.filter (fun z => decide (z.deg = 2))).length := by
   rcases _aT bf cf hM4 hbfl hcfl (fun it hit => (hbf_all it hit).1)
     (by clear * - hbf0; omega) hbf0_6 hbf1_5 hcf_ge4 hs1 hsrc with h | h
   · exact h
   · exfalso; clear * - h hover; omega
 by_cases hc0_le6 : (cf[0]'(by clear * - hM4 hcfl; omega)).deg ≤ 6
 ·                                                                                    
   let bf' := cf.map _f
   let cf' := bf.map _f
   have hbf'l : bf'.length = M := by simp [bf', hcfl]
   have hcf'l : cf'.length = M := by simp [cf', hbfl]
   have hbf'lex := _M cf hcflex hcf_sym
   have hcf'lex := _M bf hbflex hbf_sym
   rcases _H cf hcf_sym with ⟨_, hdeg_c, hdf_c, hds_c, _⟩
   rcases _H bf hbf_sym with ⟨_, hdeg_b, hdf_b, hds_b, _⟩
   have hcf_le6 : ∀ it ∈ cf, it.deg ≤ 6 := fun it hit => by
     rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
     have hle : (cf[i]'hi).deg ≤ (cf[0]'(by clear * - hM4 hcfl; omega)).deg := by
       cases i with | zero => exact le_rfl | succ m => exact _e (hcflex.imp (fun {a x} h => (by clear * - h; dsimp only [_g] at h; omega : a.deg ≥ x.deg))) (i := 0) (j := m + 1) (Nat.zero_lt_succ m) hi
     clear * - hle hc0_le6; omega
   have hbf_le6 : ∀ it ∈ bf, it.deg ≤ 6 := fun it hit => by
     rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
     cases i with | zero => exact hbf0_6 | succ m => have := hbf1_5 (m + 1) (by clear * - hi hbfl; omega) (by omega); omega
   have hdcap_eq : _j bf' cf' = _j bf cf := by
     have h1 : _j bf' cf' = _j cf bf := by
       dsimp only [_j, _b5, bf', cf']
       have hhd_b : (cf.map _f).headD ⟨3, []⟩ = _f (cf.headD ⟨3, []⟩) := by cases cf <;> rfl
       have hhd_c : (bf.map _f).headD ⟨3, []⟩ = _f (bf.headD ⟨3, []⟩) := by cases bf <;> rfl
       rw [hhd_b, hhd_c]; simp only [_f]
       congr 1; congr 1
       have htl_c : (cf.map _f).tail = cf.tail.map _f := by cases cf <;> rfl
       have htl_b : (bf.map _f).tail = bf.tail.map _f := by cases bf <;> rfl
       rw [htl_c, htl_b]; apply List.ext_getElem (by simp [hbfl, hcfl]); intro i hi _; simp [_f]
     rw [h1, _O cf bf (by clear * - hM4; omega) hcfl hbfl (by clear * - hcf0_5; omega) (by clear * - hbf0; omega)]
   have hk2_eq : (cf'.filter (fun z => decide (z.deg = 2))).length = (bf.filter (fun z => decide (z.deg = 2))).length := by
     dsimp only [cf']; rw [List.filter_map, List.length_map]; rfl
   have hsol' := _a2 (d := d) (xb := 4) hM4 hp2 hpq hq3 hqt hc1 hb1 (by omega)
     bf' cf' hbf'l hcf'l hbf'lex hcf'lex
     (fun it hit => by rcases List.mem_map.mp hit with ⟨x, hx, rfl⟩; exact (_l x (hcf_sym x hx)).2.2.2.2.2.2.2.2.2.1 false (hcf_all x hx))
     (fun it hit => by rcases List.mem_map.mp hit with ⟨x, hx, rfl⟩; exact (_l x (hbf_sym x hx)).2.2.2.2.2.2.2.2.2.1 true (hbf_all x hx))
     (fun it hit => by rcases List.mem_map.mp hit with ⟨x, hx, rfl⟩; exact ⟨hcf_ge4 x hx, hcf_le6 x hx⟩)
     (by simp only [bf', List.getElem_map, _f]; exact hcf0_5)
     (by simp only [cf', List.getElem_map, _f]; clear * - hbf0; omega)
     (fun it hit op hop => by
       rcases List.mem_map.mp hit with ⟨x, hx, rfl⟩
       rcases (_l x (hcf_sym x hx)).2.2.2.2.2.2.2.2.2.2 op hop with ⟨q, hq, _, hdf⟩
       rw [hdf]; exact hcf_op1 x hx q hq)
     (fun it hit op hop => by
       rcases List.mem_map.mp hit with ⟨x, hx, rfl⟩
       rcases (_l x (hbf_sym x hx)).2.2.2.2.2.2.2.2.2.2 op hop with ⟨q, hq, _, hdf⟩
       rw [hdf]; exact hbf_op1 x hx q hq)
     (fun z hz hz2 => by
       rcases List.mem_map.mp hz with ⟨x, hx, rfl⟩
       have hnil := hbf_2cl x hx hz2; simp [_f, _z, hnil])
     (fun it hit _ => by
       rcases List.mem_map.mp hit with ⟨x, hx, rfl⟩
       simp only [cf', List.getElem_map, _f]
       have h1 := (hbf_all x hx).1; clear * - h1 hbf0_6; omega)
     (by rw [hdeg_c]; clear * - hs1 hs2; omega)
     (by rw [hdeg_c, hdeg_b]; clear * - hs2; omega)
     (by rw [hdf_c, hdf_b]; clear * - hsum_f; omega)
     hsrb hsrc (by rw [hdf_c]; exact hub_c)
     (by rw [hdcap_eq, hk2_eq]; clear * - hk2_lt; omega)
     (by dsimp only [bf', cf']; rw [hds_c, hds_b]; clear * - hd; omega)
   dsimp only [bf', cf'] at hsol'
   exact _a4 bf cf hbf_sym hcf_sym hsol'
 · have hc0_7 : 7 ≤ (cf[0]'(by clear * - hM4 hcfl; omega)).deg := by clear * - hc0_le6; omega
   have hcf_4cl : ∀ it ∈ cf, it.deg = 4 → it.ops = [] := fun it hit h4 => by
     by_contra hne; have := hcf_gap it hit hne; clear * - this hc0_7 h4; omega
   rcases _av M bf cf le_rfl (by clear * - hM4; omega) hb1 hc1 hbfl hcfl
       hbflex hcflex hbf_all hcf_all (by clear * - hbf0; omega) hbf0_6 hbf1_5 hbf_2cl hcf_ge4 hc0_7 hcf_4cl
       (fun it hit op hop => by rw [hbf_op1 it hit op hop]; omega) hcf_op1 hs1 hs2 hsrc hsrb (by clear * - hk2_lt; omega) with
     ⟨b', c', srf, hb'3, hc'_eq, hb'_le, hb'lex, hc'lex, hb'_all, hc'_all, hb'0, hb'_2cl,
      hc'_ge4, hc'0_7, hb'_op2, hc'_op1, hs1f, hs2f, hwmf, hcmf, hdsf, hdff, hsrcf, hsrbf, hstopf⟩
   rcases _u (d := d) hb'3 hp2 hpq hq3 hqt hb1 hc1 b' c' rfl hc'_eq hb'lex hc'lex hb'_all hb'0 hc'_all
       (by clear * - hc'0_7; omega) hb'_op2 (fun it hit op hop => by rw [hc'_op1 it hit op hop]; omega)
       hs1f hs2f (by clear * - hsum_f hdff; omega) hsrcf hsrbf
       (fun i hi h2 => by have h0 := hb'_2cl _ (List.getElem_mem _) h2; simp [_a.dF, _t, h0])
       (fun i hi h2 => by exfalso; have := hc'_ge4 _ (List.getElem_mem (l := c') (n := i) (by clear * - hi hc'_eq; omega)); clear * - this h2; omega)
       (Or.inl fun it hit h2 _ => by have h0 := hb'_2cl it hit h2; simp [_a.dF, _t, h0])
       (fun _ ⟨_, hc3⟩ => by clear * - hc'0_7 hc3; omega)
       (fun ⟨_, h3, _⟩ => by have := h3 _ (List.getElem_mem (l := c') (n := 0) (by clear * - hb'3 hc'_eq; omega)); clear * - this hc'0_7; omega)
       hstopf (by clear * - hd hdsf; omega) with ⟨x, y, z, hx, hy, hz, hxyz, htr⟩
   exact ⟨x, y, z, by rw [hx, hdsf], by rw [hy, hwmf], by rw [hz, hcmf], hxyz, htr⟩

private lemma _aL {d M p q t sr b₁ c₁ : ℕ}
   (hM4 : 4 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
   (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁)
   (bf cf : List _a) (hbfl : bf.length = M) (hcfl : cf.length = M)
   (hbflex : List.Pairwise _g bf) (hcflex : List.Pairwise _g cf)
   (hbf_all : ∀ it ∈ bf, it.valid true) (hcf_all : ∀ it ∈ cf, it.valid false)
   (hbf_sym : ∀ it ∈ bf, _I it.ops) (hcf_sym : ∀ it ∈ cf, _I it.ops)
   (hbf0_5 : (bf[0]'(by clear * - hM4 hbfl; omega)).deg = 5)
   (hbf1_4 : ∀ i (hi : i < M), 1 ≤ i → (bf[i]'(by clear * - hi hbfl; omega)).deg ≤ 4)
   (hcf_ge3 : ∀ it ∈ cf, 3 ≤ it.deg) (hcf0_5 : 5 ≤ (cf[0]'(by clear * - hM4 hcfl; omega)).deg)
   (hbf_op1 : ∀ it ∈ bf, ∀ op ∈ it.ops, _q op = 1)
   (hcf_op1 : ∀ it ∈ cf, ∀ op ∈ it.ops, _q op = 1)
   (hbf_d2 : ∀ z ∈ bf, z.deg = 2 → z.dF = 0 ∨ ∃ w ∈ bf.erase z, z.dF ≤ w.dF + 1)
   (hbf_d2t : ∀ z ∈ bf, z.deg = 2 → z.dF ≤ (bf[0]'(by clear * - hM4 hbfl; omega)).dF + 1)
   (hcf_gap : ∀ it ∈ cf, it.ops ≠ [] → (cf[0]'(by clear * - hM4 hcfl; omega)).deg ≤ it.deg + 2)
   (hclean_or_gt : (∀ z ∈ bf, z.deg = 2 → z.ops = []) ∨
     (bf.filter (fun z => decide (z.deg = 2))).length < sr - _j bf cf)
   (hs1 : (bf.map _a.deg).sum = (2 * M + 1) + sr + c₁)
   (hs2 : (bf.map _a.deg).sum + b₁ = (cf.map _a.deg).sum + c₁)
   (hsum_f : p + q + t = (2 * M + 1) + _b bf + _b cf + b₁ + c₁)
   (hsrc : sr + 3 ≤ M + c₁) (hsrb : sr + 3 ≤ M + b₁)
   (hub_b : 3 + sr + _b bf ≤ M + b₁) (hub_c : 3 + sr + _b cf ≤ M + c₁)
   (hover : _j bf cf < sr)
   (hd : d = p + q + t + sr + _i bf + _i cf) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x = t ::ₘ p ::ₘ q ::ₘ Multiset.replicate (sr + _i bf + _i cf) 1 ∧
     fullCycleType y = _n bf + _c bf + _c cf + Multiset.replicate b₁ 1 ∧
     fullCycleType z = _o cf + _d bf + _d cf + Multiset.replicate c₁ 1 ∧
     x * y * z = 1 ∧ Transitive x y z := by
 have hbpw := hbflex.imp (fun {a x} h => (by clear * - h; dsimp only [_g] at h; omega : a.deg ≥ x.deg))
 have hcpw := hcflex.imp (fun {a x} h => (by clear * - h; dsimp only [_g] at h; omega : a.deg ≥ x.deg))
 have hbf_rng : ∀ it ∈ bf, 2 ≤ it.deg ∧ it.deg ≤ 5 := fun it hit => by
   refine ⟨(hbf_all it hit).1, ?_⟩
   rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
   cases i with | zero => omega | succ m => have := hbf1_4 (m + 1) (by clear * - hi hbfl; omega) (by omega); omega
 by_cases hk2_ge : sr - _j bf cf ≤ (bf.filter (fun z => decide (z.deg = 2))).length
 · have hbf_2cl : ∀ z ∈ bf, z.deg = 2 → z.ops = [] := by
     rcases hclean_or_gt with h | h; { exact h }; { exfalso; clear * - h hk2_ge; omega }
   let bf' := cf.map _f
   let cf' := bf.map _f
   have hbf'l : bf'.length = M := by simp [bf', hcfl]
   have hcf'l : cf'.length = M := by simp [cf', hbfl]
   have hbf'lex := _M cf hcflex hcf_sym
   have hcf'lex := _M bf hbflex hbf_sym
   rcases _H cf hcf_sym with ⟨_, hdeg_c, hdf_c, hds_c, _⟩
   rcases _H bf hbf_sym with ⟨_, hdeg_b, hdf_b, hds_b, _⟩
   have hdcap_eq : _j bf' cf' = _j bf cf := by
     have h1 : _j bf' cf' = _j cf bf := by
       dsimp only [_j, _b5, bf', cf']
       have hhd_b : (cf.map _f).headD ⟨3, []⟩ = _f (cf.headD ⟨3, []⟩) := by cases cf <;> rfl
       have hhd_c : (bf.map _f).headD ⟨3, []⟩ = _f (bf.headD ⟨3, []⟩) := by cases bf <;> rfl
       rw [hhd_b, hhd_c]; simp only [_f]; congr 1; congr 1
       have htl_c : (cf.map _f).tail = cf.tail.map _f := by cases cf <;> rfl
       have htl_b : (bf.map _f).tail = bf.tail.map _f := by cases bf <;> rfl
       rw [htl_c, htl_b]; apply List.ext_getElem (by simp [hbfl, hcfl]); intro i hi _; simp [_f]
     rw [h1, _O cf bf (by clear * - hM4; omega) hcfl hbfl (by clear * - hcf0_5; omega) (by clear * - hbf0_5; omega)]
   have hk2_eq : (cf'.filter (fun z => decide (z.deg = 2))).length = (bf.filter (fun z => decide (z.deg = 2))).length := by
     dsimp only [cf']; rw [List.filter_map, List.length_map]; rfl
   by_cases hc0_eq5 : (cf[0]'(by clear * - hM4 hcfl; omega)).deg = 5
   · have hcf_le5 : ∀ it ∈ cf, it.deg ≤ 5 := fun it hit => by
       rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
       have hle : (cf[i]'hi).deg ≤ (cf[0]'(by clear * - hM4 hcfl; omega)).deg := by
         cases i with | zero => exact le_rfl | succ m => exact _e hcpw (i := 0) (j := m + 1) (Nat.zero_lt_succ m) hi
       clear * - hle hc0_eq5; omega
     have hsol' := _a2 (d := d) (xb := 3) hM4 hp2 hpq hq3 hqt hc1 hb1 le_rfl
       bf' cf' hbf'l hcf'l hbf'lex hcf'lex
       (fun it hit => by rcases List.mem_map.mp hit with ⟨x, hx, rfl⟩; exact (_l x (hcf_sym x hx)).2.2.2.2.2.2.2.2.2.1 false (hcf_all x hx))
       (fun it hit => by rcases List.mem_map.mp hit with ⟨x, hx, rfl⟩; exact (_l x (hbf_sym x hx)).2.2.2.2.2.2.2.2.2.1 true (hbf_all x hx))
       (fun it hit => by rcases List.mem_map.mp hit with ⟨x, hx, rfl⟩; exact ⟨hcf_ge3 x hx, hcf_le5 x hx⟩)
       (by simp only [bf', List.getElem_map, _f]; omega)
       (by simp only [cf', List.getElem_map, _f]; omega)
       (fun it hit op hop => by
         rcases List.mem_map.mp hit with ⟨x, hx, rfl⟩
         rcases (_l x (hcf_sym x hx)).2.2.2.2.2.2.2.2.2.2 op hop with ⟨q, hq, _, hdf⟩
         rw [hdf]; exact hcf_op1 x hx q hq)
       (fun it hit op hop => by
         rcases List.mem_map.mp hit with ⟨x, hx, rfl⟩
         rcases (_l x (hbf_sym x hx)).2.2.2.2.2.2.2.2.2.2 op hop with ⟨q, hq, _, hdf⟩
         rw [hdf]; exact hbf_op1 x hx q hq)
       (fun z hz hz2 => by rcases List.mem_map.mp hz with ⟨x, hx, rfl⟩; simp [_f, _z, hbf_2cl x hx hz2])
       (fun it hit _ => by
         rcases List.mem_map.mp hit with ⟨x, hx, rfl⟩
         simp only [cf', List.getElem_map, _f]; have := (hbf_all x hx).1; clear * - this hbf0_5; omega)
       (by rw [hdeg_c]; clear * - hs1 hs2; omega)
       (by rw [hdeg_c, hdeg_b]; clear * - hs2; omega)
       (by rw [hdf_c, hdf_b]; clear * - hsum_f; omega)
       hsrb hsrc (by rw [hdf_c]; exact hub_c)
       (by rw [hdcap_eq, hk2_eq]; exact hk2_ge)
       (by dsimp only [bf', cf']; rw [hds_c, hds_b]; clear * - hd; omega)
     dsimp only [bf', cf'] at hsol'
     exact _a4 bf cf hbf_sym hcf_sym hsol'
   · have hc0_6 : 6 ≤ (cf[0]'(by clear * - hM4 hcfl; omega)).deg := by clear * - hcf0_5 hc0_eq5; omega
     have hcf_3cl : ∀ it ∈ cf, it.deg = 3 → it.ops = [] := fun it hit h3 => by
       by_contra hne; have := hcf_gap it hit hne; clear * - this hc0_6 h3; omega
     have hk2cl_eq : (cf'.filter (fun z => decide (z.deg = 2 ∧ z.ops = []))).length = (bf.filter (fun z => decide (z.deg = 2))).length := by
       dsimp only [cf']; rw [List.filter_map, List.length_map]; congr 1; apply List.filter_congr
       intro x hx; dsimp only [Function.comp_def, _f]; apply decide_eq_decide.mpr
       constructor; { intro h; exact h.1 }; { intro h2; exact ⟨h2, by simp [_z, hbf_2cl x hx h2]⟩ }
     have hsol' := _a0 (d := d) hM4 hp2 hpq hq3 hqt hc1 hb1
       bf' cf' hbf'l hcf'l hbf'lex hcf'lex
       (fun it hit => by rcases List.mem_map.mp hit with ⟨x, hx, rfl⟩; exact (_l x (hcf_sym x hx)).2.2.2.2.2.2.2.2.2.1 false (hcf_all x hx))
       (fun it hit => by rcases List.mem_map.mp hit with ⟨x, hx, rfl⟩; exact (_l x (hbf_sym x hx)).2.2.2.2.2.2.2.2.2.1 true (hbf_all x hx))
       (fun it hit => by rcases List.mem_map.mp hit with ⟨x, hx, rfl⟩; exact hcf_ge3 x hx)
       (by simp only [bf', List.getElem_map, _f]; clear * - hc0_6; omega)
       (fun it hit h3 => by rcases List.mem_map.mp hit with ⟨x, hx, rfl⟩; simp [_f, _z, hcf_3cl x hx h3])
       (by simp only [cf', List.getElem_map, _f]; omega)
       (fun it hit => by rcases List.mem_map.mp hit with ⟨x, hx, rfl⟩; exact (hbf_rng x hx).2)
       (fun it hit op hop => by
         rcases List.mem_map.mp hit with ⟨x, hx, rfl⟩
         rcases (_l x (hcf_sym x hx)).2.2.2.2.2.2.2.2.2.2 op hop with ⟨q, hq, _, hdf⟩
         rw [hdf, hcf_op1 x hx q hq]; omega)
       (Or.inl ⟨fun it hit op hop => by
         rcases List.mem_map.mp hit with ⟨x, hx, rfl⟩
         rcases (_l x (hcf_sym x hx)).2.2.2.2.2.2.2.2.2.2 op hop with ⟨q, hq, _, hdf⟩
         rw [hdf]; exact hcf_op1 x hx q hq,
         by rw [hdf_c]; exact hub_c⟩)
       (fun it hit op hop => by
         rcases List.mem_map.mp hit with ⟨x, hx, rfl⟩
         rcases (_l x (hbf_sym x hx)).2.2.2.2.2.2.2.2.2.2 op hop with ⟨q, hq, _, hdf⟩
         rw [hdf]; exact hbf_op1 x hx q hq)
       (fun z hz hz2 => by
         rcases List.mem_map.mp hz with ⟨x, hx, rfl⟩
         have hnil := hbf_2cl x hx hz2; simp [_f, _a.dF, _t, _z, hnil])
       (by rw [hdeg_c]; clear * - hs1 hs2; omega)
       (by rw [hdeg_c, hdeg_b]; clear * - hs2; omega)
       (by rw [hdf_c, hdf_b]; clear * - hsum_f; omega)
       hsrb hsrc
       (by rw [hdcap_eq, hk2cl_eq]; exact hk2_ge)
       (by dsimp only [bf', cf']; rw [hds_c, hds_b]; clear * - hd; omega)
     dsimp only [bf', cf'] at hsol'
     exact _a4 bf cf hbf_sym hcf_sym hsol'
 · have hk2_lt : (bf.filter (fun z => decide (z.deg = 2))).length < sr - _j bf cf := by clear * - hk2_ge; omega
   have hc0_6 : 6 ≤ (cf[0]'(by clear * - hM4 hcfl; omega)).deg := by
     by_contra hlt6
     rcases _az bf cf hM4 hbfl hcfl hbpw hcpw hbf_rng (by clear * - hbf0_5; omega)
         hcf_ge3 (by clear * - hlt6; omega) hs1 hs2 hsrc hsrb with h | h <;> (clear * - h hk2_lt hover; omega)
   have hcf_3cl : ∀ it ∈ cf, it.deg = 3 → it.ops = [] := fun it hit h3 => by
     by_contra hne; have := hcf_gap it hit hne; clear * - this hc0_6 h3; omega
   by_cases hk2_le_b1 : (bf.filter (fun z => decide (z.deg = 2))).length ≤ b₁
   · rcases _aC M bf cf le_rfl (by clear * - hM4; omega) hb1 hc1 le_rfl hbfl hcfl
         hbflex hcflex hbf_all hcf_all (by clear * - hbf0_5; omega) (by clear * - hbf0_5; omega) hbf1_4
         hcf_ge3 (by clear * - hc0_6; omega) hcf_3cl hbf_op1
         (fun it hit op hop => by rw [hcf_op1 it hit op hop]; omega) hbf_d2 hcf_gap
         (fun h => by omega) (fun h => by omega) (fun h => by omega) hs1 hs2 hsrc hsrb hub_b hk2_le_b1 with
       ⟨b', c', srf, Dmf, hb'3, hc'_eq, hb'_le, hDmf1, hb'lex, hc'lex, hb'_all, hc'_all, hb'0, hb'0_5,
        hc'_ge3, hc'0_4, hb'_op1, hc'_ops, hb'_d2, hc'_gap, hDmf_b1, hDmf_b4, hDmf_O, hs1f, hs2f, hwmf, hcmf,
        hdsf, hdff, hsrcf, hsrbf, hub_bf, hstopf⟩
     rcases _aS (d := d) hb'3 hp2 hpq hq3 hqt hb1 hc1 hDmf1 b' c' rfl hc'_eq hb'lex hc'lex hb'_all hc'_all hb'0
         hc'_ge3 hb'_op1 hc'_ops hb'_d2
         (fun it hit _ _ => by
           have h1 := (hb'_all it hit).1; have h2 := hc'_ge3 _ (List.getElem_mem (l := c') (n := b'.length - 1) (by clear * - hb'3 hc'_eq; omega))
           clear * - h1 h2 hb'0_5; omega)
         (fun it hit hne => by
           have h1 := hc'_gap it hit hne; have h2 := (hb'_all _ (List.getElem_mem (l := b') (n := b'.length - 1) (by clear * - hb'3; omega))).1
           clear * - h1 h2; omega)
         hDmf_b1 (fun h3 => by rcases hDmf_b4 h3 with ⟨w, hwin, hw4, hwdf⟩; exact Or.inr ⟨w, hwin, Or.inr (Or.inl ⟨hw4, hwdf⟩)⟩)
         hDmf_O
         (fun _ ⟨_, hc3⟩ => by clear * - hc'0_4 hc3; omega)
         (fun ⟨_, h3, _⟩ => by have := h3 _ (List.getElem_mem (l := c') (n := 0) (by clear * - hb'3 hc'_eq; omega)); clear * - this hc'0_4; omega)
         hs1f hs2f (by clear * - hsum_f hdff; omega) hsrcf hsrbf hub_bf hstopf (by clear * - hd hdsf; omega) with
       ⟨x, y, z, hx, hy, hz, hxyz, htr⟩
     exact ⟨x, y, z, by rw [hx, hdsf], by rw [hy, hwmf], by rw [hz, hcmf], hxyz, htr⟩
   · have hb1_lt_k2 : b₁ < (bf.filter (fun z => decide (z.deg = 2))).length := by clear * - hk2_le_b1; omega
                                                                                                      
     have hdcap_lb : M + 2 ≤ _j bf cf + 1 + (bf.filter (fun z => decide (z.deg = 2))).length := by
       have hzip : _j bf cf + 1 = ∑ i : Fin M, min ((bf[i.val]'(by clear * - i hbfl; omega)).deg - 2) ((cf[i.val]'(by clear * - i hcfl; omega)).deg - 2) := by
         rw [_p bf cf (by clear * - hM4; omega) hbfl hcfl (by clear * - hbf0_5; omega) (by clear * - hc0_6; omega), ← List.sum_ofFn]
         congr 1; apply List.ext_getElem (by simp [hbfl, hcfl]); intro i hi _; simp
       have hk2_sum : (bf.filter (fun z => decide (z.deg = 2))).length =
           ∑ i : Fin M, if (bf[i.val]'(by clear * - i hbfl; omega)).deg = 2 then 1 else 0 := by
         have haux : ∀ L : List _a, (L.filter (fun z => decide (z.deg = 2))).length =
             (L.map (fun z => if z.deg = 2 then 1 else 0)).sum := by
           intro L; induction L with | nil => simp | cons a r ihr =>
             simp only [List.filter_cons, List.map_cons, List.sum_cons, decide_eq_true_eq]
             split_ifs with h1 <;> (try simp only [List.length_cons]) <;> (clear * - ihr; omega)
         rw [haux bf, ← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hbfl]); intro i hi _; simp
       have hpt : ∀ i : Fin M, (if i.val = 0 then 3 else 1) ≤
           min ((bf[i.val]'(by clear * - i hbfl; omega)).deg - 2) ((cf[i.val]'(by clear * - i hcfl; omega)).deg - 2) +
           (if (bf[i.val]'(by clear * - i hbfl; omega)).deg = 2 then 1 else 0) := fun i => by
         have hbi := (hbf_all _ (List.getElem_mem (l := bf) (n := i.val) (by clear * - i hbfl; omega))).1
         have hci := hcf_ge3 _ (List.getElem_mem (l := cf) (n := i.val) (by clear * - i hcfl; omega))
         by_cases hi0 : i.val = 0
         · rw [if_pos hi0]; have h1 : (bf[i.val]'(by clear * - i hbfl; omega)).deg = 5 := by simpa [hi0] using hbf0_5
           have h2 : 6 ≤ (cf[i.val]'(by clear * - i hcfl; omega)).deg := by simpa [hi0] using hc0_6
           clear * - h1 h2; split_ifs <;> omega
         · rw [if_neg hi0]; clear * - hbi hci; split_ifs <;> omega
       have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpt i)
       rw [Finset.sum_add_distrib, ← hzip, ← hk2_sum] at hs
       have hlhs : (∑ i : Fin M, if i.val = 0 then 3 else 1) = M + 2 := by
         have h1 : ∀ i : Fin M, (if i.val = 0 then 3 else 1) = 1 + (if (⟨0, by clear * - hM4; omega⟩ : Fin M) = i then 2 else 0) := fun i => by
           by_cases h : i.val = 0; · rw [if_pos h, if_pos (Fin.ext h.symm)]
           · rw [if_neg h, if_neg (fun he => h (congrArg Fin.val he).symm)]
         simp_rw [h1]; rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one, Finset.sum_ite_eq]; simp
       rw [hlhs] at hs; exact hs
     have hdirty_le_df : (bf.filter (fun z => decide (z.deg = 4 ∧ z.ops ≠ []))).length +
         (bf.filter (fun z => decide (z.deg = 2 ∧ z.ops ≠ []))).length ≤ _b bf := by
       have haux : ∀ L : List _a, (∀ it ∈ L, ∀ op ∈ it.ops, _q op = 1) →
           (L.filter (fun z => decide (z.deg = 4 ∧ z.ops ≠ []))).length +
           (L.filter (fun z => decide (z.deg = 2 ∧ z.ops ≠ []))).length ≤ _b L := by
         intro L hL; induction L with | nil => simp [_b] | cons a r ihr =>
           have ihr' := ihr (fun x hx => hL x (by simp [hx]))
           have ha_df : a.ops ≠ [] → 1 ≤ a.dF := fun hne => by
             cases hop : a.ops with | nil => exact absurd hop hne | cons q qr =>
               have hq := hL a (by simp) q (by rw [hop]; simp)
               simp [_a.dF, _t, hop, hq]
           dsimp only [_b] at ihr' ⊢
           simp only [List.filter_cons, List.map_cons, List.sum_cons, decide_eq_true_eq, ne_eq] at ihr' ⊢
           by_cases h4 : a.deg = 4 <;> by_cases h2 : a.deg = 2 <;> by_cases hnil : a.ops = [] <;>
             simp only [h4, h2, hnil, show (4 : ℕ) ≠ 2 by omega, show (2 : ℕ) ≠ 4 by omega, not_true_eq_false, not_false_eq_true, and_true, and_false, ite_true, ite_false, List.length_cons]
           all_goals try (have := ha_df hnil; clear * - this ihr' h4 h2; omega)
           all_goals (clear * - ihr' h4 h2; omega)
       exact haux bf hbf_op1
     have hdirty_le : 5 + (bf.filter (fun z => decide (z.deg = 4 ∧ z.ops ≠ []))).length +
         (bf.filter (fun z => decide (z.deg = 2 ∧ z.ops ≠ []))).length ≤ b₁ := by
       clear * - hdcap_lb hk2_lt hub_b hdirty_le_df; omega
     rcases _ak M bf cf le_rfl (by clear * - hM4; omega) hb1 hc1 hbfl hcfl
         hbflex hcflex hbf_all hcf_all hbf_sym hcf_sym hbf0_5 hbf1_4 hcf_ge3 (by clear * - hc0_6; omega) hcf_3cl
         hbf_op1 (fun it hit op hop => by rw [hcf_op1 it hit op hop]; omega) hbf_d2t hs1 hs2 hsrc hsrb hdirty_le hb1_lt_k2 with
       ⟨b', c', srf, hb'3, hc'_eq, hb'_le, hb'lex, hc'lex, hb'_all, hc'_all, hb'_sym, hc'_sym,
        hb'0_5, hb'1_4, hc'_ge3, hc'0_4, hc'_3cl, hb'_op1, hc'_ops, hb'_d2t, hs1f, hs2f, hwmf, hcmf,
        hdsf, hdff, hsrcf, hsrbf, hstopf⟩
     have hsol' : ∃ x y z : Perm (Fin d),
         fullCycleType x = t ::ₘ p ::ₘ q ::ₘ Multiset.replicate (srf + _i b' + _i c') 1 ∧
         fullCycleType y = _n b' + _c b' + _c c' + Multiset.replicate b₁ 1 ∧
         fullCycleType z = _o c' + _d b' + _d c' + Multiset.replicate c₁ 1 ∧
         x * y * z = 1 ∧ Transitive x y z := by
       rcases hstopf with hsle | hM3 | hk2cl_ge
       ·                                               
         have h2D_b2 : ∀ i (hi : i < b'.length), (b'[i]'hi).deg = 2 → 2 * (b'[i]'hi).dF ≤ _b b' + 2 := fun i hi h2 => by
           have hle := hb'_d2t _ (List.getElem_mem _) h2
           have hne : (⟨i, hi⟩ : Fin b'.length) ≠ ⟨0, by clear * - hb'3; omega⟩ := fun h => by
             have := congrArg Fin.val h; simp at this; subst this; clear * - h2 hb'0_5; omega
           have hpair : (b'[i]'hi).dF + (b'[0]'(by clear * - hb'3; omega)).dF ≤ _b b' := by
             have h0i : 0 < i := by
               by_contra h0; exact hne (Fin.ext (by dsimp only; clear * - h0; omega))
             obtain ⟨k, hk⟩ : ∃ k, i = k + 1 := ⟨i - 1, by clear * - h0i; omega⟩
             subst hk; rw [add_comm]; exact _ai _a.dF b' (by clear * - hb'3; omega) hi
           clear * - hle hpair; omega
         exact _u hb'3 hp2 hpq hq3 hqt hb1 hc1 b' c' rfl hc'_eq hb'lex hc'lex hb'_all
           (by clear * - hb'0_5; omega) hc'_all (by clear * - hc'0_4; omega)
           (fun it hit op hop => by rw [hb'_op1 it hit op hop]; omega)
           (fun it hit op hop => (hc'_ops it hit op hop).2)
           hs1f hs2f (by clear * - hsum_f hdff; omega) hsrcf hsrbf h2D_b2
           (fun i hi h2 => by exfalso; have := hc'_ge3 _ (List.getElem_mem (l := c') (n := i) (by clear * - hi hc'_eq; omega)); clear * - this h2; omega)
           (Or.inr (Or.inl fun it hit h2 => by exfalso; have := hc'_ge3 it hit; clear * - this h2; omega))
           (fun _ ⟨hb3, _⟩ => by clear * - hb3 hb'0_5; omega)
           (fun ⟨h3, _⟩ => by have := h3 _ (List.getElem_mem (l := b') (n := 0) (by clear * - hb'3; omega)); clear * - this hb'0_5; omega)
           (Or.inl hsle) (by clear * - hd hdsf; omega)
       · have h2D_b2 : ∀ i (hi : i < b'.length), (b'[i]'hi).deg = 2 → 2 * (b'[i]'hi).dF ≤ _b b' + 2 := fun i hi h2 => by
           have hle := hb'_d2t _ (List.getElem_mem _) h2
           have hne : (⟨i, hi⟩ : Fin b'.length) ≠ ⟨0, by clear * - hb'3; omega⟩ := fun h => by
             have := congrArg Fin.val h; simp at this; subst this; clear * - h2 hb'0_5; omega
           have hpair : (b'[i]'hi).dF + (b'[0]'(by clear * - hb'3; omega)).dF ≤ _b b' := by
             have h0i : 0 < i := by
               by_contra h0; exact hne (Fin.ext (by dsimp only; clear * - h0; omega))
             obtain ⟨k, hk⟩ : ∃ k, i = k + 1 := ⟨i - 1, by clear * - h0i; omega⟩
             subst hk; rw [add_comm]; exact _ai _a.dF b' (by clear * - hb'3; omega) hi
           clear * - hle hpair; omega
         exact _u hb'3 hp2 hpq hq3 hqt hb1 hc1 b' c' rfl hc'_eq hb'lex hc'lex hb'_all
           (by clear * - hb'0_5; omega) hc'_all (by clear * - hc'0_4; omega)
           (fun it hit op hop => by rw [hb'_op1 it hit op hop]; omega)
           (fun it hit op hop => (hc'_ops it hit op hop).2)
           hs1f hs2f (by clear * - hsum_f hdff; omega) hsrcf hsrbf h2D_b2
           (fun i hi h2 => by exfalso; have := hc'_ge3 _ (List.getElem_mem (l := c') (n := i) (by clear * - hi hc'_eq; omega)); clear * - this h2; omega)
           (Or.inr (Or.inl fun it hit h2 => by exfalso; have := hc'_ge3 it hit; clear * - this h2; omega))
           (fun _ ⟨hb3, _⟩ => by clear * - hb3 hb'0_5; omega)
           (fun ⟨h3, _⟩ => by have := h3 _ (List.getElem_mem (l := b') (n := 0) (by clear * - hb'3; omega)); clear * - this hb'0_5; omega)
           (Or.inr hM3) (by clear * - hd hdsf; omega)
       ·                                                                                                     
         by_cases hM3' : b'.length = 3
         · have h2D_b2 : ∀ i (hi : i < b'.length), (b'[i]'hi).deg = 2 → 2 * (b'[i]'hi).dF ≤ _b b' + 2 := fun i hi h2 => by
             have hle := hb'_d2t _ (List.getElem_mem _) h2
             have hne : (⟨i, hi⟩ : Fin b'.length) ≠ ⟨0, by clear * - hb'3; omega⟩ := fun h => by
               have := congrArg Fin.val h; simp at this; subst this; clear * - h2 hb'0_5; omega
             have hpair : (b'[i]'hi).dF + (b'[0]'(by clear * - hb'3; omega)).dF ≤ _b b' := by
               have h0i : 0 < i := by
                 by_contra h0; exact hne (Fin.ext (by dsimp only; clear * - h0; omega))
               obtain ⟨k, hk⟩ : ∃ k, i = k + 1 := ⟨i - 1, by clear * - h0i; omega⟩
               subst hk; rw [add_comm]; exact _ai _a.dF b' (by clear * - hb'3; omega) hi
             clear * - hle hpair; omega
           exact _u hb'3 hp2 hpq hq3 hqt hb1 hc1 b' c' rfl hc'_eq hb'lex hc'lex hb'_all
             (by clear * - hb'0_5; omega) hc'_all (by clear * - hc'0_4; omega)
             (fun it hit op hop => by rw [hb'_op1 it hit op hop]; omega)
             (fun it hit op hop => (hc'_ops it hit op hop).2)
             hs1f hs2f (by clear * - hsum_f hdff; omega) hsrcf hsrbf h2D_b2
             (fun i hi h2 => by exfalso; have := hc'_ge3 _ (List.getElem_mem (l := c') (n := i) (by clear * - hi hc'_eq; omega)); clear * - this h2; omega)
             (Or.inr (Or.inl fun it hit h2 => by exfalso; have := hc'_ge3 it hit; clear * - this h2; omega))
             (fun _ ⟨hb3, _⟩ => by clear * - hb3 hb'0_5; omega)
             (fun ⟨h3, _⟩ => by have := h3 _ (List.getElem_mem (l := b') (n := 0) (by clear * - hb'3; omega)); clear * - this hb'0_5; omega)
             (Or.inr hM3') (by clear * - hd hdsf; omega)
         · have hM'4 : 4 ≤ b'.length := by clear * - hb'3 hM3'; omega
           let B2 := c'.map _f
           let C2 := b'.map _f
           have hB2l : B2.length = b'.length := by simp [B2, hc'_eq]
           have hC2l : C2.length = b'.length := by simp [C2]
           rcases _H c' hc'_sym with ⟨_, hdeg_c', hdf_c', hds_c', _⟩
           rcases _H b' hb'_sym with ⟨_, hdeg_b', hdf_b', hds_b', _⟩
           have hdcap_eq : _j B2 C2 = _j b' c' := by
             have h1 : _j B2 C2 = _j c' b' := by
               dsimp only [_j, _b5, B2, C2]
               have hhd_b : (c'.map _f).headD ⟨3, []⟩ = _f (c'.headD ⟨3, []⟩) := by cases c' <;> rfl
               have hhd_c : (b'.map _f).headD ⟨3, []⟩ = _f (b'.headD ⟨3, []⟩) := by cases b' <;> rfl
               rw [hhd_b, hhd_c]; simp only [_f]; congr 1; congr 1
               have htl_c : (c'.map _f).tail = c'.tail.map _f := by cases c' <;> rfl
               have htl_b : (b'.map _f).tail = b'.tail.map _f := by cases b' <;> rfl
               rw [htl_c, htl_b]; apply List.ext_getElem (by simp [hc'_eq]); intro i hi _; simp [_f]
             rw [h1, _O c' b' hb'3 hc'_eq rfl (by clear * - hc'0_4; omega) (by clear * - hb'0_5; omega)]
           have hk2cl_eq : (C2.filter (fun z => decide (z.deg = 2 ∧ z.ops = []))).length =
               (b'.filter (fun z => decide (z.deg = 2 ∧ z.ops = []))).length := by
             dsimp only [C2]; rw [List.filter_map, List.length_map]; congr 1; apply List.filter_congr
             intro x hx; simp only [Function.comp_def, decide_eq_decide]
             have hp := _l x (hb'_sym x hx)
             exact and_congr (by rw [hp.1]) hp.2.2.2.2.2.2.2.2.1
           have hsol2 := _a0 (d := d) hM'4 hp2 hpq hq3 hqt
             hc1 hb1
             B2 C2 hB2l hC2l (_M c' hc'lex hc'_sym) (_M b' hb'lex hb'_sym)
             (fun it hit => by rcases List.mem_map.mp hit with ⟨x, hx, rfl⟩; exact (_l x (hc'_sym x hx)).2.2.2.2.2.2.2.2.2.1 false (hc'_all x hx))
             (fun it hit => by rcases List.mem_map.mp hit with ⟨x, hx, rfl⟩; exact (_l x (hb'_sym x hx)).2.2.2.2.2.2.2.2.2.1 true (hb'_all x hx))
             (fun it hit => by rcases List.mem_map.mp hit with ⟨x, hx, rfl⟩; exact hc'_ge3 x hx)
             (by simp only [B2, List.getElem_map, _f]; exact hc'0_4)
             (fun it hit h3 => by rcases List.mem_map.mp hit with ⟨x, hx, rfl⟩; simp [_f, _z, hc'_3cl x hx h3])
             (by simp only [C2, List.getElem_map, _f]; clear * - hb'0_5; omega)
             (fun it hit => by
               rcases List.mem_map.mp hit with ⟨x, hx, rfl⟩
               rcases List.getElem_of_mem hx with ⟨i, hi, rfl⟩
               cases i with | zero => simp [_f, hb'0_5] | succ m => simp only [_f]; have := hb'1_4 (m + 1) hi (by omega); omega)
             (fun it hit op hop => by
               rcases List.mem_map.mp hit with ⟨x, hx, rfl⟩
               rcases (_l x (hc'_sym x hx)).2.2.2.2.2.2.2.2.2.2 op hop with ⟨q, hq, _, hdf⟩
               rw [hdf]; exact (hc'_ops x hx q hq).2)
             (Or.inr fun i hi h1 => by simp only [C2, List.getElem_map, _f]; exact hb'1_4 i hi h1)
             (fun it hit op hop => by
               rcases List.mem_map.mp hit with ⟨x, hx, rfl⟩
               rcases (_l x (hb'_sym x hx)).2.2.2.2.2.2.2.2.2.2 op hop with ⟨q, hq, _, hdf⟩
               rw [hdf]; exact hb'_op1 x hx q hq)
             (fun z hz hz2 => by
               rcases List.mem_map.mp hz with ⟨x, hx, rfl⟩
               simp only [C2, List.getElem_map]
               rw [(_l x (hb'_sym x hx)).2.1,
                   (_l _ (hb'_sym _ (List.getElem_mem _))).2.1]
               exact hb'_d2t x hx hz2)
             (by rw [hdeg_c']; clear * - hs1f hs2f; omega)
             (by rw [hdeg_c', hdeg_b']; clear * - hs2f; omega)
             (by rw [hdf_c', hdf_b']; clear * - hsum_f hdff; omega)
             hsrbf hsrcf
             (by rw [hdcap_eq, hk2cl_eq]; exact hk2cl_ge)
             (by dsimp only [B2, C2]; rw [hds_c', hds_b']; clear * - hd hdsf; omega)
           dsimp only [B2, C2] at hsol2
           exact _a4 b' c' hb'_sym hc'_sym hsol2
     rcases hsol' with ⟨x, y, z, hx, hy, hz, hxyz, htr⟩
     exact ⟨x, y, z, by rw [hx, hdsf], by rw [hy, hwmf], by rw [hz, hcmf], hxyz, htr⟩

end

theorem main : H1 → H2 → H3 → H4 → OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1.H2 := by
 intro hH1 hH2 hH3 hH4 p q t sr b₁ c₁ bF cF
 dsimp only
 intro hM4 hp2 hpq hq3 hqt hb1 hc1 hcFl hokb hokc hbH3 hcH3 hbgap hcgap hs1 hs2 hsumf hubb hubc hover
   hbH5 hcH5 hbL3 _ _ hcl hbr
 have : Fact H1 := ⟨hH1⟩
 have : Fact H2 := ⟨hH2⟩
 have : Fact H3 := ⟨hH3⟩
 have : Fact H4 := ⟨hH4⟩
 set M := bF.length
 let bf := bF.map (_k true)
 let cf := cF.map (_k false)
 rcases _aP true bF with ⟨hbfl0, hbfdeg, hbfdf, hbfu1, hbfds, hbfw, _⟩
 rcases _aP false cF with ⟨hcfl0, hcfdeg, hcfdf, hcfu1, hcfds, _, hcfc⟩
 rcases hbfw rfl with ⟨hbfwms, hbfbext0, hbfcext⟩
 rcases hcfc rfl with ⟨hcfcms, hcfbext, hcfcext0⟩
 have hbfl : bf.length = M := hbfl0
 have hcfl : cf.length = M := by rw [hcfl0, hcFl]
 have hbflex : List.Pairwise _g bf := by
   dsimp only [bf]; rw [List.pairwise_map]
   exact hokb.1.imp (fun {u v} h => by
     have pu := _r true u; have pv := _r true v
     dsimp only [_g]; rw [pu.1, pv.1, pu.2.2.1, pv.2.2.1]; exact h)
 have hcflex : List.Pairwise _g cf := by
   dsimp only [cf]; rw [List.pairwise_map]
   exact hokc.1.imp (fun {u v} h => by
     have pu := _r false u; have pv := _r false v
     dsimp only [_g]; rw [pu.1, pv.1, pu.2.2.1, pv.2.2.1]; exact h)
 have hbf_all : ∀ it ∈ bf, it.valid true := fun it hit => by
   rcases List.mem_map.mp hit with ⟨r, hr, rfl⟩
   exact (_r true r).2.2.2.2.2.2.2.1 (hokb.2.1 r hr).1 (hokb.2.1 r hr).2
 have hcf_all : ∀ it ∈ cf, it.valid false := fun it hit => by
   rcases List.mem_map.mp hit with ⟨r, hr, rfl⟩
   exact (_r false r).2.2.2.2.2.2.2.1 (hokc.2.1 r hr).1 (hokc.2.1 r hr).2
 have hbH_eq : bF.headD (0, []) = bF[0]'(by clear * - hM4; omega) := _bc bF (0, []) (by clear * - hM4; omega)
 have hcH_eq : cF.headD (0, []) = cF[0]'(by rw [hcFl]; clear * - hM4; omega) := _bc cF (0, []) (by rw [hcFl]; clear * - hM4; omega)
 have hbL_eq : bF.getLastD (0, []) = bF[M - 1]'(by clear * - hM4; omega) := _b3 bF (0, []) (by clear * - hM4; omega)
 have hcL_eq : cF.getLastD (0, []) = cF[M - 1]'(by rw [hcFl]; clear * - hM4; omega) := by
   have h := _b3 cF (0, []) (by rw [hcFl]; clear * - hM4; omega); simpa [hcFl] using h
 have hbf_att : ∀ it ∈ bf, ∀ op ∈ it.ops, ∃ x, op = S5Op.attachC x [] := fun it hit op hop => by
   rcases List.mem_map.mp hit with ⟨r, hr, rfl⟩; simpa using (_r true r).2.2.2.2.2.2.2.2 op hop
 have hcf_att : ∀ it ∈ cf, ∀ op ∈ it.ops, ∃ x, op = S5Op.attachW x [] := fun it hit op hop => by
   rcases List.mem_map.mp hit with ⟨r, hr, rfl⟩; simpa using (_r false r).2.2.2.2.2.2.2.2 op hop
 rcases _ax bf (fun it hit op hop => Or.inl (hbf_att it hit op hop)) with
   ⟨hb_sym, hbf_op1, _, hbu1_eq, hbu1_sum⟩
 rcases _ax cf (fun it hit op hop => Or.inr (hcf_att it hit op hop)) with
   ⟨hc_sym, hcf_op1, _, hcu1_eq, hcu1_sum⟩
 have hbf0_5 : 5 ≤ (bf[0]'(by clear * - hM4 hbfl; omega)).deg := by rw [hbH_eq] at hbH5; simpa [bf, _k] using hbH5
 have hcf0_5 : 5 ≤ (cf[0]'(by clear * - hM4 hcfl; omega)).deg := by rw [hcH_eq] at hcH5; simpa [cf, _k] using hcH5
 have hbf0 : 3 ≤ (bf[0]'(by clear * - hM4 hbfl; omega)).deg := by clear * - hbf0_5; omega
 have hcf0 : 3 ≤ (cf[0]'(by clear * - hM4 hcfl; omega)).deg := by clear * - hcf0_5; omega
 have hxb3 : 3 ≤ (bf[M - 1]'(by clear * - hM4 hbfl; omega)).deg := by rw [hbL_eq] at hbL3; simpa [bf, _k] using hbL3
 have hbf_gap : ∀ it ∈ bf, it.ops ≠ [] → (bf[0]'(by clear * - hM4 hbfl; omega)).deg ≤ it.deg + (cf[M - 1]'(by clear * - hM4 hcfl; omega)).deg := fun it hit hne => by
   rcases List.mem_map.mp hit with ⟨r, hr, rfl⟩
   have hrne : r.2 ≠ [] := fun h0 => hne ((_r true r).2.1.mpr h0)
   have h := hbgap r hr hrne; rw [hbH_eq, hcL_eq] at h; simpa [bf, cf, _k] using h
 have hcf_gap : ∀ it ∈ cf, it.ops ≠ [] → (cf[0]'(by clear * - hM4 hcfl; omega)).deg ≤ it.deg + (bf[M - 1]'(by clear * - hM4 hbfl; omega)).deg := fun it hit hne => by
   rcases List.mem_map.mp hit with ⟨r, hr, rfl⟩
   have hrne : r.2 ≠ [] := fun h0 => hne ((_r false r).2.1.mpr h0)
   have h := hcgap r hr hrne; rw [hcH_eq, hbL_eq] at h; simpa [bf, cf, _k] using h
 have hbf_d2 : ∀ z ∈ bf, z.deg = 2 → z.dF = 0 ∨ ∃ w ∈ bf, 3 ≤ w.deg ∧ z.dF ≤ w.dF + 1 := fun z hz hz2 => by
   rcases List.mem_map.mp hz with ⟨r, hr, rfl⟩
   rcases hokb.2.2 r hr hz2 with h0 | ⟨w, hw, hw3, hwle⟩
   · exact Or.inl (by rw [(_r true r).2.2.1, h0]; rfl)
   · exact Or.inr ⟨_k true w, List.mem_map_of_mem hw, hw3, by rw [(_r true r).2.2.1, (_r true w).2.2.1]; exact hwle⟩
 have hcf_d2 : ∀ z ∈ cf, z.deg = 2 → z.dF = 0 ∨ ∃ w ∈ cf, 3 ≤ w.deg ∧ z.dF ≤ w.dF + 1 := fun z hz hz2 => by
   rcases List.mem_map.mp hz with ⟨r, hr, rfl⟩
   rcases hokc.2.2 r hr hz2 with h0 | ⟨w, hw, hw3, hwle⟩
   · exact Or.inl (by rw [(_r false r).2.2.1, h0]; rfl)
   · exact Or.inr ⟨_k false w, List.mem_map_of_mem hw, hw3, by rw [(_r false r).2.2.1, (_r false w).2.2.1]; exact hwle⟩
 have hbf_d2_er : ∀ z ∈ bf, z.deg = 2 → z.dF = 0 ∨ ∃ w ∈ bf.erase z, z.dF ≤ w.dF + 1 := fun z hz hz2 => by
   rcases hbf_d2 z hz hz2 with h0 | ⟨w, hw, hw3, hwle⟩
   · exact Or.inl h0
   · exact Or.inr ⟨w, (List.mem_erase_of_ne (fun h => by subst h; clear * - hw3 hz2; omega)).mpr hw, hwle⟩
 have hcf_d2_er : ∀ z ∈ cf, z.deg = 2 → z.dF = 0 ∨ ∃ w ∈ cf.erase z, z.dF ≤ w.dF + 1 := fun z hz hz2 => by
   rcases hcf_d2 z hz hz2 with h0 | ⟨w, hw, hw3, hwle⟩
   · exact Or.inl h0
   · exact Or.inr ⟨w, (List.mem_erase_of_ne (fun h => by subst h; clear * - hw3 hz2; omega)).mpr hw, hwle⟩
 have hdcap_eq : _j bf cf = (((bF.map (·.1 - 2)).zip (cF.map (·.1 - 2))).map (fun v => min v.1 v.2)).sum - 1 := by
   have h1 := _p bf cf (by clear * - hM4; omega) hbfl hcfl hbf0 hcf0
   have hmb : bf.map (fun it => it.deg - 2) = bF.map (·.1 - 2) := by simp [bf, _k]
   have hmc : cf.map (fun it => it.deg - 2) = cF.map (·.1 - 2) := by simp [cf, _k]
   rw [hmb, hmc] at h1; clear * - h1; omega
 have hover' : _j bf cf < sr := by rw [hdcap_eq]; exact hover
 have hs1' : (bf.map _a.deg).sum = (2 * M + 1) + sr + c₁ := by rw [hbfdeg]; exact hs1
 have hs2' : (bf.map _a.deg).sum + b₁ = (cf.map _a.deg).sum + c₁ := by rw [hbfdeg, hcfdeg]; exact hs2
 have hsum_f' : p + q + t = (2 * M + 1) + _b bf + _b cf + b₁ + c₁ := by rw [hbfdf, hcfdf]; exact hsumf
 have hub_b_df : 3 + sr + _b bf ≤ M + b₁ := by rw [hbfdf]; exact hubb
 have hub_c_df : 3 + sr + _b cf ≤ M + c₁ := by rw [hcfdf]; exact hubc
 have hsrc : sr + 3 ≤ M + c₁ := by clear * - hub_c_df; omega
 have hsrb : sr + 3 ≤ M + b₁ := by clear * - hub_b_df; omega
 rcases _H bf hb_sym with ⟨hfl_bl, hfl_bdg, hfl_bdf, hfl_bds, hfl_bu1, _, _, _, _⟩
 rcases _H cf hc_sym with ⟨hfl_cl, hfl_cdg, hfl_cdf, hfl_cds, hfl_cu1, _, _, _, _⟩
 have hdcap_fl : _j (cf.map _f) (bf.map _f) = _j bf cf := by
   have h1 := _p (M := M) (cf.map _f) (bf.map _f) (by clear * - hM4; omega)
     (by rw [hfl_cl, hcfl]) (by rw [hfl_bl, hbfl])
     (by simp only [List.getElem_map, _f]; exact hcf0)
     (by simp only [List.getElem_map, _f]; exact hbf0)
   have h2 := _p cf bf (by clear * - hM4; omega) hcfl hbfl hcf0 hbf0
   have h3 := _O cf bf (by clear * - hM4; omega) hcfl hbfl hcf0 hbf0
   have hmb : (bf.map _f).map (fun it => it.deg - 2) = bf.map (fun it => it.deg - 2) := by
     rw [List.map_map]; exact List.map_congr_left (fun _ _ => rfl)
   have hmc : (cf.map _f).map (fun it => it.deg - 2) = cf.map (fun it => it.deg - 2) := by
     rw [List.map_map]; exact List.map_congr_left (fun _ _ => rfl)
   rw [hmb, hmc] at h1; clear * - h1 h2 h3; omega
 have hbf_fl_valid : ∀ it ∈ bf.map _f, it.valid false := fun it hit => by
   rcases List.mem_map.mp hit with ⟨a, ha, rfl⟩; exact (_l a (hb_sym a ha)).2.2.2.2.2.2.2.2.2.1 true (hbf_all a ha)
 have hcf_fl_valid : ∀ it ∈ cf.map _f, it.valid true := fun it hit => by
   rcases List.mem_map.mp hit with ⟨a, ha, rfl⟩; exact (_l a (hc_sym a ha)).2.2.2.2.2.2.2.2.2.1 false (hcf_all a ha)
 have hbf_fl_op1 : ∀ it ∈ bf.map _f, ∀ op ∈ it.ops, _q op = 1 := fun it hit op hop => by
   rcases List.mem_map.mp hit with ⟨a, ha, rfl⟩
   rcases (_l a (hb_sym a ha)).2.2.2.2.2.2.2.2.2.2 op hop with ⟨q, hq, _, hdfq⟩
   rw [hdfq, hbf_op1 a ha q hq]
 have hcf_fl_op1 : ∀ it ∈ cf.map _f, ∀ op ∈ it.ops, _q op = 1 := fun it hit op hop => by
   rcases List.mem_map.mp hit with ⟨a, ha, rfl⟩
   rcases (_l a (hc_sym a ha)).2.2.2.2.2.2.2.2.2.2 op hop with ⟨q, hq, _, hdfq⟩
   rw [hdfq, hcf_op1 a ha q hq]
 have hbf_fl_sym : ∀ it ∈ bf.map _f, _I it.ops := fun it hit => by
   rcases List.mem_map.mp hit with ⟨a, ha, rfl⟩
   exact (_X (fun op hop => by
     rcases (_l a (hb_sym a ha)).2.2.2.2.2.2.2.2.2.2 op hop with ⟨q, hq, rfl, _⟩
     rcases hbf_att a ha q hq with ⟨x, rfl⟩; exact Or.inr ⟨x, rfl⟩)).1
 have hcf_fl_sym : ∀ it ∈ cf.map _f, _I it.ops := fun it hit => by
   rcases List.mem_map.mp hit with ⟨a, ha, rfl⟩
   exact (_X (fun op hop => by
     rcases (_l a (hc_sym a ha)).2.2.2.2.2.2.2.2.2.2 op hop with ⟨q, hq, rfl, _⟩
     rcases hcf_att a ha q hq with ⟨x, rfl⟩; exact Or.inl ⟨x, rfl⟩)).1
 have hcf_fl_d2_er : ∀ z ∈ cf.map _f, z.deg = 2 → z.dF = 0 ∨ ∃ w ∈ (cf.map _f).erase z, z.dF ≤ w.dF + 1 :=
   _b6 cf hc_sym hcf_d2_er
 have hbf_fl_d2_er : ∀ z ∈ bf.map _f, z.deg = 2 → z.dF = 0 ∨ ∃ w ∈ (bf.map _f).erase z, z.dF ≤ w.dF + 1 :=
   _b6 bf hb_sym hbf_d2_er
 rcases hbr with ⟨hdc1, _, hcL2_f, hn0_f, hbf0_gt_f⟩
 have hbpw := _ap hbflex
 have hcpw := _ap hcflex
 let xb := (bf[M - 1]'(by clear * - hM4 hbfl; omega)).deg
 have hyc2 : (cf[M - 1]'(by clear * - hM4 hcfl; omega)).deg = 2 := by rw [hcL_eq] at hcL2_f; simpa [cf, _k] using hcL2_f
 have hcf_2cl : ∀ z ∈ cf, z.deg = 2 → z.ops = [] := _ba false cF hn0_f
 have hbf0_gt : xb + 3 ≤ (bf[0]'(by clear * - hM4 hbfl; omega)).deg := by
   rw [hbL_eq, hbH_eq] at hbf0_gt_f; simpa [bf, xb, _k] using hbf0_gt_f
 have hbf_ge : ∀ it ∈ bf, xb ≤ it.deg := fun it hit => by
   rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
   dsimp only [xb]; exact _m hbpw (i := i) (j := M - 1) (by clear * - hi hbfl; omega) hi (by clear * - hM4 hbfl; omega)
 have hcf_le0 : ∀ it ∈ cf, it.deg ≤ (cf[0]'(by clear * - hM4 hcfl; omega)).deg := fun it hit => by
   rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
   cases i with | zero => exact le_rfl | succ m => exact _e hcpw (i := 0) (j := m + 1) (Nat.zero_lt_succ m) hi
 have hbf_gap2 : ∀ it ∈ bf, it.ops ≠ [] → (bf[0]'(by clear * - hM4 hbfl; omega)).deg ≤ it.deg + 2 := fun it hit hne => by
   have := hbf_gap it hit hne; rw [hyc2] at this; exact this
 have hbf_tail_nil : (bf[M - 1]'(by clear * - hM4 hbfl; omega)).ops = [] := by
   by_contra hne; have := hbf_gap2 _ (List.getElem_mem _) hne; dsimp only [xb] at hbf0_gt; clear * - this hbf0_gt; omega
 have hcf_tail_nil : (cf[M - 1]'(by clear * - hM4 hcfl; omega)).ops = [] := hcf_2cl _ (List.getElem_mem _) hyc2
 have hcf_fam1 : (cf[0]'(by clear * - hM4 hcfl; omega)).deg ≤ xb + 2 ∧
     ∀ i (hi : i < M), 1 ≤ i → (cf[i]'(by clear * - hi hcfl; omega)).deg ≤ xb + 1 := by
   have hlt_or : (cf[0]'(by clear * - hM4 hcfl; omega)).deg < xb + 2 ∨
       ((cf[0]'(by clear * - hM4 hcfl; omega)).deg = xb + 2 ∧
         (cf[1]'(by clear * - hM4 hcfl; omega)).deg < (cf[0]'(by clear * - hM4 hcfl; omega)).deg) := by
     rw [hbH_eq, hcH_eq, hbL_eq, hcL_eq, _aQ bF (0, []) (by clear * - hM4; omega),
       _aQ cF (0, []) (by rw [hcFl]; clear * - hM4; omega)] at hcl
     have hcL2_flat : (cF[M - 1]'(by rw [hcFl]; clear * - hM4; omega)).1 = 2 := by simpa [cf, _k] using hyc2
     rcases hcl with h1 | h2 | h3 | ⟨h4, _⟩ | h5 | ⟨h6, h7⟩
     · exfalso; exact h1 ((_r true _).2.1.mp (by simpa [bf] using hbf_tail_nil))
     · exfalso; exact h2 ((_r false _).2.1.mp (by simpa [cf] using hcf_tail_nil))
     · exfalso; have h3' : (bf[0]'(by clear * - hM4 hbfl; omega)).deg < xb + 2 := by
         have : (bF[0]'(by clear * - hM4; omega)).1 < (bF[M - 1]'(by clear * - hM4; omega)).1 + (cF[M - 1]'(by rw [hcFl]; clear * - hM4; omega)).1 := h3
         simpa [bf, xb, _k, hcL2_flat] using this
       clear * - h3' hbf0_gt; omega
     · exfalso; have h4' : (bf[0]'(by clear * - hM4 hbfl; omega)).deg = xb + 2 := by
         simpa [bf, xb, _k, hcL2_flat] using h4
       clear * - h4' hbf0_gt; omega
     · left; simpa [bf, cf, xb, _k, hcL2_flat] using h5
     · right; exact ⟨by simpa [bf, cf, xb, _k, hcL2_flat] using h6, by simpa [cf, _k] using h7⟩
   refine ⟨by rcases hlt_or with h | ⟨h, _⟩ <;> omega, fun i hi hi1 => ?_⟩
   rcases hlt_or with hlt | ⟨heq, h1lt⟩
   · have hle := hcf_le0 _ (List.getElem_mem (l := cf) (n := i) (by clear * - hi hcfl; omega)); clear * - hle hlt; omega
   · have hle : (cf[i]'(by clear * - hi hcfl; omega)).deg ≤ (cf[1]'(by clear * - hM4 hcfl; omega)).deg :=
       _m hcpw (i := 1) (j := i) hi1 (by clear * - hM4 hcfl; omega) (by clear * - hi hcfl; omega)
     clear * - hle heq h1lt; omega
 have hres : ∃ x y z : Perm (Fin (p + q + t + sr + _i bf + _i cf)),
     fullCycleType x = t ::ₘ p ::ₘ q ::ₘ replicate (sr + _i bf + _i cf) 1 ∧
     fullCycleType y = _n bf + _c bf + _c cf + replicate b₁ 1 ∧
     fullCycleType z = _o cf + _d bf + _d cf + replicate c₁ 1 ∧
     x * y * z = 1 ∧ Transitive x y z := by
   by_cases hxb5 : 5 ≤ xb
   · exfalso
     have hno_drain : ¬ (1 + sr + (cf.filter (fun z => decide (z.deg = 2 ∧ z.ops ≠ []))).length ≤
         M * (2 - 1) + (cf.filter (fun z => decide (z.deg = 2 ∧ z.ops = []))).length * (xb - 3)) := by
       intro h
       apply hdc1; rw [hcL_eq, hbL_eq]
       have hcL2' : (cF[M - 1]'(by rw [hcFl]; clear * - hM4; omega)).1 = 2 := by simpa [cf, _k] using hyc2
       have hbL_eq_xb : (bF[M - 1]'(by clear * - hM4; omega)).1 = xb := by simp only [xb, bf, List.getElem_map, _k]
       refine ⟨by clear * - hcL2' hbL_eq_xb hxb5; omega, ?_⟩
       rw [hcL2', hbL_eq_xb]
       rw [← _as false cF 2, ← _aZ false cF 2]
       simpa [cf, Nat.sub_sub] using h
     have hk2_d0 : (cf.filter (fun z => decide (z.deg = 2 ∧ z.ops ≠ []))).length = 0 := by
       rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]; intro z hz; simp; intro h2; exact hcf_2cl z hz h2
     have hk2_ceq : (cf.filter (fun z => decide (z.deg = 2 ∧ z.ops = []))).length =
         (cf.filter (fun z => decide (z.deg = 2))).length := by
       have haux : ∀ L : List _a, (∀ z ∈ L, z.deg = 2 → z.ops = []) →
           (L.filter (fun z => decide (z.deg = 2 ∧ z.ops = []))).length = (L.filter (fun z => decide (z.deg = 2))).length := by
         intro L hL; induction L with | nil => simp | cons a r ihr =>
           have hr := ihr (fun x hx => hL x (by simp [hx]))
           simp only [List.filter_cons, decide_eq_true_eq]
           by_cases h2 : a.deg = 2
           · rw [if_pos ⟨h2, hL a (by simp) h2⟩, if_pos h2]; simp only [List.length_cons, hr]
           · rw [if_neg (fun h => h2 h.1), if_neg h2, hr]
       exact haux cf hcf_2cl
     rw [hk2_d0, hk2_ceq] at hno_drain
     exact _b4 cf bf hM4 hxb5 hcfl hbfl (fun it hit => (hcf_all it hit).1)
       (by clear * - hcf0_5; omega) hcf_fam1.1 hcf_fam1.2 hbf_ge
       (by clear * - hs1' hs2'; omega) hsrb (by clear * - hno_drain; omega)
       (by rw [_O cf bf (by clear * - hM4; omega) hcfl hbfl hcf0 hbf0]; exact hover')
   · by_cases hxb4 : xb = 4
     · apply _a4 bf cf hb_sym hc_sym
       exact _aK hM4 hp2 hpq hq3 hqt hc1 hb1
         (cf.map _f) (bf.map _f) (by rw [hfl_cl, hcfl]) (by rw [hfl_bl, hbfl])
         (_M cf hcflex hc_sym) (_M bf hbflex hb_sym)
         hcf_fl_valid hbf_fl_valid hcf_fl_sym hbf_fl_sym
         (by simp [_f]; exact hcf0_5)
         (by simp [_f]; have := hcf_fam1.1; clear * - this hxb4; omega)
         (fun i hi hi1 => by simp [_f]; have := hcf_fam1.2 i hi hi1; clear * - this hxb4; omega)
         (fun z hz hz2 => by
           rcases List.mem_map.mp hz with ⟨a, ha, rfl⟩
           exact (_l a (hc_sym a ha)).2.2.2.2.2.2.2.2.1.mpr (hcf_2cl a ha (by simpa [_f] using hz2)))
         (fun it hit => by rcases List.mem_map.mp hit with ⟨a, ha, rfl⟩; have := hbf_ge a ha; simp [_f]; clear * - this hxb4; omega)
         (by simp [_f]; exact hbf0_5)
         hcf_fl_op1 hbf_fl_op1
         (fun it hit hne => by
           rcases List.mem_map.mp hit with ⟨a, ha, rfl⟩
           have hnea : a.ops ≠ [] := fun h => hne ((_l a (hb_sym a ha)).2.2.2.2.2.2.2.2.1.mpr h)
           simpa [_f] using hbf_gap2 a ha hnea)
         (by rw [hfl_cdg]; clear * - hs1' hs2'; omega)
         (by rw [hfl_cdg, hfl_bdg]; clear * - hs1' hs2'; omega)
         (by rw [hfl_cdf, hfl_bdf]; clear * - hsum_f'; omega)
         hsrb hsrc (by rw [hfl_bdf]; exact hub_b_df)
         (by rw [hdcap_fl]; exact hover') (by rw [hfl_cds, hfl_bds]; omega)
     · have hxb3eq : xb = 3 := by clear * - hxb3 hxb5 hxb4; omega
       apply _a4 bf cf hb_sym hc_sym
       exact _aL hM4 hp2 hpq hq3 hqt hc1 hb1
         (cf.map _f) (bf.map _f) (by rw [hfl_cl, hcfl]) (by rw [hfl_bl, hbfl])
         (_M cf hcflex hc_sym) (_M bf hbflex hb_sym)
         hcf_fl_valid hbf_fl_valid hcf_fl_sym hbf_fl_sym
         (by simp [_f]; have := hcf_fam1.1; clear * - this hcf0_5 hxb3eq; omega)
         (fun i hi hi1 => by simp [_f]; have := hcf_fam1.2 i hi hi1; clear * - this hxb3eq; omega)
         (fun it hit => by rcases List.mem_map.mp hit with ⟨a, ha, rfl⟩; have := hbf_ge a ha; simp [_f]; clear * - this hxb3eq; omega)
         (by simp [_f]; exact hbf0_5)
         hcf_fl_op1 hbf_fl_op1 hcf_fl_d2_er
         (fun z hz hz2 => by
           rcases List.mem_map.mp hz with ⟨a, ha, rfl⟩
           have hnil : a.ops = [] := hcf_2cl a ha (by simpa [_f] using hz2)
           have hda := (_l a (hc_sym a ha)).2.1
           rw [hda]; simp [_a.dF, _t, hnil])
         (fun it hit hne => by
           rcases List.mem_map.mp hit with ⟨a, ha, rfl⟩
           have hnea : a.ops ≠ [] := fun h => hne ((_l a (hb_sym a ha)).2.2.2.2.2.2.2.2.1.mpr h)
           simpa [_f] using hbf_gap2 a ha hnea)
         (Or.inl (fun z hz hz2 => by
           rcases List.mem_map.mp hz with ⟨a, ha, rfl⟩
           exact (_l a (hc_sym a ha)).2.2.2.2.2.2.2.2.1.mpr (hcf_2cl a ha (by simpa [_f] using hz2))))
         (by rw [hfl_cdg]; clear * - hs1' hs2'; omega)
         (by rw [hfl_cdg, hfl_bdg]; clear * - hs1' hs2'; omega)
         (by rw [hfl_cdf, hfl_bdf]; clear * - hsum_f'; omega)
         hsrb hsrc (by rw [hfl_cdf]; exact hub_c_df) (by rw [hfl_bdf]; exact hub_b_df)
         (by rw [hdcap_fl]; exact hover') (by rw [hfl_cds, hfl_bds]; omega)
 rw [hbfds, hcfds] at hres
 rcases hres with ⟨x, y, z, hx, hy, hz, hxyz, htr⟩
 exact ⟨x, y, z, hx, by rw [hy, hbfwms, hbfbext0, hcfbext, add_zero], by rw [hz, hcfcms, hbfcext, hcfcext0, add_zero], hxyz, htr⟩

end OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1