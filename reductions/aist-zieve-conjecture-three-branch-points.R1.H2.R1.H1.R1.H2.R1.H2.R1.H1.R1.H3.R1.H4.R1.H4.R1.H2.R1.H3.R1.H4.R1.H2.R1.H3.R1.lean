import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1

-- Reduction aist-zieve-conjecture-three-branch-points.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H3.R1.H4.R1.H4.R1.H2.R1.H3.R1.H4.R1.H2.R1.H3.R1
-- Credit: @pokemonlover1234

/-!
# Lossless Reduction H3.R1.H4.R1.H2.R1.H3.R1 for F3-A b4_c5_xb3 Low-Regime Cert

Discharges b4_c5_xb3 low-regime terminal states into universal H1 (Dm<=2), H2 (Dm>=3), and H3 (box) via s5_F3A_terminal_Dmge3_e0.
-/

namespace OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1

open Equiv Equiv.Perm
open Multiset (replicate)
open Finset (univ)
open OMA.S_aist_zieve_conjecture_three_branch_points



private lemma s5_lt0_len2 {α : Type*} {L : List α} {M : ℕ} (hl : L.length = M) (hM : 2 ≤ M) :
    0 < L.length := hl.symm ▸ Nat.lt_of_lt_of_le (by decide) hM

private lemma s5_lt1_len2 {α : Type*} {L : List α} {M : ℕ} (hl : L.length = M) (hM : 2 ≤ M) :
    1 < L.length := hl.symm ▸ Nat.lt_of_lt_of_le (by decide) hM

private lemma s5_lt0_len {α : Type*} {L : List α} {M : ℕ} (hl : L.length = M) (hM : 3 ≤ M) :
    0 < L.length := hl.symm ▸ Nat.lt_of_lt_of_le (by decide) hM

private lemma s5_lt1_len {α : Type*} {L : List α} {M : ℕ} (hl : L.length = M) (hM : 3 ≤ M) :
    1 < L.length := hl.symm ▸ Nat.lt_of_lt_of_le (by decide) hM

private lemma s5_lt0_len4 {α : Type*} {L : List α} {M : ℕ} (hl : L.length = M) (hM : 4 ≤ M) :
    0 < L.length := hl.symm ▸ Nat.lt_of_lt_of_le (by decide) hM

private lemma s5_lt1_len4 {α : Type*} {L : List α} {M : ℕ} (hl : L.length = M) (hM : 4 ≤ M) :
    1 < L.length := hl.symm ▸ Nat.lt_of_lt_of_le (by decide) hM

private lemma s5_lt_succ_len {α : Type*} {L : List α} {i M : ℕ} (hl : L.length = M) (hi : i < M - 1) :
    i + 1 < L.length := hl.symm ▸ Nat.add_lt_of_lt_sub hi


private inductive S5Op
  | partC (y k : ℕ)
  | loop12 (wsub : List S5Op)
  | pairW (x y : ℕ) (wsub csub : List S5Op)
  | attachC (x : ℕ) (csub : List S5Op)
  | pairC (x y : ℕ) (wsub csub : List S5Op)
  | attachW (x : ℕ) (wsub : List S5Op)
  | b2c1 (wsub : List S5Op)

private noncomputable instance instDecEqS5Op : DecidableEq S5Op := Classical.decEq S5Op

private def S5Op.isW : S5Op → Bool
  | .partC _ _ => true
  | .loop12 _ => true
  | .pairW _ _ _ _ => true
  | .attachC _ _ => true
  | .pairC _ _ _ _ => false
  | .attachW _ _ => false
  | .b2c1 _ => false


mutual
  private def s5OpValid : S5Op → Prop
    | .partC y k => 1 ≤ k ∧ k ≤ y - 1
    | .loop12 ws => s5OpsValid true ws
    | .pairW x y ws cs => 2 ≤ x ∧ x < y ∧ s5OpsValid true ws ∧ s5OpsValid false cs
    | .attachC x cs => 2 ≤ x ∧ s5OpsValid false cs
    | .pairC x y ws cs => 2 ≤ y ∧ y < x ∧ s5OpsValid true ws ∧ s5OpsValid false cs
    | .attachW x ws => 2 ≤ x ∧ s5OpsValid true ws
    | .b2c1 ws => s5OpsValid true ws

  private def s5OpsValid (side : Bool) : List S5Op → Prop
    | [] => True
    | op :: rest => op.isW = side ∧ s5OpValid op ∧ s5OpsValid side rest
end


mutual
  private def s5OpDF : S5Op → ℕ
    | .partC y k => y - k
    | .loop12 ws => 3 + s5OpsDF ws
    | .pairW _ _ ws cs => 2 + s5OpsDF ws + s5OpsDF cs
    | .attachC _ cs => 1 + s5OpsDF cs
    | .pairC _ _ ws cs => 2 + s5OpsDF ws + s5OpsDF cs
    | .attachW _ ws => 1 + s5OpsDF ws
    | .b2c1 ws => 2 + s5OpsDF ws

  private def s5OpsDF : List S5Op → ℕ
    | [] => 0
    | op :: rest => s5OpDF op + s5OpsDF rest
end


mutual
  private def s5OpDS : S5Op → ℕ
    | .partC _ k => k
    | .loop12 ws => 1 + s5OpsDS ws
    | .pairW _ y ws cs => (y - 2) + s5OpsDS ws + s5OpsDS cs
    | .attachC x cs => (x - 1) + s5OpsDS cs
    | .pairC x _ ws cs => (x - 2) + s5OpsDS ws + s5OpsDS cs
    | .attachW x ws => (x - 1) + s5OpsDS ws
    | .b2c1 ws => s5OpsDS ws

  private def s5OpsDS : List S5Op → ℕ
    | [] => 0
    | op :: rest => s5OpDS op + s5OpsDS rest
end


mutual
  private def s5OpDBW : S5Op → ℕ
    | .partC _ k => k + 1
    | .loop12 _ => 1
    | .pairW x y _ _ => y - x
    | .attachC x _ => x
    | .pairC _ _ _ _ => 0
    | .attachW _ _ => 0
    | .b2c1 _ => 0

  private def s5OpsDBW : List S5Op → ℕ
    | [] => 0
    | op :: rest => s5OpDBW op + s5OpsDBW rest
end


mutual
  private def s5OpDBC : S5Op → ℕ
    | .partC _ _ => 0
    | .loop12 _ => 0
    | .pairW _ _ _ _ => 0
    | .attachC _ _ => 0
    | .pairC x y _ _ => x - y
    | .attachW x _ => x
    | .b2c1 _ => 1

  private def s5OpsDBC : List S5Op → ℕ
    | [] => 0
    | op :: rest => s5OpDBC op + s5OpsDBC rest
end


mutual
  private def s5OpDAdd : S5Op → ℕ
    | .partC y _ => y
    | .loop12 ws => 4 + s5OpsDAdd ws
    | .pairW _ y ws cs => y + s5OpsDAdd ws + s5OpsDAdd cs
    | .attachC x cs => x + s5OpsDAdd cs
    | .pairC x _ ws cs => x + s5OpsDAdd ws + s5OpsDAdd cs
    | .attachW x ws => x + s5OpsDAdd ws
    | .b2c1 ws => 2 + s5OpsDAdd ws

  private def s5OpsDAdd : List S5Op → ℕ
    | [] => 0
    | op :: rest => s5OpDAdd op + s5OpsDAdd rest
end


mutual
  private def s5OpBExt : S5Op → Multiset ℕ
    | .partC y k => Multiset.replicate (y - 1 - k) 1
    | .loop12 ws => (3 + s5OpsDBW ws) ::ₘ s5OpsBExt ws
    | .pairW x _ ws cs => (x + s5OpsDBW ws) ::ₘ (s5OpsBExt ws + s5OpsBExt cs)
    | .attachC _ cs => s5OpsBExt cs
    | .pairC x _ ws cs => (x + s5OpsDBW ws) ::ₘ (s5OpsBExt ws + s5OpsBExt cs)
    | .attachW x ws => (x + s5OpsDBW ws) ::ₘ s5OpsBExt ws
    | .b2c1 ws => (2 + s5OpsDBW ws) ::ₘ s5OpsBExt ws

  private def s5OpsBExt : List S5Op → Multiset ℕ
    | [] => 0
    | op :: rest => s5OpBExt op + s5OpsBExt rest
end


mutual
  private def s5OpCExt : S5Op → Multiset ℕ
    | .partC y _ => {y}
    | .loop12 ws => 2 ::ₘ 2 ::ₘ s5OpsCExt ws
    | .pairW _ y ws cs => (y + s5OpsDBC cs) ::ₘ (s5OpsCExt ws + s5OpsCExt cs)
    | .attachC x cs => (x + s5OpsDBC cs) ::ₘ s5OpsCExt cs
    | .pairC _ y ws cs => (y + s5OpsDBC cs) ::ₘ (s5OpsCExt ws + s5OpsCExt cs)
    | .attachW _ ws => s5OpsCExt ws
    | .b2c1 ws => 1 ::ₘ s5OpsCExt ws

  private def s5OpsCExt : List S5Op → Multiset ℕ
    | [] => 0
    | op :: rest => s5OpCExt op + s5OpsCExt rest
end


private structure S5Item where
  deg : ℕ
  ops : List S5Op

private noncomputable instance instDecEqS5Item : DecidableEq S5Item := Classical.decEq S5Item

private def S5Item.valid (side : Bool) (it : S5Item) : Prop :=
  2 ≤ it.deg ∧ s5OpsValid side it.ops


private def S5Item.dF (it : S5Item) : ℕ := s5OpsDF it.ops

private def S5Item.ds (it : S5Item) : ℕ := s5OpsDS it.ops

private def S5Item.dbw (it : S5Item) : ℕ := s5OpsDBW it.ops

private def S5Item.dbc (it : S5Item) : ℕ := s5OpsDBC it.ops

private def S5Item.dAdd (it : S5Item) : ℕ := s5OpsDAdd it.ops

private def S5Item.bExt (it : S5Item) : Multiset ℕ := s5OpsBExt it.ops

private def S5Item.cExt (it : S5Item) : Multiset ℕ := s5OpsCExt it.ops


private def s5ItemsDF (L : List S5Item) : ℕ := (L.map S5Item.dF).sum

private def s5ItemsDS (L : List S5Item) : ℕ := (L.map S5Item.ds).sum

private def s5ItemsBExt (L : List S5Item) : Multiset ℕ := (L.map S5Item.bExt).sum

private def s5ItemsCExt (L : List S5Item) : Multiset ℕ := (L.map S5Item.cExt).sum

private def s5ItemsWMs (L : List S5Item) : Multiset ℕ := (L.map (fun it => it.deg + it.dbw) : Multiset ℕ)

private def s5ItemsCMs (L : List S5Item) : Multiset ℕ := (L.map (fun it => it.deg + it.dbc) : Multiset ℕ)


private lemma list_pairwise_ge_getElem {α : Type*} {r : α → α → Prop} {L : List α}
    (hpw : List.Pairwise r L) {i j : ℕ} (hij : i < j) (hj : j < L.length) :
    r (L[i]'(by omega)) (L[j]'hj) :=
  List.pairwise_iff_getElem.mp hpw i j (by omega) hj hij


private def s5DcapInt (b_cur c_in : List S5Item) : ℕ :=
  ((b_cur.tail.zip c_in.tail).map (fun p => min (p.1.deg - 2) (p.2.deg - 2))).sum


private def s5DcapAll (b_cur c_in : List S5Item) : ℕ :=
  min ((b_cur.headD ⟨3, []⟩).deg - 3) ((c_in.headD ⟨3, []⟩).deg - 3) + s5DcapInt b_cur c_in


private def s5EndCap (b_cur c_in : List S5Item) : ℕ :=
  let eb0 := (b_cur.headD ⟨3, []⟩).deg - 3
  let ec0 := (c_in.headD ⟨3, []⟩).deg - 3
  let max_ec := ((b_cur.tail.zip c_in.tail).map (fun p => p.2.deg - p.1.deg)).foldr max 0
  let max_eb := ((b_cur.tail.zip c_in.tail).map (fun p => p.1.deg - p.2.deg)).foldr max 0
  min eb0 max_ec + min ec0 max_eb


private def s5DiagPrefix : List ℕ → ℕ → List ℕ
  | [], _ => []
  | a :: rest, rem => min a rem :: s5DiagPrefix rest (rem - min a rem)


private lemma s5DiagPrefix_length : ∀ (L : List ℕ) (rem : ℕ), (s5DiagPrefix L rem).length = L.length
  | [], _ => rfl
  | _ :: rest, rem => by simp [s5DiagPrefix, s5DiagPrefix_length rest]


private lemma s5DiagPrefix_props :
    ∀ (L : List ℕ) (rem : ℕ),
      (s5DiagPrefix L rem).length = L.length ∧
      (∀ i (hi : i < L.length), (s5DiagPrefix L rem)[i]'(by rw [s5DiagPrefix_length]; exact hi) ≤ L[i]'hi) ∧
      (s5DiagPrefix L rem).sum = min rem L.sum ∧
      (L.sum ≤ rem → s5DiagPrefix L rem = L)
  | [], rem => by simp [s5DiagPrefix]
  | a :: rest, rem => by
    rcases s5DiagPrefix_props rest (rem - min a rem) with ⟨hl, hle, hsum, hfull⟩
    refine ⟨by simp [s5DiagPrefix, hl], ?_, ?_, ?_⟩
    · intro i hi
      cases i with
      | zero => simp [s5DiagPrefix]
      | succ k => simpa [s5DiagPrefix] using hle k (by simp at hi; omega)
    · simp only [s5DiagPrefix, List.sum_cons, hsum]; omega
    · intro hge
      simp only [List.sum_cons] at hge
      have hmin : min a rem = a := Nat.min_eq_left (by omega)
      rw [hmin] at hfull
      rw [s5DiagPrefix, hmin, hfull (by omega)]


private def s5DiagCaps (b_cur c_in : List S5Item) : List ℕ :=
  (b_cur.tail.zip c_in.tail).map (fun p => min (p.1.deg - 2) (p.2.deg - 2))


private lemma s5_sum_tail_deg_eq_zero :
    ∀ (m : ℕ) (La : List S5Item) (ua va : List ℕ)
      (_ : La.length = m) (_ : ua.length = m) (_ : va.length = m),
      (∀ i (hi : i < m), 2 + ua[i]'(by omega) + va[i]'(by omega) = (La[i]'(by omega)).deg) →
      2 * m + ua.sum + va.sum = (La.map S5Item.deg).sum
  | 0, La, ua, va, h1, h2, h3, _ => by
    cases La <;> cases ua <;> cases va <;> simp at h1 h2 h3 ⊢
  | m + 1, La, ua, va, h1, h2, h3, hp => by
    cases La with | nil => simp at h1 | cons b Lb =>
    cases ua with | nil => simp at h2 | cons ub ub' =>
    cases va with | nil => simp at h3 | cons vb vb' =>
    have hp0 := hp 0 (by omega); simp at hp0
    have hpr := s5_sum_tail_deg_eq_zero m Lb ub' vb' (by simp at h1; omega) (by simp at h2; omega)
      (by simp at h3; omega) (fun i hi => by simpa using hp (i + 1) (by omega))
    simp only [List.map_cons, List.sum_cons]; omega


private lemma s5_sum_tail_deg_eq :
    ∀ (n : ℕ) (L : List S5Item) (u v : List ℕ) (k x : ℕ)
      (_ : L.length = n) (_ : u.length = n) (_ : v.length = n) (_ : k < n),
      (∀ i (hi : i < n), 2 + u[i]'(by omega) + (if i = k then x else 0) + v[i]'(by omega) =
        (L[i]'(by omega)).deg) →
      2 * n + u.sum + x + v.sum = (L.map S5Item.deg).sum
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
      have hr := s5_sum_tail_deg_eq_zero n Lr ur vr (by simp at hL'; omega) (by simp at hu'; omega)
        (by simp at hv'; omega)
        (fun i hi => by have := hpt' (i + 1) (by omega); simp at this; exact this)
      simp only [List.map_cons, List.sum_cons]; omega
    · simp only [if_neg (Ne.symm hk0), add_zero] at h0
      have hr := s5_sum_tail_deg_eq n Lr ur vr (k' - 1) x (by simp at hL'; omega)
        (by simp at hu'; omega) (by simp at hv'; omega) (by omega) (fun i hi => by
          have := hpt' (i + 1) (by omega)
          have hiff : (i + 1 = k') ↔ (i = k' - 1) := by omega
          simpa [hiff] using this)
      simp only [List.map_cons, List.sum_cons]; omega


private lemma s5e1_list_foldr_max_ge :
    ∀ (L : List ℕ), (∀ x ∈ L, x ≤ L.foldr max 0) ∧ (L = [] ∨ L.foldr max 0 ∈ L)
  | [] => ⟨by simp, Or.inl rfl⟩
  | a :: rest => by
    rcases s5e1_list_foldr_max_ge rest with ⟨h1, h2⟩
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


private lemma s5e1_list_cap_alloc (caps : List ℕ) (s : ℕ) (hs : s ≤ caps.sum) :
    ∃ (d : List ℕ) (_ : d.length = caps.length),
      (∀ i (hi : i < caps.length), d[i]'(by omega) ≤ caps[i]'hi) ∧
      d.sum = s := by
  rcases s5DiagPrefix_props caps s with ⟨hl, hle, hsum, _⟩
  exact ⟨s5DiagPrefix caps s, hl, fun i hi => hle i hi, hsum.trans (Nat.min_eq_left hs)⟩


private def s5LexItems (a b : S5Item) : Prop :=
  a.deg > b.deg ∨ (a.deg = b.deg ∧ a.dF ≥ b.dF)


private lemma s5DcapAll_add_one_eq {M : ℕ} (b c : List S5Item) (hM1 : 1 ≤ M)
    (hb : b.length = M) (hc : c.length = M)
    (hb0 : 3 ≤ (b[0]'(by omega)).deg) (hc0 : 3 ≤ ((c)[0]'(by omega)).deg) :
    s5DcapAll b c + 1 =
      (((b.map (fun it : S5Item => it.deg - 2)).zip (c.map (fun it : S5Item => it.deg - 2))).map
        (fun p => min p.1 p.2)).sum := by
  cases b with
  | nil => simp at hb; omega
  | cons b0 btl =>
    cases c with
    | nil => simp at hc; omega
    | cons c0 ctl =>
      simp only [s5DcapAll, s5DcapInt, List.headD_cons, List.tail_cons,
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


private lemma s5e1_map_deg_sum_cons (L : List S5Item) (hpos : 0 < L.length) :
    (L.map S5Item.deg).sum = (L[0]'hpos).deg + (L.tail.map S5Item.deg).sum := by
  cases L with
  | nil => simp at hpos
  | cons a r => simp


private def s5FullCap (b_cur c_in : List S5Item) : ℕ :=
  let A := (b_cur.headD ⟨3, []⟩).deg - 3
  let B := (c_in.headD ⟨3, []⟩).deg - 3
  let Es := ((b_cur.tail.zip c_in.tail).map (fun p => p.2.deg - p.1.deg)).foldr max 0
  let Ee := ((b_cur.tail.zip c_in.tail).map (fun p => p.1.deg - p.2.deg)).foldr max 0
  let ds := min A Es
  let de := min B Ee
  s5DcapInt b_cur c_in + ds + de + min (A - ds) (B - de)


private lemma s5e1_list_eq_of_le_sum (U V : List ℕ) (hUV : U.length = V.length)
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


private lemma s5_diag_fullCap_alloc {M sr b₁ c₁ : ℕ} (b_cur c_in : List S5Item)
    (hM3 : 3 ≤ M) (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hb2 : ∀ it ∈ b_cur, 2 ≤ it.deg) (hb0 : 3 ≤ (b_cur[0]'(s5_lt0_len hblen hM3)).deg)
    (hc2 : ∀ it ∈ c_in, 2 ≤ it.deg) (hc0 : 3 ≤ (c_in[0]'(s5_lt0_len hclen hM3)).deg)
    (hsum1 : (b_cur.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hsum2 : (b_cur.map S5Item.deg).sum + b₁ = (c_in.map S5Item.deg).sum + c₁)
    (hfc : sr ≤ s5FullCap b_cur c_in) :
    ∃ (d_00 d_start d_end : ℕ) (js je : Fin (M - 1))
      (d_int eb_int ec_int : List ℕ) (eb0 ec0 : ℕ)
      (hdil : d_int.length = M - 1) (hebl : eb_int.length = M - 1) (hecl : ec_int.length = M - 1),
      d_00 + d_start + d_end + d_int.sum = sr ∧
      3 + d_00 + d_start + eb0 = (b_cur[0]'(s5_lt0_len hblen hM3)).deg ∧
      3 + d_00 + d_end + ec0 = (c_in[0]'(s5_lt0_len hclen hM3)).deg ∧
      (∀ i (hi : i < M - 1),
        2 + d_int[i]'(hdil.symm ▸ hi) + (if i = je.val then d_end else 0) + eb_int[i]'(hebl.symm ▸ hi) =
          (b_cur[i + 1]'(s5_lt_succ_len hblen hi)).deg ∧
        2 + d_int[i]'(hdil.symm ▸ hi) + (if i = js.val then d_start else 0) + ec_int[i]'(hecl.symm ▸ hi) =
          (c_in[i + 1]'(s5_lt_succ_len hclen hi)).deg) ∧
      eb0 + eb_int.sum = c₁ ∧
      ec0 + ec_int.sum = b₁ ∧
      (0 < d_start → 0 < d_end → js ≠ je) ∧
      (0 < d_00 + d_start + d_end → ∀ i (hi : i < M - 1),
        eb_int[i]'(hebl.symm ▸ hi) = 0 ∨ ec_int[i]'(hecl.symm ▸ hi) = 0) ∧
      (0 < d_00 → ∀ i (hi : i < M - 1),
        eb_int[i]'(hebl.symm ▸ hi) ≤ d_end ∧ ec_int[i]'(hecl.symm ▸ hi) ≤ d_start) ∧
      (sr ≤ s5DcapInt b_cur c_in + s5EndCap b_cur c_in → d_00 = 0) ∧
      d_start ≤ min ((b_cur[0]'(s5_lt0_len hblen hM3)).deg - 3)
        (((b_cur.tail.zip c_in.tail).map (fun x : S5Item × S5Item => x.2.deg - x.1.deg)).foldr max 0) ∧
      d_end ≤ min ((c_in[0]'(s5_lt0_len hclen hM3)).deg - 3)
        (((b_cur.tail.zip c_in.tail).map (fun x : S5Item × S5Item => x.1.deg - x.2.deg)).foldr max 0) ∧
      d_int.sum ≤ s5DcapInt b_cur c_in ∧
      (0 < d_00 → d_int.sum = s5DcapInt b_cur c_in ∧
        d_start = min ((b_cur[0]'(s5_lt0_len hblen hM3)).deg - 3)
          (((b_cur.tail.zip c_in.tail).map (fun x : S5Item × S5Item => x.2.deg - x.1.deg)).foldr max 0) ∧
        d_end = min ((c_in[0]'(s5_lt0_len hclen hM3)).deg - 3)
          (((b_cur.tail.zip c_in.tail).map (fun x : S5Item × S5Item => x.1.deg - x.2.deg)).foldr max 0)) := by
  have hb_cons : b_cur = (b_cur[0]'(s5_lt0_len hblen hM3)) :: b_cur.tail := by
    cases b_cur with | nil => simp at hblen; omega | cons _ _ => rfl
  have hc_cons : c_in = (c_in[0]'(s5_lt0_len hclen hM3)) :: c_in.tail := by
    cases c_in with | nil => simp at hclen; omega | cons _ _ => rfl
  have hhd_b : b_cur.headD ⟨3, []⟩ = b_cur[0]'(s5_lt0_len hblen hM3) := by
    cases b_cur with | nil => simp at hblen; omega | cons _ _ => rfl
  have hhd_c : c_in.headD ⟨3, []⟩ = c_in[0]'(s5_lt0_len hclen hM3) := by
    cases c_in with | nil => simp at hclen; omega | cons _ _ => rfl
  have hcaps_len : (s5DiagCaps b_cur c_in).length = M - 1 := by simp [s5DiagCaps, hblen, hclen]
  have hcaps_get : ∀ i (hi : i < M - 1),
      (s5DiagCaps b_cur c_in)[i]'(by omega) =
        min ((b_cur[i + 1]'(s5_lt_succ_len hblen hi)).deg - 2) ((c_in[i + 1]'(s5_lt_succ_len hclen hi)).deg - 2) := fun i hi => by
    simp only [s5DiagCaps, List.getElem_map, List.getElem_zip, List.getElem_tail]
  have hcaps_sum : (s5DiagCaps b_cur c_in).sum = s5DcapInt b_cur c_in := rfl
  let L_ec := (b_cur.tail.zip c_in.tail).map (fun p => p.2.deg - p.1.deg)
  let L_eb := (b_cur.tail.zip c_in.tail).map (fun p => p.1.deg - p.2.deg)
  have hL_ec_ne : L_ec ≠ [] := by
    intro h; have := congrArg List.length h; simp [L_ec, hblen, hclen] at this; omega
  have hL_eb_ne : L_eb ≠ [] := by
    intro h; have := congrArg List.length h; simp [L_eb, hblen, hclen] at this; omega
  rcases List.mem_iff_getElem.mp ((s5e1_list_foldr_max_ge L_ec).2.resolve_left hL_ec_ne) with ⟨ks, hks_lt, hks_eq⟩
  rcases List.mem_iff_getElem.mp ((s5e1_list_foldr_max_ge L_eb).2.resolve_left hL_eb_ne) with ⟨ke, hke_lt, hke_eq⟩
  have hks_m : ks < M - 1 := by simp [L_ec, hblen, hclen] at hks_lt; omega
  have hke_m : ke < M - 1 := by simp [L_eb, hblen, hclen] at hke_lt; omega
  let Es := L_ec.foldr max 0
  let Ee := L_eb.foldr max 0
  have hks_v : (c_in[ks + 1]'(by omega)).deg - (b_cur[ks + 1]'(by omega)).deg = Es := by
    simpa [L_ec, Es, List.getElem_tail] using hks_eq
  have hke_v : (b_cur[ke + 1]'(by omega)).deg - (c_in[ke + 1]'(by omega)).deg = Ee := by
    simpa [L_eb, Ee, List.getElem_tail] using hke_eq
  have hle_Es : ∀ i (hi : i < M - 1), (c_in[i + 1]'(s5_lt_succ_len hclen hi)).deg - (b_cur[i + 1]'(s5_lt_succ_len hblen hi)).deg ≤ Es := by
    intro i hi
    have hmem : (c_in[i + 1]'(s5_lt_succ_len hclen hi)).deg - (b_cur[i + 1]'(s5_lt_succ_len hblen hi)).deg ∈ L_ec :=
      List.mem_iff_getElem.mpr ⟨i, by simp [L_ec, hblen, hclen]; omega, by simp [L_ec, List.getElem_tail]⟩
    exact (s5e1_list_foldr_max_ge L_ec).1 _ hmem
  have hle_Ee : ∀ i (hi : i < M - 1), (b_cur[i + 1]'(s5_lt_succ_len hblen hi)).deg - (c_in[i + 1]'(s5_lt_succ_len hclen hi)).deg ≤ Ee := by
    intro i hi
    have hmem : (b_cur[i + 1]'(s5_lt_succ_len hblen hi)).deg - (c_in[i + 1]'(s5_lt_succ_len hclen hi)).deg ∈ L_eb :=
      List.mem_iff_getElem.mpr ⟨i, by simp [L_eb, hblen, hclen]; omega, by simp [L_eb, List.getElem_tail]⟩
    exact (s5e1_list_foldr_max_ge L_eb).1 _ hmem
  let A := (b_cur[0]'(s5_lt0_len hblen hM3)).deg - 3
  let B := (c_in[0]'(s5_lt0_len hclen hM3)).deg - 3
  let sr_int := min sr (s5DcapInt b_cur c_in)
  rcases s5e1_list_cap_alloc (s5DiagCaps b_cur c_in) sr_int (by rw [hcaps_sum]; exact Nat.min_le_right _ _) with
    ⟨d_int, hdil, hd_le, hd_sum⟩
  let rem := sr - sr_int
  let ds_cap := min A Es
  let de_cap := min B Ee
  let d_start := min rem ds_cap
  let d_end := min (rem - d_start) de_cap
  let d_00 := rem - d_start - d_end
  have hfc' : sr ≤ s5DcapInt b_cur c_in + ds_cap + de_cap + min (A - ds_cap) (B - de_cap) := by
    dsimp only [s5FullCap] at hfc; rw [hhd_b, hhd_c] at hfc; exact hfc
  have hd00_bd : d_00 ≤ min (A - ds_cap) (B - de_cap) := by
    dsimp only [d_00, d_end, d_start, rem, sr_int] at *
    clear * - hfc'; omega
  let eb0 := A - d_00 - d_start
  let ec0 := B - d_00 - d_end
  let eb_int := List.ofFn (fun i : Fin (M - 1) =>
    (b_cur[i.val + 1]'(s5_lt_succ_len hblen i.isLt)).deg - 2 - d_int[i.val]'(by clear * - hdil hcaps_len; omega) - (if i.val = ke then d_end else 0))
  let ec_int := List.ofFn (fun i : Fin (M - 1) =>
    (c_in[i.val + 1]'(s5_lt_succ_len hclen i.isLt)).deg - 2 - d_int[i.val]'(by clear * - hdil hcaps_len; omega) - (if i.val = ks then d_start else 0))
  have hdi_full : 0 < rem → ∀ i (hi : i < M - 1),
      d_int[i]'(by clear * - hdil hcaps_len hi; omega) = min ((b_cur[i + 1]'(s5_lt_succ_len hblen hi)).deg - 2) ((c_in[i + 1]'(s5_lt_succ_len hclen hi)).deg - 2) := by
    intro hrem i hi
    have hsr_ge : s5DcapInt b_cur c_in ≤ sr := by dsimp only [rem, sr_int] at hrem; clear * - hrem; omega
    have hsum_eq : d_int.sum = (s5DiagCaps b_cur c_in).sum := by rw [hd_sum, hcaps_sum]; dsimp only [sr_int]; clear * - hsr_ge; omega
    rw [← hcaps_get i hi]
    exact s5e1_list_eq_of_le_sum d_int (s5DiagCaps b_cur c_in) (by clear * - hdil hcaps_len; omega)
      (fun j hj => hd_le j (by clear * - hdil hcaps_len hj; omega)) hsum_eq i (by clear * - hdil hcaps_len hi; omega)
  have hpt : ∀ i (hi : i < M - 1),
      2 + d_int[i]'(by clear * - hdil hcaps_len hi; omega) + (if i = ke then d_end else 0) + eb_int[i]'(by simp [eb_int]; exact hi) =
        (b_cur[i + 1]'(s5_lt_succ_len hblen hi)).deg ∧
      2 + d_int[i]'(by clear * - hdil hcaps_len hi; omega) + (if i = ks then d_start else 0) + ec_int[i]'(by simp [ec_int]; exact hi) =
        (c_in[i + 1]'(s5_lt_succ_len hclen hi)).deg := by
    intro i hi
    have hbi2 : 2 ≤ (b_cur[i + 1]'(s5_lt_succ_len hblen hi)).deg := hb2 _ (List.getElem_mem _)
    have hci2 : 2 ≤ (c_in[i + 1]'(s5_lt_succ_len hclen hi)).deg := hc2 _ (List.getElem_mem _)
    have hdi_le : d_int[i]'(by clear * - hdil hcaps_len hi; omega) ≤ min ((b_cur[i + 1]'(s5_lt_succ_len hblen hi)).deg - 2) ((c_in[i + 1]'(s5_lt_succ_len hclen hi)).deg - 2) := by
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
  have hbsum : eb0 + eb_int.sum + (2 * M + 1) + sr = (b_cur.map S5Item.deg).sum :=
    hsum_arith d_00 d_start d_end d_int.sum eb_int.sum (b_cur[0]'(s5_lt0_len hblen hM3)).deg
      (b_cur.tail.map S5Item.deg).sum (b_cur.map S5Item.deg).sum M sr hM3 hb0 htot_sr hd00_le_A
      (s5_sum_tail_deg_eq (M - 1) b_cur.tail d_int eb_int ke d_end
        (by simp [hblen]) (by clear * - hdil hcaps_len; omega) (by simp [eb_int]) hke_m
        (fun i hi => by simpa [List.getElem_tail] using (hpt i hi).1))
      (s5e1_map_deg_sum_cons b_cur (by clear * - hblen hM3; omega))
  have hcsum : ec0 + ec_int.sum + (2 * M + 1) + sr = (c_in.map S5Item.deg).sum :=
    hsum_arith d_00 d_end d_start d_int.sum ec_int.sum (c_in[0]'(s5_lt0_len hclen hM3)).deg
      (c_in.tail.map S5Item.deg).sum (c_in.map S5Item.deg).sum M sr hM3 hc0 (by clear * - htot_sr; omega) hd00_le_B
      (s5_sum_tail_deg_eq (M - 1) c_in.tail d_int ec_int ks d_start
        (by simp [hclen]) (by clear * - hdil hcaps_len; omega) (by simp [ec_int]) hks_m
        (fun i hi => by simpa [List.getElem_tail] using (hpt i hi).2))
      (s5e1_map_deg_sum_cons c_in (by clear * - hclen hM3; omega))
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
    have hbi2 : 2 ≤ (b_cur[i + 1]'(s5_lt_succ_len hblen hi)).deg := hb2 _ (List.getElem_mem _)
    have hci2 : 2 ≤ (c_in[i + 1]'(s5_lt_succ_len hclen hi)).deg := hc2 _ (List.getElem_mem _)
    simp only [eb_int, ec_int, List.getElem_ofFn]
    clear * - hdi hbi2 hci2; omega
  · intro hd00 i hi
    have hrem : 0 < rem :=
      (by clear * - ; intro r a b h; omega : ∀ r a b : ℕ, 0 < r - min r a - min (r - min r a) b → 0 < r)
        rem ds_cap de_cap hd00
    have hdi := hdi_full hrem i hi
    have hbi2 : 2 ≤ (b_cur[i + 1]'(s5_lt_succ_len hblen hi)).deg := hb2 _ (List.getElem_mem _)
    have hci2 : 2 ≤ (c_in[i + 1]'(s5_lt_succ_len hclen hi)).deg := hc2 _ (List.getElem_mem _)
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
        (b_cur[i + 1]'(s5_lt_succ_len hblen hi)).deg (c_in[i + 1]'(s5_lt_succ_len hclen hi)).deg
        (d_int[i]'(by clear * - hdil hcaps_len hi; omega)) d_end Ee (if i = ke then d_end else 0)
        hdi hbi2 hci2 hde_eq hb_le,
      (by clear * - ; intro b c di ds es x h1 h2 h3 h4 h5; omega :
        ∀ b c di ds es x : ℕ, di = min (b - 2) (c - 2) → 2 ≤ b → 2 ≤ c → ds = es → c - b ≤ es →
          c - 2 - di - x ≤ ds)
        (b_cur[i + 1]'(s5_lt_succ_len hblen hi)).deg (c_in[i + 1]'(s5_lt_succ_len hclen hi)).deg
        (d_int[i]'(by clear * - hdil hcaps_len hi; omega)) d_start Es (if i = ks then d_start else 0)
        hdi hbi2 hci2 hds_eq hc_le⟩
  · intro hend
    dsimp only [s5EndCap] at hend; rw [hhd_b, hhd_c] at hend
    exact (by clear * - ; intro s d a b h; omega :
      ∀ s d a b : ℕ, s ≤ d + (a + b) →
        (s - min s d) - min (s - min s d) a - min ((s - min s d) - min (s - min s d) a) b = 0)
      sr (s5DcapInt b_cur c_in) ds_cap de_cap hend
  · exact Nat.min_le_right rem ds_cap
  · exact Nat.min_le_right (rem - d_start) de_cap
  · rw [hd_sum]; exact Nat.min_le_right sr (s5DcapInt b_cur c_in)
  · intro hd00
    have hmin_sat : ∀ r a b : ℕ, 0 < r - min r a - min (r - min r a) b → min r a = a ∧ min (r - min r a) b = b ∧ 0 < r := by
      clear * - ; intro r a b h; omega
    rcases hmin_sat rem ds_cap de_cap hd00 with ⟨hds_c, hde_c, hrem⟩
    exact ⟨by rw [hd_sum]; dsimp only [rem, sr_int] at hrem ⊢; clear * - hrem; omega, hds_c, hde_c⟩


private lemma s5_diag_M3_hub_swap (b_cur c_in : List S5Item) {sr b₁ c₁ : ℕ}
    (hblen : b_cur.length = 3) (hclen : c_in.length = 3)
    (hb2 : ∀ it ∈ b_cur, 2 ≤ it.deg) (hb0 : 3 ≤ (b_cur[0]'(by omega)).deg)
    (hc2 : ∀ it ∈ c_in, 2 ≤ it.deg) (hc0 : 3 ≤ (c_in[0]'(by omega)).deg)
    (hsum1 : (b_cur.map S5Item.deg).sum = 7 + sr + c₁)
    (hsum2 : (b_cur.map S5Item.deg).sum + b₁ = (c_in.map S5Item.deg).sum + c₁)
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
        2 + d_int[i]'(hdil.symm ▸ hi) + (if i = je.val then d_end else 0) + eb_int[i]'(hebl.symm ▸ hi) =
          (b_cur[i + 1]'(s5_lt_succ_len hblen hi)).deg ∧
        2 + d_int[i]'(hdil.symm ▸ hi) + (if i = js.val then d_start else 0) + ec_int[i]'(hecl.symm ▸ hi) =
          (c_in[i + 1]'(s5_lt_succ_len hclen hi)).deg) ∧
      eb0 + eb_int.sum = c₁ ∧
      ec0 + ec_int.sum = b₁ ∧
      (0 < d_start → 0 < d_end → js ≠ je) ∧
      (0 < d_00 + d_start + d_end → ∀ i (hi : i < 2),
        eb_int[i]'(hebl.symm ▸ hi) = 0 ∨ ec_int[i]'(hecl.symm ▸ hi) = 0) := by
  have hfc : sr ≤ s5FullCap b_cur c_in := by
    rcases List.length_eq_three.mp hblen with ⟨b0, b1, b2, rfl⟩
    rcases List.length_eq_three.mp hclen with ⟨c0, c1, c2, rfl⟩
    have hb1_2 : 2 ≤ b1.deg := hb2 b1 (by simp); have hb2_2 : 2 ≤ b2.deg := hb2 b2 (by simp)
    have hc1_2 : 2 ≤ c1.deg := hc2 c1 (by simp); have hc2_2 : 2 ≤ c2.deg := hc2 c2 (by simp)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hsum1 hsum2
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hb0 hc0 hsort
    simp only [s5FullCap, s5DcapInt, List.headD_cons, List.tail_cons,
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
  rcases s5_diag_fullCap_alloc b_cur c_in le_rfl hblen hclen hb2 hb0 hc2 hc0 hsum1 hsum2 hfc with
    ⟨d_00, ds, de, js, je, di, ebi, eci, eb0, ec0, hdil, hebl, hecl, hdt, hb0e, hc0e, hpt, hebt, hect, hne, hxor, _, _, _, _, _, _⟩
  exact ⟨d_00, ds, de, js, je, di, ebi, eci, eb0, ec0, hdil, hebl, hecl, hdt, hb0e, hc0e, hpt, hebt, hect, hne, hxor⟩


private lemma s5_lt0 {M n : ℕ} (h1 : n = M) (h2 : 3 ≤ M) : 0 < n := by omega


private lemma s5_succ_lt {M n i : ℕ} (h1 : n = M) (hi : i < M - 1) : i + 1 < n := by omega


private def s5ItemU1 (it : S5Item) : ℕ :=
  (it.ops.filter (fun op => decide (s5OpDF op = 1))).length


private def s5ItemsU1 (L : List S5Item) : ℕ :=
  (L.map s5ItemU1).sum


private lemma s5g_lt1 {M n : ℕ} (h1 : n = M) (h2 : 3 ≤ M) : 1 < n := by omega

private lemma s5g_lt2_ge3 {M n : ℕ} (h1 : n = M) (h2 : 3 ≤ M) : 2 < n := by omega

private lemma s5g_lt_pred {M n : ℕ} (h1 : n = M) (h2 : 3 ≤ M) : M - 1 < n := by omega

private abbrev S5Item.u1 (it : S5Item) : ℕ := s5ItemU1 it


private lemma list_cap_alloc : ∀ (caps : List ℕ) (s : ℕ), s ≤ caps.sum →
    ∃ (d : List ℕ) (hd : d.length = caps.length),
      (∀ i (hi : i < caps.length), d[i]'(hd.symm ▸ hi) ≤ caps[i]'hi) ∧ d.sum = s
  | [], s, hs => ⟨[], rfl, fun _ hi => by simp at hi, by simp at hs; exact hs.symm⟩
  | a :: r, s, hs => by
    let d0 := min a s
    rcases list_cap_alloc r (s - d0) (by simp only [List.sum_cons] at hs; dsimp only [d0]; omega) with
      ⟨dr, hdr, hle, hsum⟩
    refine ⟨d0 :: dr, by simp [hdr], fun i hi => ?_, by simp only [List.sum_cons, hsum]; dsimp only [d0]; omega⟩
    cases i with
    | zero => simp only [List.getElem_cons_zero]; dsimp only [d0]; omega
    | succ k => exact hle k (Nat.lt_of_succ_lt_succ hi)


private lemma s5g_flow_c {a b c d : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b) (hc : 3 ≤ c) (hd : 2 ≤ d) :
    let A := a - 3; let B := b - 3; let C := c - 2; let D := d - 2
    let x1 := min A B; let x3 := min C D
    let x2 := min (B - x1) (C - x3); let y2 := min (A - x1) (D - x3)
    min (b - 3) (c - 3) + min (d - 2) (a - 2) ≤ x1 + x2 + y2 + x3 := by
  intro A B C D x1 x3 x2 y2
  dsimp only [x2, y2, x1, x3, A, B, C, D]
  by_cases hcd : c - 2 ≤ d - 2
  · rw [Nat.min_eq_left hcd]; omega
  · rw [Nat.min_eq_right (le_of_not_ge hcd)]; omega


private lemma s5g_sum_deg_head_tail (L : List S5Item) (hL : 0 < L.length) :
    (L.map S5Item.deg).sum = (L[0]'hL).deg + (L.tail.map S5Item.deg).sum := by
  cases L with | nil => simp at hL | cons _ _ => simp

/-! ###### Part 5g.1: Elementary Non-Nesting, Domination & `all 3` `D_gt1 = 0` Helpers -/


private lemma s5g_build_diag_alloc {M sr b₁ c₁ : ℕ} (b_sw c_sw : List S5Item)
    (hM3 : 3 ≤ M) (hbsw_l : b_sw.length = M) (hcsw_l : c_sw.length = M)
    (hb2 : ∀ it ∈ b_sw, 2 ≤ it.deg) (hb0 : 3 ≤ (b_sw[0]'(s5_lt0 hbsw_l hM3)).deg)
    (hc2 : ∀ it ∈ c_sw, 2 ≤ it.deg) (hc0 : 3 ≤ (c_sw[0]'(s5_lt0 hcsw_l hM3)).deg)
    (hsum1 : (b_sw.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hsum2 : (b_sw.map S5Item.deg).sum + b₁ = (c_sw.map S5Item.deg).sum + c₁)
    (js je : Fin (M - 1)) (s_cap e_cap z_cap : ℕ)
    (hjsne : 0 < s_cap → 0 < e_cap → js ≠ je)
    (hrem : sr ≤ (List.ofFn (fun i : Fin (M - 1) =>
      min ((b_sw[i.val + 1]'(s5_succ_lt hbsw_l i.isLt)).deg - 2)
          ((c_sw[i.val + 1]'(s5_succ_lt hcsw_l i.isLt)).deg - 2))).sum + s_cap + e_cap + z_cap)
    (hs_b0 : s_cap + z_cap ≤ (b_sw[0]'(s5_lt0 hbsw_l hM3)).deg - 3)
    (he_c0 : e_cap + z_cap ≤ (c_sw[0]'(s5_lt0 hcsw_l hM3)).deg - 3)
    (hs_c : s_cap ≤ (c_sw[js.val + 1]'(s5_succ_lt hcsw_l js.isLt)).deg - 2 -
      min ((b_sw[js.val + 1]'(s5_succ_lt hbsw_l js.isLt)).deg - 2)
          ((c_sw[js.val + 1]'(s5_succ_lt hcsw_l js.isLt)).deg - 2))
    (he_b : e_cap ≤ (b_sw[je.val + 1]'(s5_succ_lt hbsw_l je.isLt)).deg - 2 -
      min ((b_sw[je.val + 1]'(s5_succ_lt hbsw_l je.isLt)).deg - 2)
          ((c_sw[je.val + 1]'(s5_succ_lt hcsw_l je.isLt)).deg - 2)) :
    ∃ (d_00 d_start d_end : ℕ) (d_int eb_int ec_int : List ℕ) (eb0 ec0 : ℕ)
      (hdil : d_int.length = M - 1) (hebl : eb_int.length = M - 1) (hecl : ec_int.length = M - 1),
      d_00 + d_start + d_end + d_int.sum = sr ∧
      3 + d_00 + d_start + eb0 = (b_sw[0]'(s5_lt0 hbsw_l hM3)).deg ∧
      3 + d_00 + d_end + ec0 = (c_sw[0]'(s5_lt0 hcsw_l hM3)).deg ∧
      (∀ i (hi : i < M - 1),
        2 + d_int[i]'(hdil.symm ▸ hi) + (if i = je.val then d_end else 0) + eb_int[i]'(hebl.symm ▸ hi) =
          (b_sw[i + 1]'(s5_succ_lt hbsw_l hi)).deg ∧
        2 + d_int[i]'(hdil.symm ▸ hi) + (if i = js.val then d_start else 0) + ec_int[i]'(hecl.symm ▸ hi) =
          (c_sw[i + 1]'(s5_succ_lt hcsw_l hi)).deg) ∧
      eb0 + eb_int.sum = c₁ ∧ ec0 + ec_int.sum = b₁ ∧
      (0 < d_start → 0 < d_end → js ≠ je) ∧
      (0 < d_00 + d_start + d_end → ∀ i (hi : i < M - 1),
        eb_int[i]'(hebl.symm ▸ hi) = 0 ∨ ec_int[i]'(hecl.symm ▸ hi) = 0) := by
  let caps := List.ofFn (fun i : Fin (M - 1) =>
    min ((b_sw[i.val + 1]'(s5_succ_lt hbsw_l i.isLt)).deg - 2)
        ((c_sw[i.val + 1]'(s5_succ_lt hcsw_l i.isLt)).deg - 2))
  have hcapsl : caps.length = M - 1 := by simp only [caps, List.length_ofFn]
  let sr_int := min sr caps.sum
  rcases list_cap_alloc caps sr_int (Nat.min_le_right _ _) with ⟨d_int, hdil, hd_le, hd_sum⟩
  have hdil' : d_int.length = M - 1 := hdil.trans hcapsl
  let rem := sr - sr_int
  have hrem_le : rem ≤ s_cap + e_cap + z_cap := by dsimp only [rem, sr_int, caps]; clear * - hrem; omega
  let d_start := min rem s_cap
  let d_end := min (rem - d_start) e_cap
  let d_00 := rem - d_start - d_end
  let eb0 := (b_sw[0]'(s5_lt0 hbsw_l hM3)).deg - 3 - d_00 - d_start
  let ec0 := (c_sw[0]'(s5_lt0 hcsw_l hM3)).deg - 3 - d_00 - d_end
  let eb_int := List.ofFn (fun i : Fin (M - 1) =>
    (b_sw[i.val + 1]'(s5_succ_lt hbsw_l i.isLt)).deg - 2 - d_int[i.val]'(hdil'.symm ▸ i.isLt) - (if i.val = je.val then d_end else 0))
  let ec_int := List.ofFn (fun i : Fin (M - 1) =>
    (c_sw[i.val + 1]'(s5_succ_lt hcsw_l i.isLt)).deg - 2 - d_int[i.val]'(hdil'.symm ▸ i.isLt) - (if i.val = js.val then d_start else 0))
  have hebl' : eb_int.length = M - 1 := by simp only [eb_int, List.length_ofFn]
  have hecl' : ec_int.length = M - 1 := by simp only [ec_int, List.length_ofFn]
  have h0b : 3 + d_00 + d_start + eb0 = (b_sw[0]'(s5_lt0 hbsw_l hM3)).deg := by
    dsimp only [eb0, d_00, d_end, d_start]; clear * - hrem_le hs_b0 hb0; omega
  have h0c : 3 + d_00 + d_end + ec0 = (c_sw[0]'(s5_lt0 hcsw_l hM3)).deg := by
    dsimp only [ec0, d_00, d_end, d_start]; clear * - hrem_le he_c0 hc0; omega
  have hpt : ∀ i (hi : i < M - 1),
      2 + d_int[i]'(hdil'.symm ▸ hi) + (if i = je.val then d_end else 0) + eb_int[i]'(hebl'.symm ▸ hi) =
        (b_sw[i + 1]'(s5_succ_lt hbsw_l hi)).deg ∧
      2 + d_int[i]'(hdil'.symm ▸ hi) + (if i = js.val then d_start else 0) + ec_int[i]'(hecl'.symm ▸ hi) =
        (c_sw[i + 1]'(s5_succ_lt hcsw_l hi)).deg := fun i hi => by
    have hdi := hd_le i (hcapsl.symm ▸ hi)
    simp only [caps, List.getElem_ofFn] at hdi
    have hb_i := hb2 _ (List.getElem_mem (l := b_sw) (n := i + 1) (s5_succ_lt hbsw_l hi))
    have hc_i := hc2 _ (List.getElem_mem (l := c_sw) (n := i + 1) (s5_succ_lt hcsw_l hi))
    simp only [eb_int, ec_int, List.getElem_ofFn]; constructor
    · by_cases hje : i = je.val
      · subst hje; simp only [↓reduceIte]; dsimp only [d_end]; clear * - hdi he_b hb_i; omega
      · simp only [hje, ↓reduceIte]; clear * - hdi hb_i; omega
    · by_cases hjs : i = js.val
      · subst hjs; simp only [↓reduceIte]; dsimp only [d_start]; clear * - hdi hs_c hc_i; omega
      · simp only [hjs, ↓reduceIte]; clear * - hdi hc_i; omega
  have hebt : eb0 + eb_int.sum = c₁ := by
    have ht := s5_sum_tail_deg_eq (M - 1) b_sw.tail d_int eb_int je.val d_end
      (by simp [hbsw_l]) hdil' hebl' je.isLt (fun i hi => by simpa [List.getElem_tail] using (hpt i hi).1)
    have hsp := s5g_sum_deg_head_tail b_sw (s5_lt0 hbsw_l hM3)
    clear * - ht hsp h0b hd_sum hsum1 hM3; dsimp only [d_00, d_end, d_start, rem, sr_int] at *; omega
  have hect : ec0 + ec_int.sum = b₁ := by
    have ht := s5_sum_tail_deg_eq (M - 1) c_sw.tail d_int ec_int js.val d_start
      (by simp [hcsw_l]) hdil' hecl' js.isLt (fun i hi => by simpa [List.getElem_tail] using (hpt i hi).2)
    have hsp := s5g_sum_deg_head_tail c_sw (s5_lt0 hcsw_l hM3)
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


private lemma s5_hub_swap_c_xor {M sr b₁ c₁ : ℕ} (b_cur c_in : List S5Item)
    (hM3 : 3 ≤ M) (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hb2 : ∀ it ∈ b_cur, 2 ≤ it.deg) (hb0 : 3 ≤ (b_cur[0]'(s5_lt0 hblen hM3)).deg)
    (hc2 : ∀ it ∈ c_in, 2 ≤ it.deg) (hc0 : 3 ≤ (c_in[0]'(s5_lt0 hclen hM3)).deg)
    (hsum1 : (b_cur.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hsum2 : (b_cur.map S5Item.deg).sum + b₁ = (c_in.map S5Item.deg).sum + c₁)
    (hsr : (sr ≤ s5DcapAll b_cur c_in ∨ M = 3) ∧
      (M = 3 → sr ≤ b₁ ∧ sr ≤ c₁ ∧
        (b_cur[1]'(s5g_lt1 hblen hM3)).deg ≤ (b_cur[0]'(s5_lt0 hblen hM3)).deg ∧
        (b_cur[2]'(s5g_lt2_ge3 hblen hM3)).deg ≤ (b_cur[0]'(s5_lt0 hblen hM3)).deg))
    (u : Fin (M - 1)) (hcu3 : 3 ≤ (c_in[u.val + 1]'(s5_succ_lt hclen u.isLt)).deg) :
    let c_sw := c_in.swap 0 (u.val + 1)
    ∃ (d_00 d_start d_end : ℕ) (js je : Fin (M - 1))
      (d_int eb_int ec_int : List ℕ) (eb0 ec0 : ℕ)
      (hdil : d_int.length = M - 1) (hebl : eb_int.length = M - 1) (hecl : ec_int.length = M - 1),
      c_sw.length = M ∧ (c_sw : Multiset S5Item) = (c_in : Multiset S5Item) ∧
      c_sw[0]'(by simp [c_sw, hclen]; omega) = c_in[u.val + 1]'(s5_succ_lt hclen u.isLt) ∧
      c_sw[u.val + 1]'(by simp [c_sw, hclen]; omega) = c_in[0]'(s5_lt0 hclen hM3) ∧
      (∀ i (hi : i < M), i ≠ 0 → i ≠ u.val + 1 → c_sw[i]'(by simp [c_sw, hclen]; omega) = c_in[i]'(hclen.symm ▸ hi)) ∧
      d_00 + d_start + d_end + d_int.sum = sr ∧
      3 + d_00 + d_start + eb0 = (b_cur[0]'(s5_lt0 hblen hM3)).deg ∧
      3 + d_00 + d_end + ec0 = (c_sw[0]'(by simp [c_sw, hclen]; omega)).deg ∧
      (∀ i (hi : i < M - 1),
        2 + d_int[i]'(hdil.symm ▸ hi) + (if i = je.val then d_end else 0) + eb_int[i]'(hebl.symm ▸ hi) =
          (b_cur[i + 1]'(s5_succ_lt hblen hi)).deg ∧
        2 + d_int[i]'(hdil.symm ▸ hi) + (if i = js.val then d_start else 0) + ec_int[i]'(hecl.symm ▸ hi) =
          (c_sw[i + 1]'(by simp [c_sw, hclen]; omega)).deg) ∧
      eb0 + eb_int.sum = c₁ ∧ ec0 + ec_int.sum = b₁ ∧
      (0 < d_start → 0 < d_end → js ≠ je) ∧
      (0 < d_00 + d_start + d_end → ∀ i (hi : i < M - 1),
        eb_int[i]'(hebl.symm ▸ hi) = 0 ∨ ec_int[i]'(hecl.symm ▸ hi) = 0) := by
  intro c_sw
  have hcsw_l : c_sw.length = M := by simp [c_sw, hclen]
  have hcsw_ms : (c_sw : Multiset S5Item) = (c_in : Multiset S5Item) :=
    Multiset.coe_eq_coe.mpr (List.swap_perm _ _ _)
  have hcsw_0 : c_sw[0]'(by clear * - hM3 hcsw_l; omega) = c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt) := by
    dsimp only [c_sw]; rw [List.getElem_swap_left]; rw [dif_pos (by clear * - u hclen; omega)]
  have hcsw_u : c_sw[u.val + 1]'(by clear * - u hcsw_l; omega) = c_in[0]'(s5_lt0_len hclen hM3) := by
    dsimp only [c_sw]; rw [List.getElem_swap_right]; rw [dif_pos (by clear * - hM3 hclen; omega)]
  have hcsw_o : ∀ i (hi : i < M), i ≠ 0 → i ≠ u.val + 1 →
      c_sw[i]'(by clear * - hi hcsw_l; omega) = c_in[i]'(by clear * - hi hclen; omega) := fun i hi h0 hu =>
    List.getElem_swap_of_ne h0 hu _
  have hcsw_sum : (c_sw.map S5Item.deg).sum = (c_in.map S5Item.deg).sum := by
    simpa using congrArg (fun m : Multiset S5Item => (m.map S5Item.deg).sum) hcsw_ms
  by_cases hM3_eq : M = 3
  · subst hM3_eq
    rcases hsr.2 rfl with ⟨hsrb, hsrc, hb10, hb20⟩
    rcases s5_diag_M3_hub_swap b_cur c_sw hblen hcsw_l hb2 hb0
        (fun it hit => hc2 it (Multiset.mem_coe.mp (hcsw_ms ▸ Multiset.mem_coe.mpr hit)))
        (by rw [hcsw_0]; exact hcu3) hsum1 (by rw [hcsw_sum]; exact hsum2) hsrb hsrc (Or.inr ⟨hb10, hb20⟩) with
      ⟨d00, ds, de, js, je, di, ebi, eci, eb0, ec0, hdil, hebl, hecl, hdt, hb0e, hc0e, hpt, hebt, hect, hne, hxor⟩
    exact ⟨d00, ds, de, js, je, di, ebi, eci, eb0, ec0, hdil, hebl, hecl,
      hcsw_l, hcsw_ms, hcsw_0, hcsw_u, hcsw_o, hdt, hb0e, hc0e, hpt, hebt, hect, hne, hxor⟩
  · have hall : sr ≤ s5DcapAll b_cur c_in := hsr.1.resolve_right hM3_eq
    let A := (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).deg - 3
    let B := (b_cur[0]'(s5_lt0_len hblen hM3)).deg - 3
    let C := (c_in[0]'(s5_lt0_len hclen hM3)).deg - 2
    let D := (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).deg - 2
    let x1 := min A B; let x3 := min C D; let x2 := min (B - x1) (C - x3); let y2 := min (A - x1) (D - x3)
    have hflow : min ((b_cur[0]'(s5_lt0_len hblen hM3)).deg - 3)
        ((c_in[0]'(s5_lt0_len hclen hM3)).deg - 3) +
        min ((b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).deg - 2)
        ((c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).deg - 2) ≤ x1 + x2 + y2 + x3 :=
      s5g_flow_c hcu3 hb0 hc0 (hb2 _ (List.getElem_mem _))
    let caps := List.ofFn (fun i : Fin (M - 1) =>
      min ((b_cur[i.val + 1]'(s5_lt_succ_len hblen i.isLt)).deg - 2)
          ((c_sw[i.val + 1]'(by clear * - i hcsw_l; omega)).deg - 2))
    have hcaps_sum : sr ≤ caps.sum + x2 + y2 + x1 := by
      have hold : s5DcapAll b_cur c_in =
          min ((b_cur[0]'(s5_lt0_len hblen hM3)).deg - 3)
              ((c_in[0]'(s5_lt0_len hclen hM3)).deg - 3) +
          (List.ofFn (fun i : Fin (M - 1) =>
            min ((b_cur[i.val + 1]'(s5_lt_succ_len hblen i.isLt)).deg - 2)
                ((c_in[i.val + 1]'(s5_lt_succ_len hclen i.isLt)).deg - 2))).sum := by
        have hhd_b : b_cur.headD ⟨3, []⟩ = b_cur[0]'(s5_lt0_len hblen hM3) := by
          cases b_cur with | nil => simp at hblen; omega | cons _ _ => rfl
        have hhd_c : c_in.headD ⟨3, []⟩ = c_in[0]'(s5_lt0_len hclen hM3) := by
          cases c_in with | nil => simp at hclen; omega | cons _ _ => rfl
        simp only [s5DcapAll, hhd_b, hhd_c, s5DcapInt]
        congr 2; apply List.ext_getElem (by simp [hblen, hclen])
        intro i hi _; simp [List.getElem_tail]
      have hdiff : caps.sum + min ((b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).deg - 2)
          ((c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).deg - 2) =
          (List.ofFn (fun i : Fin (M - 1) =>
            min ((b_cur[i.val + 1]'(s5_lt_succ_len hblen i.isLt)).deg - 2)
                ((c_in[i.val + 1]'(s5_lt_succ_len hclen i.isLt)).deg - 2))).sum + x3 := by
        dsimp only [caps]; rw [List.sum_ofFn, List.sum_ofFn]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u), ← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
        have hcongr : ∑ i ∈ Finset.univ.erase u,
            min ((b_cur[i.val + 1]'(s5_lt_succ_len hblen i.isLt)).deg - 2)
                ((c_sw[i.val + 1]'(by clear * - i hcsw_l; omega)).deg - 2) =
            ∑ i ∈ Finset.univ.erase u,
            min ((b_cur[i.val + 1]'(s5_lt_succ_len hblen i.isLt)).deg - 2)
                ((c_in[i.val + 1]'(s5_lt_succ_len hclen i.isLt)).deg - 2) :=
          Finset.sum_congr rfl (fun i hi => by
            have hne : i.val ≠ u.val := fun h => Finset.ne_of_mem_erase hi (Fin.ext h)
            rw [hcsw_o (i.val + 1) (by clear * - i; omega) (by omega) (by clear * - hne; omega)])
        rw [hcongr, hcsw_u]; dsimp only [x3, C, D]; omega
      rw [hold] at hall; clear * - hall hflow hdiff; omega
    rcases s5g_build_diag_alloc b_cur c_sw hM3 hblen hcsw_l hb2 hb0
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


private def s5ItemO (it : S5Item) : ℕ :=
  ((it.ops.filter (fun op => decide (2 ≤ s5OpDF op))).map s5OpDF).sum


private lemma s5Item_dF_eq_u1_add_O (it : S5Item) (h1 : ∀ op ∈ it.ops, 1 ≤ s5OpDF op) :
    it.dF = it.u1 + s5ItemO it := by
  rcases it with ⟨deg, ops⟩
  dsimp only [S5Item.dF, S5Item.u1, s5ItemU1, s5ItemO] at h1 ⊢
  induction ops with
  | nil => simp [s5OpsDF]
  | cons a r ih =>
    have ha := h1 a (by simp)
    have ihr := ih (fun q hq => h1 q (by simp [hq]))
    simp only [s5OpsDF, List.filter_cons]
    by_cases h2 : 2 ≤ s5OpDF a
    · simp [h2, show ¬ s5OpDF a = 1 by clear * - h2; omega]; clear * - ihr; omega
    · have heq1 : s5OpDF a = 1 := by clear * - ha h2; omega
      simp [heq1]; clear * - ihr; omega


private lemma s5Item_u1_only_O0 (it : S5Item) (h1 : ∀ op ∈ it.ops, s5OpDF op = 1) :
    s5ItemO it = 0 ∧ it.u1 = it.dF := by
  have hO : s5ItemO it = 0 := by
    dsimp only [s5ItemO]
    have hflt : it.ops.filter (fun op => decide (2 ≤ s5OpDF op)) = [] :=
      List.filter_eq_nil_iff.mpr (fun q hq => by simp [h1 q hq])
    simp [hflt]
  have hsp := s5Item_dF_eq_u1_add_O it (fun q hq => by rw [h1 q hq])
  exact ⟨hO, by clear * - hO hsp; omega⟩


private lemma s5_F3A_dmge3_close_alloc_bge3_shift {M p q t sr b₁ c₁ Dm d_00 d_start d_end eb0 ec0 : ℕ}
    (hM3 : 3 ≤ M) (_hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hMt1 : M + 1 ≤ t) (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁) (hDm3 : 3 ≤ Dm)
    (b_cur c_in : List S5Item) (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (_hCap_df : 3 * Dm - 2 ≤ b₁ + c₁ + s5ItemsDF b_cur + s5ItemsDF c_in)
    (hDm_ex : Dm ≤ s5ItemsDF c_in)
    (hub_b : 3 + sr + s5ItemsDF b_cur ≤ M + b₁)
    (d_int eb_int ec_int : List ℕ) (hdil : d_int.length = M - 1) (hebl : eb_int.length = M - 1) (hecl : ec_int.length = M - 1)
    (hd_tot : d_00 + d_start + d_end + d_int.sum = sr)
    (hds_z : d_start = 0) (hde_z : d_end = 0) (js je : Fin (M - 1))
    (hpt0 : ∀ i (hi : i < M - 1),
      2 + d_int[i]'(hdil.symm ▸ hi) + eb_int[i]'(hebl.symm ▸ hi) = (b_cur[i + 1]'(s5_succ_lt hblen hi)).deg ∧
      2 + d_int[i]'(hdil.symm ▸ hi) + ec_int[i]'(hecl.symm ▸ hi) = (c_in[i + 1]'(s5_succ_lt hclen hi)).deg)
    (heb_tot : eb0 + eb_int.sum = c₁) (hec_tot : ec0 + ec_int.sum = b₁)
    (hsum_f : p + q + t = (2 * M + 1) + s5ItemsDF b_cur + s5ItemsDF c_in + b₁ + c₁)
    (hcost_leB : ∀ u : Fin (M - 1),
      1 + ((b_cur[u.val + 1]'(s5_succ_lt hblen u.isLt)).dF + (c_in[u.val + 1]'(s5_succ_lt hclen u.isLt)).dF) +
        (eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)) ≤ (t - M) + q - 1)
    (u0 : Fin (M - 1))
    (hu0_uniq : ∀ v : Fin (M - 1), v ≠ u0 →
      eb_int[v.val]'(hebl.symm ▸ v.isLt) + ec_int[v.val]'(hecl.symm ▸ v.isLt) = 0)
    (heb_u0 : eb_int[u0.val]'(hebl.symm ▸ u0.isLt) = c₁)
    (hec_u0 : ec_int[u0.val]'(hecl.symm ▸ u0.isLt) = b₁)
    (hb_ge3 : ∀ it ∈ b_cur, 3 ≤ it.deg) (hE3 : 3 ≤ b₁ + c₁)
    (hCu3_dom : ∀ u : Fin (M - 1), 3 ≤ (c_in[u.val + 1]'(s5_succ_lt hclen u.isLt)).deg →
      (c_in[u.val + 1]'(s5_succ_lt hclen u.isLt)).dF ≤ (c_in[0]'(s5_lt0 hclen hM3)).dF) :
    ∃ (di' ebi' eci' : List ℕ) (hdil' : di'.length = M - 1) (hebl' : ebi'.length = M - 1) (hecl' : eci'.length = M - 1),
      d_00 + d_start + d_end + di'.sum = sr ∧
      (∀ i (hi : i < M - 1),
        2 + di'[i]'(hdil'.symm ▸ hi) + (if i = je.val then d_end else 0) + ebi'[i]'(hebl'.symm ▸ hi) =
          (b_cur[i + 1]'(s5_lt_succ_len hblen hi)).deg ∧
        2 + di'[i]'(hdil'.symm ▸ hi) + (if i = js.val then d_start else 0) + eci'[i]'(hecl'.symm ▸ hi) =
          (c_in[i + 1]'(s5_lt_succ_len hclen hi)).deg) ∧
      eb0 + ebi'.sum = c₁ ∧ ec0 + eci'.sum = b₁ ∧
      (∀ w : Fin (M - 1), 1 + ((b_cur[w.val + 1]'(s5_lt_succ_len hblen w.isLt)).dF + (c_in[w.val + 1]'(s5_lt_succ_len hclen w.isLt)).dF) +
        (ebi'[w.val]'(hebl'.symm ▸ w.isLt) + eci'[w.val]'(hecl'.symm ▸ w.isLt)) ≤ (t - M) + q - 1) ∧
      ∃ u1 u2 : Fin (M - 1), u1 ≠ u2 ∧
        1 ≤ ebi'[u1.val]'(hebl'.symm ▸ u1.isLt) + eci'[u1.val]'(hecl'.symm ▸ u1.isLt) ∧
        1 ≤ ebi'[u2.val]'(hebl'.symm ▸ u2.isLt) + eci'[u2.val]'(hecl'.symm ▸ u2.isLt) := by
  have hsum_set : ∀ (L : List ℕ) (idx : ℕ) (hidx : idx < L.length) (val : ℕ),
      (L.set idx val).sum + L[idx]'hidx = L.sum + val := by
    intro L; induction L with
    | nil => intro _ h; simp at h
    | cons a r ih =>
      intro idx hidx val; cases idx with
      | zero => simp; clear * - ; omega
      | succ k => have h := ih k (by simp at hidx; clear * - hidx; omega) val; simp only [List.set_cons_succ, List.sum_cons, List.getElem_cons_succ]; clear * - h; omega
  have hsum0_v : ∀ (L : List S5Item) (hL : L.length = M) (v : Fin (M - 1)),
      (L[0]'(s5_lt0_len hL hM3)).dF + (L[v.val + 1]'(s5_lt_succ_len hL v.isLt)).dF ≤ s5ItemsDF L := fun L hL v => by
    cases L with
    | nil => simp at hL; omega
    | cons a tl =>
      simp only [s5ItemsDF, List.map_cons, List.sum_cons, List.getElem_cons_zero, List.getElem_cons_succ]
      have := List.le_sum_of_mem (List.mem_map_of_mem (f := S5Item.dF) (List.getElem_mem (l := tl) (n := v.val) (by simp at hL; clear * - hL v; omega))); omega
  have hdi_pos : ∀ v : Fin (M - 1), v ≠ u0 → 1 ≤ d_int[v.val]'(hdil.symm ▸ v.isLt) := fun v hv => by
    have h := hpt0 v.val v.isLt; have hz := hu0_uniq v hv
    have h3 := hb_ge3 _ (List.getElem_mem (n := v.val + 1) (by clear * - v hblen; omega))
    clear * - h hz h3; omega
  let v : Fin (M - 1) := if u0.val = 0 then ⟨1, by clear * - hM3; omega⟩ else ⟨0, by clear * - hM3; omega⟩
  have hv_ne : v ≠ u0 := fun h => by
    have := congrArg Fin.val h; dsimp only [v] at this
    split_ifs at this with h0 <;> (dsimp only at this; clear * - this h0; omega)
  have hne_val : v.val ≠ u0.val := fun h => hv_ne (Fin.ext h)
  have hv_di1 : 1 ≤ d_int[v.val]'(hdil.symm ▸ v.isLt) := hdi_pos v hv_ne
  set di' := (d_int.set u0.val (d_int[u0.val]'(hdil.symm ▸ u0.isLt) + 1)).set v.val (d_int[v.val]'(hdil.symm ▸ v.isLt) - 1)
  set ebi' := (eb_int.set u0.val (c₁ - 1)).set v.val 1
  set eci' := (ec_int.set u0.val (b₁ - 1)).set v.val 1
  have hdi'_l : di'.length = M - 1 := by simp [di', hdil]
  have hebi'_l : ebi'.length = M - 1 := by simp [ebi', hebl]
  have heci'_l : eci'.length = M - 1 := by simp [eci', hecl]
  have hdi'_s : di'.sum = d_int.sum := by
    have h1 := hsum_set d_int u0.val (by clear * - u0 hdil; omega) (d_int[u0.val]'(hdil.symm ▸ u0.isLt) + 1)
    have h2 := hsum_set (d_int.set u0.val (d_int[u0.val]'(hdil.symm ▸ u0.isLt) + 1)) v.val (by simp [hdil])
      (d_int[v.val]'(hdil.symm ▸ v.isLt) - 1)
    have hg : (d_int.set u0.val (d_int[u0.val]'(hdil.symm ▸ u0.isLt) + 1))[v.val]'(by simp [hdil]) =
        d_int[v.val]'(hdil.symm ▸ v.isLt) := by rw [List.getElem_set_ne (Ne.symm hne_val)]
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
        have hcv_3 : 3 ≤ (c_in[v.val + 1]'(s5_lt_succ_len hclen v.isLt)).deg := by
          have h := hpt0 v.val v.isLt; clear * - h hv_di1; omega
        have hC_le := hCu3_dom v hcv_3
        have hsr_ge : M - 2 ≤ sr := by
          have hdis : M - 2 ≤ d_int.sum := by
            have hof : d_int = List.ofFn (fun k : Fin (M - 1) => d_int[k.val]'(hdil.symm ▸ k.isLt)) := by
              apply List.ext_getElem (by simp [hdil]); intro i hi _; simp
            rw [congrArg List.sum hof, List.sum_ofFn, ← Finset.add_sum_erase _ _ (Finset.mem_univ u0)]
            have hle : M - 2 ≤ ∑ k ∈ Finset.univ.erase u0, d_int[k.val]'(hdil.symm ▸ k.isLt) := by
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


private lemma s5_list_deg_count_take {L : List S5Item} {D : ℕ}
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


private lemma s5Lex_to_deg_pw {L : List S5Item} (h : List.Pairwise s5LexItems L) :
    List.Pairwise (fun a b => a.deg ≥ b.deg) L :=
  h.imp (fun hab => by dsimp only [s5LexItems] at hab; omega)


private lemma s5g2_headD_eq_getElem0 {M : ℕ} (L : List S5Item) (hM : 1 ≤ M) (hL : L.length = M) :
    L.headD ⟨3, []⟩ = L[0]'(by omega) := by
  rcases List.exists_cons_of_ne_nil (l := L) (by intro h; subst h; simp at hL; omega) with ⟨a, tl, rfl⟩
  rfl


private def s5DiagPref : List ℕ → ℕ → List ℕ
  | [], _ => []
  | c :: cs, r => min c r :: s5DiagPref cs (r - min c r)


private lemma s5DiagPref_len : ∀ (cs : List ℕ) (r : ℕ), (s5DiagPref cs r).length = cs.length := by
  intro cs; induction cs with
  | nil => intro _; rfl
  | cons _ cs ih => intro r; simp only [s5DiagPref, List.length_cons, ih]


private lemma s5DiagPref_props : ∀ (cs : List ℕ) (r : ℕ),
    (s5DiagPref cs r).sum = min cs.sum r ∧
    (∀ i (hi : i < cs.length), (s5DiagPref cs r)[i]'(by rw [s5DiagPref_len]; exact hi) ≤ cs[i]'hi) ∧
    (cs.sum ≤ r → s5DiagPref cs r = cs) := by
  intro cs; induction cs with
  | nil => intro r; exact ⟨by simp [s5DiagPref], fun i hi => by simp at hi, fun _ => rfl⟩
  | cons c cs ih =>
    intro r
    rcases ih (r - min c r) with ⟨hsum, hle, hfull⟩
    refine ⟨by simp only [s5DiagPref, List.sum_cons, hsum]; clear * -; omega, ?_, ?_⟩
    · intro i hi; cases i with
      | zero => simp only [s5DiagPref, List.getElem_cons_zero]; clear * -; omega
      | succ j => simp only [s5DiagPref, List.getElem_cons_succ]; exact hle j (by simp at hi; exact hi)
    · intro hle_r
      simp only [List.sum_cons] at hle_r
      have hmin : min c r = c := by clear * - hle_r; omega
      have hrec : s5DiagPref cs (r - c) = cs := by rw [← hmin]; exact hfull (by clear * - hle_r hmin; omega)
      simp only [s5DiagPref, hmin, hrec]


private lemma s5_b4_c5_xb3_dcap_id {M : ℕ} (bf cf : List S5Item)
    (hM3 : 3 ≤ M) (hbfl : bf.length = M) (hcfl : cf.length = M)
    (hbpw : List.Pairwise (fun a b : S5Item => b.deg ≤ a.deg) bf)
    (hcpw : List.Pairwise (fun a b : S5Item => b.deg ≤ a.deg) cf)
    (hb_rng : ∀ it ∈ bf, 3 ≤ it.deg ∧ it.deg ≤ 4) (hc_rng : ∀ it ∈ cf, 2 ≤ it.deg ∧ it.deg ≤ 5)
    (hb0 : (bf[0]'(s5_lt0_len hbfl hM3)).deg = 4)
    (hc0 : 4 ≤ (cf[0]'(s5_lt0_len hcfl hM3)).deg) :
    let a4 := (bf.filter (fun z => decide (z.deg = 4))).length
    let k5 := (cf.filter (fun z => decide (z.deg = 5))).length
    let k4 := (cf.filter (fun z => decide (z.deg = 4))).length
    let k3 := (cf.filter (fun z => decide (z.deg = 3))).length
    let k2 := (cf.filter (fun z => decide (z.deg = 2))).length
    (bf.map S5Item.deg).sum = 3 * M + a4 ∧
    (cf.map S5Item.deg).sum = 2 * M + 3 * k5 + 2 * k4 + k3 ∧
    k5 + k4 + k3 + k2 = M ∧
    s5DcapAll bf cf = min a4 (k5 + k4) + (k5 + k4 + k3) - 1 ∧
    s5DcapInt bf cf = min a4 (k5 + k4) + (k5 + k4 + k3) - 2 ∧
    s5DcapAll bf cf = s5DcapInt bf cf + 1 := by
  intro a4 k5 k4 k3 k2
  have hsb : (bf.map S5Item.deg).sum = 3 * M + a4 := by
    have h1 : ∀ L : List S5Item, (∀ it ∈ L, 3 ≤ it.deg ∧ it.deg ≤ 4) →
        (L.map S5Item.deg).sum = 3 * L.length + (L.filter (fun z => decide (z.deg = 4))).length := by
      intro L; induction L with
      | nil => intro _; simp
      | cons a tl ihL =>
        intro hr; have ha := hr a (by simp); have ihr := ihL (fun x hx => hr x (List.mem_cons_of_mem a hx))
        simp only [List.map_cons, List.sum_cons, List.length_cons, List.filter_cons, decide_eq_true_eq]
        by_cases h4 : a.deg = 4 <;> (simp [h4]; clear * - ihr ha h4; omega)
    rw [← hbfl]; exact h1 bf hb_rng
  have hsc_part : (cf.map S5Item.deg).sum = 2 * M + 3 * k5 + 2 * k4 + k3 ∧ k5 + k4 + k3 + k2 = M := by
    have h1 : ∀ L : List S5Item, (∀ it ∈ L, 2 ≤ it.deg ∧ it.deg ≤ 5) →
        (L.map S5Item.deg).sum = 2 * L.length + 3 * (L.filter (fun z => decide (z.deg = 5))).length +
          2 * (L.filter (fun z => decide (z.deg = 4))).length + (L.filter (fun z => decide (z.deg = 3))).length ∧
        (L.filter (fun z => decide (z.deg = 5))).length + (L.filter (fun z => decide (z.deg = 4))).length +
          (L.filter (fun z => decide (z.deg = 3))).length + (L.filter (fun z => decide (z.deg = 2))).length = L.length := by
      intro L; induction L with
      | nil => intro _; simp
      | cons a tl ihL =>
        intro hr; have ha := hr a (by simp); have ihr := ihL (fun x hx => hr x (List.mem_cons_of_mem a hx))
        simp only [List.map_cons, List.sum_cons, List.length_cons, List.filter_cons, decide_eq_true_eq]
        by_cases h5 : a.deg = 5; · simp [h5]; clear * - ihr; omega
        · by_cases h4 : a.deg = 4; · simp [h4]; clear * - ihr; omega
          · by_cases h3 : a.deg = 3; · simp [h3]; clear * - ihr; omega
            · have h2 : a.deg = 2 := by clear * - ha h5 h4 h3; omega
              simp [h2]; clear * - ihr; omega
    have hr := h1 cf hc_rng; rw [hcfl] at hr; exact hr
  have hzip : ((bf.zip cf).map (fun x : S5Item × S5Item => min (x.1.deg - 2) (x.2.deg - 2))).sum =
      min a4 (k5 + k4) + (k5 + k4 + k3) := by
    have ha4_take : ∀ i (hi : i < M), (bf[i]'(by clear * - hi hbfl; omega)).deg = 4 ↔ i < a4 := fun i hi => by
      have ht := s5_list_deg_count_take hbpw (fun x hx => (hb_rng x hx).2)
      constructor
      · intro h4
        by_contra hge
        have hlt : a4 ≤ i := by clear * - hge; omega
        have hsub : Finset.range (i + 1) ⊆ (Finset.univ.filter (fun k : Fin M => (bf[k.val]'(by clear * - k hbfl; omega)).deg = 4)).map ⟨Fin.val, Fin.val_injective⟩ := by
          intro x hx; simp only [Finset.mem_range] at hx
          simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
          refine ⟨⟨x, by clear * - hx hi; omega⟩, ?_, rfl⟩
          dsimp only
          have hge4 : 4 ≤ (bf[x]'(by clear * - hx hi hbfl; omega)).deg := by
            by_cases he : x = i; subst he; omega
            have := list_pairwise_ge_getElem hbpw (i := x) (j := i) (by clear * - hx he; omega) (by clear * - hi hbfl; omega)
            clear * - this h4; omega
          have hle4 := (hb_rng _ (List.getElem_mem (l := bf) (n := x) (by clear * - hx hi hbfl; omega))).2
          clear * - hge4 hle4; omega
        have hcard := Finset.card_le_card hsub; simp only [Finset.card_range, Finset.card_map] at hcard
        have hlen : a4 = (Finset.univ.filter (fun k : Fin M => (bf[k.val]'(by clear * - k hbfl; omega)).deg = 4)).card := by
          have hof : bf = List.ofFn (fun k : Fin M => bf[k.val]'(by clear * - k hbfl; omega)) := by
            apply List.ext_getElem (by simp [hbfl]); intro k hk _; simp
          dsimp only [a4]; conv_lhs => rw [hof]
          rw [List.ofFn_eq_map, List.filter_map, List.length_map, ← List.toFinset_card_of_nodup ((List.nodup_finRange M).filter _)]
          congr 1; ext k; simp [Function.comp]
        clear * - hcard hlen hlt; omega
      · intro hlt
        have hm : bf[i]'(by clear * - hi hbfl; omega) ∈ bf.take a4 :=
          List.mem_iff_getElem.mpr ⟨i, by simp [List.length_take]; exact ⟨hlt, by clear * - hi hbfl; omega⟩, by simp⟩
        rw [← ht] at hm; simpa using (List.mem_filter.mp hm).2
    have hc_ge_iff : ∀ t_deg c_cnt, (cf.filter (fun z => decide (t_deg ≤ z.deg))).length = c_cnt →
        ∀ i (hi : i < M), t_deg ≤ (cf[i]'(by clear * - hi hcfl; omega)).deg ↔ i < c_cnt := fun t_deg c_cnt hcnt_eq i hi => by
      have hcnt : (Finset.univ.filter (fun k : Fin M => t_deg ≤ (cf[k.val]'(by clear * - k hcfl; omega)).deg)).card = c_cnt := by
        have hof : cf = List.ofFn (fun k : Fin M => cf[k.val]'(by clear * - k hcfl; omega)) := by
          apply List.ext_getElem (by simp [hcfl]); intro k hk _; simp
        rw [← hcnt_eq]; conv_rhs => rw [hof]
        rw [List.ofFn_eq_map, List.filter_map, List.length_map, ← List.toFinset_card_of_nodup ((List.nodup_finRange M).filter _)]
        congr 1; ext k; simp [Function.comp]
      constructor
      · intro ht
        have hsub : Finset.range (i + 1) ⊆ (Finset.univ.filter (fun k : Fin M => t_deg ≤ (cf[k.val]'(by clear * - k hcfl; omega)).deg)).map ⟨Fin.val, Fin.val_injective⟩ := by
          intro x hx; simp only [Finset.mem_range] at hx
          simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
          refine ⟨⟨x, by clear * - hx hi; omega⟩, ?_, rfl⟩
          by_cases he : x = i; subst he; exact ht
          exact le_trans ht (list_pairwise_ge_getElem hcpw (i := x) (j := i) (by clear * - hx he; omega) (by clear * - hi hcfl; omega))
        have hcard := Finset.card_le_card hsub; simp only [Finset.card_range, Finset.card_map, hcnt] at hcard; clear * - hcard; omega
      · intro hlt; by_contra hlt_d
        have hsub : (Finset.univ.filter (fun k : Fin M => t_deg ≤ (cf[k.val]'(by clear * - k hcfl; omega)).deg)).map ⟨Fin.val, Fin.val_injective⟩ ⊆ Finset.range i := by
          intro x hx; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk] at hx
          rcases hx with ⟨k, hkd, rfl⟩; simp only [Finset.mem_range]
          by_contra hge
          have hle : i ≤ k.val := by clear * - hge; omega
          by_cases he : i = k.val; subst he; exact hlt_d hkd
          exact hlt_d (le_trans hkd (list_pairwise_ge_getElem hcpw (i := i) (j := k.val) (by clear * - hle he; omega) (by clear * - k hcfl; omega)))
        have hcard := Finset.card_le_card hsub; simp only [Finset.card_map, Finset.card_range, hcnt] at hcard; clear * - hcard hlt; omega
    have hc4_cnt : (cf.filter (fun z => decide (4 ≤ z.deg))).length = k5 + k4 := by
      have h1 : ∀ L : List S5Item, (∀ it ∈ L, 2 ≤ it.deg ∧ it.deg ≤ 5) →
          (L.filter (fun z => decide (4 ≤ z.deg))).length =
          (L.filter (fun z => decide (z.deg = 5))).length + (L.filter (fun z => decide (z.deg = 4))).length := by
        intro L; induction L with | nil => intro _; simp | cons a tl ihL =>
          intro hr; have ha := hr a (by simp); have ihr := ihL (fun x hx => hr x (List.mem_cons_of_mem a hx))
          simp only [List.filter_cons, decide_eq_true_eq]
          by_cases h5 : a.deg = 5; · simp [h5]; clear * - ihr; omega
          · by_cases h4 : a.deg = 4; · simp [h4]; clear * - ihr; omega
            · have hlt4 : ¬ 4 ≤ a.deg := by clear * - ha h5 h4; omega
              simp [h5, h4, hlt4]; exact ihr
      exact h1 cf hc_rng
    have hc3_cnt : (cf.filter (fun z => decide (3 ≤ z.deg))).length = k5 + k4 + k3 := by
      have h1 : ∀ L : List S5Item, (∀ it ∈ L, 2 ≤ it.deg ∧ it.deg ≤ 5) →
          (L.filter (fun z => decide (3 ≤ z.deg))).length =
          (L.filter (fun z => decide (z.deg = 5))).length + (L.filter (fun z => decide (z.deg = 4))).length +
          (L.filter (fun z => decide (z.deg = 3))).length := by
        intro L; induction L with | nil => intro _; simp | cons a tl ihL =>
          intro hr; have ha := hr a (by simp); have ihr := ihL (fun x hx => hr x (List.mem_cons_of_mem a hx))
          simp only [List.filter_cons, decide_eq_true_eq]
          by_cases h5 : a.deg = 5; · simp [h5]; clear * - ihr; omega
          · by_cases h4 : a.deg = 4; · simp [h4]; clear * - ihr; omega
            · by_cases h3 : a.deg = 3; · simp [h3]; clear * - ihr; omega
              · have hlt3 : ¬ 3 ≤ a.deg := by clear * - ha h5 h4 h3; omega
                simp [h5, h4, h3, hlt3]; exact ihr
      exact h1 cf hc_rng
    have hc4_iff := hc_ge_iff 4 (k5 + k4) hc4_cnt
    have hc3_iff := hc_ge_iff 3 (k5 + k4 + k3) hc3_cnt
    have hsum_fn : ((bf.zip cf).map (fun x : S5Item × S5Item => min (x.1.deg - 2) (x.2.deg - 2))).sum =
        ∑ k : Fin M, ((if k.val < min a4 (k5 + k4) then 1 else 0) + (if k.val < k5 + k4 + k3 then 1 else 0)) := by
      rw [← List.sum_ofFn]; congr 1
      apply List.ext_getElem (by simp [hbfl, hcfl]); intro i hi _
      simp only [List.length_map, List.length_zip, hbfl, hcfl, min_self] at hi
      simp only [List.getElem_map, List.getElem_zip, List.getElem_ofFn]
      have hbi := hb_rng _ (List.getElem_mem (l := bf) (n := i) (by clear * - hi hbfl hcfl; omega))
      have hci := hc_rng _ (List.getElem_mem (l := cf) (n := i) (by clear * - hi hbfl hcfl; omega))
      have hb4 := ha4_take i (by clear * - hi hbfl hcfl; omega)
      have hc4 := hc4_iff i (by clear * - hi hbfl hcfl; omega)
      have hc3 := hc3_iff i (by clear * - hi hbfl hcfl; omega)
      by_cases h1 : i < min a4 (k5 + k4)
      · have hbi4 : (bf[i]'(by clear * - hi hbfl hcfl; omega)).deg = 4 := hb4.mpr (by clear * - h1; omega)
        have hci4 : 4 ≤ (cf[i]'(by clear * - hi hbfl hcfl; omega)).deg := hc4.mpr (by clear * - h1; omega)
        have h2 : i < k5 + k4 + k3 := by clear * - h1; omega
        simp [h1, h2]; clear * - hbi4 hci4; omega
      · by_cases h2 : i < k5 + k4 + k3
        · have hci3 : 3 ≤ (cf[i]'(by clear * - hi hbfl hcfl; omega)).deg := hc3.mpr h2
          have hnotboth : ¬ ((bf[i]'(by clear * - hi hbfl hcfl; omega)).deg = 4 ∧ 4 ≤ (cf[i]'(by clear * - hi hbfl hcfl; omega)).deg) := by
            rintro ⟨hb', hc'⟩; exact h1 (by have := hb4.mp hb'; have := hc4.mp hc'; omega)
          simp [h1, h2]; clear * - hbi hci hci3 hnotboth; omega
        · have hci2 : (cf[i]'(by clear * - hi hbfl hcfl; omega)).deg = 2 := by
            have := mt hc3.mp h2; clear * - hci this; omega
          simp [h1, h2, hci2]
    rw [hsum_fn, Finset.sum_add_distrib]
    have hcnt_lt : ∀ m, m ≤ M → (∑ k : Fin M, if k.val < m then 1 else 0) = m := fun m hm => by
      rw [← Finset.card_filter]
      have heq : (Finset.univ.filter (fun k : Fin M => k.val < m)).map ⟨Fin.val, Fin.val_injective⟩ = Finset.range m := by
        ext x; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk, Finset.mem_range]
        constructor; · rintro ⟨k, hk, rfl⟩; exact hk
        · intro hx; exact ⟨⟨x, by clear * - hx hm; omega⟩, hx, rfl⟩
      have := congrArg Finset.card heq; simpa using this
    have ha4_le : a4 ≤ M := by rw [← hbfl]; exact List.length_filter_le _ _
    rw [hcnt_lt (min a4 (k5 + k4)) (by clear * - ha4_le; omega), hcnt_lt (k5 + k4 + k3) (by clear * - hsc_part; omega)]
  have hall_eq : s5DcapAll bf cf = s5DcapInt bf cf + 1 ∧
      s5DcapAll bf cf + 1 = ((bf.zip cf).map (fun x : S5Item × S5Item => min (x.1.deg - 2) (x.2.deg - 2))).sum := by
    dsimp only [s5DcapAll, s5DcapInt]
    cases hb : bf with | nil => simp [hb] at hbfl; omega | cons b0 btl =>
    cases hc : cf with | nil => simp [hc] at hcfl; omega | cons c0 ctl =>
      have hb0' : b0.deg = 4 := by simpa [hb] using hb0
      have hc0' : 4 ≤ c0.deg := by simpa [hc] using hc0
      simp only [List.headD_cons, List.tail_cons, List.zip_cons_cons, List.map_cons, List.sum_cons, hb0']
      have hm2 : min (4 - 2) (c0.deg - 2) = 2 := by clear * - hc0'; omega
      rw [hm2]; omega
  refine ⟨hsb, hsc_part.1, hsc_part.2, ?_, ?_, hall_eq.1⟩ <;> (clear * - hzip hall_eq; omega)



private def mkDummyOp (w : Bool) (x : ℕ) : S5Op :=
  if x ≤ 1 then (if w then S5Op.attachC 2 [] else S5Op.attachW 2 [])
  else if w then S5Op.pairW 2 3 (List.replicate (x - 2) (S5Op.attachC 2 [])) []
  else S5Op.pairC 3 2 (List.replicate (x - 2) (S5Op.attachC 2 [])) []

private lemma mkDummyOp_props (w : Bool) (x : ℕ) (hx : 1 ≤ x) :
    (mkDummyOp w x).isW = w ∧ s5OpValid (mkDummyOp w x) ∧ s5OpDF (mkDummyOp w x) = x ∧
    ∀ y k, mkDummyOp w x ≠ S5Op.partC y k := by
  have hrep_v : ∀ m, s5OpsValid true (List.replicate m (S5Op.attachC 2 [])) := fun m => by
    induction m with | zero => trivial | succ m ih => exact ⟨rfl, ⟨le_rfl, trivial⟩, ih⟩
  have hrep_df : ∀ m, s5OpsDF (List.replicate m (S5Op.attachC 2 [])) = m := fun m => by
    induction m with
    | zero => rfl
    | succ m ih => simp only [List.replicate_succ, s5OpsDF, s5OpDF, add_zero, ih]; omega
  by_cases h1 : x ≤ 1
  · have hx1 : x = 1 := by omega
    subst hx1; cases w <;> simp [mkDummyOp, S5Op.isW, s5OpValid, s5OpsValid, s5OpDF, s5OpsDF]
  · cases w
    · refine ⟨by simp [mkDummyOp, h1, S5Op.isW],
        by simp [mkDummyOp, h1, s5OpValid, s5OpsValid, hrep_v],
        by simp [mkDummyOp, h1, s5OpDF, s5OpsDF, hrep_df]; omega,
        fun y k => by simp [mkDummyOp, h1]⟩
    · refine ⟨by simp [mkDummyOp, h1, S5Op.isW],
        by simp [mkDummyOp, h1, s5OpValid, s5OpsValid, hrep_v],
        by simp [mkDummyOp, h1, s5OpDF, s5OpsDF, hrep_df]; omega,
        fun y k => by simp [mkDummyOp, h1]⟩

private lemma mkDummyOps_props (w : Bool) (xs : List ℕ) (hxs : ∀ x ∈ xs, 1 ≤ x) :
    let ops := xs.map (mkDummyOp w)
    s5OpsValid w ops ∧ ops.map s5OpDF = xs ∧ (∀ op ∈ ops, ∀ y k, op ≠ S5Op.partC y k) := by
  induction xs with
  | nil => exact ⟨trivial, rfl, fun _ h => by simp at h⟩
  | cons x tl ih =>
    rcases ih (fun y hy => hxs y (by simp [hy])) with ⟨hv, hmap, hnp⟩
    rcases mkDummyOp_props w x (hxs x (by simp)) with ⟨hw, hvx, hdfx, hnpx⟩
    refine ⟨⟨hw, hvx, hv⟩, by simp [hdfx, hmap], fun op hop => by
      simp only [List.map_cons, List.mem_cons] at hop
      rcases hop with rfl | htl; exact hnpx; exact hnp op htl⟩

private lemma list_perm_to_equiv {α : Type*} :
    ∀ {L1 L2 : List α} (_hp : L1.Perm L2),
      ∃ σ : Perm (Fin L1.length), ∀ i : Fin L1.length,
        L1[i.val]'i.isLt = L2[(σ i).val]'(_hp.length_eq ▸ (σ i).isLt) := by
  intro L1 L2 hp
  induction hp with
  | nil => exact ⟨1, fun i => Fin.elim0 i⟩
  | @cons x l1 l2 h ih =>
    rcases ih with ⟨σ, hσ⟩
    let σ' : Perm (Fin (l1.length + 1)) :=
      { toFun := Fin.cases 0 (fun i => (σ i).succ)
        invFun := Fin.cases 0 (fun i => (σ.symm i).succ)
        left_inv := fun i => Fin.cases rfl (fun j => by simp) i
        right_inv := fun i => Fin.cases rfl (fun j => by simp) i }
    refine ⟨σ', fun i => Fin.cases rfl (fun j => by
      simpa [σ'] using hσ j) i⟩
  | @swap x y l =>
    let i0 : Fin (l.length + 2) := ⟨0, by omega⟩
    let i1 : Fin (l.length + 2) := ⟨1, by omega⟩
    refine ⟨Equiv.swap i0 i1, fun i => ?_⟩
    rcases i with ⟨k, hk⟩
    match k with
    | 0 => simp [i0, i1]
    | 1 => simp [i0, i1]
    | m + 2 =>
      have hne0 : (⟨m + 2, hk⟩ : Fin (l.length + 2)) ≠ i0 := by simp [i0]
      have hne1 : (⟨m + 2, hk⟩ : Fin (l.length + 2)) ≠ i1 := by simp [i1]
      simp [Equiv.swap_apply_of_ne_of_ne hne0 hne1]
  | @trans l1 l2 l3 h12 h23 ih1 ih2 =>
    rcases ih1 with ⟨σ1, hσ1⟩
    rcases ih2 with ⟨σ2, hσ2⟩
    let e : Fin l1.length ≃ Fin l2.length := finCongr h12.length_eq
    let σ2' : Perm (Fin l1.length) := e.trans (σ2.trans e.symm)
    refine ⟨σ1.trans σ2', fun i => ?_⟩
    have h1 := hσ1 i
    have h2 := hσ2 (e (σ1 i))
    simpa [σ2', e] using h1.trans h2

private lemma list_finRange_filter_to_finset_card {N : ℕ} (P : Fin N → Fin 3) (k : Fin 3) :
    ((List.finRange N).filter (fun u => decide (P u = k))).length = (univ.filter (P · = k)).card := by
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange N).filter _)]
  congr 1; ext u; simp

private lemma list_nodup_filter_mem_iff {N : ℕ} (L : List (Fin N)) (hnd : L.Nodup) (P : Fin N → Fin 3) (k : Fin 3)
    (hiff : ∀ u, P u = k ↔ u ∈ L) :
    L.length = (univ.filter (P · = k)).card ∧
    ∀ (f : Fin N → ℕ), (L.map f).sum = ∑ u ∈ univ.filter (P · = k), f u := by
  have hfe : L.toFinset = univ.filter (P · = k) := by
    ext u; simp [hiff u]
  refine ⟨by rw [← List.toFinset_card_of_nodup hnd, hfe], fun f => ?_⟩
  rw [← Multiset.sum_coe, ← Multiset.map_coe, ← hfe, Finset.sum_eq_multiset_sum, List.toFinset_val, List.dedup_eq_self.mpr hnd]

private lemma card_fin_filter_eq_list_filter_length {α : Type*} {m : ℕ} (L : List α) (hL : L.length = m) (p : α → Bool) :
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

private lemma list_count_eq_card_fin_filter {α : Type*} [DecidableEq α] {m : ℕ} (L : List α) (hL : L.length = m) (x : α) :
    L.count x = (univ.filter (fun i : Fin m => L[i.val]'(hL.symm ▸ i.isLt) = x)).card := by
  induction L generalizing m with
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
      rw [htl, ← ih hL]
      by_cases hax : a = x <;> simp [hax, Nat.add_comm]


/-- Universal F3-A low-regime Dm <= 2 theta-certificate producer. -/
def H1 : Prop :=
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

/-- Universal F3-A low-regime Dm >= 3 (on_c / bswap) theta-certificate producer. -/
def H2 : Prop :=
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

/-- Universal F3-A low-regime Dm >= 3 box theta-certificate producer. -/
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

section

private lemma s5_nat_tagged_fin3_props (L : List (ℕ × Fin 3)) :
    let part (k : Fin 3) := (L.filter (fun z => decide (z.2 = k))).map Prod.fst
    (part 0 ++ part 1 ++ part 2).Perm (L.map Prod.fst) ∧
    (∀ k : Fin 3, (part k).sum = (L.map (fun z : ℕ × Fin 3 => if z.2 = k then z.1 else 0)).sum) ∧
    (∀ k : Fin 3, (∀ z ∈ L, z.2 ≠ k) → part k = []) := by
  induction L with
  | nil => exact ⟨List.Perm.refl _, fun _ => rfl, fun _ _ => rfl⟩
  | cons a tl ih =>
    rcases ih with ⟨hp, hsum, hnil⟩
    refine ⟨?_, fun k => ?_, fun k hne => ?_⟩
    · simp only [List.filter_cons, List.map_cons]
      generalize ha : a.2 = k
      fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
        decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, List.map_cons]
      · exact hp.cons a.1
      · exact (List.perm_middle.append_right _).trans (hp.cons a.1)
      · exact List.perm_middle.trans (hp.cons a.1)
    · simp only [List.filter_cons, List.map_cons, List.sum_cons]
      by_cases hk : a.2 = k
      · simp only [hk, decide_true, ↓reduceIte, List.map_cons, List.sum_cons, hsum k]
      · simp only [hk, decide_false, Bool.false_eq_true, ↓reduceIte, zero_add, hsum k]
    · simp only [List.filter_cons]
      have hne0 : a.2 ≠ k := hne a (by simp)
      simp only [hne0, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact hnil k (fun z hz => hne z (by simp [hz]))

private lemma s5_list_count_fin3_sum (tg : List (Fin 3)) :
    (∑ k : Fin 3, tg.count k) = tg.length := by
  induction tg with
  | nil => simp
  | cons a tl ih =>
    simp only [Fin.sum_univ_three, List.count_cons, List.length_cons] at ih ⊢
    fin_cases a <;> simp <;> omega

private lemma s5_zip_ones_sum_cert (xs : List ℕ) (tg : List (Fin 3))
    (hlen : xs.length = tg.length) (h1 : ∀ x ∈ xs, x = 1) (k : Fin 3) :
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

private def S5Dmge3Cert (_d p q t sr b₁ c₁ : ℕ) (bm cm : Multiset S5Item) : Prop :=
  ∀ (n : ℕ) (bf cf : List S5Item),
    (hbf : bf.length = n + 3) → (hcf : cf.length = n + 3) →
    (bf : Multiset S5Item) = bm → (cf : Multiset S5Item) = cm →
    (n + 4 ≤ t ∧ n + 3 ≤ p + q - 2) →
    (∀ it ∈ bf, ∀ op ∈ it.ops, s5OpDF op = 1) →
    ∃ (π σ : Perm (Fin (n + 3))) (d eb ec gb gc : ℕ) (m : Fin 3 → ℕ) (jb jc : Fin (n + 2))
      (r hb hc : Fin (n + 2) → ℕ) (P : Fin (n + 2) → Fin 3) (Q : Fin (n + 3) → Fin 3 → ℕ)
      (T : Fin (n + 3) → Fin 3 → List ℕ),
      let S x := univ.filter (P · = x)
      let K x := (S x).card + (S (x + 2)).card + 1 + (∑ i : Fin (n + 3), (Q i x + (T i x).sum)) + m x
      (∀ i, (∑ x : Fin 3, Q i x) = (bf[(π i).val]'(by omega)).dF ∧
        (T i 0 ++ T i 1 ++ T i 2).Perm ((cf[(σ i).val]'(by omega)).ops.map s5OpDF)) ∧
      (d = 0 ∨ ∃ x, S x = ∅) ∧ (0 < eb → 0 < ec → jb ≠ jc) ∧
      d + eb + ec + ∑ x, r x = sr ∧ gb + ∑ x, hb x = c₁ ∧ gc + ∑ x, hc x = b₁ ∧
      3 + d + eb + gb = (bf[(π 0).val]'(by omega)).deg ∧ 3 + d + ec + gc = (cf[(σ 0).val]'(by omega)).deg ∧
      (∀ x : Fin (n + 2),
        2 + r x + (if x = jc then ec else 0) + hb x = (bf[(π x.succ).val]'(by omega)).deg ∧
        2 + r x + (if x = jb then eb else 0) + hc x = (cf[(σ x.succ).val]'(by omega)).deg ∧
        Q x.succ (P x + 2) = 0 ∧ T x.succ (P x + 2) = []) ∧
      (∑ x, m x) = b₁ + c₁ ∧ K 0 = t ∧ K 1 = p ∧ K 2 = q ∧
      ∀ x, (∑ y ∈ S x, (hb y + hc y)) ≤ m x + m (x + 1)

private lemma s5_originA_hi_regime_close {d M p q t sr b₁ c₁ : ℕ}
    (_hM3 : 3 ≤ M) (_hp2 : 2 ≤ p) (_hpq : p ≤ q) (_hq3 : 3 ≤ q) (_hqt : q ≤ t)
    (hhi : ¬ (M + 1 ≤ t ∧ M ≤ p + q - 2)) (_hb1 : 1 ≤ b₁) (_hc1 : 1 ≤ c₁)
    (bf cf : List S5Item) (hbfl : bf.length = M) (_hcfl : cf.length = M)
    (_hbflex : List.Pairwise s5LexItems bf) (_hcflex : List.Pairwise s5LexItems cf)
    (_hbf_all : ∀ it ∈ bf, it.valid true) (_hbf0 : 3 ≤ (bf[0]'(by clear * - hbfl _hM3; omega)).deg)
    (_hcf_all : ∀ it ∈ cf, it.valid false) (_hcf0 : 3 ≤ (cf[0]'(by clear * - _hcfl _hM3; omega)).deg)
    (_hnot33_D0 : s5ItemsDF bf + s5ItemsDF cf = 0 →
      ¬ ((bf[0]'(by clear * - hbfl _hM3; omega)).deg = 3 ∧ (cf[0]'(by clear * - _hcfl _hM3; omega)).deg = 3))
    (_hsum1 : (bf.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (_hsum2 : (bf.map S5Item.deg).sum + b₁ = (cf.map S5Item.deg).sum + c₁)
    (_hsum_f : p + q + t = (2 * M + 1) + s5ItemsDF bf + s5ItemsDF cf + b₁ + c₁)
    (_hsrc : sr + 3 ≤ M + c₁) (_hsrb : sr + 3 ≤ M + b₁)
    (_hsr : sr ≤ s5DcapAll bf cf ∨ M = 3)
    (_hd : d = p + q + t + sr + s5ItemsDS bf + s5ItemsDS cf) :
    S5Dmge3Cert (d) (p) (q) (t) (sr) (b₁) (c₁) (bf : Multiset S5Item) (cf : Multiset S5Item) := by
  intro n bf' _ hbf' _ hbm _ hlow _
  have hM : M = n + 3 := by
    have h1 := congrArg Multiset.card hbm; simp only [Multiset.coe_card, hbf', hbfl] at h1; exact h1.symm
  subst hM; exact (hhi hlow).elim

private lemma s5_box_u1_eq (ops1 ops2 : List S5Op) :
    ((ops1 ++ ops2).filter (fun op => decide (s5OpDF op = 1))).length =
    (ops1.map s5OpDF).count 1 + (ops2.map s5OpDF).count 1 := by
  have aux : ∀ (ops : List S5Op), (ops.filter (fun op => decide (s5OpDF op = 1))).length = (ops.map s5OpDF).count 1 := fun ops => by
    induction ops with
    | nil => rfl
    | cons a r ih =>
      simp only [List.filter_cons, List.map_cons, List.count_cons]
      by_cases h1 : s5OpDF a = 1 <;> simp [h1, ih]
  rw [List.filter_append, List.length_append, aux ops1, aux ops2]

private lemma s5_box_o2_eq (ops1 ops2 : List S5Op) :
    (((ops1 ++ ops2).filter (fun op => decide (2 ≤ s5OpDF op))).map s5OpDF).sum =
    ((ops1.map s5OpDF ++ ops2.map s5OpDF).filter (fun x => decide (2 ≤ x))).sum := by
  rw [← List.map_append, List.filter_map]; simp [Function.comp_def]

private lemma s5_box_has2_iff (ops1 ops2 : List S5Op) :
    (∃ op ∈ (ops1 ++ ops2).filter (fun op => decide (2 ≤ s5OpDF op)), s5OpDF op = 2) ↔
    (2 ∈ ops1.map s5OpDF ∨ 2 ∈ ops2.map s5OpDF) := by
  constructor
  · rintro ⟨op, hop, h2⟩
    rcases List.mem_append.mp (List.mem_filter.mp hop).1 with h | h
    · exact Or.inl (List.mem_map.mpr ⟨op, h, h2⟩)
    · exact Or.inr (List.mem_map.mpr ⟨op, h, h2⟩)
  · rintro (h | h) <;> rcases List.mem_map.mp h with ⟨op, hop, h2⟩
    · exact ⟨op, List.mem_filter.mpr ⟨List.mem_append_left _ hop, by simp [h2]⟩, h2⟩
    · exact ⟨op, List.mem_filter.mpr ⟨List.mem_append_right _ hop, by simp [h2]⟩, h2⟩


private lemma s5_box_bridge_cert [Fact H3] {d M p q t sr b₁ c₁ Dm d_00 d_start d_end eb0 ec0 : ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hMt1 : M + 1 ≤ t) (hMpq : M ≤ p + q - 2) (hDm3 : 3 ≤ Dm)
    (b_cur c_in : List S5Item) (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (_hb_all : ∀ it ∈ b_cur, it.valid true) (_hc_all : ∀ it ∈ c_in, it.valid false)
    (hbd_b : ∀ it ∈ b_cur, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm)
    (hbd_c : ∀ it ∈ c_in, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm)
    (js je : Fin (M - 1)) (d_int eb_int ec_int : List ℕ)
    (hdil : d_int.length = M - 1) (hebl : eb_int.length = M - 1) (hecl : ec_int.length = M - 1)
    (hd_tot : d_00 + d_start + d_end + d_int.sum = sr)
    (hb0_eq : 3 + d_00 + d_start + eb0 = (b_cur[0]'(s5_lt0 hblen hM3)).deg)
    (hc0_eq : 3 + d_00 + d_end + ec0 = (c_in[0]'(s5_lt0 hclen hM3)).deg)
    (hpt : ∀ i (hi : i < M - 1),
      2 + d_int[i]'(hdil.symm ▸ hi) + (if i = je.val then d_end else 0) + eb_int[i]'(hebl.symm ▸ hi) =
        (b_cur[i + 1]'(s5_succ_lt hblen hi)).deg ∧
      2 + d_int[i]'(hdil.symm ▸ hi) + (if i = js.val then d_start else 0) + ec_int[i]'(hecl.symm ▸ hi) =
        (c_in[i + 1]'(s5_succ_lt hclen hi)).deg)
    (heb_tot : eb0 + eb_int.sum = c₁) (hec_tot : ec0 + ec_int.sum = b₁)
    (hjs_ne : 0 < d_start → 0 < d_end → js ≠ je)
    (hsum_f : p + q + t = (2 * M + 1) + s5ItemsDF b_cur + s5ItemsDF c_in + b₁ + c₁)
    (hcost_leB : ∀ u : Fin (M - 1),
      1 + ((b_cur[u.val + 1]'(s5_succ_lt hblen u.isLt)).dF + (c_in[u.val + 1]'(s5_succ_lt hclen u.isLt)).dF) +
        (eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)) ≤ (t - M) + q - 1)
    (hcond :
      let n := M - 3
      let O (s : Bool) (i : Fin (n + 3)) :=
        ((if s then b_cur[i.val]'(by clear * - hblen hM3 i; omega) else c_in[i.val]'(by clear * - hclen hM3 i; omega)).ops).map s5OpDF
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
    (_hd : d = p + q + t + sr + s5ItemsDS b_cur + s5ItemsDS c_in) :
    S5Dmge3Cert (d) (p) (q) (t) (sr) (b₁) (c₁) (b_cur : Multiset S5Item) (c_in : Multiset S5Item) := by
  intro n bf cf hbf hcf hbm hcm _ hbf_op1
  have hMn : M = n + 3 := by
    have h1 := congrArg Multiset.card hbm; simp only [Multiset.coe_card, hbf, hblen] at h1; exact h1.symm
  subst hMn
  have hHbox : H3 := Fact.out
  dsimp only [H3] at hHbox
  have hn2 : n + 2 = (n + 3) - 1 := rfl
  let B : Fin (n + 3) → S5Item := fun i => b_cur[i.val]'(hblen.symm ▸ i.isLt)
  let C : Fin (n + 3) → S5Item := fun i => c_in[i.val]'(hclen.symm ▸ i.isLt)
  let O (s : Bool) (i : Fin (n + 3)) : List ℕ := ((if s then B i else C i).ops).map s5OpDF
  let e0 : Bool → ℕ := fun s => if s then d_start else d_end
  let k0 : Bool → ℕ := fun s => if s then eb0 else ec0
  let j : Bool → Fin (n + 2) := fun s => if s then js else je
  let di : Fin (n + 2) → ℕ := fun u => d_int[u.val]'(hdil.symm ▸ u.isLt)
  let ek : Bool → Fin (n + 2) → ℕ := fun s u =>
    if s then eb_int[u.val]'(hebl.symm ▸ u.isLt) else ec_int[u.val]'(hecl.symm ▸ u.isLt)
  have hO_sum : ∀ s i, (O s i).sum = (if s then B i else C i).dF := fun s i => by
    have aux : ∀ ops, (ops.map s5OpDF).sum = s5OpsDF ops := fun ops => by
      induction ops with | nil => rfl | cons a r ih => simp [s5OpsDF, ih]
    exact aux _
  have hdf_tot : (∑ s : Bool, ∑ i : Fin (n + 3), (O s i).sum) = s5ItemsDF b_cur + s5ItemsDF c_in := by
    rw [Fintype.sum_bool]; simp_rw [hO_sum]
    have hL : ∀ (L : List S5Item) (hL : L.length = n + 3), (∑ i : Fin (n + 3), (L[i.val]'(hL.symm ▸ i.isLt)).dF) = s5ItemsDF L := by
      intro L hL; dsimp only [s5ItemsDF]; rw [← List.sum_ofFn]; congr 1
      apply List.ext_getElem (by simp [hL]); intro i hi _; simp only [List.getElem_ofFn, List.getElem_map]
    exact congrArg₂ (· + ·) (hL b_cur hblen) (hL c_in hclen)
  have hsum_d : (∑ u : Fin (n + 2), di u) = d_int.sum := by
    rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hdil]); intro i hi _; simp only [List.getElem_ofFn, di]
  have hsum_eb : (∑ u : Fin (n + 2), ek true u) = eb_int.sum := by
    rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hebl]); intro i hi _; simp only [List.getElem_ofFn, ek, ite_true]
  have hsum_ec : (∑ u : Fin (n + 2), ek false u) = ec_int.sum := by
    rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hecl]); intro i hi _; simp only [List.getElem_ofFn, ek, Bool.false_eq_true, ite_false]
  rcases hHbox n p q t sr b₁ c₁ Dm d_00 e0 k0 j di ek O hp2 hpq hq3 hqt hMt1 hMpq hDm3
      (fun s i x hx => by
        rcases List.mem_map.mp hx with ⟨op, hop, rfl⟩
        cases s
        · exact hbd_c _ (List.getElem_mem _) op hop
        · exact hbd_b _ (List.getElem_mem _) op hop)
      (by simpa [e0, hsum_d] using hd_tot)
      (by simpa [k0, hsum_eb] using heb_tot)
      (by simpa [k0, hsum_ec] using hec_tot)
      hjs_ne (by rw [hdf_tot]; clear * - hsum_f; omega)
      (fun u => by
        rw [hO_sum true u.succ, hO_sum false u.succ]
        have hu := hcost_leB u; simp only [B, C, ek, Fin.val_succ, ite_true, Bool.false_eq_true, ite_false]; clear * - hu; omega)
      hcond with
    ⟨m, P, tg, htg_len, hd0, hforb, hm, hF0, hF1, hF2, hW⟩
  have hpb : b_cur.Perm bf := Multiset.coe_eq_coe.mp hbm.symm
  have hpc : c_in.Perm cf := Multiset.coe_eq_coe.mp hcm.symm
  rcases list_perm_to_equiv hpb with ⟨σb, hσb⟩
  rcases list_perm_to_equiv hpc with ⟨σc, hσc⟩
  let π : Perm (Fin (n + 3)) := (finCongr hblen.symm).trans (σb.trans (finCongr hblen))
  let σ : Perm (Fin (n + 3)) := (finCongr hclen.symm).trans (σc.trans (finCongr hclen))
  have hπb : ∀ i : Fin (n + 3), bf[(π i).val]'(by omega) = B i := fun i => by
    have h := hσb ((finCongr hblen.symm) i); simpa [π, B] using h.symm
  have hσc' : ∀ i : Fin (n + 3), cf[(σ i).val]'(by omega) = C i := fun i => by
    have h := hσc ((finCongr hclen.symm) i); simpa [σ, C] using h.symm
  have hbcur_op1 : ∀ it ∈ b_cur, ∀ op ∈ it.ops, s5OpDF op = 1 := fun it hit => hbf_op1 it (hpb.mem_iff.mp hit)
  have hO_true_1 : ∀ i, ∀ x ∈ O true i, x = 1 := fun i x hx => by
    rcases List.mem_map.mp hx with ⟨op, hop, rfl⟩; exact hbcur_op1 _ (List.getElem_mem _) op hop
  have hO_true_len : ∀ i, (O true i).length = (B i).dF := fun i => by
    have h1 : ∀ ops : List S5Op, (∀ op ∈ ops, s5OpDF op = 1) → (ops.map s5OpDF).length = s5OpsDF ops := fun ops h => by
      induction ops with | nil => rfl | cons a tl ih =>
        simp only [List.map_cons, List.length_cons, s5OpsDF, h a (by simp), ih (fun q hq => h q (by simp [hq]))]; omega
    exact h1 (B i).ops (hbcur_op1 _ (List.getElem_mem _))
  let Q (i : Fin (n + 3)) (k : Fin 3) : ℕ := (tg true i).count k
  let T (i : Fin (n + 3)) (k : Fin 3) : List ℕ :=
    (((O false i).zip (tg false i)).filter (fun z => decide (z.2 = k))).map Prod.fst
  have hQ_sum : ∀ i k, (((O true i).zip (tg true i)).map (fun z => if z.2 = k then z.1 else 0)).sum = Q i k := fun i k =>
    s5_zip_ones_sum_cert (O true i) (tg true i) (htg_len true i).symm (hO_true_1 i) k
  have hT_sum : ∀ i k, (((O false i).zip (tg false i)).map (fun z => if z.2 = k then z.1 else 0)).sum = (T i k).sum := fun i k =>
    ((s5_nat_tagged_fin3_props ((O false i).zip (tg false i))).2.1 k).symm
  have hface_eq : ∀ k : Fin 3,
      (∑ i : Fin (n + 3), (Q i k + (T i k).sum)) =
      ∑ s : Bool, ∑ i : Fin (n + 3), (((O s i).zip (tg s i)).map (fun z => if z.2 = k then z.1 else 0)).sum := fun k => by
    rw [Fintype.sum_bool, Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl (fun i _ => (hQ_sum i k).symm))
      (Finset.sum_congr rfl (fun i _ => (hT_sum i k).symm))
  refine ⟨π, σ, d_00, d_start, d_end, eb0, ec0, m, js, je, di, ek true, ek false, P, Q, T,
    ?_, ?_, hjs_ne, by rw [hsum_d]; exact hd_tot, by rw [hsum_eb]; exact heb_tot, by rw [hsum_ec]; exact hec_tot,
    by rw [hπb 0]; exact hb0_eq, by rw [hσc' 0]; exact hc0_eq, ?_, hm,
    by dsimp only; rw [hface_eq 0]; exact hF0, by dsimp only; rw [hface_eq 1]; exact hF1, by dsimp only; rw [hface_eq 2]; exact hF2, hW⟩
  · intro i; refine ⟨?_, ?_⟩
    · rw [hπb i, s5_list_count_fin3_sum (tg true i), htg_len true i, hO_true_len i]
    · rw [hσc' i]
      have hp := (s5_nat_tagged_fin3_props ((O false i).zip (tg false i))).1
      rwa [List.map_fst_zip (le_of_eq (htg_len false i).symm)] at hp
  · rcases hd0 with h0 | h1 | h2 | h3
    · exact Or.inr ⟨0, Finset.card_eq_zero.mp h0⟩
    · exact Or.inr ⟨1, Finset.card_eq_zero.mp h1⟩
    · exact Or.inr ⟨2, Finset.card_eq_zero.mp h2⟩
    · exact Or.inl h3
  · intro x
    have hpx := hpt x.val x.isLt
    refine ⟨by simpa [di, ek, hπb x.succ, B, Fin.ext_iff] using hpx.1,
      by simpa [di, ek, hσc' x.succ, C, Fin.ext_iff] using hpx.2, ?_, ?_⟩
    · dsimp only [Q]; exact List.count_eq_zero.mpr (fun hm => hforb true x (P x + 2) hm rfl)
    · exact (s5_nat_tagged_fin3_props ((O false x.succ).zip (tg false x.succ))).2.2 (P x + 2)
        (fun z hz => hforb false x z.2 (List.of_mem_zip hz).2)

private lemma s5_originA1_F3_box_core [Fact H3] {d M p q t sr b₁ c₁ Dm d_00 d_start d_end eb0 ec0 : ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hMt1 : M + 1 ≤ t) (hMpq : M ≤ p + q - 2) (hDm3 : 3 ≤ Dm)
    (b_cur c_in : List S5Item) (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hb_all : ∀ it ∈ b_cur, it.valid true) (hc_all : ∀ it ∈ c_in, it.valid false)
    (hbd_b : ∀ it ∈ b_cur, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm)
    (hbd_c : ∀ it ∈ c_in, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm)
    (js je : Fin (M - 1)) (d_int eb_int ec_int : List ℕ)
    (hdil : d_int.length = M - 1) (hebl : eb_int.length = M - 1) (hecl : ec_int.length = M - 1)
    (hd_tot : d_00 + d_start + d_end + d_int.sum = sr)
    (hb0_eq : 3 + d_00 + d_start + eb0 = (b_cur[0]'(s5_lt0 hblen hM3)).deg)
    (hc0_eq : 3 + d_00 + d_end + ec0 = (c_in[0]'(s5_lt0 hclen hM3)).deg)
    (hpt : ∀ i (hi : i < M - 1),
      2 + d_int[i]'(hdil.symm ▸ hi) + (if i = je.val then d_end else 0) + eb_int[i]'(hebl.symm ▸ hi) =
        (b_cur[i + 1]'(s5_succ_lt hblen hi)).deg ∧
      2 + d_int[i]'(hdil.symm ▸ hi) + (if i = js.val then d_start else 0) + ec_int[i]'(hecl.symm ▸ hi) =
        (c_in[i + 1]'(s5_succ_lt hclen hi)).deg)
    (heb_tot : eb0 + eb_int.sum = c₁) (hec_tot : ec0 + ec_int.sum = b₁)
    (hjs_ne : 0 < d_start → 0 < d_end → js ≠ je)
    (hsum_f : p + q + t = (2 * M + 1) + s5ItemsDF b_cur + s5ItemsDF c_in + b₁ + c₁)
    (hW0u0_ge : Dm - 2 ≤ (eb0 + ec0) +
      (((b_cur[0]'(s5_lt0 hblen hM3)).ops ++ (c_in[0]'(s5_lt0 hclen hM3)).ops).filter (fun op => decide (s5OpDF op = 1))).length)
    (hCap0_ge : Dm + max (Dm - 2)
      (((b_cur[0]'(s5_lt0 hblen hM3)).ops ++ (c_in[0]'(s5_lt0 hclen hM3)).ops).filter (fun op => decide (s5OpDF op = 1))).length ≤
      (eb0 + ec0) +
      (((b_cur[0]'(s5_lt0 hblen hM3)).ops ++ (c_in[0]'(s5_lt0 hclen hM3)).ops).filter (fun op => decide (s5OpDF op = 1))).length +
      ((List.finRange (M - 1)).map (fun u : Fin (M - 1) =>
        (eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)) +
        (((b_cur[u.val + 1]'(s5_succ_lt hblen u.isLt)).ops ++ (c_in[u.val + 1]'(s5_succ_lt hclen u.isLt)).ops).filter
          (fun op => decide (s5OpDF op = 1))).length)).sum)
    (hO_ub : ∀ u : Fin (M - 1),
      let ops0 := ((b_cur[0]'(s5_lt0 hblen hM3)).ops ++ (c_in[0]'(s5_lt0 hclen hM3)).ops).filter (fun op => decide (2 ≤ s5OpDF op))
      let u0_raw := (((b_cur[0]'(s5_lt0 hblen hM3)).ops ++ (c_in[0]'(s5_lt0 hclen hM3)).ops).filter (fun op => decide (s5OpDF op = 1))).length
      let O0_eff := (ops0.map s5OpDF).sum + (max (Dm - 2) u0_raw - (Dm - 2))
      let opsu := ((b_cur[u.val + 1]'(s5_succ_lt hblen u.isLt)).ops ++ (c_in[u.val + 1]'(s5_succ_lt hclen u.isLt)).ops).filter (fun op => decide (2 ≤ s5OpDF op))
      (opsu.map s5OpDF).sum ≤ O0_eff + Dm ∨
      ((opsu.map s5OpDF).sum ≤ O0_eff + Dm + 2 ∧ ∃ op ∈ opsu, s5OpDF op = 2))
    (hcost_leB : ∀ u : Fin (M - 1),
      1 + ((b_cur[u.val + 1]'(s5_succ_lt hblen u.isLt)).dF + (c_in[u.val + 1]'(s5_succ_lt hclen u.isLt)).dF) +
        (eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)) ≤ (t - M) + q - 1)
    (h2wu_if_tight : (eb0 + ec0) +
        (((b_cur[0]'(s5_lt0 hblen hM3)).ops ++ (c_in[0]'(s5_lt0 hclen hM3)).ops).filter (fun op => decide (s5OpDF op = 1))).length ≤
        max (Dm - 2) (((b_cur[0]'(s5_lt0 hblen hM3)).ops ++ (c_in[0]'(s5_lt0 hclen hM3)).ops).filter (fun op => decide (s5OpDF op = 1))).length →
      2 ≤ ((List.finRange (M - 1)).filter (fun u : Fin (M - 1) =>
        decide (1 ≤ (eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)) +
          (((b_cur[u.val + 1]'(s5_succ_lt hblen u.isLt)).ops ++ (c_in[u.val + 1]'(s5_succ_lt hclen u.isLt)).ops).filter
            (fun op => decide (s5OpDF op = 1))).length))).length)
    (hd : d = p + q + t + sr + s5ItemsDS b_cur + s5ItemsDS c_in) :
    S5Dmge3Cert (d) (p) (q) (t) (sr) (b₁) (c₁) (b_cur : Multiset S5Item) (c_in : Multiset S5Item) := by
  have hn2 : (M - 3) + 2 = M - 1 := by clear * - hM3; omega
  let eN : Fin ((M - 3) + 2) ≃ Fin (M - 1) := finCongr hn2
  have heN : ∀ u : Fin ((M - 3) + 2), (eN u).val = u.val := fun _ => rfl
  have heNs : ∀ v : Fin (M - 1), (eN.symm v).val = v.val := fun _ => rfl
  refine s5_box_bridge_cert hM3 hp2 hpq hq3 hqt hMt1 hMpq hDm3 b_cur c_in hblen hclen
    hb_all hc_all hbd_b hbd_c js je d_int eb_int ec_int hdil hebl hecl hd_tot hb0_eq hc0_eq hpt
    heb_tot hec_tot hjs_ne hsum_f hcost_leB (Or.inl ?_) hd
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Fin.cases_zero, Fin.val_zero, ite_true, Bool.false_eq_true, ite_false]
    rw [s5_box_u1_eq] at hW0u0_ge; exact hW0u0_ge
  · rw [Fin.sum_univ_succ]
    simp only [Fin.cases_zero, Fin.cases_succ, Fin.val_zero, Fin.val_succ, ite_true, Bool.false_eq_true, ite_false]
    have hsum_tail : (∑ u : Fin ((M - 3) + 2),
        (eb_int[u.val]'(by clear * - hebl hM3 u; omega) + ec_int[u.val]'(by clear * - hecl hM3 u; omega) +
          (((b_cur[u.val + 1]'(by clear * - hblen hM3 u; omega)).ops.map s5OpDF).count 1 +
           ((c_in[u.val + 1]'(by clear * - hclen hM3 u; omega)).ops.map s5OpDF).count 1))) =
        ((List.finRange (M - 1)).map (fun u : Fin (M - 1) =>
          (eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)) +
          (((b_cur[u.val + 1]'(s5_succ_lt hblen u.isLt)).ops ++ (c_in[u.val + 1]'(s5_succ_lt hclen u.isLt)).ops).filter
            (fun op => decide (s5OpDF op = 1))).length)).sum := by
      have h1 : ∀ (f : Fin (M - 1) → ℕ), ((List.finRange (M - 1)).map f).sum = ∑ u : Fin (M - 1), f u := fun f => by
        rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp); intro i hi _; simp
      rw [h1, ← Equiv.sum_comp eN]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      simp only [s5_box_u1_eq, heN]
    rw [s5_box_u1_eq, ← hsum_tail] at hCap0_ge; exact hCap0_ge
  · intro u
    have hu := hO_ub (eN u)
    dsimp only at hu ⊢
    rw [s5_box_o2_eq, s5_box_o2_eq, s5_box_u1_eq, s5_box_has2_iff] at hu
    simpa only [Fin.val_zero, Fin.val_succ, heN, ite_true, Bool.false_eq_true, ite_false] using hu
  · intro htight
    simp only [Fin.cases_zero, Fin.val_zero, ite_true, Bool.false_eq_true, ite_false] at htight
    have h2 := h2wu_if_tight (by rw [s5_box_u1_eq]; exact htight)
    have hcard : (univ.filter (fun u : Fin ((M - 3) + 2) =>
        1 ≤ (eb_int[u.val]'(by clear * - hebl hM3 u; omega) + ec_int[u.val]'(by clear * - hecl hM3 u; omega)) +
          (((b_cur[u.val + 1]'(by clear * - hblen hM3 u; omega)).ops.map s5OpDF).count 1 +
           ((c_in[u.val + 1]'(by clear * - hclen hM3 u; omega)).ops.map s5OpDF).count 1))).card =
        ((List.finRange (M - 1)).filter (fun u : Fin (M - 1) =>
          decide (1 ≤ (eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)) +
            (((b_cur[u.val + 1]'(s5_succ_lt hblen u.isLt)).ops ++ (c_in[u.val + 1]'(s5_succ_lt hclen u.isLt)).ops).filter
              (fun op => decide (s5OpDF op = 1))).length))).length := by
      rw [← List.toFinset_card_of_nodup ((List.nodup_finRange (M - 1)).filter _)]
      refine Finset.card_bij (fun u _ => eN u) (fun u hu => ?_) (fun _ _ _ _ h => eN.injective h) (fun v hv => ?_)
      · rw [List.mem_toFinset, List.mem_filter]; refine ⟨List.mem_finRange _, ?_⟩
        have hf := (Finset.mem_filter.mp hu).2
        simp only [decide_eq_true_eq, s5_box_u1_eq, heN]; exact hf
      · rw [List.mem_toFinset, List.mem_filter] at hv
        refine ⟨eN.symm v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
        have hv2 := of_decide_eq_true hv.2
        rw [s5_box_u1_eq] at hv2; simp only [heNs]; exact hv2
    simp only [Fin.cases_succ, Fin.val_succ, ite_true, Bool.false_eq_true, ite_false]
    rw [hcard]; exact h2

private lemma s5_F3A_box_core_W0pos [Fact H3] {d M p q t sr b₁ c₁ Dm d_00 d_start d_end eb0 ec0 u0_box W0_box : ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hMt1 : M + 1 ≤ t) (hMpq : M ≤ p + q - 2) (hDm3 : 3 ≤ Dm)
    (b_cur c_in : List S5Item) (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hb_all : ∀ it ∈ b_cur, it.valid true) (hc_all : ∀ it ∈ c_in, it.valid false)
    (hbd_b : ∀ it ∈ b_cur, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm)
    (hbd_c : ∀ it ∈ c_in, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm)
    (js je : Fin (M - 1)) (d_int eb_int ec_int : List ℕ)
    (hdil : d_int.length = M - 1) (hebl : eb_int.length = M - 1) (hecl : ec_int.length = M - 1)
    (hd_tot : d_00 + d_start + d_end + d_int.sum = sr)
    (hb0_eq : 3 + d_00 + d_start + eb0 = (b_cur[0]'(s5_lt0 hblen hM3)).deg)
    (hc0_eq : 3 + d_00 + d_end + ec0 = (c_in[0]'(s5_lt0 hclen hM3)).deg)
    (hpt : ∀ i (hi : i < M - 1),
      2 + d_int[i]'(hdil.symm ▸ hi) + (if i = je.val then d_end else 0) + eb_int[i]'(hebl.symm ▸ hi) =
        (b_cur[i + 1]'(s5_succ_lt hblen hi)).deg ∧
      2 + d_int[i]'(hdil.symm ▸ hi) + (if i = js.val then d_start else 0) + ec_int[i]'(hecl.symm ▸ hi) =
        (c_in[i + 1]'(s5_succ_lt hclen hi)).deg)
    (heb_tot : eb0 + eb_int.sum = c₁) (hec_tot : ec0 + ec_int.sum = b₁)
    (hjs_ne : 0 < d_start → 0 < d_end → js ≠ je)
    (hsum_f : p + q + t = (2 * M + 1) + s5ItemsDF b_cur + s5ItemsDF c_in + b₁ + c₁)
    (hu0_ge : Dm - 2 ≤ u0_box) (hW0_pos : 1 ≤ W0_box)
    (hW0u0_eq : W0_box + u0_box = (eb0 + ec0) +
      (((b_cur[0]'(s5_lt0 hblen hM3)).ops ++ (c_in[0]'(s5_lt0 hclen hM3)).ops).filter (fun op => decide (s5OpDF op = 1))).length)
    (hCap0_ge : Dm + u0_box ≤ (eb0 + ec0) +
      (((b_cur[0]'(s5_lt0 hblen hM3)).ops ++ (c_in[0]'(s5_lt0 hclen hM3)).ops).filter (fun op => decide (s5OpDF op = 1))).length +
      ((List.finRange (M - 1)).map (fun u : Fin (M - 1) =>
        (eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)) +
        (((b_cur[u.val + 1]'(s5_succ_lt hblen u.isLt)).ops ++ (c_in[u.val + 1]'(s5_succ_lt hclen u.isLt)).ops).filter
          (fun op => decide (s5OpDF op = 1))).length)).sum)
    (hO_ub : ∀ u : Fin (M - 1),
      let ops0 := ((b_cur[0]'(s5_lt0 hblen hM3)).ops ++ (c_in[0]'(s5_lt0 hclen hM3)).ops).filter (fun op => decide (2 ≤ s5OpDF op))
      let O0_eff := (ops0.map s5OpDF).sum + (u0_box - (Dm - 2))
      let opsu := ((b_cur[u.val + 1]'(s5_succ_lt hblen u.isLt)).ops ++ (c_in[u.val + 1]'(s5_succ_lt hclen u.isLt)).ops).filter (fun op => decide (2 ≤ s5OpDF op))
      (opsu.map s5OpDF).sum ≤ O0_eff + Dm ∨
      ((opsu.map s5OpDF).sum ≤ O0_eff + Dm + 2 ∧ ∃ op ∈ opsu, s5OpDF op = 2))
    (hcost_leB : ∀ u : Fin (M - 1),
      1 + ((b_cur[u.val + 1]'(s5_succ_lt hblen u.isLt)).dF + (c_in[u.val + 1]'(s5_succ_lt hclen u.isLt)).dF) +
        (eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)) ≤ (t - M) + q - 1)
    (hd : d = p + q + t + sr + s5ItemsDS b_cur + s5ItemsDS c_in) :
    S5Dmge3Cert (d) (p) (q) (t) (sr) (b₁) (c₁) (b_cur : Multiset S5Item) (c_in : Multiset S5Item) := by
  have hn2 : (M - 3) + 2 = M - 1 := by clear * - hM3; omega
  let eN : Fin ((M - 3) + 2) ≃ Fin (M - 1) := finCongr hn2
  have heN : ∀ u : Fin ((M - 3) + 2), (eN u).val = u.val := fun _ => rfl
  refine s5_box_bridge_cert hM3 hp2 hpq hq3 hqt hMt1 hMpq hDm3 b_cur c_in hblen hclen
    hb_all hc_all hbd_b hbd_c js je d_int eb_int ec_int hdil hebl hecl hd_tot hb0_eq hc0_eq hpt
    heb_tot hec_tot hjs_ne hsum_f hcost_leB (Or.inr ⟨u0_box, hu0_ge, ?_, ?_, ?_⟩) hd
  · simp only [Fin.cases_zero, Fin.val_zero, ite_true, Bool.false_eq_true, ite_false]
    rw [s5_box_u1_eq] at hW0u0_eq; clear * - hW0_pos hW0u0_eq; omega
  · rw [Fin.sum_univ_succ]
    simp only [Fin.cases_zero, Fin.cases_succ, Fin.val_zero, Fin.val_succ, ite_true, Bool.false_eq_true, ite_false]
    have hsum_tail : (∑ u : Fin ((M - 3) + 2),
        (eb_int[u.val]'(by clear * - hebl hM3 u; omega) + ec_int[u.val]'(by clear * - hecl hM3 u; omega) +
          (((b_cur[u.val + 1]'(by clear * - hblen hM3 u; omega)).ops.map s5OpDF).count 1 +
           ((c_in[u.val + 1]'(by clear * - hclen hM3 u; omega)).ops.map s5OpDF).count 1))) =
        ((List.finRange (M - 1)).map (fun u : Fin (M - 1) =>
          (eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)) +
          (((b_cur[u.val + 1]'(s5_succ_lt hblen u.isLt)).ops ++ (c_in[u.val + 1]'(s5_succ_lt hclen u.isLt)).ops).filter
            (fun op => decide (s5OpDF op = 1))).length)).sum := by
      have h1 : ∀ (f : Fin (M - 1) → ℕ), ((List.finRange (M - 1)).map f).sum = ∑ u : Fin (M - 1), f u := fun f => by
        rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp); intro i hi _; simp
      rw [h1, ← Equiv.sum_comp eN]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      simp only [s5_box_u1_eq, heN]
    rw [s5_box_u1_eq, ← hsum_tail] at hCap0_ge; exact hCap0_ge
  · intro u
    have hu := hO_ub (eN u)
    dsimp only at hu ⊢
    rw [s5_box_o2_eq, s5_box_o2_eq, s5_box_has2_iff] at hu
    simpa only [Fin.val_zero, Fin.val_succ, heN, ite_true, Bool.false_eq_true, ite_false] using hu


variable [Fact H3]


private lemma s5_F3A_dmge3_close_alloc {d M p q t sr b₁ c₁ Dm d_00 d_start d_end eb0 ec0 : ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hMt1 : M + 1 ≤ t) (hMpq : M ≤ p + q - 2) (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁) (hDm3 : 3 ≤ Dm)
    (b_cur c_in : List S5Item) (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hb_all : ∀ it ∈ b_cur, it.valid true) (hc_all : ∀ it ∈ c_in, it.valid false)
    (hb_op1 : ∀ it ∈ b_cur, ∀ op ∈ it.ops, s5OpDF op = 1)
    (hc_ops : ∀ it ∈ c_in, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm)
    (hb_d2 : ∀ z ∈ b_cur, z.deg = 2 → z.dF = 0 ∨ ∃ w ∈ b_cur.erase z, z.dF ≤ w.dF + 1)
    (hCap0 : Dm + max (Dm - 2) ((b_cur[0]'(s5_lt0 hblen hM3)).dF + (c_in[0]'(s5_lt0 hclen hM3)).u1) ≤
      b₁ + c₁ + s5ItemsDF b_cur + s5ItemsU1 c_in)
    (hCap_df : 3 * Dm - 2 ≤ b₁ + c₁ + s5ItemsDF b_cur + s5ItemsDF c_in)
    (hDm_ex : Dm ≤ s5ItemsDF c_in)
    (hO_dom : ∀ u : Fin (M - 1),
      ((c_in[u.val + 1]'(s5_succ_lt hclen u.isLt)).dF ≤ (c_in[0]'(s5_lt0 hclen hM3)).dF + Dm ∨
        ((c_in[u.val + 1]'(s5_succ_lt hclen u.isLt)).deg = 2 ∧
          s5ItemO (c_in[u.val + 1]'(s5_succ_lt hclen u.isLt)) = 0 ∧
          2 * (c_in[u.val + 1]'(s5_succ_lt hclen u.isLt)).dF + Dm ≤ s5ItemsDF c_in + 1)) ∧
      (Dm - 2 ≤ (b_cur[0]'(s5_lt0 hblen hM3)).dF ∨
        s5ItemO (c_in[u.val + 1]'(s5_succ_lt hclen u.isLt)) ≤
          s5ItemO (c_in[0]'(s5_lt0 hclen hM3)) +
          (max (Dm - 2) ((b_cur[0]'(s5_lt0 hblen hM3)).dF + (c_in[0]'(s5_lt0 hclen hM3)).u1) - (Dm - 2)) + Dm))
    (hC_tight :
      ((∀ u : Fin (M - 1), 3 ≤ (c_in[u.val + 1]'(s5_succ_lt hclen u.isLt)).deg →
          (c_in[u.val + 1]'(s5_succ_lt hclen u.isLt)).dF ≤ (c_in[0]'(s5_lt0 hclen hM3)).dF) ∧
        Dm + 1 ≤ (c_in[0]'(s5_lt0 hclen hM3)).dF ∧
        ((∃ z ∈ b_cur, z.deg = 2) → ∀ it ∈ c_in, it.deg ≤ (c_in[0]'(s5_lt0 hclen hM3)).deg + 2)) ∨
      (∀ it ∈ c_in, it.deg ≤ (c_in[0]'(s5_lt0 hclen hM3)).deg) ∨
      ((b_cur[0]'(s5_lt0 hblen hM3)).deg = 3 →
        (c_in[0]'(s5_lt0 hclen hM3)).deg = 3 →
        c₁ = 1 → (t - M) + q - 1 < 3 + (s5ItemsDF b_cur - (b_cur[0]'(s5_lt0 hblen hM3)).dF) + (c_in[0]'(s5_lt0 hclen hM3)).dF) ∨
      ((Dm - 1 ≤ (b_cur[0]'(s5_lt0 hblen hM3)).dF + (c_in[0]'(s5_lt0 hclen hM3)).u1 ∧
          (Dm - 1 ≤ (b_cur[0]'(s5_lt0 hblen hM3)).dF ∨
            ∀ u : Fin (M - 1), s5ItemO (c_in[u.val + 1]'(s5_succ_lt hclen u.isLt)) ≤
              s5ItemO (c_in[0]'(s5_lt0 hclen hM3)) +
              ((b_cur[0]'(s5_lt0 hblen hM3)).dF + (c_in[0]'(s5_lt0 hclen hM3)).u1 - 1 - (Dm - 2)) + Dm)) ∨
        4 ≤ (b_cur[0]'(s5_lt0 hblen hM3)).deg ∨
        4 ≤ (c_in[0]'(s5_lt0 hclen hM3)).deg ∨
        (((∀ it ∈ b_cur, 3 ≤ it.deg) ∧ 3 ≤ b₁ + c₁ ∧
          ∀ u : Fin (M - 1), 3 ≤ (c_in[u.val + 1]'(s5_succ_lt hclen u.isLt)).deg →
            (c_in[u.val + 1]'(s5_succ_lt hclen u.isLt)).dF ≤ (c_in[0]'(s5_lt0 hclen hM3)).dF) ∨
        (∃ u1 u2 : Fin (M - 1), u1 ≠ u2 ∧
          1 ≤ (b_cur[u1.val + 1]'(s5_succ_lt hblen u1.isLt)).dF ∧
          1 ≤ (b_cur[u2.val + 1]'(s5_succ_lt hblen u2.isLt)).dF))))
    (hdom_or_strict : (∀ it ∈ b_cur, it.deg ≤ (b_cur[0]'(s5_lt0 hblen hM3)).deg) ∨
      ((Dm - 1 ≤ (b_cur[0]'(s5_lt0 hblen hM3)).dF + (c_in[0]'(s5_lt0 hclen hM3)).u1 ∧
          (Dm - 1 ≤ (b_cur[0]'(s5_lt0 hblen hM3)).dF ∨
            ∀ u : Fin (M - 1), s5ItemO (c_in[u.val + 1]'(s5_succ_lt hclen u.isLt)) ≤
              s5ItemO (c_in[0]'(s5_lt0 hclen hM3)) +
              ((b_cur[0]'(s5_lt0 hblen hM3)).dF + (c_in[0]'(s5_lt0 hclen hM3)).u1 - 1 - (Dm - 2)) + Dm)) ∨
        4 ≤ (b_cur[0]'(s5_lt0 hblen hM3)).deg ∨
        4 ≤ (c_in[0]'(s5_lt0 hclen hM3)).deg ∨
        (((∀ it ∈ b_cur, 3 ≤ it.deg) ∧ 3 ≤ b₁ + c₁ ∧
          ∀ u : Fin (M - 1), 3 ≤ (c_in[u.val + 1]'(s5_succ_lt hclen u.isLt)).deg →
            (c_in[u.val + 1]'(s5_succ_lt hclen u.isLt)).dF ≤ (c_in[0]'(s5_lt0 hclen hM3)).dF) ∨
        (∃ u1 u2 : Fin (M - 1), u1 ≠ u2 ∧
          1 ≤ (b_cur[u1.val + 1]'(s5_succ_lt hblen u1.isLt)).dF ∧
          1 ≤ (b_cur[u2.val + 1]'(s5_succ_lt hblen u2.isLt)).dF))))
    (hub_b : 3 + sr + s5ItemsDF b_cur ≤ M + b₁)
    (hna3 : ¬ ((∀ it ∈ b_cur, it.deg = 3) ∧ (∀ it ∈ c_in, it.deg = 3) ∧ sr = M - 2 ∧ b₁ = 1 ∧ c₁ = 1))
    (js je : Fin (M - 1)) (d_int eb_int ec_int : List ℕ)
    (hdil : d_int.length = M - 1) (hebl : eb_int.length = M - 1) (hecl : ec_int.length = M - 1)
    (hDm_hub : Dm - 2 ≤ (b_cur[0]'(s5_lt0 hblen hM3)).dF + (c_in[0]'(s5_lt0 hclen hM3)).u1 ∨
      (Dm - 2 ≤ (eb0 + ec0) + (b_cur[0]'(s5_lt0 hblen hM3)).dF + (c_in[0]'(s5_lt0 hclen hM3)).u1 ∧
        (Dm - 1 ≤ (eb0 + ec0) + (b_cur[0]'(s5_lt0 hblen hM3)).dF + (c_in[0]'(s5_lt0 hclen hM3)).u1 ∨
          ∃ u1 u2 : Fin (M - 1), u1 ≠ u2 ∧
            1 ≤ (eb_int[u1.val]'(hebl.symm ▸ u1.isLt) + ec_int[u1.val]'(hecl.symm ▸ u1.isLt)) +
              (b_cur[u1.val + 1]'(s5_succ_lt hblen u1.isLt)).dF + (c_in[u1.val + 1]'(s5_succ_lt hclen u1.isLt)).u1 ∧
            1 ≤ (eb_int[u2.val]'(hebl.symm ▸ u2.isLt) + ec_int[u2.val]'(hecl.symm ▸ u2.isLt)) +
              (b_cur[u2.val + 1]'(s5_succ_lt hblen u2.isLt)).dF + (c_in[u2.val + 1]'(s5_succ_lt hclen u2.isLt)).u1)))
    (hd_tot : d_00 + d_start + d_end + d_int.sum = sr)
    (hb0_eq : 3 + d_00 + d_start + eb0 = (b_cur[0]'(s5_lt0 hblen hM3)).deg)
    (hc0_eq : 3 + d_00 + d_end + ec0 = (c_in[0]'(s5_lt0 hclen hM3)).deg)
    (hpt : ∀ i (hi : i < M - 1),
      2 + d_int[i]'(hdil.symm ▸ hi) + (if i = je.val then d_end else 0) + eb_int[i]'(hebl.symm ▸ hi) =
        (b_cur[i + 1]'(s5_succ_lt hblen hi)).deg ∧
      2 + d_int[i]'(hdil.symm ▸ hi) + (if i = js.val then d_start else 0) + ec_int[i]'(hecl.symm ▸ hi) =
        (c_in[i + 1]'(s5_succ_lt hclen hi)).deg)
    (heb_tot : eb0 + eb_int.sum = c₁) (hec_tot : ec0 + ec_int.sum = b₁)
    (hjs_ne : 0 < d_start → 0 < d_end → js ≠ je)
    (hxor_all : 0 < d_00 + d_start + d_end → ∀ i (hi : i < M - 1),
      eb_int[i]'(hebl.symm ▸ hi) = 0 ∨ ec_int[i]'(hecl.symm ▸ hi) = 0)
    (hsum_f : p + q + t = (2 * M + 1) + s5ItemsDF b_cur + s5ItemsDF c_in + b₁ + c₁)
    (hcost_leB : ∀ u : Fin (M - 1),
      1 + ((b_cur[u.val + 1]'(s5_succ_lt hblen u.isLt)).dF + (c_in[u.val + 1]'(s5_succ_lt hclen u.isLt)).dF) +
        (eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)) ≤ (t - M) + q - 1)
    (hd : d = p + q + t + sr + s5ItemsDS b_cur + s5ItemsDS c_in) :
    S5Dmge3Cert (d) (p) (q) (t) (sr) (b₁) (c₁) (b_cur : Multiset S5Item) (c_in : Multiset S5Item) := by
  have hb_u1_eq : ∀ it ∈ b_cur, (it.ops.filter (fun op => decide (s5OpDF op = 1))).length = it.dF :=
    fun it hit => (s5Item_u1_only_O0 it (hb_op1 it hit)).2
  have hb_gt1_0 : ∀ it ∈ b_cur, ((it.ops.filter (fun op => decide (2 ≤ s5OpDF op))).map s5OpDF).sum = 0 :=
    fun it hit => (s5Item_u1_only_O0 it (hb_op1 it hit)).1
  have hc_split : ∀ it ∈ c_in,
      ((it.ops.filter (fun op => decide (2 ≤ s5OpDF op))).map s5OpDF).sum +
        (it.ops.filter (fun op => decide (s5OpDF op = 1))).length = it.dF := fun it hit => by
    have h := s5Item_dF_eq_u1_add_O it (fun op hop => (hc_ops it hit op hop).1)
    dsimp only [S5Item.u1, s5ItemU1, s5ItemO] at h; clear * - h; omega
  have hbd_b : ∀ it ∈ b_cur, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm := fun it hit op hop => by
    have h := hb_op1 it hit op hop; clear * - h hDm3; omega
  have hmap_fr : ∀ {n : ℕ} (f : Fin n → ℕ), ((List.finRange n).map f).sum = ∑ u : Fin n, f u := by
    intro n f; rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem <;> simp
  have hcap_sum : ∀ (b' : List S5Item) (hb'l : b'.length = M) (hb'ms : (b' : Multiset S5Item) = (b_cur : Multiset S5Item))
      (ebi' eci' : List ℕ) (hebl' : ebi'.length = M - 1) (hecl' : eci'.length = M - 1),
      eb0 + ebi'.sum = c₁ → ec0 + eci'.sum = b₁ →
      (eb0 + ec0) +
        (((b'[0]'(by clear * - hM3 hb'l; omega)).ops ++ (c_in[0]'(s5_lt0_len hclen hM3)).ops).filter (fun op => decide (s5OpDF op = 1))).length +
        ((List.finRange (M - 1)).map (fun u : Fin (M - 1) =>
          (ebi'[u.val]'(hebl'.symm ▸ u.isLt) + eci'[u.val]'(hecl'.symm ▸ u.isLt)) +
          (((b'[u.val + 1]'(by clear * - u hb'l; omega)).ops ++ (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops).filter
            (fun op => decide (s5OpDF op = 1))).length)).sum =
      b₁ + c₁ + s5ItemsDF b_cur + s5ItemsU1 c_in := by
    intro b' hb'l hb'ms ebi' eci' hebl' hecl' hebt' hect'
    have hb'_sub : ∀ it ∈ b', it ∈ b_cur := fun it hit => Multiset.mem_coe.mp (hb'ms ▸ Multiset.mem_coe.mpr hit)
    have hms_df : s5ItemsDF b' = s5ItemsDF b_cur := by simpa [s5ItemsDF] using congrArg (fun m : Multiset S5Item => (m.map S5Item.dF).sum) hb'ms
    have hLsum : ∀ (L : List ℕ) (hL : L.length = M - 1), L.sum = ((List.finRange (M - 1)).map (fun u : Fin (M - 1) => L[u.val]'(by clear * - u hL; omega))).sum := by
      intro L hL; rw [hmap_fr, ← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hL]); intro i hi _; simp
    have hsp_b : ((b'[0]'(by clear * - hM3 hb'l; omega)).ops.filter (fun op => decide (s5OpDF op = 1))).length +
        ((List.finRange (M - 1)).map (fun u : Fin (M - 1) => ((b'[u.val + 1]'(by clear * - u hb'l; omega)).ops.filter (fun op => decide (s5OpDF op = 1))).length)).sum =
        s5ItemsDF b' := by
      rw [hb_u1_eq _ (hb'_sub _ (List.getElem_mem _))]
      have hmap : (List.finRange (M - 1)).map (fun u : Fin (M - 1) => ((b'[u.val + 1]'(by clear * - u hb'l; omega)).ops.filter (fun op => decide (s5OpDF op = 1))).length) =
          (List.finRange (M - 1)).map (fun u : Fin (M - 1) => (b'[u.val + 1]'(by clear * - u hb'l; omega)).dF) :=
        List.map_congr_left (fun u _ => hb_u1_eq _ (hb'_sub _ (List.getElem_mem _)))
      rw [hmap]; cases b' with | nil => simp at hb'l; clear * - hb'l hM3; omega | cons a tl =>
        simp only [s5ItemsDF, List.map_cons, List.sum_cons, List.getElem_cons_zero]
        congr 1; rw [hmap_fr, ← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp at hb'l ⊢; clear * - hb'l; omega)
        intro i hi _; simp [List.getElem_cons_succ]
    have hsp_c : ((c_in[0]'(s5_lt0_len hclen hM3)).ops.filter (fun op => decide (s5OpDF op = 1))).length +
        ((List.finRange (M - 1)).map (fun u : Fin (M - 1) => ((c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops.filter (fun op => decide (s5OpDF op = 1))).length)).sum =
        s5ItemsU1 c_in := by
      cases c_in with | nil => simp at hclen; clear * - hclen hM3; omega | cons a tl =>
        simp only [s5ItemsU1, s5ItemU1, List.map_cons, List.sum_cons, List.getElem_cons_zero]
        congr 1; rw [hmap_fr, ← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp at hclen ⊢; clear * - hclen; omega)
        intro i hi _; simp [List.getElem_cons_succ, s5ItemU1]
    have htot : ((List.finRange (M - 1)).map (fun u : Fin (M - 1) =>
        (ebi'[u.val]'(hebl'.symm ▸ u.isLt) + eci'[u.val]'(hecl'.symm ▸ u.isLt)) +
        (((b'[u.val + 1]'(by clear * - u hb'l; omega)).ops ++ (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops).filter
          (fun op => decide (s5OpDF op = 1))).length)).sum =
        ebi'.sum + eci'.sum +
        ((List.finRange (M - 1)).map (fun u : Fin (M - 1) => ((b'[u.val + 1]'(by clear * - u hb'l; omega)).ops.filter (fun op => decide (s5OpDF op = 1))).length)).sum +
        ((List.finRange (M - 1)).map (fun u : Fin (M - 1) => ((c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops.filter (fun op => decide (s5OpDF op = 1))).length)).sum := by
      rw [hLsum ebi' hebl', hLsum eci' hecl', hmap_fr, hmap_fr, hmap_fr, hmap_fr, hmap_fr]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun u _ => by simp only [List.filter_append, List.length_append]; clear * - ; omega)
    rw [List.filter_append, List.length_append, htot]
    clear * - hms_df hsp_b hsp_c hebt' hect'; omega
  have hrun_core : ∀ (b' : List S5Item) (hb'l : b'.length = M) (hb'ms : (b' : Multiset S5Item) = (b_cur : Multiset S5Item))
      (hb'0 : b'[0]'(by clear * - hM3 hb'l; omega) = b_cur[0]'(s5_lt0_len hblen hM3))
      (di' ebi' eci' : List ℕ) (hdil' : di'.length = M - 1) (hebl' : ebi'.length = M - 1) (hecl' : eci'.length = M - 1),
      d_00 + d_start + d_end + di'.sum = sr →
      (∀ i (hi : i < M - 1),
        2 + di'[i]'(hdil'.symm ▸ hi) + (if i = je.val then d_end else 0) + ebi'[i]'(hebl'.symm ▸ hi) =
          (b'[i + 1]'(by clear * - hi hb'l; omega)).deg ∧
        2 + di'[i]'(hdil'.symm ▸ hi) + (if i = js.val then d_start else 0) + eci'[i]'(hecl'.symm ▸ hi) =
          (c_in[i + 1]'(s5_lt_succ_len hclen hi)).deg) →
      eb0 + ebi'.sum = c₁ → ec0 + eci'.sum = b₁ →
      (∀ u : Fin (M - 1), 1 + ((b'[u.val + 1]'(by clear * - u hb'l; omega)).dF + (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).dF) +
        (ebi'[u.val]'(hebl'.symm ▸ u.isLt) + eci'[u.val]'(hecl'.symm ▸ u.isLt)) ≤ (t - M) + q - 1) →
      ((eb0 + ec0) + (((b'[0]'(by clear * - hM3 hb'l; omega)).ops ++ (c_in[0]'(s5_lt0_len hclen hM3)).ops).filter (fun op => decide (s5OpDF op = 1))).length ≤
        max (Dm - 2) (((b'[0]'(by clear * - hM3 hb'l; omega)).ops ++ (c_in[0]'(s5_lt0_len hclen hM3)).ops).filter (fun op => decide (s5OpDF op = 1))).length →
        ∃ u1 u2 : Fin (M - 1), u1 ≠ u2 ∧
          1 ≤ (ebi'[u1.val]'(hebl'.symm ▸ u1.isLt) + eci'[u1.val]'(hecl'.symm ▸ u1.isLt)) +
            (((b'[u1.val + 1]'(by clear * - u1 hb'l; omega)).ops ++ (c_in[u1.val + 1]'(s5_lt_succ_len hclen u1.isLt)).ops).filter (fun op => decide (s5OpDF op = 1))).length ∧
          1 ≤ (ebi'[u2.val]'(hebl'.symm ▸ u2.isLt) + eci'[u2.val]'(hecl'.symm ▸ u2.isLt)) +
            (((b'[u2.val + 1]'(by clear * - u2 hb'l; omega)).ops ++ (c_in[u2.val + 1]'(s5_lt_succ_len hclen u2.isLt)).ops).filter (fun op => decide (s5OpDF op = 1))).length) →
      S5Dmge3Cert (d) (p) (q) (t) (sr) (b₁) (c₁) (b_cur : Multiset S5Item) (c_in : Multiset S5Item) := by
    intro b' hb'l hb'ms hb'0 di' ebi' eci' hdil' hebl' hecl' hdt' hpt' hebt' hect' hcost' h2wu_ex
    have hb'_sub : ∀ it ∈ b', it ∈ b_cur := fun it hit => Multiset.mem_coe.mp (hb'ms ▸ Multiset.mem_coe.mpr hit)
    have hms_w : s5ItemsWMs b' = s5ItemsWMs b_cur := by simpa [s5ItemsWMs] using congrArg (fun m : Multiset S5Item => m.map (fun it => it.deg + it.dbw)) hb'ms
    have hms_be : s5ItemsBExt b' = s5ItemsBExt b_cur := by simpa [s5ItemsBExt] using congrArg (fun m : Multiset S5Item => (m.map S5Item.bExt).sum) hb'ms
    have hms_ce : s5ItemsCExt b' = s5ItemsCExt b_cur := by simpa [s5ItemsCExt] using congrArg (fun m : Multiset S5Item => (m.map S5Item.cExt).sum) hb'ms
    have hms_df : s5ItemsDF b' = s5ItemsDF b_cur := by simpa [s5ItemsDF] using congrArg (fun m : Multiset S5Item => (m.map S5Item.dF).sum) hb'ms
    have hms_ds : s5ItemsDS b' = s5ItemsDS b_cur := by simpa [s5ItemsDS] using congrArg (fun m : Multiset S5Item => (m.map S5Item.ds).sum) hb'ms
    have hu0_raw_eq : (((b'[0]'(by clear * - hM3 hb'l; omega)).ops ++ (c_in[0]'(s5_lt0_len hclen hM3)).ops).filter (fun op => decide (s5OpDF op = 1))).length =
        (b_cur[0]'(s5_lt0_len hblen hM3)).dF + (c_in[0]'(s5_lt0_len hclen hM3)).u1 := by
      rw [List.filter_append, List.length_append, hb'0, hb_u1_eq _ (List.getElem_mem _)]; rfl
    have hW0u0 : Dm - 2 ≤ (eb0 + ec0) +
        (((b'[0]'(by clear * - hM3 hb'l; omega)).ops ++ (c_in[0]'(s5_lt0_len hclen hM3)).ops).filter (fun op => decide (s5OpDF op = 1))).length := by
      rw [hu0_raw_eq]; rcases hDm_hub with h | ⟨h, _⟩ <;> (clear * - h; omega)
    have hCap0' : Dm + max (Dm - 2)
        (((b'[0]'(by clear * - hM3 hb'l; omega)).ops ++ (c_in[0]'(s5_lt0_len hclen hM3)).ops).filter (fun op => decide (s5OpDF op = 1))).length ≤
        (eb0 + ec0) +
        (((b'[0]'(by clear * - hM3 hb'l; omega)).ops ++ (c_in[0]'(s5_lt0_len hclen hM3)).ops).filter (fun op => decide (s5OpDF op = 1))).length +
        ((List.finRange (M - 1)).map (fun u : Fin (M - 1) =>
          (ebi'[u.val]'(hebl'.symm ▸ u.isLt) + eci'[u.val]'(hecl'.symm ▸ u.isLt)) +
          (((b'[u.val + 1]'(by clear * - u hb'l; omega)).ops ++ (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops).filter
            (fun op => decide (s5OpDF op = 1))).length)).sum := by
      rw [hcap_sum b' hb'l hb'ms ebi' eci' hebl' hecl' hebt' hect', hu0_raw_eq]; exact hCap0
    have hO_ub : ∀ u : Fin (M - 1),
        let ops0 := ((b'[0]'(by clear * - hM3 hb'l; omega)).ops ++ (c_in[0]'(s5_lt0_len hclen hM3)).ops).filter (fun op => decide (2 ≤ s5OpDF op))
        let u0_raw := (((b'[0]'(by clear * - hM3 hb'l; omega)).ops ++ (c_in[0]'(s5_lt0_len hclen hM3)).ops).filter (fun op => decide (s5OpDF op = 1))).length
        let O0_eff := (ops0.map s5OpDF).sum + (max (Dm - 2) u0_raw - (Dm - 2))
        let opsu := ((b'[u.val + 1]'(by clear * - u hb'l; omega)).ops ++ (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops).filter (fun op => decide (2 ≤ s5OpDF op))
        (opsu.map s5OpDF).sum ≤ O0_eff + Dm ∨ ((opsu.map s5OpDF).sum ≤ O0_eff + Dm + 2 ∧ ∃ op ∈ opsu, s5OpDF op = 2) := by
      intro u ops0 u0_raw O0_eff opsu; left
      have h0_sp := hc_split _ (List.getElem_mem (l := c_in) (n := 0) (by clear * - hM3 hclen; omega))
      have hu_sp := hc_split _ (List.getElem_mem (l := c_in) (n := u.val + 1) (by clear * - u hclen; omega))
      have hO0_eq : (ops0.map s5OpDF).sum = (((c_in[0]'(s5_lt0_len hclen hM3)).ops.filter (fun op => decide (2 ≤ s5OpDF op))).map s5OpDF).sum := by
        dsimp only [ops0]; rw [List.filter_append, List.map_append, List.sum_append, hb_gt1_0 _ (hb'_sub _ (List.getElem_mem _)), zero_add]
      have hOu_eq : (opsu.map s5OpDF).sum = (((c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops.filter (fun op => decide (2 ≤ s5OpDF op))).map s5OpDF).sum := by
        dsimp only [opsu]; rw [List.filter_append, List.map_append, List.sum_append, hb_gt1_0 _ (hb'_sub _ (List.getElem_mem _)), zero_add]
      have hu0_eq : u0_raw = (b_cur[0]'(s5_lt0_len hblen hM3)).dF +
          ((c_in[0]'(s5_lt0_len hclen hM3)).ops.filter (fun op => decide (s5OpDF op = 1))).length := by
        dsimp only [u0_raw]; rw [List.filter_append, List.length_append, hb'0, hb_u1_eq _ (List.getElem_mem _)]
      rcases (hO_dom u).2 with hDm_b0 | hO_ok
      · rcases (hO_dom u).1 with hdom | ⟨_, hO0, _⟩
        · dsimp only [O0_eff]; rw [hO0_eq, hOu_eq, hu0_eq]; clear * - h0_sp hu_sp hDm_b0 hdom; omega
        · dsimp only [O0_eff]; rw [hOu_eq]; dsimp only [s5ItemO] at hO0; clear * - hO0; omega
      · dsimp only [O0_eff]; rw [hO0_eq, hOu_eq, hu0_eq]; simpa only [s5ItemO, S5Item.u1, s5ItemU1] using hO_ok
    rw [← hb'ms]
    exact s5_originA1_F3_box_core (d := d) hM3 hp2 hpq hq3 hqt hMt1 hMpq hDm3 b' c_in hb'l hclen
        (fun it hit => hb_all it (hb'_sub it hit)) hc_all (fun it hit => hbd_b it (hb'_sub it hit)) hc_ops
        js je di' ebi' eci' hdil' hebl' hecl' hdt' (by rw [hb'0]; exact hb0_eq) hc0_eq hpt' hebt' hect' hjs_ne
        (by rw [hms_df]; exact hsum_f) hW0u0 hCap0' hO_ub hcost' (fun htight => by
          rcases h2wu_ex htight with ⟨u1, u2, hne, h1, h2⟩
          let pred : Fin (M - 1) → Bool := fun u =>
            decide (1 ≤ (ebi'[u.val]'(hebl'.symm ▸ u.isLt) + eci'[u.val]'(hecl'.symm ▸ u.isLt)) +
              (((b'[u.val + 1]'(by clear * - u hb'l; omega)).ops ++ (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops).filter
                (fun op => decide (s5OpDF op = 1))).length)
          have hnd : ((List.finRange (M - 1)).filter pred).Nodup := (List.nodup_finRange _).filter _
          rw [← List.toFinset_card_of_nodup hnd]
          have hsub : ({u1, u2} : Finset (Fin (M - 1))) ⊆ ((List.finRange (M - 1)).filter pred).toFinset := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and, pred, decide_eq_true_eq]
            rcases hx with rfl | rfl; exact h1; exact h2
          have := Finset.card_le_card hsub; rw [Finset.card_pair hne] at this; exact this)
        (by rw [hms_ds]; exact hd)
  by_cases hnot_tight : ¬ ((eb0 + ec0) + (((b_cur[0]'(s5_lt0_len hblen hM3)).ops ++ (c_in[0]'(s5_lt0_len hclen hM3)).ops).filter (fun op => decide (s5OpDF op = 1))).length ≤
        max (Dm - 2) (((b_cur[0]'(s5_lt0_len hblen hM3)).ops ++ (c_in[0]'(s5_lt0_len hclen hM3)).ops).filter (fun op => decide (s5OpDF op = 1))).length) ∨
      ∃ u1 u2 : Fin (M - 1), u1 ≠ u2 ∧
        1 ≤ (eb_int[u1.val]'(hebl.symm ▸ u1.isLt) + ec_int[u1.val]'(hecl.symm ▸ u1.isLt)) +
          (((b_cur[u1.val + 1]'(s5_lt_succ_len hblen u1.isLt)).ops ++ (c_in[u1.val + 1]'(s5_lt_succ_len hclen u1.isLt)).ops).filter (fun op => decide (s5OpDF op = 1))).length ∧
        1 ≤ (eb_int[u2.val]'(hebl.symm ▸ u2.isLt) + ec_int[u2.val]'(hecl.symm ▸ u2.isLt)) +
          (((b_cur[u2.val + 1]'(s5_lt_succ_len hblen u2.isLt)).ops ++ (c_in[u2.val + 1]'(s5_lt_succ_len hclen u2.isLt)).ops).filter (fun op => decide (s5OpDF op = 1))).length
  · exact hrun_core b_cur hblen rfl rfl d_int eb_int ec_int hdil hebl hecl hd_tot hpt heb_tot hec_tot hcost_leB
      (fun htight => hnot_tight.resolve_left (fun h => h htight))
  · push Not at hnot_tight
    rcases hnot_tight with ⟨htight, hno2⟩
    have hu0_cur_eq : (((b_cur[0]'(s5_lt0_len hblen hM3)).ops ++ (c_in[0]'(s5_lt0_len hclen hM3)).ops).filter (fun op => decide (s5OpDF op = 1))).length =
        (b_cur[0]'(s5_lt0_len hblen hM3)).dF + (c_in[0]'(s5_lt0_len hclen hM3)).u1 := by
      rw [List.filter_append, List.length_append, hb_u1_eq _ (List.getElem_mem _)]; rfl
    have hDm_hub0 : Dm - 2 ≤ (b_cur[0]'(s5_lt0_len hblen hM3)).dF + (c_in[0]'(s5_lt0_len hclen hM3)).u1 := by
      rcases hDm_hub with h | ⟨hge, hstr | ⟨u1, u2, hne, h1, h2⟩⟩
      · exact h
      · rw [hu0_cur_eq] at htight; clear * - htight hstr hDm3; omega
      · exfalso
        have h1' : 1 ≤ (eb_int[u1.val]'(hebl.symm ▸ u1.isLt) + ec_int[u1.val]'(hecl.symm ▸ u1.isLt)) +
            (((b_cur[u1.val + 1]'(s5_lt_succ_len hblen u1.isLt)).ops ++ (c_in[u1.val + 1]'(s5_lt_succ_len hclen u1.isLt)).ops).filter (fun op => decide (s5OpDF op = 1))).length := by
          rw [List.filter_append, List.length_append, hb_u1_eq _ (List.getElem_mem _)]; dsimp only [S5Item.u1, s5ItemU1] at h1; clear * - h1; omega
        have h2' : 1 ≤ (eb_int[u2.val]'(hebl.symm ▸ u2.isLt) + ec_int[u2.val]'(hecl.symm ▸ u2.isLt)) +
            (((b_cur[u2.val + 1]'(s5_lt_succ_len hblen u2.isLt)).ops ++ (c_in[u2.val + 1]'(s5_lt_succ_len hclen u2.isLt)).ops).filter (fun op => decide (s5OpDF op = 1))).length := by
          rw [List.filter_append, List.length_append, hb_u1_eq _ (List.getElem_mem _)]; dsimp only [S5Item.u1, s5ItemU1] at h2; clear * - h2; omega
        have := hno2 u1 u2 hne h1'; clear * - this h2'; omega
    have hW0z : eb0 + ec0 = 0 := by
      rw [hu0_cur_eq] at htight; clear * - htight hDm_hub0; omega
    have hclose_strict :
        (Dm - 1 ≤ (b_cur[0]'(s5_lt0 hblen hM3)).dF + (c_in[0]'(s5_lt0 hclen hM3)).u1 ∧
          (Dm - 1 ≤ (b_cur[0]'(s5_lt0 hblen hM3)).dF ∨
            ∀ u : Fin (M - 1), s5ItemO (c_in[u.val + 1]'(s5_succ_lt hclen u.isLt)) ≤
              s5ItemO (c_in[0]'(s5_lt0 hclen hM3)) +
              ((b_cur[0]'(s5_lt0 hblen hM3)).dF + (c_in[0]'(s5_lt0 hclen hM3)).u1 - 1 - (Dm - 2)) + Dm)) →
        S5Dmge3Cert (d) (p) (q) (t) (sr) (b₁) (c₁) (b_cur : Multiset S5Item) (c_in : Multiset S5Item) := by
      rintro ⟨hge1, hO_str⟩
      let u0_b := (b_cur[0]'(s5_lt0_len hblen hM3)).dF + (c_in[0]'(s5_lt0_len hclen hM3)).u1 - 1
      exact s5_F3A_box_core_W0pos (u0_box := u0_b) (W0_box := 1) hM3 hp2 hpq hq3 hqt hMt1 hMpq hDm3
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
          have hO0_eq : ((((b_cur[0]'(s5_lt0 hblen hM3)).ops ++ (c_in[0]'(s5_lt0 hclen hM3)).ops).filter (fun op => decide (2 ≤ s5OpDF op))).map s5OpDF).sum =
              s5ItemO (c_in[0]'(s5_lt0 hclen hM3)) := by
            rw [List.filter_append, List.map_append, List.sum_append, hb_gt1_0 _ (List.getElem_mem _), zero_add]; rfl
          have hOu_eq : ((((b_cur[u.val + 1]'(s5_succ_lt hblen u.isLt)).ops ++ (c_in[u.val + 1]'(s5_succ_lt hclen u.isLt)).ops).filter (fun op => decide (2 ≤ s5OpDF op))).map s5OpDF).sum =
              s5ItemO (c_in[u.val + 1]'(s5_succ_lt hclen u.isLt)) := by
            rw [List.filter_append, List.map_append, List.sum_append, hb_gt1_0 _ (List.getElem_mem _), zero_add]; rfl
          rw [hO0_eq, hOu_eq]
          rcases hO_str with hbdm | hO_u
          · rcases (hO_dom u).1 with hdom | ⟨_, hO0, _⟩
            · dsimp only [s5ItemO, S5Item.u1, s5ItemU1] at h0_sp hu_sp ⊢; clear * - h0_sp hu_sp hbdm hdom hDm3; omega
            · clear * - hO0; omega
          · exact hO_u u)
        hcost_leB hd
    have hDm_sum0 : Dm - 2 ≤ (b_cur[0]'(s5_lt0_len hblen hM3)).dF + (c_in[0]'(s5_lt0_len hclen hM3)).dF := by
      have h0_sp := hc_split _ (List.getElem_mem (l := c_in) (n := 0) (by clear * - hM3 hclen; omega))
      dsimp only [S5Item.u1, s5ItemU1] at hDm_hub0; clear * - hDm_hub0 h0_sp; omega
    have hex_b : ∃ ub : Fin (M - 1), 1 ≤ eb_int[ub.val]'(hebl.symm ▸ ub.isLt) := by
      by_contra h0; push Not at h0
      have hz : eb_int.sum = 0 := List.sum_eq_zero (fun x hx => by
        rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩; have := h0 ⟨i, by clear * - hi hebl; omega⟩; dsimp only at this; clear * - this; omega)
      clear * - hz heb_tot hW0z hc1; omega
    have hex_c : ∃ uc : Fin (M - 1), 1 ≤ ec_int[uc.val]'(hecl.symm ▸ uc.isLt) := by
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
        eb_int[v.val]'(hebl.symm ▸ v.isLt) + ec_int[v.val]'(hecl.symm ▸ v.isLt) = 0 := fun v hv => by
      have := hno2 u0 v hv.symm (by clear * - hu0_b; omega); clear * - this; omega
    have hsum_only : ∀ (L : List ℕ) (hL : L.length = M - 1),
        (∀ v : Fin (M - 1), v ≠ u0 → L[v.val]'(by clear * - v hL; omega) = 0) →
        L.sum = L[u0.val]'(by clear * - u0 hL; omega) := fun L hL hz => by
      have hof : L = List.ofFn (fun k : Fin (M - 1) => L[k.val]'(by clear * - k hL; omega)) := by
        apply List.ext_getElem (by simp [hL]); intro i hi _; simp
      rw [congrArg List.sum hof, List.sum_ofFn, ← Finset.add_sum_erase _ _ (Finset.mem_univ u0)]
      simp [Finset.sum_eq_zero (fun v hv => hz v (Finset.ne_of_mem_erase hv))]
    have heb_u0 : eb_int[u0.val]'(hebl.symm ▸ u0.isLt) = c₁ := by
      have h1 := hsum_only eb_int hebl (fun v hv => by have := hu0_uniq v hv; clear * - this; omega)
      clear * - h1 heb_tot hW0z; omega
    have hec_u0 : ec_int[u0.val]'(hecl.symm ▸ u0.isLt) = b₁ := by
      have h1 := hsum_only ec_int hecl (fun v hv => by have := hu0_uniq v hv; clear * - this; omega)
      clear * - h1 hec_tot hW0z; omega
    have hb0_3 : (b_cur[0]'(s5_lt0_len hblen hM3)).deg = 3 := by clear * - hb0_eq hd_hub0 hW0z; omega
    have hc0_3 : (c_in[0]'(s5_lt0_len hclen hM3)).deg = 3 := by clear * - hc0_eq hd_hub0 hW0z; omega
    have hds_z : d_start = 0 := by clear * - hd_hub0; omega
    have hde_z : d_end = 0 := by clear * - hd_hub0; omega
    have hpt0 : ∀ i (hi : i < M - 1),
        2 + d_int[i]'(hdil.symm ▸ hi) + eb_int[i]'(hebl.symm ▸ hi) = (b_cur[i + 1]'(s5_succ_lt hblen hi)).deg ∧
        2 + d_int[i]'(hdil.symm ▸ hi) + ec_int[i]'(hecl.symm ▸ hi) = (c_in[i + 1]'(s5_succ_lt hclen hi)).deg := fun i hi => by
      have := hpt i hi; simp only [hds_z, hde_z, ite_self, add_zero] at this; exact this
    have hsum_set : ∀ (L : List ℕ) (idx : ℕ) (hidx : idx < L.length) (val : ℕ),
        (L.set idx val).sum + L[idx]'hidx = L.sum + val := by
      intro L; induction L with
      | nil => intro _ h; simp at h
      | cons a r ih =>
        intro idx hidx val; cases idx with
        | zero => simp; clear * - ; omega
        | succ k => have h := ih k (by simp at hidx; clear * - hidx; omega) val; simp only [List.set_cons_succ, List.sum_cons, List.getElem_cons_succ]; clear * - h; omega
    have hsum0_v : ∀ (L : List S5Item) (hL : L.length = M) (v : Fin (M - 1)),
        (L[0]'(s5_lt0_len hL hM3)).dF + (L[v.val + 1]'(s5_lt_succ_len hL v.isLt)).dF ≤ s5ItemsDF L := fun L hL v => by
      cases L with
      | nil => simp at hL; clear * - hL hM3; omega
      | cons a tl =>
        simp only [s5ItemsDF, List.map_cons, List.sum_cons, List.getElem_cons_zero, List.getElem_cons_succ]
        have := List.le_sum_of_mem (List.mem_map_of_mem (f := S5Item.dF) (List.getElem_mem (l := tl) (n := v.val) (by simp at hL; clear * - hL v; omega))); clear * - this; omega
    rcases hdom_or_strict with hb_dom | (hstr | h4b | h4c | ⟨hb_ge3, hE3, hCu3_dom⟩ | ⟨u1, u2, hne12, hu1d, hu2d⟩)
    · have hc1_eq1 : c₁ = 1 := by
        have hptu := hpt u0.val u0.isLt; have hle := hb_dom _ (List.getElem_mem (n := u0.val + 1) (by clear * - u0 hblen; omega))
        clear * - hptu hle hb0_3 heb_u0 hc1 hd_hub0; omega
      have hdi_u0_0 : d_int[u0.val]'(hdil.symm ▸ u0.isLt) = 0 := by
        have hptu := hpt u0.val u0.isLt; have hle := hb_dom _ (List.getElem_mem (n := u0.val + 1) (by clear * - u0 hblen; omega))
        clear * - hptu hle hb0_3 heb_u0 hc1_eq1 hd_hub0; omega
      have hC_clean_or :
          (((∀ u : Fin (M - 1), 3 ≤ (c_in[u.val + 1]'(s5_succ_lt hclen u.isLt)).deg →
              (c_in[u.val + 1]'(s5_succ_lt hclen u.isLt)).dF ≤ (c_in[0]'(s5_lt0 hclen hM3)).dF) ∧
            Dm + 1 ≤ (c_in[0]'(s5_lt0 hclen hM3)).dF ∧
            ((∃ z ∈ b_cur, z.deg = 2) → ∀ it ∈ c_in, it.deg ≤ (c_in[0]'(s5_lt0 hclen hM3)).deg + 2)) ∨
          (∀ it ∈ c_in, it.deg ≤ (c_in[0]'(s5_lt0 hclen hM3)).deg) ∨
          ((b_cur[0]'(s5_lt0 hblen hM3)).deg = 3 →
            (c_in[0]'(s5_lt0 hclen hM3)).deg = 3 →
            c₁ = 1 → (t - M) + q - 1 < 3 + (s5ItemsDF b_cur - (b_cur[0]'(s5_lt0 hblen hM3)).dF) + (c_in[0]'(s5_lt0 hclen hM3)).dF) ∨
          ((∀ it ∈ b_cur, 3 ≤ it.deg) ∧ 3 ≤ b₁ + c₁ ∧
            ∀ u : Fin (M - 1), 3 ≤ (c_in[u.val + 1]'(s5_succ_lt hclen u.isLt)).deg →
              (c_in[u.val + 1]'(s5_succ_lt hclen u.isLt)).dF ≤ (c_in[0]'(s5_lt0 hclen hM3)).dF)) ∨
          S5Dmge3Cert (d) (p) (q) (t) (sr) (b₁) (c₁) (b_cur : Multiset S5Item) (c_in : Multiset S5Item) := by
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
      by_cases hv_z : ∃ v : Fin (M - 1), v ≠ u0 ∧ d_int[v.val]'(hdil.symm ▸ v.isLt) = 0
      · rcases hv_z with ⟨v, hv_ne, hv_di0⟩
        have hne_val : v.val ≠ u0.val := fun h => hv_ne (Fin.ext h)
        set b_sw := b_cur.swap (u0.val + 1) (v.val + 1)
        have hbsw_l : b_sw.length = M := by simp [b_sw, hblen]
        have hbsw_ms : (b_sw : Multiset S5Item) = (b_cur : Multiset S5Item) := Multiset.coe_eq_coe.mpr (List.swap_perm _ _ _)
        have hbsw_0 : b_sw[0]'(by clear * - hM3 hbsw_l; omega) = b_cur[0]'(s5_lt0_len hblen hM3) :=
          List.getElem_swap_of_ne (by clear * - ; omega) (by clear * - ; omega) _
        have hbsw_u0 : b_sw[u0.val + 1]'(by clear * - u0 hbsw_l; omega) = b_cur[v.val + 1]'(s5_lt_succ_len hblen v.isLt) := by
          dsimp only [b_sw]; rw [List.getElem_swap_left]; rw [dif_pos (by clear * - v hblen; omega)]
        have hbsw_v : b_sw[v.val + 1]'(by clear * - v hbsw_l; omega) = b_cur[u0.val + 1]'(s5_lt_succ_len hblen u0.isLt) := by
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
        have hbv2 : (b_cur[v.val + 1]'(s5_lt_succ_len hblen v.isLt)).deg = 2 := by
          have h := hpt0 v.val v.isLt; have hz := hu0_uniq v hv_ne; clear * - h hz hv_di0; omega
        have hbv_d2 : 2 * (b_cur[v.val + 1]'(s5_lt_succ_len hblen v.isLt)).dF ≤ s5ItemsDF b_cur + 1 := by
          rcases hb_d2 _ (List.getElem_mem _) hbv2 with h0 | ⟨w, hw_er, hzw⟩
          · clear * - h0; omega
          · have hms := Multiset.cons_erase (Multiset.mem_coe.mpr (List.getElem_mem (l := b_cur) (n := v.val + 1) (by clear * - v hblen; omega)))
            have hsum := congrArg (fun m : Multiset S5Item => (m.map S5Item.dF).sum) hms
            simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at hsum
            rw [Multiset.coe_erase, Multiset.map_coe, Multiset.sum_coe] at hsum
            have hwle := List.le_sum_of_mem (List.mem_map_of_mem (f := S5Item.dF) hw_er)
            dsimp only [s5ItemsDF]; clear * - hsum hwle hzw; omega
        have hB0_u0_v : (b_cur[0]'(s5_lt0_len hblen hM3)).dF +
            (b_cur[u0.val + 1]'(s5_lt_succ_len hblen u0.isLt)).dF +
            (b_cur[v.val + 1]'(s5_lt_succ_len hblen v.isLt)).dF ≤ s5ItemsDF b_cur := by
          have h1 : (b_cur.map S5Item.dF).sum = ∑ k : Fin M, (b_cur[k.val]'(by clear * - k hblen; omega)).dF := by
            rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hblen]); intro k hk _; simp
          dsimp only [s5ItemsDF]; rw [h1]
          let f0 : Fin M := ⟨0, by clear * - hM3; omega⟩
          let fu : Fin M := ⟨u0.val + 1, by clear * - u0; omega⟩
          let fv : Fin M := ⟨v.val + 1, by clear * - v; omega⟩
          have hne1 : f0 ≠ fu := fun h => by have := congrArg Fin.val h; simp [f0, fu] at this
          have hne2 : f0 ≠ fv := fun h => by have := congrArg Fin.val h; simp [f0, fv] at this
          have hne3 : fu ≠ fv := fun h => hne_val (by have := congrArg Fin.val h; simp [fu, fv] at this; clear * - this; omega)
          have hle := Finset.sum_le_sum_of_subset (f := fun k : Fin M => (b_cur[k.val]'(by clear * - k hblen; omega)).dF)
            (Finset.subset_univ ({f0, fu, fv} : Finset (Fin M)))
          rw [Finset.sum_insert (by simp [hne1, hne2]), Finset.sum_pair hne3] at hle; dsimp only [f0, fu, fv] at hle; clear * - hle; omega
        have hC0_u0_v : (c_in[0]'(s5_lt0_len hclen hM3)).dF +
            (c_in[u0.val + 1]'(s5_lt_succ_len hclen u0.isLt)).dF +
            (c_in[v.val + 1]'(s5_lt_succ_len hclen v.isLt)).dF ≤ s5ItemsDF c_in := by
          have h1 : (c_in.map S5Item.dF).sum = ∑ k : Fin M, (c_in[k.val]'(by clear * - k hclen; omega)).dF := by
            rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hclen]); intro k hk _; simp
          dsimp only [s5ItemsDF]; rw [h1]
          let f0 : Fin M := ⟨0, by clear * - hM3; omega⟩
          let fu : Fin M := ⟨u0.val + 1, by clear * - u0; omega⟩
          let fv : Fin M := ⟨v.val + 1, by clear * - v; omega⟩
          have hne1 : f0 ≠ fu := fun h => by have := congrArg Fin.val h; simp [f0, fu] at this
          have hne2 : f0 ≠ fv := fun h => by have := congrArg Fin.val h; simp [f0, fv] at this
          have hne3 : fu ≠ fv := fun h => hne_val (by have := congrArg Fin.val h; simp [fu, fv] at this; clear * - this; omega)
          have hle := Finset.sum_le_sum_of_subset (f := fun k : Fin M => (c_in[k.val]'(by clear * - k hclen; omega)).dF)
            (Finset.subset_univ ({f0, fu, fv} : Finset (Fin M)))
          rw [Finset.sum_insert (by simp [hne1, hne2]), Finset.sum_pair hne3] at hle; dsimp only [f0, fu, fv] at hle; clear * - hle; omega
        have hcu10 : (c_in[0]'(s5_lt0_len hclen hM3)).u1 ≤ (c_in[0]'(s5_lt0_len hclen hM3)).dF := by
          have haux : ∀ (L : List S5Op), (∀ op ∈ L, 1 ≤ s5OpDF op) → (L.filter (fun op => decide (s5OpDF op = 1))).length ≤ s5OpsDF L := by
            intro L; induction L with | nil => intro _; simp [s5OpsDF] | cons a tl ih =>
              intro h; have h1 := h a (by simp); have h2 := ih (fun x hx => h x (by simp [hx]))
              simp only [s5OpsDF]; by_cases ha : s5OpDF a = 1
              · rw [List.filter_cons_of_pos (by simpa using ha), List.length_cons]; clear * - h1 h2; omega
              · rw [List.filter_cons_of_neg (by simpa using ha)]; clear * - h1 h2; omega
          exact haux _ (fun op hop => (hc_ops _ (List.getElem_mem _) op hop).1)
        have hno2_v := hno2 u0 v hv_ne.symm (by clear * - hu0_b; omega)
        rw [List.filter_append, List.length_append, hb_u1_eq _ (List.getElem_mem _)] at hno2_v
        have hbv_dF0 : (b_cur[v.val + 1]'(s5_lt_succ_len hblen v.isLt)).dF = 0 := by clear * - hno2_v; omega
        have hcv_u1_0 : ((c_in[v.val + 1]'(s5_lt_succ_len hclen v.isLt)).ops.filter (fun op => decide (s5OpDF op = 1))).length = 0 := by
          clear * - hno2_v; omega
        have hCv_O : Dm - 2 ≤ (b_cur[0]'(s5_lt0_len hblen hM3)).dF ∨
            (c_in[v.val + 1]'(s5_lt_succ_len hclen v.isLt)).dF ≤
              (b_cur[0]'(s5_lt0_len hblen hM3)).dF + (c_in[0]'(s5_lt0_len hclen hM3)).dF + 2 := by
          rcases (hO_dom v).2 with h | h
          · exact Or.inl h
          · right
            have h0_sp := hc_split _ (List.getElem_mem (l := c_in) (n := 0) (by clear * - hM3 hclen; omega))
            have hv_sp := hc_split _ (List.getElem_mem (l := c_in) (n := v.val + 1) (by clear * - v hclen; omega))
            dsimp only [s5ItemO, S5Item.u1, s5ItemU1] at h hDm_hub0; clear * - h h0_sp hv_sp hcv_u1_0 hDm_hub0 hDm3; omega
        have h3pq : 3 * ((t - p) + q) ≥ p + q + t := by clear * - hpq hqt; omega
        have hcost_sw : ∀ w : Fin (M - 1), 1 + ((b_sw[w.val + 1]'(by clear * - w hbsw_l; omega)).dF + (c_in[w.val + 1]'(s5_lt_succ_len hclen w.isLt)).dF) +
            (ebi'[w.val]'(by clear * - w hebi'_l; omega) + ec_int[w.val]'(hecl.symm ▸ w.isLt)) ≤ (t - M) + q - 1 := fun w => by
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
        have hdi_all1 : ∀ v : Fin (M - 1), v ≠ u0 → d_int[v.val]'(hdil.symm ▸ v.isLt) = 1 := fun v hv => by
          have hpos : 1 ≤ d_int[v.val]'(hdil.symm ▸ v.isLt) := Nat.pos_of_ne_zero (hv_z v hv)
          have h := hpt0 v.val v.isLt; have hz := hu0_uniq v hv
          have hle := hb_dom _ (List.getElem_mem (n := v.val + 1) (by clear * - v hblen; omega))
          clear * - hpos h hz hle hb0_3; omega
        by_cases hb1_ge2 : 2 ≤ b₁
        · let v : Fin (M - 1) := if u0.val = 0 then ⟨1, by clear * - hM3; omega⟩ else ⟨0, by clear * - hM3; omega⟩
          have hv_ne : v ≠ u0 := fun h => by
            have := congrArg Fin.val h; dsimp only [v] at this
            split_ifs at this with h0 <;> (dsimp only at this; clear * - this h0; omega)
          have hne_val : v.val ≠ u0.val := fun h => hv_ne (Fin.ext h)
          have hv_di1 : d_int[v.val]'(hdil.symm ▸ v.isLt) = 1 := hdi_all1 v hv_ne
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
          have hcost_sh : ∀ w : Fin (M - 1), 1 + ((b_cur[w.val + 1]'(s5_lt_succ_len hblen w.isLt)).dF + (c_in[w.val + 1]'(s5_lt_succ_len hclen w.isLt)).dF) +
              (ebi'[w.val]'(by simp [ebi', hebl]) + eci'[w.val]'(by simp [eci', hecl])) ≤ (t - M) + q - 1 := fun w => by
            by_cases hwu : w = u0
            · subst w; simp only [ebi', eci', List.getElem_set_ne hne_val, List.getElem_set_self]
              have h := hcost_leB u0; clear * - h heb_u0 hec_u0 hc1_eq1 hb1_ge2; omega
            · by_cases hwv : w = v
              · subst w; simp only [ebi', eci', List.getElem_set_self]
                have h3pq : 3 * ((t - p) + q) ≥ p + q + t := by clear * - hpq hqt; omega
                have hB0_v := hsum0_v b_cur hblen v
                have hC0_v := hsum0_v c_in hclen v
                have hcv_3 : 3 ≤ (c_in[v.val + 1]'(s5_lt_succ_len hclen v.isLt)).deg := by
                  have h := hpt0 v.val v.isLt; clear * - h hv_di1; omega
                have hsr_m2 : sr = M - 2 := by
                  have hdis : d_int.sum = M - 2 := by
                    have hof : d_int = List.ofFn (fun k : Fin (M - 1) => d_int[k.val]'(hdil.symm ▸ k.isLt)) := by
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
                  have hCv : (c_in[v.val + 1]'(s5_lt_succ_len hclen v.isLt)).dF ≤ (c_in[0]'(s5_lt0_len hclen hM3)).dF + Dm := by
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
                have hof : d_int = List.ofFn (fun k : Fin (M - 1) => d_int[k.val]'(hdil.symm ▸ k.isLt)) := by
                  apply List.ext_getElem (by simp [hdil]); intro i hi _; simp
                rw [congrArg List.sum hof, List.sum_ofFn, ← Finset.add_sum_erase _ _ (Finset.mem_univ u0), hdi_u0_0, zero_add]
                rw [Finset.sum_congr rfl (fun k hk => hdi_all1 k (Finset.ne_of_mem_erase hk))]; simp; clear * - hM3; omega
              clear * - hd_tot hd_hub0 hdis; omega, hb1_eq1, hc1_eq1⟩
    · exact hclose_strict hstr
    · exfalso; clear * - h4b hb0_3; omega
    · exfalso; clear * - h4c hc0_3; omega
    · rcases s5_F3A_dmge3_close_alloc_bge3_shift hM3 hp2 hpq hq3 hqt hMt1 hb1 hc1 hDm3 b_cur c_in hblen hclen
          hCap_df hDm_ex hub_b d_int eb_int ec_int hdil hebl hecl hd_tot hds_z hde_z js je hpt0 heb_tot hec_tot
          hsum_f hcost_leB u0 hu0_uniq heb_u0 hec_u0 hb_ge3 hE3 hCu3_dom with
        ⟨di', ebi', eci', hdi'_l, hebi'_l, heci'_l, hdt', hpt', hebt', hect', hcost', u1, u2, hne12, h1, h2⟩
      exact hrun_core b_cur hblen rfl rfl di' ebi' eci' hdi'_l hebi'_l heci'_l hdt' hpt' hebt' hect' hcost'
        (fun _ => ⟨u1, u2, hne12, by clear * - h1; omega, by clear * - h2; omega⟩)
    · exfalso
      have h1 := hno2 u1 u2 hne12 (by rw [List.filter_append, List.length_append, hb_u1_eq _ (List.getElem_mem _)]; clear * - hu1d; omega)
      rw [List.filter_append, List.length_append, hb_u1_eq _ (List.getElem_mem _)] at h1; clear * - h1 hu2d; omega


private lemma s5_F3A_terminal_Dmge3_e0_swap {d M p q t sr b₁ c₁ Dm : ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hMt1 : M + 1 ≤ t) (hMpq : M ≤ p + q - 2) (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁) (hDm3 : 3 ≤ Dm)
    (bf cf : List S5Item) (hbfl : bf.length = M) (hcfl : cf.length = M)
    (hbflex : List.Pairwise s5LexItems bf) (hcflex : List.Pairwise s5LexItems cf)
    (hbf_all : ∀ it ∈ bf, it.valid true) (hcf_all : ∀ it ∈ cf, it.valid false)
    (hbf0 : (bf[0]'(s5_lt0_len hbfl hM3)).deg = 4)
    (hbf_ge3 : ∀ it ∈ bf, 3 ≤ it.deg)
    (hcf0 : 4 ≤ (cf[0]'(s5_lt0_len hcfl hM3)).deg)
    (hcf_le6 : ∀ it ∈ cf, it.deg ≤ 6)
    (hbf_op1 : ∀ it ∈ bf, ∀ op ∈ it.ops, s5OpDF op = 1)
    (hcf_ops : ∀ it ∈ cf, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm)
    (hbf_dom_dF : ∀ it ∈ bf, it.dF ≤ (bf[0]'(s5_lt0_len hbfl hM3)).dF)
    (hcf_O_le : ∀ it ∈ cf, s5ItemO it ≤ s5ItemO (cf[0]'(s5_lt0_len hcfl hM3)) + Dm ∧
      ((cf[0]'(s5_lt0_len hcfl hM3)).dF + Dm < it.dF → s5ItemO it ≤ Dm))
    (hcf_d2_inv : ∀ z ∈ cf, z.deg = 2 → z.dF ≤ (cf[0]'(s5_lt0_len hcfl hM3)).dF + Dm ∨
      (s5ItemO z = 0 ∧ 2 * z.dF + Dm ≤ s5ItemsDF cf + 1))
    (hC0_lb : Dm - 3 ≤ (bf[0]'(s5_lt0_len hbfl hM3)).dF + (cf[0]'(s5_lt0_len hcfl hM3)).dF)
    (hCap0_pair : 2 * (Dm - 1) ≤ b₁ + c₁ + s5ItemsDF bf + s5ItemsU1 cf ∧
      ∀ it_b ∈ bf, ∀ it_c ∈ cf, Dm + (it_b.dF + it_c.u1) ≤ b₁ + c₁ + s5ItemsDF bf + s5ItemsU1 cf)
    (hDc_ge : s5ItemsU1 cf + Dm ≤ s5ItemsDF cf)
    (hs1 : (bf.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hs2 : (bf.map S5Item.deg).sum + b₁ = (cf.map S5Item.deg).sum + c₁)
    (hsum_f : p + q + t = (2 * M + 1) + s5ItemsDF bf + s5ItemsDF cf + b₁ + c₁)
    (hsrc : sr + 3 ≤ M + c₁) (hsrb : sr + 3 ≤ M + b₁)
    (hub_b : 3 + sr + s5ItemsDF bf ≤ M + b₁)
    (hsr : sr ≤ s5DcapAll bf cf)
    (hmax_big : ∃ u_hi : Fin (M - 1), 3 ≤ (cf[u_hi.val + 1]'(s5_lt_succ_len hcfl u_hi.isLt)).deg ∧
      (cf[0]'(s5_lt0_len hcfl hM3)).dF + Dm < (cf[u_hi.val + 1]'(s5_lt_succ_len hcfl u_hi.isLt)).dF)
    (hd : d = p + q + t + sr + s5ItemsDS bf + s5ItemsDS cf) :
    S5Dmge3Cert (d) (p) (q) (t) (sr) (b₁) (c₁) (bf : Multiset S5Item) (cf : Multiset S5Item) := by
  have hCap0 := hCap0_pair.1
  have hbpw := s5Lex_to_deg_pw hbflex
  have hcpw := s5Lex_to_deg_pw hcflex
  have hb2 : ∀ it ∈ bf, 2 ≤ it.deg := fun it hit => (hbf_all it hit).1
  have hc2 : ∀ it ∈ cf, 2 ≤ it.deg := fun it hit => (hcf_all it hit).1
  have hb_dom : ∀ it ∈ bf, it.deg ≤ (bf[0]'(s5_lt0_len hbfl hM3)).deg := fun it hit => by
    rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
    cases i with | zero => exact le_rfl | succ j => exact list_pairwise_ge_getElem hbpw (i := 0) (j := j + 1) (by omega) hi
  have hc_dom : ∀ it ∈ cf, it.deg ≤ (cf[0]'(s5_lt0_len hcfl hM3)).deg := fun it hit => by
    rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
    cases i with | zero => exact le_rfl | succ j => exact list_pairwise_ge_getElem hcpw (i := 0) (j := j + 1) (by omega) hi
  have hbf_d2 : ∀ z ∈ bf, z.deg = 2 → z.dF = 0 ∨ ∃ w ∈ bf.erase z, z.dF ≤ w.dF + 1 := fun z hz h2 => by
    exfalso; have := hbf_ge3 z hz; clear * - this h2; omega
  have hna3 : ¬ ((∀ it ∈ bf, it.deg = 3) ∧ (∀ it ∈ cf, it.deg = 3) ∧ sr = M - 2 ∧ b₁ = 1 ∧ c₁ = 1) := by
    rintro ⟨h1, _⟩; have := h1 _ (List.getElem_mem (l := bf) (n := 0) (by clear * - hM3 hbfl; omega)); clear * - this hbf0; omega
  have hCap_df : 3 * Dm - 2 ≤ b₁ + c₁ + s5ItemsDF bf + s5ItemsDF cf := by clear * - hCap0 hDc_ge hDm3; omega
  have hDm_ex : Dm ≤ s5ItemsDF cf := by clear * - hDc_ge; omega
  have h3pq : 3 * ((t - p) + q) ≥ p + q + t := by clear * - hpq hqt; omega
  have hsum_dF2 : ∀ (L : List S5Item) (hL : L.length = M) (i j : ℕ) (hi : i < M) (hj : j < M), i ≠ j →
      (L[i]'(by clear * - hi hL; omega)).dF + (L[j]'(by clear * - hj hL; omega)).dF ≤ s5ItemsDF L := fun L hL i j hi hj hij => by
    have h1 : (L.map S5Item.dF).sum = ∑ k : Fin M, (L[k.val]'(by clear * - k hL; omega)).dF := by
      rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by clear * - hL; simp [hL]); intro k hk _; simp
    dsimp only [s5ItemsDF]; rw [h1]
    have hle := Finset.sum_le_sum_of_subset (f := fun k : Fin M => (L[k.val]'(by clear * - k hL; omega)).dF)
      (Finset.subset_univ ({⟨i, hi⟩, ⟨j, hj⟩} : Finset (Fin M)))
    rw [Finset.sum_pair (fun h => hij (congrArg Fin.val h))] at hle; exact hle
  have hS_ne : (Finset.univ.filter (fun i : Fin M => 3 ≤ (cf[i.val]'(by clear * - i hcfl; omega)).deg)).Nonempty :=
    ⟨⟨0, by clear * - hM3; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; clear * - hcf0; omega⟩⟩
  rcases Finset.exists_max_image _ (fun i : Fin M => (cf[i.val]'(by clear * - i hcfl; omega)).dF) hS_ne with
    ⟨ic, hic_mem, hic_max⟩
  have hic_deg3 : 3 ≤ (cf[ic.val]'(by clear * - ic hcfl; omega)).deg := (Finset.mem_filter.mp hic_mem).2
  have hic_gt : (cf[0]'(s5_lt0_len hcfl hM3)).dF + Dm < (cf[ic.val]'(by clear * - ic hcfl; omega)).dF := by
    rcases hmax_big with ⟨u_hi, hu3, hugt⟩
    have hle := hic_max ⟨u_hi.val + 1, by clear * - u_hi; omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu3⟩)
    dsimp only at hle; clear * - hugt hle; omega
  have hic_pos : 0 < ic.val := by
    by_contra hz; have h0 : ic.val = 0 := by clear * - hz; omega
    simp only [h0] at hic_gt; clear * - hic_gt hDm3; omega
  have hic_u1_lb : Dm - 2 ≤ (bf[0]'(s5_lt0_len hbfl hM3)).dF + (cf[ic.val]'(by clear * - ic hcfl; omega)).u1 := by
    have hsp := s5Item_dF_eq_u1_add_O (cf[ic.val]'(by clear * - ic hcfl; omega)) (fun op hop => (hcf_ops _ (List.getElem_mem _) op hop).1)
    have hO := (hcf_O_le _ (List.getElem_mem (l := cf) (n := ic.val) (by clear * - ic hcfl; omega))).2 hic_gt
    clear * - hsp hO hic_gt hC0_lb hDm3; omega
  have hic_dF_lb : 2 * Dm - 2 ≤ (bf[0]'(s5_lt0_len hbfl hM3)).dF + (cf[ic.val]'(by clear * - ic hcfl; omega)).dF := by
    clear * - hic_gt hC0_lb hDm3; omega
  let u_ic : Fin (M - 1) := ⟨ic.val - 1, by clear * - ic hic_pos; omega⟩
  have huic_eq : u_ic.val + 1 = ic.val := by dsimp only [u_ic]; clear * - hic_pos; omega
  have hsr_c : (sr ≤ s5DcapAll bf cf ∨ M = 3) ∧
      (M = 3 → sr ≤ b₁ ∧ sr ≤ c₁ ∧ (bf[1]'(s5_lt1_len hbfl hM3)).deg ≤ (bf[0]'(s5_lt0_len hbfl hM3)).deg ∧
        (bf[2]'(by clear * - hM3 hbfl; omega)).deg ≤ (bf[0]'(s5_lt0_len hbfl hM3)).deg) :=
    ⟨Or.inl hsr, fun h3 => ⟨by clear * - hsrb h3; omega, by clear * - hsrc h3; omega, hb_dom _ (List.getElem_mem _), hb_dom _ (List.getElem_mem _)⟩⟩
  rcases s5_hub_swap_c_xor bf cf hM3 hbfl hcfl hb2 (by clear * - hbf0; omega) hc2 (by clear * - hcf0; omega)
      hs1 hs2 hsr_c u_ic (by simpa [huic_eq] using hic_deg3) with
    ⟨d00, ds, de, js, je, di, ebi, eci, eb0, ec0, hdil, hebl, hecl,
     hcswl, hcswms, hcsw0, _, _, hdt, hb0e, hc0e, hpt, hebt, hect, hne, hxor⟩
  let c_sw := cf.swap 0 (u_ic.val + 1)
  change c_sw.length = M at hcswl
  change (c_sw : Multiset S5Item) = (cf : Multiset S5Item) at hcswms
  change c_sw[0]'(s5_lt0_len hcswl hM3) = cf[u_ic.val + 1]'(s5_lt_succ_len hcfl u_ic.isLt) at hcsw0
  change ∀ i (hi : i < M - 1),
    2 + di[i]'(hdil.symm ▸ hi) + (if i = je.val then de else 0) + ebi[i]'(hebl.symm ▸ hi) =
      (bf[i + 1]'(s5_lt_succ_len hbfl hi)).deg ∧
    2 + di[i]'(hdil.symm ▸ hi) + (if i = js.val then ds else 0) + eci[i]'(hecl.symm ▸ hi) =
      (c_sw[i + 1]'(s5_lt_succ_len hcswl hi)).deg at hpt
  have hms_map : ∀ {α : Type} (f : S5Item → α), (c_sw.map f : Multiset α) = (cf.map f : Multiset α) := fun f => by
    rw [← Multiset.map_coe, ← Multiset.map_coe, hcswms]
  have hms_c : s5ItemsCMs c_sw = s5ItemsCMs cf := by
    dsimp only [s5ItemsCMs]; exact hms_map (fun it => it.deg + it.dbc)
  have hms_be : s5ItemsBExt c_sw = s5ItemsBExt cf := by
    dsimp only [s5ItemsBExt]; rw [← Multiset.sum_coe, ← Multiset.sum_coe, hms_map S5Item.bExt]
  have hms_ce : s5ItemsCExt c_sw = s5ItemsCExt cf := by
    dsimp only [s5ItemsCExt]; rw [← Multiset.sum_coe, ← Multiset.sum_coe, hms_map S5Item.cExt]
  have hms_df : s5ItemsDF c_sw = s5ItemsDF cf := by
    dsimp only [s5ItemsDF]; rw [← Multiset.sum_coe, ← Multiset.sum_coe, hms_map S5Item.dF]
  have hms_ds : s5ItemsDS c_sw = s5ItemsDS cf := by
    dsimp only [s5ItemsDS]; rw [← Multiset.sum_coe, ← Multiset.sum_coe, hms_map S5Item.ds]
  have hms_u1 : s5ItemsU1 c_sw = s5ItemsU1 cf := by
    dsimp only [s5ItemsU1]; rw [← Multiset.sum_coe, ← Multiset.sum_coe, hms_map s5ItemU1]
  have hcsw_sub : ∀ it ∈ c_sw, it ∈ cf := fun it hit => Multiset.mem_coe.mp (hcswms ▸ Multiset.mem_coe.mpr hit)
  have hcsw0_eq : c_sw[0]'(s5_lt0_len hcswl hM3) = cf[ic.val]'(by clear * - ic hcfl; omega) := by
    rw [hcsw0]; congr 1
  have hDc_lb : 2 * Dm - 2 ≤ s5ItemsDF bf + s5ItemsDF cf := by
    have h1 := List.le_sum_of_mem (List.mem_map_of_mem (f := S5Item.dF) (List.getElem_mem (l := cf) (n := ic.val) (by clear * - ic hcfl; omega)))
    have h2 := List.le_sum_of_mem (List.mem_map_of_mem (f := S5Item.dF) (List.getElem_mem (l := bf) (n := 0) (by clear * - hM3 hbfl; omega)))
    dsimp only [s5ItemsDF]; clear * - h1 h2 hic_dF_lb; omega
  have hcost_sw : ∀ v : Fin (M - 1), 1 + ((bf[v.val + 1]'(s5_lt_succ_len hbfl v.isLt)).dF +
      (c_sw[v.val + 1]'(s5_lt_succ_len hcswl v.isLt)).dF) +
      (ebi[v.val]'(hebl.symm ▸ v.isLt) + eci[v.val]'(hecl.symm ▸ v.isLt)) ≤ (t - M) + q - 1 := fun v => by
    have hB0v := hsum_dF2 bf hbfl 0 (v.val + 1) (by clear * - hM3; omega) (by clear * - v; omega) (by clear * -; omega)
    have hBv_le : 2 * (bf[v.val + 1]'(s5_lt_succ_len hbfl v.isLt)).dF ≤ s5ItemsDF bf := by
      have h1 := hbf_dom_dF _ (List.getElem_mem (l := bf) (n := v.val + 1) (by clear * - v hbfl; omega))
      clear * - h1 hB0v; omega
    have hCv_sum : (c_sw[0]'(s5_lt0_len hcswl hM3)).dF + (c_sw[v.val + 1]'(s5_lt_succ_len hcswl v.isLt)).dF ≤ s5ItemsDF cf := by
      rw [← hms_df]; exact hsum_dF2 c_sw hcswl 0 (v.val + 1) (by clear * - hM3; omega) (by clear * - v; omega) (by clear * -; omega)
    have hptv := hpt v.val v.isLt
    have hbv_le4 := hb_dom _ (List.getElem_mem (l := bf) (n := v.val + 1) (by clear * - v hbfl; omega))
    have hcv_le6 := hcf_le6 _ (hcsw_sub _ (List.getElem_mem (l := c_sw) (n := v.val + 1) (by clear * - v hcswl; omega)))
    have hebv_le := List.le_sum_of_mem (List.getElem_mem (l := ebi) (n := v.val) (by clear * - v hebl; omega))
    have hecv_le := List.le_sum_of_mem (List.getElem_mem (l := eci) (n := v.val) (by clear * - v hecl; omega))
    have hebv_2 : ebi[v.val]'(hebl.symm ▸ v.isLt) ≤ 2 := by clear * - hptv hbv_le4 hbf0; omega
    have hecv_4 : eci[v.val]'(hecl.symm ▸ v.isLt) ≤ 4 := by clear * - hptv hcv_le6; omega
    have hW_xor_or : ebi[v.val]'(hebl.symm ▸ v.isLt) = 0 ∨ eci[v.val]'(hecl.symm ▸ v.isLt) = 0 ∨
        ebi[v.val]'(hebl.symm ▸ v.isLt) + 1 ≤ c₁ := by
      by_cases hdp : 0 < d00 + ds + de
      · rcases hxor hdp v.val v.isLt with hz | hz; exact Or.inl hz; exact Or.inr (Or.inl hz)
      · right; right; have : 1 ≤ eb0 := by clear * - hb0e hbf0 hdp; omega
        clear * - this hebv_le hebt; omega
    by_cases hcv3 : 3 ≤ (c_sw[v.val + 1]'(s5_lt_succ_len hcswl v.isLt)).deg
    · have hCv_le : (c_sw[v.val + 1]'(s5_lt_succ_len hcswl v.isLt)).dF ≤ (c_sw[0]'(s5_lt0_len hcswl hM3)).dF := by
        rcases List.getElem_of_mem (hcsw_sub _ (List.getElem_mem (l := c_sw) (n := v.val + 1) (by clear * - v hcswl; omega))) with ⟨j, hj, hj_eq⟩
        rw [hcsw0_eq, ← hj_eq]; exact hic_max ⟨j, by clear * - hj hcfl; omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hj_eq]; exact hcv3⟩)
      have h2Cv : 2 * (c_sw[v.val + 1]'(s5_lt_succ_len hcswl v.isLt)).dF ≤ s5ItemsDF cf := by clear * - hCv_le hCv_sum; omega
      by_cases hcv6 : (c_sw[v.val + 1]'(s5_lt_succ_len hcswl v.isLt)).deg = 6
      · have hcf0_6 : (cf[0]'(s5_lt0_len hcfl hM3)).deg = 6 := by
          have h1 := hc_dom _ (hcsw_sub _ (List.getElem_mem (l := c_sw) (n := v.val + 1) (by clear * - v hcswl; omega)))
          have h2 := hcf_le6 _ (List.getElem_mem (l := cf) (n := 0) (by clear * - hM3 hcfl; omega))
          clear * - h1 h2 hcv6; omega
        have hCv_le0 : (c_sw[v.val + 1]'(s5_lt_succ_len hcswl v.isLt)).dF ≤ (cf[0]'(s5_lt0_len hcfl hM3)).dF := by
          rcases List.getElem_of_mem (hcsw_sub _ (List.getElem_mem (l := c_sw) (n := v.val + 1) (by clear * - v hcswl; omega))) with ⟨j, hj, hj_eq⟩
          cases j with | zero => rw [← hj_eq] | succ m =>
            have hrel := List.pairwise_iff_getElem.mp hcflex 0 (m + 1) (by clear * - hM3 hcfl; omega) hj (by omega)
            dsimp only [s5LexItems] at hrel; rw [hj_eq] at hrel; clear * - hrel hcf0_6 hcv6; omega
        have h2Cv_s : 2 * (c_sw[v.val + 1]'(s5_lt_succ_len hcswl v.isLt)).dF + Dm + 1 ≤ s5ItemsDF cf := by
          rw [hcsw0_eq] at hCv_sum; clear * - hCv_sum hCv_le0 hic_gt; omega
        rcases hW_xor_or with h1 | h2 | h3
        · clear * - hM3 hp2 hpq hq3 hqt hMt1 hb1 hc1 hDm3 hsum_f h3pq hCap_df hDc_lb hB0v hBv_le h2Cv_s hebv_le hecv_le hebt hect hebv_2 hecv_4 h1; omega
        · clear * - hM3 hp2 hpq hq3 hqt hMt1 hb1 hc1 hDm3 hsum_f h3pq hCap_df hDc_lb hB0v hBv_le h2Cv_s hebv_le hecv_le hebt hect hebv_2 hecv_4 h2; omega
        · clear * - hM3 hp2 hpq hq3 hqt hMt1 hb1 hc1 hDm3 hsum_f h3pq hCap_df hDc_lb hB0v hBv_le h2Cv_s hebv_le hecv_le hebt hect hebv_2 hecv_4 h3; omega
      · have hecv_3 : eci[v.val]'(hecl.symm ▸ v.isLt) ≤ 3 := by clear * - hptv hcv_le6 hcv6; omega
        rcases hW_xor_or with h1 | h2 | h3
        · clear * - hM3 hp2 hpq hq3 hqt hMt1 hb1 hc1 hDm3 hsum_f h3pq hCap_df hDc_lb hB0v hBv_le h2Cv hebv_le hecv_le hebt hect hebv_2 hecv_3 h1; omega
        · clear * - hM3 hp2 hpq hq3 hqt hMt1 hb1 hc1 hDm3 hsum_f h3pq hCap_df hDc_lb hB0v hBv_le h2Cv hebv_le hecv_le hebt hect hebv_2 hecv_3 h2; omega
        · clear * - hM3 hp2 hpq hq3 hqt hMt1 hb1 hc1 hDm3 hsum_f h3pq hCap_df hDc_lb hB0v hBv_le h2Cv hebv_le hecv_le hebt hect hebv_2 hecv_3 h3; omega
    · have hcv2 : (c_sw[v.val + 1]'(s5_lt_succ_len hcswl v.isLt)).deg = 2 := by
        have := hc2 _ (hcsw_sub _ (List.getElem_mem (l := c_sw) (n := v.val + 1) (by clear * - v hcswl; omega))); clear * - this hcv3; omega
      have hecv0 : eci[v.val]'(hecl.symm ▸ v.isLt) = 0 := by clear * - hptv hcv2; omega
      have h2Cv : 2 * (c_sw[v.val + 1]'(s5_lt_succ_len hcswl v.isLt)).dF ≤ s5ItemsDF cf := by
        rcases hcf_d2_inv _ (hcsw_sub _ (List.getElem_mem (l := c_sw) (n := v.val + 1) (by clear * - v hcswl; omega))) hcv2 with htop | ⟨_, h2⟩
        · rw [hcsw0_eq] at hCv_sum; clear * - htop hic_gt hCv_sum; omega
        · clear * - h2 hDm3; omega
      clear * - hM3 hp2 hpq hq3 hqt hMt1 hb1 hc1 hDm3 hsum_f h3pq hCap_df hDc_lb hB0v hBv_le h2Cv hebv_le hebt hebv_2 hecv0; omega
  have hna3' : ¬ ((∀ it ∈ bf, it.deg = 3) ∧ (∀ it ∈ c_sw, it.deg = 3) ∧ sr = M - 2 ∧ b₁ = 1 ∧ c₁ = 1) := by
    rintro ⟨h1, _⟩; exact hna3 ⟨h1, fun _ _ => by exfalso; have := h1 _ (List.getElem_mem (l := bf) (n := 0) (by clear * - hM3 hbfl; omega)); clear * - this hbf0; omega, by omega, by omega, by omega⟩
  rw [← hcswms]
  exact s5_F3A_dmge3_close_alloc (d := d) hM3 hp2 hpq hq3 hqt hMt1 hMpq hb1 hc1 hDm3 bf c_sw hbfl hcswl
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
          by_cases hcv3 : 3 ≤ (c_sw[v.val + 1]'(s5_lt_succ_len hcswl v.isLt)).deg
          · left; rcases List.getElem_of_mem (hcsw_sub _ (List.getElem_mem (l := c_sw) (n := v.val + 1) (by clear * - v hcswl; omega))) with ⟨j, hj, hj_eq⟩
            rw [hcsw0_eq, ← hj_eq]
            have := hic_max ⟨j, by clear * - hj hcfl; omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hj_eq]; exact hcv3⟩)
            dsimp only at this; clear * - this; omega
          · have hcv2 : (c_sw[v.val + 1]'(s5_lt_succ_len hcswl v.isLt)).deg = 2 := by
              have := hc2 _ (hcsw_sub _ (List.getElem_mem (l := c_sw) (n := v.val + 1) (by clear * - v hcswl; omega))); clear * - this hcv3; omega
            rcases hcf_d2_inv _ (hcsw_sub _ (List.getElem_mem (l := c_sw) (n := v.val + 1) (by clear * - v hcswl; omega))) hcv2 with htop | ⟨hO0, h2⟩
            · left; rw [hcsw0_eq]; clear * - htop hic_gt; omega
            · right; rw [hms_df]; exact ⟨hcv2, hO0, h2⟩,
        Or.inr (by
          have hOv := (hcf_O_le _ (hcsw_sub _ (List.getElem_mem (l := c_sw) (n := v.val + 1) (by clear * - v hcswl; omega)))).1
          have hsp0 := s5Item_dF_eq_u1_add_O (cf[0]'(s5_lt0_len hcfl hM3)) (fun op hop => (hcf_ops _ (List.getElem_mem _) op hop).1)
          have hspic := s5Item_dF_eq_u1_add_O (cf[ic.val]'(by clear * - ic hcfl; omega)) (fun op hop => (hcf_ops _ (List.getElem_mem _) op hop).1)
          rw [hcsw0_eq]; clear * - hOv hsp0 hspic hic_gt hic_u1_lb hDm3; omega)⟩)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - hbf0; omega))))))
      (Or.inl hb_dom) hub_b hna3' js je di ebi eci hdil hebl hecl
      (Or.inl (by rw [hcsw0_eq]; exact hic_u1_lb))
      hdt hb0e hc0e hpt hebt hect hne hxor
      (by rw [hms_df]; exact hsum_f) hcost_sw (by rw [hms_ds]; exact hd)


private lemma s5_F3A_terminal_Dmge3_e0 {d M p q t sr b₁ c₁ Dm : ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁) (hDm3 : 3 ≤ Dm)
    (bf cf : List S5Item) (hbfl : bf.length = M) (hcfl : cf.length = M)
    (hbflex : List.Pairwise s5LexItems bf) (hcflex : List.Pairwise s5LexItems cf)
    (hbf_all : ∀ it ∈ bf, it.valid true) (hcf_all : ∀ it ∈ cf, it.valid false)
    (hbf0 : (bf[0]'(s5_lt0_len hbfl hM3)).deg = 4)
    (hbf_ge3 : ∀ it ∈ bf, 3 ≤ it.deg)
    (hcf0 : 4 ≤ (cf[0]'(s5_lt0_len hcfl hM3)).deg)
    (hcf_le6 : ∀ it ∈ cf, it.deg ≤ 6)
    (hbf_op1 : ∀ it ∈ bf, ∀ op ∈ it.ops, s5OpDF op = 1)
    (hcf_ops : ∀ it ∈ cf, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm)
    (hbf_dom_dF : ∀ it ∈ bf, it.dF ≤ (bf[0]'(s5_lt0_len hbfl hM3)).dF)
    (hcf_O_le : ∀ it ∈ cf, s5ItemO it ≤ s5ItemO (cf[0]'(s5_lt0_len hcfl hM3)) + Dm ∧
      ((cf[0]'(s5_lt0_len hcfl hM3)).dF + Dm < it.dF → s5ItemO it ≤ Dm))
    (hcf_O_deg : ∀ it ∈ cf, 0 < s5ItemO it → (3 ≤ it.deg ∧ it.deg ≤ 4) ∨ (it.deg = 5 ∧ s5ItemO it = 2 ∧ 2 * it.u1 ≤ s5ItemsU1 cf))
    (hcf_d2_inv : ∀ z ∈ cf, z.deg = 2 → z.dF ≤ (cf[0]'(s5_lt0_len hcfl hM3)).dF + Dm ∨
      (s5ItemO z = 0 ∧ 2 * z.dF + Dm ≤ s5ItemsDF cf + 1))
    (hC0_lb : Dm - 3 ≤ (bf[0]'(s5_lt0_len hbfl hM3)).dF + (cf[0]'(s5_lt0_len hcfl hM3)).dF)
    (hC0_c4 : (cf[0]'(s5_lt0_len hcfl hM3)).deg = 4 → Dm - 2 ≤ (cf[0]'(s5_lt0_len hcfl hM3)).dF)
    (hDm_u1 : Dm ≤ 3 + (bf[0]'(s5_lt0_len hbfl hM3)).dF + (cf[0]'(s5_lt0_len hcfl hM3)).u1)
    (hDm_c4_d00 : (cf[0]'(s5_lt0_len hcfl hM3)).deg = 4 →
      sr ≤ s5DcapInt bf cf ∨ Dm - 2 ≤ (bf[0]'(s5_lt0_len hbfl hM3)).dF + (cf[0]'(s5_lt0_len hcfl hM3)).u1)
    (hCap0_pair : 2 * (Dm - 1) ≤ b₁ + c₁ + s5ItemsDF bf + s5ItemsU1 cf ∧
      ∀ it_b ∈ bf, ∀ it_c ∈ cf, Dm + (it_b.dF + it_c.u1) ≤ b₁ + c₁ + s5ItemsDF bf + s5ItemsU1 cf)
    (hDm_O_ex : ∃ y ∈ cf, Dm ≤ s5ItemO y)
    (hDc_ge : s5ItemsU1 cf + Dm ≤ s5ItemsDF cf)
    (hs1 : (bf.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hs2 : (bf.map S5Item.deg).sum + b₁ = (cf.map S5Item.deg).sum + c₁)
    (hsum_f : p + q + t = (2 * M + 1) + s5ItemsDF bf + s5ItemsDF cf + b₁ + c₁)
    (hsrc : sr + 3 ≤ M + c₁) (hsrb : sr + 3 ≤ M + b₁)
    (hub_b : 3 + sr + s5ItemsDF bf ≤ M + b₁)
    (hsr : sr ≤ s5DcapAll bf cf)
    (hd : d = p + q + t + sr + s5ItemsDS bf + s5ItemsDS cf) :
    S5Dmge3Cert (d) (p) (q) (t) (sr) (b₁) (c₁) (bf : Multiset S5Item) (cf : Multiset S5Item) := by
  by_cases hlow : M + 1 ≤ t ∧ M ≤ p + q - 2
  swap
  · exact s5_originA_hi_regime_close hM3 hp2 hpq hq3 hqt hlow hb1 hc1 bf cf hbfl hcfl hbflex hcflex
      hbf_all (by clear * - hbf0; omega) hcf_all (by clear * - hcf0; omega)
      (fun _ ⟨h3, _⟩ => by clear * - h3 hbf0; omega) hs1 hs2 hsum_f hsrc hsrb (Or.inl hsr) hd
  rcases hlow with ⟨hMt1, hMpq⟩
  have hCap0 := hCap0_pair.1
  have hbpw := s5Lex_to_deg_pw hbflex
  have hcpw := s5Lex_to_deg_pw hcflex
  have hb2 : ∀ it ∈ bf, 2 ≤ it.deg := fun it hit => (hbf_all it hit).1
  have hc2 : ∀ it ∈ cf, 2 ≤ it.deg := fun it hit => (hcf_all it hit).1
  have hb_dom : ∀ it ∈ bf, it.deg ≤ (bf[0]'(s5_lt0_len hbfl hM3)).deg := fun it hit => by
    rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
    cases i with | zero => exact le_rfl | succ j => exact list_pairwise_ge_getElem hbpw (i := 0) (j := j + 1) (by omega) hi
  have hc_dom : ∀ it ∈ cf, it.deg ≤ (cf[0]'(s5_lt0_len hcfl hM3)).deg := fun it hit => by
    rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
    cases i with | zero => exact le_rfl | succ j => exact list_pairwise_ge_getElem hcpw (i := 0) (j := j + 1) (by omega) hi
  have hbf_d2 : ∀ z ∈ bf, z.deg = 2 → z.dF = 0 ∨ ∃ w ∈ bf.erase z, z.dF ≤ w.dF + 1 := fun z hz h2 => by
    exfalso; have := hbf_ge3 z hz; clear * - this h2; omega
  have hna3 : ¬ ((∀ it ∈ bf, it.deg = 3) ∧ (∀ it ∈ cf, it.deg = 3) ∧ sr = M - 2 ∧ b₁ = 1 ∧ c₁ = 1) := by
    rintro ⟨h1, _⟩; have := h1 _ (List.getElem_mem (l := bf) (n := 0) (by clear * - hM3 hbfl; omega)); clear * - this hbf0; omega
  have hCap_df : 3 * Dm - 2 ≤ b₁ + c₁ + s5ItemsDF bf + s5ItemsDF cf := by clear * - hCap0 hDc_ge hDm3; omega
  have hDm_ex : Dm ≤ s5ItemsDF cf := by clear * - hDc_ge; omega
  have h3pq : 3 * ((t - p) + q) ≥ p + q + t := by clear * - hpq hqt; omega
  have hsum_dF2 : ∀ (L : List S5Item) (hL : L.length = M) (i j : ℕ) (hi : i < M) (hj : j < M), i ≠ j →
      (L[i]'(by clear * - hi hL; omega)).dF + (L[j]'(by clear * - hj hL; omega)).dF ≤ s5ItemsDF L := fun L hL i j hi hj hij => by
    have h1 : (L.map S5Item.dF).sum = ∑ k : Fin M, (L[k.val]'(by clear * - k hL; omega)).dF := by
      rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by clear * - hL; simp [hL]); intro k hk _; simp
    dsimp only [s5ItemsDF]; rw [h1]
    have hle := Finset.sum_le_sum_of_subset (f := fun k : Fin M => (L[k.val]'(by clear * - k hL; omega)).dF)
      (Finset.subset_univ ({⟨i, hi⟩, ⟨j, hj⟩} : Finset (Fin M)))
    rw [Finset.sum_pair (fun h => hij (congrArg Fin.val h))] at hle; exact hle
  by_cases hmax_big : ∃ u_hi : Fin (M - 1), 3 ≤ (cf[u_hi.val + 1]'(s5_lt_succ_len hcfl u_hi.isLt)).deg ∧
      (cf[0]'(s5_lt0_len hcfl hM3)).dF + Dm < (cf[u_hi.val + 1]'(s5_lt_succ_len hcfl u_hi.isLt)).dF
  · exact s5_F3A_terminal_Dmge3_e0_swap hM3 hp2 hpq hq3 hqt hMt1 hMpq hb1 hc1 hDm3 bf cf hbfl hcfl
      hbflex hcflex hbf_all hcf_all hbf0 hbf_ge3 hcf0 hcf_le6 hbf_op1 hcf_ops hbf_dom_dF hcf_O_le
      hcf_d2_inv hC0_lb hCap0_pair hDc_ge hs1 hs2 hsum_f hsrc hsrb hub_b hsr hmax_big hd
  · push Not at hmax_big
    let caps : List ℕ := List.ofFn (fun u : Fin (M - 1) =>
      min ((bf[u.val + 1]'(s5_lt_succ_len hbfl u.isLt)).deg - 2) ((cf[u.val + 1]'(s5_lt_succ_len hcfl u.isLt)).deg - 2))
    have hcaps_len : caps.length = M - 1 := by simp [caps]
    have hcaps_sum : caps.sum = s5DcapInt bf cf := by
      dsimp only [caps, s5DcapInt]; congr 1
      apply List.ext_getElem (by clear * - hbfl hcfl; simp [hbfl, hcfl]); intro i hi _; simp
    let di : List ℕ := s5DiagPref caps sr
    have hdil : di.length = M - 1 := by rw [s5DiagPref_len, hcaps_len]
    rcases s5DiagPref_props caps sr with ⟨hdi_sum, hdi_le, hdi_full⟩
    rw [hcaps_sum] at hdi_sum hdi_full
    change di.sum = min (s5DcapInt bf cf) sr at hdi_sum
    let d00 : ℕ := sr - s5DcapInt bf cf
    let ds : ℕ := 0
    let de : ℕ := 0
    let js : Fin (M - 1) := ⟨0, by clear * - hM3; omega⟩
    let je : Fin (M - 1) := js
    let eb0 : ℕ := (bf[0]'(s5_lt0_len hbfl hM3)).deg - 3 - d00
    let ec0 : ℕ := (cf[0]'(s5_lt0_len hcfl hM3)).deg - 3 - d00
    let ebi : List ℕ := List.ofFn (fun u : Fin (M - 1) =>
      (bf[u.val + 1]'(s5_lt_succ_len hbfl u.isLt)).deg - 2 - di[u.val]'(hdil.symm ▸ u.isLt))
    let eci : List ℕ := List.ofFn (fun u : Fin (M - 1) =>
      (cf[u.val + 1]'(s5_lt_succ_len hcfl u.isLt)).deg - 2 - di[u.val]'(hdil.symm ▸ u.isLt))
    have hebl : ebi.length = M - 1 := by simp [ebi]
    have hecl : eci.length = M - 1 := by simp [eci]
    have hds0 : ds = 0 := rfl
    have hde0 : de = 0 := rfl
    have hd00_eq : d00 = sr - s5DcapInt bf cf := rfl
    have hd00_cap : d00 ≤ min ((bf[0]'(s5_lt0_len hbfl hM3)).deg - 3) ((cf[0]'(s5_lt0_len hcfl hM3)).deg - 3) := by
      dsimp only [s5DcapAll] at hsr
      rw [s5g2_headD_eq_getElem0 bf (by clear * - hM3; omega) hbfl, s5g2_headD_eq_getElem0 cf (by clear * - hM3; omega) hcfl] at hsr
      dsimp only [d00]; clear * - hsr; omega
    have hdt : d00 + ds + de + di.sum = sr := by dsimp only [d00, ds, de]; clear * - hdi_sum; omega
    have hb0e : 3 + d00 + ds + eb0 = (bf[0]'(s5_lt0_len hbfl hM3)).deg := by
      dsimp only [ds, eb0]; clear * - hd00_cap hbf0; omega
    have hc0e : 3 + d00 + de + ec0 = (cf[0]'(s5_lt0_len hcfl hM3)).deg := by
      dsimp only [de, ec0]; clear * - hd00_cap hcf0; omega
    have hdi_le_i : ∀ i (hi : i < M - 1), di[i]'(hdil.symm ▸ hi) ≤
        min ((bf[i + 1]'(s5_lt_succ_len hbfl hi)).deg - 2) ((cf[i + 1]'(s5_lt_succ_len hcfl hi)).deg - 2) := fun i hi => by
      have h := hdi_le i (by clear * - hi hcaps_len; omega)
      simp only [caps, List.getElem_ofFn] at h; exact h
    have hpt_clean : ∀ i (hi : i < M - 1),
        2 + di[i]'(hdil.symm ▸ hi) + ebi[i]'(hebl.symm ▸ hi) = (bf[i + 1]'(s5_lt_succ_len hbfl hi)).deg ∧
        2 + di[i]'(hdil.symm ▸ hi) + eci[i]'(hecl.symm ▸ hi) = (cf[i + 1]'(s5_lt_succ_len hcfl hi)).deg := fun i hi => by
      have hle := hdi_le_i i hi
      have hb_i := hb2 _ (List.getElem_mem (l := bf) (n := i + 1) (by clear * - hi hbfl; omega))
      have hc_i := hc2 _ (List.getElem_mem (l := cf) (n := i + 1) (by clear * - hi hcfl; omega))
      simp only [ebi, eci, List.getElem_ofFn]; clear * - hle hb_i hc_i; omega
    have hpt : ∀ i (hi : i < M - 1),
        2 + di[i]'(hdil.symm ▸ hi) + (if i = je.val then de else 0) + ebi[i]'(hebl.symm ▸ hi) =
          (bf[i + 1]'(s5_lt_succ_len hbfl hi)).deg ∧
        2 + di[i]'(hdil.symm ▸ hi) + (if i = js.val then ds else 0) + eci[i]'(hecl.symm ▸ hi) =
          (cf[i + 1]'(s5_lt_succ_len hcfl hi)).deg := fun i hi => by
      have h := hpt_clean i hi; dsimp only [ds, de]; simp only [ite_self, add_zero]; exact h
    have hlist_split : ∀ (L : List S5Item) (hL : L.length = M),
        (L.map S5Item.deg).sum = (L[0]'(s5_lt0_len hL hM3)).deg +
          ∑ u : Fin (M - 1), (L[u.val + 1]'(s5_lt_succ_len hL u.isLt)).deg := fun L hL => by
      have heq : L = (L[0]'(s5_lt0_len hL hM3)) :: List.ofFn (fun u : Fin (M - 1) => L[u.val + 1]'(s5_lt_succ_len hL u.isLt)) := by
        apply List.ext_getElem (by clear * - hL hM3; simp [hL]; omega)
        intro i hi _; cases i with | zero => simp | succ j => simp
      conv_lhs => rw [heq]
      simp only [List.map_cons, List.sum_cons, List.map_ofFn, Function.comp, List.sum_ofFn]
    have hdi_ofFn : di.sum = ∑ u : Fin (M - 1), di[u.val]'(hdil.symm ▸ u.isLt) := by
      rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by clear * - hdil; simp [hdil]); intro i hi _; simp
    have hebt : eb0 + ebi.sum = c₁ := by
      have hsp := hlist_split bf hbfl
      have htail : 2 * (M - 1) + di.sum + ebi.sum = ∑ u : Fin (M - 1), (bf[u.val + 1]'(s5_lt_succ_len hbfl u.isLt)).deg := by
        have h2m : 2 * (M - 1) = ∑ _u : Fin (M - 1), 2 := by simp [mul_comm]
        have hebi_s : ebi.sum = ∑ u : Fin (M - 1), ebi[u.val]'(hebl.symm ▸ u.isLt) := by
          rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by clear * - hebl; simp [hebl]); intro i hi _; simp
        rw [h2m, hdi_ofFn, hebi_s, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun u _ => (hpt_clean u.val u.isLt).1)
      clear * - hsp htail hb0e hdt hds0 hde0 hs1 hM3; omega
    have hect : ec0 + eci.sum = b₁ := by
      have hsp := hlist_split cf hcfl
      have htail : 2 * (M - 1) + di.sum + eci.sum = ∑ u : Fin (M - 1), (cf[u.val + 1]'(s5_lt_succ_len hcfl u.isLt)).deg := by
        have h2m : 2 * (M - 1) = ∑ _u : Fin (M - 1), 2 := by simp [mul_comm]
        have heci_s : eci.sum = ∑ u : Fin (M - 1), eci[u.val]'(hecl.symm ▸ u.isLt) := by
          rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by clear * - hecl; simp [hecl]); intro i hi _; simp
        rw [h2m, hdi_ofFn, heci_s, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun u _ => (hpt_clean u.val u.isLt).2)
      clear * - hsp htail hc0e hdt hds0 hde0 hs1 hs2 hM3; omega
    have hne : 0 < ds → 0 < de → js ≠ je := fun h _ => by clear * - h hds0; omega
    have hxor : 0 < d00 + ds + de → ∀ i (hi : i < M - 1),
        ebi[i]'(hebl.symm ▸ hi) = 0 ∨ eci[i]'(hecl.symm ▸ hi) = 0 := fun hpos i hi => by
      have hfull : di = caps := hdi_full (by dsimp only [d00, ds, de] at hpos; clear * - hpos; omega)
      have hdi_eq : di[i]'(hdil.symm ▸ hi) =
          min ((bf[i + 1]'(s5_lt_succ_len hbfl hi)).deg - 2) ((cf[i + 1]'(s5_lt_succ_len hcfl hi)).deg - 2) := by
        simp only [hfull, caps, List.getElem_ofFn]
      have hp := hpt_clean i hi; clear * - hdi_eq hp; omega
    have hW_le2 : ∀ i (hi : i < M - 1),
        ebi[i]'(hebl.symm ▸ hi) + eci[i]'(hecl.symm ▸ hi) ≤ eb0 + ec0 + 2 := fun i hi => by
      have hp := hpt_clean i hi
      have hbd := hb_dom _ (List.getElem_mem (l := bf) (n := i + 1) (by clear * - hi hbfl; omega))
      have hcd := hc_dom _ (List.getElem_mem (l := cf) (n := i + 1) (by clear * - hi hcfl; omega))
      have hbg := hbf_ge3 _ (List.getElem_mem (l := bf) (n := i + 1) (by clear * - hi hbfl; omega))
      by_cases hd0 : d00 = 0
      · clear * - hp hbd hcd hb0e hc0e hd0 hds0 hde0; omega
      · rcases hxor (by clear * - hd0; omega) i hi with hz | hz
        · clear * - hp hz hcd hbg hb0e hc0e hbf0 hds0 hde0; omega
        · clear * - hp hz hbd hbf0 hds0 hde0; omega
    have heb0_eq : eb0 = (bf[0]'(s5_lt0_len hbfl hM3)).deg - 3 - (sr - s5DcapInt bf cf) := rfl
    have hec0_eq : ec0 = (cf[0]'(s5_lt0_len hcfl hM3)).deg - 3 - (sr - s5DcapInt bf cf) := rfl
    have hDm_hub_e0 : Dm - 2 ≤ (bf[0]'(s5_lt0_len hbfl hM3)).dF + (cf[0]'(s5_lt0_len hcfl hM3)).u1 ∨
        (Dm - 2 ≤ (eb0 + ec0) + (bf[0]'(s5_lt0_len hbfl hM3)).dF + (cf[0]'(s5_lt0_len hcfl hM3)).u1 ∧
          (Dm - 1 ≤ (eb0 + ec0) + (bf[0]'(s5_lt0_len hbfl hM3)).dF + (cf[0]'(s5_lt0_len hcfl hM3)).u1 ∨
            ∃ u1 u2 : Fin (M - 1), u1 ≠ u2 ∧
              1 ≤ (ebi[u1.val]'(hebl.symm ▸ u1.isLt) + eci[u1.val]'(hecl.symm ▸ u1.isLt)) +
                (bf[u1.val + 1]'(s5_lt_succ_len hbfl u1.isLt)).dF + (cf[u1.val + 1]'(s5_lt_succ_len hcfl u1.isLt)).u1 ∧
              1 ≤ (ebi[u2.val]'(hebl.symm ▸ u2.isLt) + eci[u2.val]'(hecl.symm ▸ u2.isLt)) +
                (bf[u2.val + 1]'(s5_lt_succ_len hbfl u2.isLt)).dF + (cf[u2.val + 1]'(s5_lt_succ_len hcfl u2.isLt)).u1)) := by
      by_cases hge2 : 2 ≤ eb0 + ec0
      · exact Or.inr ⟨by clear * - hge2 hDm_u1 hDm3; omega, Or.inl (by clear * - hge2 hDm_u1 hDm3; omega)⟩
      · by_cases heq0 : eb0 + ec0 = 0
        · have hd00_1 : d00 = 1 := by clear * - hb0e hbf0 heq0 hds0; omega
          have hc0_4 : (cf[0]'(s5_lt0_len hcfl hM3)).deg = 4 := by clear * - hc0e hcf0 hd00_1 heq0 hde0; omega
          rcases hDm_c4_d00 hc0_4 with hle | hok
          · exfalso; clear * - hd00_1 hd00_eq hle; omega
          · exact Or.inl hok
        · have heq1 : eb0 + ec0 = 1 := by clear * - hge2 heq0; omega
          have hd00_1 : d00 = 1 := by clear * - hb0e hc0e hbf0 hcf0 heq1 hds0 hde0; omega
          have heb0_0 : eb0 = 0 := by clear * - hb0e hbf0 hd00_1 hds0; omega
          have hec0_1 : ec0 = 1 := by clear * - heq1 heb0_0; omega
          right; refine ⟨by clear * - heq1 hDm_u1 hDm3; omega, Or.inr ?_⟩
          by_contra hno2; push Not at hno2
          have hex_eb : ∃ u0 : Fin (M - 1), 1 ≤ ebi[u0.val]'(hebl.symm ▸ u0.isLt) := by
            by_contra hz; push Not at hz
            have hs0 : ebi.sum = 0 := List.sum_eq_zero (fun x hx => by
              rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
              have := hz ⟨i, by clear * - hi hebl; omega⟩; dsimp only at this; clear * - this; omega)
            clear * - hs0 hebt heb0_0 hc1; omega
          rcases hex_eb with ⟨u0, hu0_eb⟩
          have hec_u0 : eci[u0.val]'(hecl.symm ▸ u0.isLt) = 0 := by
            rcases hxor (by clear * - hd00_1; omega) u0.val u0.isLt with hz | hz
            · exfalso; clear * - hz hu0_eb; omega
            · exact hz
          have hall_ne : ∀ v : Fin (M - 1), v ≠ u0 →
              ebi[v.val]'(hebl.symm ▸ v.isLt) = 0 ∧ eci[v.val]'(hecl.symm ▸ v.isLt) = 0 := fun v hv => by
            have := hno2 u0 v hv.symm (by clear * - hu0_eb; omega); clear * - this; omega
          have heci_sum0 : eci.sum = 0 := by
            apply List.sum_eq_zero; intro x hx; rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
            by_cases hiu : i = u0.val; · subst hiu; exact hec_u0
            · exact (hall_ne ⟨i, by clear * - hi hecl; omega⟩ (fun h => hiu (congrArg Fin.val h))).2
          have hb1_1 : b₁ = 1 := by clear * - hect hec0_1 heci_sum0; omega
          have hdi_sum : M - 2 ≤ di.sum := by
            have hof : di = List.ofFn (fun k : Fin (M - 1) => di[k.val]'(hdil.symm ▸ k.isLt)) := by
              apply List.ext_getElem (by clear * - hdil; simp [hdil]); intro i hi _; simp
            rw [hof, List.sum_ofFn, ← Finset.add_sum_erase _ _ (Finset.mem_univ u0)]
            have hle : M - 2 ≤ ∑ k ∈ Finset.univ.erase u0, di[k.val]'(hdil.symm ▸ k.isLt) := by
              calc M - 2 = ∑ _ ∈ Finset.univ.erase u0, 1 := by simp [Finset.card_erase_of_mem (Finset.mem_univ u0)]; clear * - hM3; omega
                _ ≤ _ := Finset.sum_le_sum (fun k hk => by
                  have hptk := hpt_clean k.val k.isLt
                  have hbk3 := hbf_ge3 _ (List.getElem_mem (l := bf) (n := k.val + 1) (by clear * - k hbfl; omega))
                  have hzk := (hall_ne k (Finset.ne_of_mem_erase hk)).1
                  clear * - hptk hbk3 hzk; omega)
            clear * - hle; omega
          clear * - hdt hd00_1 hdi_sum hsrb hb1_1 hM3; omega
    have hO_dom_all : ∀ u : Fin (M - 1),
        (cf[u.val + 1]'(s5_lt_succ_len hcfl u.isLt)).dF ≤ (cf[0]'(s5_lt0_len hcfl hM3)).dF + Dm ∨
        ((cf[u.val + 1]'(s5_lt_succ_len hcfl u.isLt)).deg = 2 ∧
          s5ItemO (cf[u.val + 1]'(s5_lt_succ_len hcfl u.isLt)) = 0 ∧
          2 * (cf[u.val + 1]'(s5_lt_succ_len hcfl u.isLt)).dF + Dm ≤ s5ItemsDF cf + 1) := fun u => by
      by_cases h3 : 3 ≤ (cf[u.val + 1]'(s5_lt_succ_len hcfl u.isLt)).deg
      · exact Or.inl (hmax_big u h3)
      · have hd2 : (cf[u.val + 1]'(s5_lt_succ_len hcfl u.isLt)).deg = 2 := by
          have := hc2 _ (List.getElem_mem (l := cf) (n := u.val + 1) (by clear * - u hcfl; omega)); clear * - this h3; omega
        rcases hcf_d2_inv _ (List.getElem_mem (l := cf) (n := u.val + 1) (by clear * - u hcfl; omega)) hd2 with htop | ⟨hO0, h2⟩
        · exact Or.inl htop
        · exact Or.inr ⟨hd2, hO0, h2⟩
    have hcost_all : ∀ u : Fin (M - 1), 1 + ((bf[u.val + 1]'(s5_lt_succ_len hbfl u.isLt)).dF +
        (cf[u.val + 1]'(s5_lt_succ_len hcfl u.isLt)).dF) +
        (ebi[u.val]'(hebl.symm ▸ u.isLt) + eci[u.val]'(hecl.symm ▸ u.isLt)) ≤ (t - M) + q - 1 := fun u => by
      have hB0u := hsum_dF2 bf hbfl 0 (u.val + 1) (by clear * - hM3; omega) (by clear * - u; omega) (by clear * -; omega)
      have hBu_le : 2 * (bf[u.val + 1]'(s5_lt_succ_len hbfl u.isLt)).dF ≤ s5ItemsDF bf := by
        have h1 := hbf_dom_dF _ (List.getElem_mem (l := bf) (n := u.val + 1) (by clear * - u hbfl; omega))
        clear * - h1 hB0u; omega
      have hC0u := hsum_dF2 cf hcfl 0 (u.val + 1) (by clear * - hM3; omega) (by clear * - u; omega) (by clear * -; omega)
      have hptu := hpt_clean u.val u.isLt
      have hbu_le4 := hb_dom _ (List.getElem_mem (l := bf) (n := u.val + 1) (by clear * - u hbfl; omega))
      have hbu_ge3 := hbf_ge3 _ (List.getElem_mem (l := bf) (n := u.val + 1) (by clear * - u hbfl; omega))
      have hebu_le := List.le_sum_of_mem (List.getElem_mem (l := ebi) (n := u.val) (by clear * - u hebl; omega))
      have hecu_le := List.le_sum_of_mem (List.getElem_mem (l := eci) (n := u.val) (by clear * - u hecl; omega))
      have hWu_le2 : 2 * (ebi[u.val]'(hebl.symm ▸ u.isLt) + eci[u.val]'(hecl.symm ▸ u.isLt)) ≤ b₁ + c₁ + 2 := by
        have h3 := hW_le2 u.val u.isLt; clear * - hebu_le hecu_le h3 hebt hect; omega
      have hebu_2 : ebi[u.val]'(hebl.symm ▸ u.isLt) ≤ 2 := by clear * - hptu hbu_le4 hbf0; omega
      by_cases hcu2 : (cf[u.val + 1]'(s5_lt_succ_len hcfl u.isLt)).deg = 2
      · have hecu0 : eci[u.val]'(hecl.symm ▸ u.isLt) = 0 := by clear * - hptu hcu2; omega
        have hO0_u : s5ItemO (cf[u.val + 1]'(s5_lt_succ_len hcfl u.isLt)) = 0 := by
          by_contra hneO
          rcases hcf_O_deg _ (List.getElem_mem (l := cf) (n := u.val + 1) (by clear * - u hcfl; omega)) (by clear * - hneO; omega) with ⟨h3, _⟩ | ⟨h5, _⟩
          · clear * - h3 hcu2; omega
          · clear * - h5 hcu2; omega
        have hCu_u1 : (cf[u.val + 1]'(s5_lt_succ_len hcfl u.isLt)).dF ≤ s5ItemsU1 cf := by
          have hsp := s5Item_dF_eq_u1_add_O (cf[u.val + 1]'(s5_lt_succ_len hcfl u.isLt)) (fun op hop => (hcf_ops _ (List.getElem_mem _) op hop).1)
          have hu1_le := List.le_sum_of_mem (List.mem_map_of_mem (f := s5ItemU1) (List.getElem_mem (l := cf) (n := u.val + 1) (by clear * - u hcfl; omega)))
          dsimp only [s5ItemsU1]; dsimp only [S5Item.u1] at hsp; clear * - hsp hO0_u hu1_le; omega
        rcases hcf_d2_inv _ (List.getElem_mem (l := cf) (n := u.val + 1) (by clear * - u hcfl; omega)) hcu2 with htop | ⟨_, h2Cu⟩
        · by_cases h2le : 2 * (cf[u.val + 1]'(s5_lt_succ_len hcfl u.isLt)).dF + Dm ≤ s5ItemsDF cf + 1
          · clear * - hM3 hp2 hpq hq3 hqt hMt1 hb1 hc1 hDm3 hsum_f h3pq hCap0 hDc_ge hCap_df hBu_le h2le hWu_le2 hebu_le hecu0 hebt hebu_2; omega
          · have h2le2 : 2 * (cf[u.val + 1]'(s5_lt_succ_len hcfl u.isLt)).dF ≤ s5ItemsDF cf + Dm := by clear * - htop hC0u; omega
            clear * - hM3 hp2 hpq hq3 hqt hMt1 hMpq hb1 hc1 hDm3 hsum_f h3pq hCap0 hDc_ge hCap_df hBu_le hCu_u1 h2le2 hWu_le2 hebu_le hecu0 hebt hebu_2; omega
        · clear * - hM3 hp2 hpq hq3 hqt hMt1 hb1 hc1 hDm3 hsum_f h3pq hCap0 hDc_ge hCap_df hBu_le h2Cu hWu_le2 hebu_le hecu0 hebt hebu_2; omega
      · have hcu3 : 3 ≤ (cf[u.val + 1]'(s5_lt_succ_len hcfl u.isLt)).deg := by
          have := hc2 _ (List.getElem_mem (l := cf) (n := u.val + 1) (by clear * - u hcfl; omega)); clear * - this hcu2; omega
        have hCu_le : (cf[u.val + 1]'(s5_lt_succ_len hcfl u.isLt)).dF ≤ (cf[0]'(s5_lt0_len hcfl hM3)).dF + Dm :=
          hmax_big u hcu3
        by_cases hO_u : 0 < s5ItemO (cf[u.val + 1]'(s5_lt_succ_len hcfl u.isLt))
        · rcases hcf_O_deg _ (List.getElem_mem (l := cf) (n := u.val + 1) (by clear * - u hcfl; omega)) hO_u with ⟨_, hcu_le4⟩ | ⟨hcu5, hOu2, h2u1_u⟩
          · have hecu_2 : eci[u.val]'(hecl.symm ▸ u.isLt) ≤ 2 := by clear * - hptu hcu_le4; omega
            by_cases hd00_p : 0 < d00
            · have hW1 : ebi[u.val]'(hebl.symm ▸ u.isLt) + eci[u.val]'(hecl.symm ▸ u.isLt) ≤ 1 := by
                rcases hxor (by clear * - hd00_p; omega) u.val u.isLt with hz | hz
                · clear * - hptu hz hbu_ge3 hbu_le4 hbf0 hcu3 hcu_le4; omega
                · clear * - hptu hz hbu_ge3 hbu_le4 hbf0 hcu3 hcu_le4; omega
              clear * - hM3 hp2 hpq hq3 hqt hMt1 hb1 hc1 hDm3 hsum_f h3pq hCap0 hDc_ge hCap_df hB0u hBu_le hC0u hCu_le hC0_lb hW1; omega
            · have hd00_0 : d00 = 0 := by clear * - hd00_p; omega
              have heb0_1 : 1 ≤ eb0 := by clear * - hb0e hbf0 hd00_0 hds0; omega
              have hebu_c1 : ebi[u.val]'(hebl.symm ▸ u.isLt) + 1 ≤ c₁ := by clear * - hebu_le heb0_1 hebt; omega
              by_cases hc0_ge5 : 5 ≤ (cf[0]'(s5_lt0_len hcfl hM3)).deg
              · have hec0_2 : 2 ≤ ec0 := by clear * - hc0e hc0_ge5 hd00_0 hde0; omega
                have hecu_b1 : eci[u.val]'(hecl.symm ▸ u.isLt) + 2 ≤ b₁ := by clear * - hecu_le hec0_2 hect; omega
                clear * - hM3 hp2 hpq hq3 hqt hMt1 hb1 hc1 hDm3 hsum_f h3pq hCap0 hDc_ge hCap_df hB0u hBu_le hC0u hCu_le hC0_lb
                  hWu_le2 hebu_2 hecu_2 hebu_c1 hecu_b1; omega
              · have hc0_4 : (cf[0]'(s5_lt0_len hcfl hM3)).deg = 4 := by clear * - hcf0 hc0_ge5; omega
                have hC0_Dm : Dm - 2 ≤ (cf[0]'(s5_lt0_len hcfl hM3)).dF := hC0_c4 hc0_4
                have hec0_1 : 1 ≤ ec0 := by clear * - hc0e hc0_4 hd00_0 hde0; omega
                have hecu_b1 : eci[u.val]'(hecl.symm ▸ u.isLt) + 1 ≤ b₁ := by clear * - hecu_le hec0_1 hect; omega
                by_cases hcu4 : (cf[u.val + 1]'(s5_lt_succ_len hcfl u.isLt)).deg = 4
                · have hCu_le0 : (cf[u.val + 1]'(s5_lt_succ_len hcfl u.isLt)).dF ≤ (cf[0]'(s5_lt0_len hcfl hM3)).dF := by
                    have hrel := List.pairwise_iff_getElem.mp hcflex 0 (u.val + 1) (by clear * - hM3 hcfl; omega) (by clear * - u hcfl; omega) (by clear * -; omega)
                    dsimp only [s5LexItems] at hrel; clear * - hrel hc0_4 hcu4; omega
                  clear * - hM3 hp2 hpq hq3 hqt hMt1 hb1 hc1 hDm3 hsum_f h3pq hCap0 hDc_ge hCap_df hBu_le hC0u hCu_le0 hC0_Dm
                    hWu_le2 hebu_2 hecu_2 hebu_c1 hecu_b1; omega
                · have hecu_1 : eci[u.val]'(hecl.symm ▸ u.isLt) ≤ 1 := by clear * - hptu hcu_le4 hcu4; omega
                  clear * - hM3 hp2 hpq hq3 hqt hMt1 hb1 hc1 hDm3 hsum_f h3pq hCap0 hDc_ge hCap_df hBu_le hC0u hCu_le hC0_Dm
                    hWu_le2 hebu_2 hecu_1 hebu_c1 hecu_b1; omega
          · have hc0_ge5 : 5 ≤ (cf[0]'(s5_lt0_len hcfl hM3)).deg := by
              have := hc_dom _ (List.getElem_mem (l := cf) (n := u.val + 1) (by clear * - u hcfl; omega)); clear * - this hcu5; omega
            have he0_ge1 : 1 ≤ eb0 + ec0 := by clear * - hb0e hc0e hbf0 hc0_ge5 hds0 hde0; omega
            have h2Cu : 2 * (cf[u.val + 1]'(s5_lt_succ_len hcfl u.isLt)).dF ≤ s5ItemsDF cf := by
              rcases hDm_O_ex with ⟨ydm, hydm_in, hydm_O⟩
              rcases List.getElem_of_mem hydm_in with ⟨kdm, hkdm, rfl⟩
              have hne_dm : kdm ≠ u.val + 1 := fun he => by subst he; clear * - hydm_O hOu2 hDm3; omega
              have hsp_all : s5ItemsDF cf = s5ItemsU1 cf + (cf.map s5ItemO).sum := by
                have h1 : ∀ L : List S5Item, (∀ it ∈ L, ∀ op ∈ it.ops, 1 ≤ s5OpDF op) →
                    s5ItemsDF L = s5ItemsU1 L + (L.map s5ItemO).sum := fun L => by
                  induction L with
                  | nil => intro _; simp [s5ItemsDF, s5ItemsU1]
                  | cons a tl ihL =>
                    intro h1op; have hspa := s5Item_dF_eq_u1_add_O a (h1op a (by simp))
                    dsimp only [S5Item.u1] at hspa
                    have ihr := ihL (fun x hx => h1op x (List.mem_cons_of_mem a hx))
                    dsimp only [s5ItemsDF, s5ItemsU1] at ihr ⊢; simp only [List.map_cons, List.sum_cons]; clear * - hspa ihr; omega
                exact h1 cf (fun it hit op hop => (hcf_ops it hit op hop).1)
              have h2O : s5ItemO (cf[kdm]'hkdm) + s5ItemO (cf[u.val + 1]'(s5_lt_succ_len hcfl u.isLt)) ≤ (cf.map s5ItemO).sum := by
                have h1 : (cf.map s5ItemO).sum = ∑ k : Fin M, s5ItemO (cf[k.val]'(by clear * - k hcfl; omega)) := by
                  rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by clear * - hcfl; simp [hcfl]); intro k hk _; simp
                rw [h1]
                have hle := Finset.sum_le_sum_of_subset (f := fun k : Fin M => s5ItemO (cf[k.val]'(by clear * - k hcfl; omega)))
                  (Finset.subset_univ ({⟨kdm, by clear * - hkdm hcfl; omega⟩, ⟨u.val + 1, by clear * - u; omega⟩} : Finset (Fin M)))
                rw [Finset.sum_pair (fun h => hne_dm (congrArg Fin.val h))] at hle; exact hle
              have hsp_u := s5Item_dF_eq_u1_add_O (cf[u.val + 1]'(s5_lt_succ_len hcfl u.isLt)) (fun op hop => (hcf_ops _ (List.getElem_mem _) op hop).1)
              clear * - hsp_all h2O hydm_O hOu2 h2u1_u hsp_u hDm3; omega
            clear * - hM3 hp2 hpq hq3 hqt hMt1 hb1 hc1 hDm3 hsum_f h3pq hCap0 hDc_ge hCap_df hBu_le h2Cu hWu_le2 hebu_le hecu_le hebt hect he0_ge1; omega
        · have hO0_u : s5ItemO (cf[u.val + 1]'(s5_lt_succ_len hcfl u.isLt)) = 0 := by clear * - hO_u; omega
          have hCu_eq : (cf[u.val + 1]'(s5_lt_succ_len hcfl u.isLt)).dF = (cf[u.val + 1]'(s5_lt_succ_len hcfl u.isLt)).u1 := by
            have := s5Item_dF_eq_u1_add_O (cf[u.val + 1]'(s5_lt_succ_len hcfl u.isLt)) (fun op hop => (hcf_ops _ (List.getElem_mem _) op hop).1); clear * - this hO0_u; omega
          have hCu_u1 : (cf[u.val + 1]'(s5_lt_succ_len hcfl u.isLt)).dF ≤ s5ItemsU1 cf := by
            have hu1_le := List.le_sum_of_mem (List.mem_map_of_mem (f := s5ItemU1) (List.getElem_mem (l := cf) (n := u.val + 1) (by clear * - u hcfl; omega)))
            dsimp only [s5ItemsU1]; dsimp only [S5Item.u1] at hCu_eq; clear * - hCu_eq hu1_le; omega
          have h2Cu2 : 2 * (cf[u.val + 1]'(s5_lt_succ_len hcfl u.isLt)).dF ≤ s5ItemsDF cf + Dm := by
            clear * - hC0u hCu_le; omega
          by_cases he0z : eb0 + ec0 = 0
          · have hd00_1 : d00 = 1 := by clear * - hb0e hbf0 he0z hds0; omega
            have hc0_4 : (cf[0]'(s5_lt0_len hcfl hM3)).deg = 4 := by clear * - hc0e hcf0 hd00_1 he0z hde0; omega
            have hcu_le4 : (cf[u.val + 1]'(s5_lt_succ_len hcfl u.isLt)).deg ≤ 4 := by
              have := hc_dom _ (List.getElem_mem (l := cf) (n := u.val + 1) (by clear * - u hcfl; omega)); clear * - this hc0_4; omega
            have hW_le1 : ebi[u.val]'(hebl.symm ▸ u.isLt) + eci[u.val]'(hecl.symm ▸ u.isLt) ≤ 1 := by
              rcases hxor (by clear * - hd00_1; omega) u.val u.isLt with hz | hz
              · clear * - hptu hz hbu_ge3 hbu_le4 hbf0 hcu3 hcu_le4; omega
              · clear * - hptu hz hbu_ge3 hbu_le4 hbf0 hcu3 hcu_le4; omega
            clear * - hM3 hp2 hpq hq3 hqt hMt1 hMpq hb1 hc1 hDm3 hsum_f h3pq hCap0 hDc_ge hCap_df hBu_le hCu_u1 h2Cu2 hW_le1; omega
          · have he0_ge1 : 1 ≤ eb0 + ec0 := by clear * - he0z; omega
            clear * - hM3 hp2 hpq hq3 hqt hMt1 hMpq hb1 hc1 hDm3 hsum_f h3pq hCap0 hDc_ge hCap_df hBu_le hCu_u1 h2Cu2 hWu_le2 hebu_le hecu_le hebt hect he0_ge1; omega
    exact s5_F3A_dmge3_close_alloc hM3 hp2 hpq hq3 hqt hMt1 hMpq hb1 hc1 hDm3 bf cf hbfl hcfl
      hbf_all hcf_all hbf_op1 hcf_ops hbf_d2
      (by have h1 := hCap0_pair.1
          have h2 := hCap0_pair.2 _ (List.getElem_mem (l := bf) (n := 0) (by clear * - hM3 hbfl; omega)) _
            (List.getElem_mem (l := cf) (n := 0) (by clear * - hM3 hcfl; omega))
          clear * - h1 h2; omega)
      hCap_df hDm_ex
      (fun u => ⟨hO_dom_all u, Or.inr (by have := (hcf_O_le _ (List.getElem_mem (l := cf) (n := u.val + 1) (by clear * - u hcfl; omega))).1; clear * - this; omega)⟩)
      (Or.inr (Or.inl hc_dom)) (Or.inl hb_dom) hub_b hna3 js je di ebi eci hdil hebl hecl hDm_hub_e0 hdt hb0e hc0e hpt
      hebt hect hne hxor hsum_f hcost_all hd



end

private lemma fin_sum_eq_list_map_sum {α β : Type*} [AddCommMonoid β] {M : ℕ} (f : Fin M → α) (g : α → β) :
    (∑ i : Fin M, g (f i)) = ((List.ofFn f).map g).sum := by
  rw [List.map_ofFn, List.sum_ofFn]; rfl

theorem main : H1 → H2 → H3 → OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1.H3 := by
  intro hH1 hH2 hH3 n p q t sr b₁ c₁ Dm u0 bp B C a O
  dsimp only
  intro hp2 hpq hq3 hqt hMt1 hMpq hb1 hc1 hDm1 hBCO hB0 hC0 hB3cl hlex hOdeg hOterm hC2 hbp hC5u0 hC4c0 hDminv hwu0 hubb hs1 hs2 hsumf hsrc hsrb hdone
  have : Fact H3 := ⟨hH3⟩
  have hM3 : 3 ≤ n + 3 := by omega
  have h2u1_d2 : ∀ i : Fin (n + 3), C i = 2 → 2 * (O i).count 1 ≤ (∑ j, (O j).count 1) + 1 := fun i h2 => by
    rcases hwu0 with ⟨w, hw3, hwu⟩
    have hne : i ≠ w := fun he => by subst he; clear * - h2 hw3; omega
    have h2s : (O i).count 1 + (O w).count 1 ≤ ∑ j : Fin (n + 3), (O j).count 1 := by
      have hle := Finset.sum_le_sum_of_subset (f := fun j : Fin (n + 3) => (O j).count 1)
        (Finset.subset_univ ({i, w} : Finset (Fin (n + 3))))
      rw [Finset.sum_pair hne] at hle; exact hle
    have hle := (hC2 i h2).2
    clear * - h2s hwu hle; omega
  have hna3 : ¬(sr = (n + 3) - 2 ∧ b₁ = 1 ∧ c₁ = 1 ∧ ∀ i : Fin (n + 3), B i = 3 ∧ C i = 3) := by
    rintro ⟨_, _, _, hall⟩; have := (hall 0).1; clear * - this hB0; omega
  have hsr_or : sr ≤ (∑ i : Fin (n + 3), min (B i - 2) (C i - 2)) - 1 ∨ n + 3 = 3 := by
    rcases hdone with h3 | ⟨hsr, _⟩; exact Or.inr h3; exact Or.inl hsr
  have hsplit_O : ∀ i : Fin (n + 3), (O i).sum = (O i).count 1 + ((O i).filter (2 ≤ ·)).sum := fun i => by
    have h1 := (hBCO i).2.2.2.2
    have aux : ∀ xs : List ℕ, (∀ x ∈ xs, 1 ≤ x) → xs.sum = xs.count 1 + (xs.filter (fun x => decide (2 ≤ x))).sum := by
      intro xs h; induction xs with | nil => simp | cons x tl ih =>
        have hx := h x (by simp); have iht := ih (fun y hy => h y (by simp [hy]))
        simp only [List.sum_cons, List.count_cons, List.filter_cons]
        by_cases hx1 : x = 1
        · subst hx1; simp [iht]; omega
        · have hx2 : 2 ≤ x := by clear * - hx hx1; omega
          simp [hx1, hx2, iht]; omega
    exact aux (O i) (fun x hx => (h1 x hx).1)
  have hU1_le_F : (∑ i : Fin (n + 3), (O i).count 1) ≤ ∑ i : Fin (n + 3), (O i).sum :=
    Finset.sum_le_sum (fun i _ => by rw [hsplit_O i]; omega)
  by_cases hDm2 : Dm ≤ 2
  · dsimp only [H1] at hH1
    let D (s : Bool) (i : Fin (n + 3)) : ℕ := if s then B i else C i
    let Ob (s : Bool) (i : Fin (n + 3)) : List ℕ := if s then List.replicate (a i) 1 else O i
    have hOb_sum_t : ∀ i, (Ob true i).sum = a i := fun i => by simp [Ob]
    rcases hH1 n p q t sr b₁ c₁ D Ob hp2 hpq hq3 hqt hMt1 hMpq hb1 hc1
        (fun s i => by
          cases s
          · exact ⟨(hBCO i).2.2.1, fun x hx => ⟨((hBCO i).2.2.2.2 x hx).1, le_trans ((hBCO i).2.2.2.2 x hx).2 hDm2⟩⟩
          · exact ⟨by simp only [D, ↓reduceIte]; have := (hBCO i).1; clear * - this; omega, fun x hx => by
              have h1 := (List.mem_replicate.mp hx).2; subst h1; omega⟩)
        (fun s i j hij => by
          cases s
          · exact (hlex i j hij).2
          · simpa [D, Ob] using (hlex i j hij).1)
        (fun s => by cases s; rcases hC0 with h | h <;> simp [D, h]; simp [D, hB0])
        hs1 hs2 (by simp only [Ob, ite_true, Bool.false_eq_true, ite_false, List.sum_replicate, smul_eq_mul, mul_one]; exact hsumf) hsrc hsrb
        (fun s i h2 => by
          cases s
          · have h1 := h2u1_d2 i h2
            have hO0 := (hC2 i h2).1
            have hsp := hsplit_O i
            dsimp only [Ob] at *; simp only [Bool.false_eq_true, ↓reduceIte] at *
            clear * - h1 hO0 hsp hU1_le_F; omega
          · exfalso; have := (hBCO i).1; simp only [D, ↓reduceIte] at h2; clear * - this h2; omega)
        (Or.inl ⟨true, fun i h2 => by exfalso; have := (hBCO i).1; simp only [D, ↓reduceIte] at h2; clear * - this h2; omega⟩)
        (fun _ ⟨h3, _⟩ => by simp only [D, ↓reduceIte] at h3; clear * - h3 hB0; omega)
        (fun ⟨hall, hsr', hb1', hc1'⟩ => hna3 ⟨hsr', hb1', hc1', fun i => ⟨hall true i, hall false i⟩⟩)
        hsr_or with
      ⟨πb, d0, e0, k0, m, j, di, ek, P, tg, htg_len, hd0, hj, hsr_e, hkt, hkf, hd0s, hdIs, hforb, hm, hF0, hF1, hF2, hW⟩
    let Q (i : Fin (n + 3)) (k : Fin 3) : ℕ := (tg true i).count k
    let T (i : Fin (n + 3)) (k : Fin 3) : List ℕ :=
      (((O (πb false i)).zip (tg false i)).filter (fun z => decide (z.2 = k))).map Prod.fst
    have hQ_sum : ∀ i k, (((Ob true (πb true i)).zip (tg true i)).map (fun z => if z.2 = k then z.1 else 0)).sum = Q i k := fun i k =>
      s5_zip_ones_sum_cert _ _ (htg_len true i).symm (fun x hx => (List.mem_replicate.mp hx).2) k
    have hT_sum : ∀ i k, (((Ob false (πb false i)).zip (tg false i)).map (fun z => if z.2 = k then z.1 else 0)).sum = (T i k).sum := fun i k =>
      ((s5_nat_tagged_fin3_props ((O (πb false i)).zip (tg false i))).2.1 k).symm
    have hface_eq : ∀ k : Fin 3,
        (∑ i : Fin (n + 3), (Q i k + (T i k).sum)) =
        ∑ s : Bool, ∑ i : Fin (n + 3), (((Ob s (πb s i)).zip (tg s i)).map (fun z => if z.2 = k then z.1 else 0)).sum := fun k => by
      rw [Fintype.sum_bool, Finset.sum_add_distrib]
      exact congrArg₂ (· + ·) (Finset.sum_congr rfl (fun i _ => (hQ_sum i k).symm))
        (Finset.sum_congr rfl (fun i _ => (hT_sum i k).symm))
    refine ⟨πb true, πb false, d0, e0 true, e0 false, k0 true, k0 false, m, j true, j false, di, ek true, ek false, P, Q, T,
      ?_, ?_, hj, hsr_e, hkt, hkf, hd0s true, hd0s false, ?_, hm,
      by rw [hface_eq 0]; exact hF0, by rw [hface_eq 1]; exact hF1, by rw [hface_eq 2]; exact hF2, hW⟩
    · intro i; refine ⟨?_, ?_⟩
      · rw [s5_list_count_fin3_sum (tg true i), htg_len true i]; simp [Ob]
      · have hlen := htg_len false i; simp only [Ob, Bool.false_eq_true, ↓reduceIte] at hlen
        have hp := (s5_nat_tagged_fin3_props ((O (πb false i)).zip (tg false i))).1
        rwa [List.map_fst_zip (le_of_eq hlen.symm)] at hp
    · rcases hd0 with h0 | h1 | h2 | h3
      · exact Or.inr ⟨0, Finset.card_eq_zero.mp h0⟩
      · exact Or.inr ⟨1, Finset.card_eq_zero.mp h1⟩
      · exact Or.inr ⟨2, Finset.card_eq_zero.mp h2⟩
      · exact Or.inl h3
    · intro x
      refine ⟨by simpa [D] using hdIs true x, by simpa [D] using hdIs false x, ?_, ?_⟩
      · dsimp only [Q]; exact List.count_eq_zero.mpr (fun hm => hforb true x (P x + 2) hm rfl)
      · exact (s5_nat_tagged_fin3_props ((O (πb false x.succ)).zip (tg false x.succ))).2.2 (P x + 2)
          (fun z hz => hforb false x z.2 (List.of_mem_zip hz).2)
  · have hDm3 : 3 ≤ Dm := by clear * - hDm2; omega
    rcases hDminv.resolve_left hDm2 with ⟨hDm_bd, hDm_b0, ⟨i_dm, hi_dm⟩⟩
    have hDc_ge : (∑ i : Fin (n + 3), (O i).count 1) + Dm ≤ ∑ i : Fin (n + 3), (O i).sum := by
      have h1 : (∑ i : Fin (n + 3), (O i).sum) = (∑ i, (O i).count 1) + (∑ i, ((O i).filter (2 ≤ ·)).sum) := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl (fun i _ => hsplit_O i)
      have h2 : Dm ≤ ∑ i : Fin (n + 3), ((O i).filter (2 ≤ ·)).sum :=
        le_trans hi_dm (Finset.single_le_sum (f := fun i : Fin (n + 3) => ((O i).filter (2 ≤ ·)).sum) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i_dm))
      clear * - h1 h2; omega
    have hu0_le_U1 : u0 ≤ ∑ i : Fin (n + 3), (O i).count 1 := by
      rcases hwu0 with ⟨w, _, hwu⟩
      exact le_trans hwu (Finset.single_le_sum (f := fun i : Fin (n + 3) => (O i).count 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ w))
    have hbp_le_a0 : bp ≤ a 0 := by
      by_cases hp : 0 < bp
      · exact (hbp hp).2 0 hB0
      · omega
    have hB1_4 : 0 < bp → B ⟨1, by omega⟩ = 4 := fun hp => by
      have hcnt := (hbp hp).1
      by_contra hne4
      have hlt4 : B ⟨1, by omega⟩ < 4 := by have := (hBCO ⟨1, by omega⟩).2.1; clear * - this hne4; omega
      have hsub : univ.filter (B · = 4) ⊆ {0} := fun i hi => by
        rw [Finset.mem_singleton]
        by_contra hi0
        have hi1 : 1 ≤ i.val := by cases i with | mk v hv => dsimp only; by_contra h; exact hi0 (Fin.ext (by show v = 0; omega))
        have hbi4 : B i = 4 := (Finset.mem_filter.mp hi).2
        by_cases he : i.val = 1
        · have heq : i = ⟨1, by omega⟩ := Fin.ext he; rw [heq] at hbi4; clear * - hbi4 hlt4; omega
        · have hlex1 := (hlex ⟨1, by omega⟩ i (by show 1 < i.val; omega)).1
          clear * - hlex1 hbi4 hlt4; omega
      have hle1 : (univ.filter (B · = 4)).card ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
      clear * - hcnt hle1; omega
    have h2bp_le_A : 2 * bp ≤ ∑ i : Fin (n + 3), a i := by
      by_cases hp : 0 < bp
      · have h0 := (hbp hp).2 0 hB0
        have h1 := (hbp hp).2 ⟨1, by omega⟩ (hB1_4 hp)
        have hle := Finset.sum_le_sum_of_subset (f := a) (Finset.subset_univ ({0, ⟨1, by omega⟩} : Finset (Fin (n + 3))))
        rw [Finset.sum_pair (by intro h; simp at h)] at hle
        clear * - h0 h1 hle; omega
      · omega
    have hCap0 : 2 * (Dm - 1) ≤ b₁ + c₁ + (∑ i, a i) + (∑ i, (O i).count 1) := by
      rcases hDm_bd with h1 | ⟨h1, h2⟩
      · clear * - h1 h2bp_le_A hb1 hc1; omega
      · clear * - h1 h2 h2bp_le_A hu0_le_U1 hb1; omega
    have hCap_pair : ∀ i j : Fin (n + 3), Dm + a i + (O j).count 1 ≤ b₁ + c₁ + (∑ r, a r) + (∑ r, (O r).count 1) := fun i j => by
      have hj := Finset.single_le_sum (f := fun r : Fin (n + 3) => (O r).count 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      have hi_bp : a i + bp ≤ ∑ r : Fin (n + 3), a r := by
        by_cases hp : 0 < bp
        · by_cases hi0 : i = 0
          · subst hi0
            have h1 := (hbp hp).2 ⟨1, by omega⟩ (hB1_4 hp)
            have hle := Finset.sum_le_sum_of_subset (f := a) (Finset.subset_univ ({0, ⟨1, by omega⟩} : Finset (Fin (n + 3))))
            rw [Finset.sum_pair (by intro h; simp at h)] at hle; clear * - h1 hle; omega
          · have h0 := (hbp hp).2 0 hB0
            have hle := Finset.sum_le_sum_of_subset (f := a) (Finset.subset_univ ({0, i} : Finset (Fin (n + 3))))
            rw [Finset.sum_pair (Ne.symm hi0)] at hle; clear * - h0 hle; omega
        · have hi := Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i); clear * - hi hp; omega
      rcases hDm_bd with h1 | ⟨_, h2⟩
      · clear * - h1 hi_bp hj hb1 hc1; omega
      · clear * - h2 hi_bp hj hb1; omega
    by_cases hD1 : Dm - 2 ≤ a 0
    · dsimp only [H2] at hH2
      exact hH2 n p q t sr b₁ c₁ Dm B C a O hp2 hpq hq3 hqt hMt1 hMpq hb1 hc1 hDm3
        (fun i => ⟨by have := (hBCO i).1; omega, (hBCO i).2.2.1, (hBCO i).2.2.2.2⟩)
        hlex (by clear * - hB0; omega) (by rcases hC0 with h | h <;> omega)
        (fun i h2 => by exfalso; have := (hBCO i).1; clear * - this h2; omega)
        (fun i h3 _ => by have := (hBCO (Fin.last (n + 2))).2.2.1; clear * - hB0 h3 this; omega)
        (fun i h3 _ => by have h5 := (hBCO 0).2.2.2.1; have h3b := (hBCO (Fin.last (n + 2))).1; clear * - h3 h5 h3b; omega)
        (Or.inl (Or.inl hD1)) hCap0 hCap_pair (by clear * - hCap0 hDc_ge hDm3; omega) (by clear * - hDc_ge; omega)
        (fun i h2 => Or.inr (Or.inr ⟨(hC2 i h2).1, by
          have h1 := h2u1_d2 i h2; have hO0 := (hC2 i h2).1; have hsp := hsplit_O i
          clear * - h1 hO0 hsp hDc_ge; omega⟩))
        hs1 hs2 hsumf hsrc hubb hna3 hsr_or
    · let bi (i : Fin (n + 3)) : S5Item := ⟨B i, List.replicate (a i) (S5Op.attachC 2 [])⟩
      let ci (i : Fin (n + 3)) : S5Item := ⟨C i, (O i).map (mkDummyOp false)⟩
      let bf : List S5Item := List.ofFn bi
      let cf : List S5Item := List.ofFn ci
      have hbfl : bf.length = n + 3 := List.length_ofFn
      have hcfl : cf.length = n + 3 := List.length_ofFn
      have hrep_v : ∀ m, s5OpsValid true (List.replicate m (S5Op.attachC 2 [])) := fun m => by
        induction m with | zero => trivial | succ m ih => exact ⟨rfl, ⟨le_rfl, trivial⟩, ih⟩
      have hrep_df : ∀ m, s5OpsDF (List.replicate m (S5Op.attachC 2 [])) = m := fun m => by
        induction m with | zero => rfl | succ m ih => simp only [List.replicate_succ, s5OpsDF, s5OpDF, add_zero, ih]; omega
      have hbi_df : ∀ i, (bi i).dF = a i := fun i => hrep_df (a i)
      have hci_p : ∀ i, s5OpsValid false (ci i).ops ∧ (ci i).ops.map s5OpDF = O i := fun i => by
        have h := mkDummyOps_props false (O i) (fun x hx => ((hBCO i).2.2.2.2 x hx).1); exact ⟨h.1, h.2.1⟩
      have hOps_df : ∀ ops, s5OpsDF ops = (ops.map s5OpDF).sum := fun ops => by
        induction ops with | nil => rfl | cons x tl ih => simp [s5OpsDF, ih]
      have hOps_u1 : ∀ ops : List S5Op, (ops.filter (fun op => decide (s5OpDF op = 1))).length = (ops.map s5OpDF).count 1 := fun ops => by
        induction ops with | nil => rfl | cons x tl ih =>
          simp only [List.filter_cons, List.map_cons, List.count_cons]; by_cases h1 : s5OpDF x = 1 <;> simp [h1, ih]
      have hci_df : ∀ i, (ci i).dF = (O i).sum := fun i => by rw [S5Item.dF, hOps_df, (hci_p i).2]
      have hci_u1 : ∀ i, (ci i).u1 = (O i).count 1 := fun i => by rw [S5Item.u1, s5ItemU1, hOps_u1, (hci_p i).2]
      have hci_o2 : ∀ i, s5ItemO (ci i) = ((O i).filter (2 ≤ ·)).sum := fun i => by
        have aux : ∀ ops : List S5Op, ((ops.filter (fun op => decide (2 ≤ s5OpDF op))).map s5OpDF).sum = ((ops.map s5OpDF).filter (2 ≤ ·)).sum := fun ops => by
          induction ops with | nil => rfl | cons x tl ih =>
            simp only [List.filter_cons, List.map_cons]; by_cases h2 : 2 ≤ s5OpDF x <;> simp [h2, ih]
        rw [s5ItemO, aux, (hci_p i).2]
      have hbf_df : s5ItemsDF bf = ∑ i : Fin (n + 3), a i := by
        rw [s5ItemsDF, ← fin_sum_eq_list_map_sum bi S5Item.dF]; exact Finset.sum_congr rfl (fun i _ => hbi_df i)
      have hcf_df : s5ItemsDF cf = ∑ i : Fin (n + 3), (O i).sum := by
        rw [s5ItemsDF, ← fin_sum_eq_list_map_sum ci S5Item.dF]; exact Finset.sum_congr rfl (fun i _ => hci_df i)
      have hcf_u1 : s5ItemsU1 cf = ∑ i : Fin (n + 3), (O i).count 1 := by
        rw [s5ItemsU1, ← fin_sum_eq_list_map_sum ci S5Item.u1]; exact Finset.sum_congr rfl (fun i _ => hci_u1 i)
      have hbf_all : ∀ it ∈ bf, it.valid true := fun it hit => by
        rcases List.mem_ofFn.mp hit with ⟨i, rfl⟩; exact ⟨by dsimp only [bi]; have := (hBCO i).1; clear * - this; omega, hrep_v (a i)⟩
      have hcf_all : ∀ it ∈ cf, it.valid false := fun it hit => by
        rcases List.mem_ofFn.mp hit with ⟨i, rfl⟩; exact ⟨(hBCO i).2.2.1, (hci_p i).1⟩
      have hbf_op1 : ∀ it ∈ bf, ∀ op ∈ it.ops, s5OpDF op = 1 := fun it hit op hop => by
        rcases List.mem_ofFn.mp hit with ⟨i, rfl⟩; rw [List.mem_replicate.mp hop |>.2]; rfl
      have hcf_ops : ∀ it ∈ cf, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm := fun it hit op hop => by
        rcases List.mem_ofFn.mp hit with ⟨i, rfl⟩
        have hm : s5OpDF op ∈ O i := by rw [← (hci_p i).2]; exact List.mem_map_of_mem hop
        exact (hBCO i).2.2.2.2 _ hm
      have hbflex : List.Pairwise s5LexItems bf := by
        rw [List.pairwise_iff_getElem]; intro i j hi hj hij
        simp only [bf, List.getElem_ofFn, s5LexItems, hbi_df]
        exact (hlex ⟨i, hbfl ▸ hi⟩ ⟨j, hbfl ▸ hj⟩ hij).1
      have hcflex : List.Pairwise s5LexItems cf := by
        rw [List.pairwise_iff_getElem]; intro i j hi hj hij
        simp only [cf, List.getElem_ofFn, s5LexItems, hci_df]
        exact (hlex ⟨i, hcfl ▸ hi⟩ ⟨j, hcfl ▸ hj⟩ hij).2
      have hbf0 : (bf[0]'(by omega)).deg = 4 := by simpa [bf, bi] using hB0
      have hcf0 : 4 ≤ (cf[0]'(by omega)).deg := by rcases hC0 with h | h <;> simp [cf, ci, h]
      have hsb : (bf.map S5Item.deg).sum = ∑ i : Fin (n + 3), B i := by rw [← fin_sum_eq_list_map_sum bi S5Item.deg]
      have hsc : (cf.map S5Item.deg).sum = ∑ i : Fin (n + 3), C i := by rw [← fin_sum_eq_list_map_sum ci S5Item.deg]
      have hdc : s5DcapAll bf cf = (∑ i : Fin (n + 3), min (B i - 2) (C i - 2)) - 1 := by
        have h1 := s5DcapAll_add_one_eq bf cf (by omega) hbfl hcfl (by clear * - hbf0; omega) (by clear * - hcf0; omega)
        have h2 : (((bf.map (fun it => it.deg - 2)).zip (cf.map (fun it => it.deg - 2))).map (fun p => min p.1 p.2)).sum =
            ∑ i : Fin (n + 3), min (B i - 2) (C i - 2) := by
          rw [← List.sum_ofFn]; congr 1
          apply List.ext_getElem (by simp [hbfl, hcfl]); intro i hi _
          simp only [List.getElem_map, List.getElem_zip, List.getElem_ofFn, bf, cf, bi, ci]
        rw [h2] at h1; clear * - h1; omega
      have hdi_eq : s5DcapInt bf cf = ∑ j : Fin (n + 2), min (B j.succ - 2) (C j.succ - 2) := by
        dsimp only [s5DcapInt]; rw [← List.sum_ofFn]; congr 1
        apply List.ext_getElem (by simp [hbfl, hcfl]); intro i hi _
        simp only [List.getElem_map, List.getElem_zip, List.getElem_tail, List.getElem_ofFn, bf, cf, bi, ci]; rfl
      have hDm_gt_p : bp + 2 < Dm := by clear * - hD1 hbp_le_a0; omega
      have hDm_3u_c1 : Dm ≤ 3 + bp + u0 ∧ Dm ≤ bp + c₁ := by
        rcases hDm_bd with h1 | h2
        · exfalso; clear * - h1 hDm_gt_p; omega
        · exact h2
      have hc1_ge3 : 3 ≤ c₁ := by clear * - hDm_gt_p hDm_3u_c1; omega
      have hbpw := s5Lex_to_deg_pw hbflex
      have hcpw := s5Lex_to_deg_pw hcflex
      have hid := s5_b4_c5_xb3_dcap_id bf cf hM3 hbfl hcfl hbpw hcpw
        (fun it hit => by rcases List.mem_ofFn.mp hit with ⟨i, rfl⟩; exact ⟨(hBCO i).1, (hBCO i).2.1⟩)
        (fun it hit => by rcases List.mem_ofFn.mp hit with ⟨i, rfl⟩; exact ⟨(hBCO i).2.2.1, (hBCO i).2.2.2.1⟩)
        hbf0 hcf0
      dsimp only at hid
      have hm3_caps : n + 3 = 3 → sr ≤ s5DcapAll bf cf ∧ ((cf[0]'(by omega)).deg = 4 → sr ≤ s5DcapInt bf cf) := fun hM3_eq => by
        have ha4_le3 : (bf.filter (fun z => decide (z.deg = 4))).length ≤ 3 := by rw [← hM3_eq, ← hbfl]; exact List.length_filter_le _ _
        have ha4_pos : 1 ≤ (bf.filter (fun z => decide (z.deg = 4))).length :=
          List.length_pos_of_mem (List.mem_filter.mpr ⟨List.getElem_mem (l := bf) (n := 0) (by omega), by simp [hbf0]⟩)
        have hk54_pos : 1 ≤ (cf.filter (fun z => decide (z.deg = 5))).length + (cf.filter (fun z => decide (z.deg = 4))).length := by
          rcases hC0 with h5 | h4
          · have : 1 ≤ (cf.filter (fun z => decide (z.deg = 5))).length :=
              List.length_pos_of_mem (List.mem_filter.mpr ⟨List.getElem_mem (l := cf) (n := 0) (by omega), by simp [cf, ci, h5]⟩); omega
          · have : 1 ≤ (cf.filter (fun z => decide (z.deg = 4))).length :=
              List.length_pos_of_mem (List.mem_filter.mpr ⟨List.getElem_mem (l := cf) (n := 0) (by omega), by simp [cf, ci, h4]⟩); omega
        refine ⟨by rw [hsb, hsc] at hid; clear * - hid hs1 hs2 hM3_eq hc1_ge3 hb1 ha4_le3 ha4_pos hk54_pos; omega, fun hc0_4 => ?_⟩
        have hk5_0 : (cf.filter (fun z => decide (z.deg = 5))).length = 0 := by
          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]; intro z hz; simp only [decide_eq_true_eq]; intro h5
          rcases List.getElem_of_mem hz with ⟨i, hi, rfl⟩
          cases i with | zero => clear * - h5 hc0_4; omega | succ j =>
            have := list_pairwise_ge_getElem hcpw (i := 0) (j := j + 1) (by omega) hi; clear * - this h5 hc0_4; omega
        rw [hsb, hsc] at hid; clear * - hid hs1 hs2 hM3_eq hc1_ge3 hb1 ha4_le3 ha4_pos hk54_pos hk5_0; omega
      have hsr_le_dcap : sr ≤ s5DcapAll bf cf := by
        rcases hdone with h3 | ⟨hsr, _⟩
        · exact (hm3_caps h3).1
        · rw [hdc]; exact hsr
      have hbf0_eq : bf[0]'(by omega) = bi 0 := by simp [bf]
      have hcf0_eq : cf[0]'(by omega) = ci 0 := by simp [cf]
      have hDm_c4_d00 : (cf[0]'(by omega)).deg = 4 → sr ≤ s5DcapInt bf cf ∨ Dm - 2 ≤ (bf[0]'(by omega)).dF + (cf[0]'(by omega)).u1 := fun hc0_4 => by
        rcases hdone with h3 | ⟨_, hcond⟩
        · exact Or.inl ((hm3_caps h3).2 hc0_4)
        · rcases hcond with h2 | h5 | hint | hhub
          · exfalso; clear * - h2 hDm3; omega
          · exfalso; rw [hcf0_eq] at hc0_4; dsimp only [ci] at hc0_4; clear * - h5 hc0_4; omega
          · exact Or.inl (by rw [hdi_eq]; exact hint)
          · exact Or.inr (by rw [hbf0_eq, hcf0_eq, hbi_df 0, hci_u1 0]; exact hhub)
      have hC0_lb : Dm - 3 ≤ (bf[0]'(by omega)).dF + (cf[0]'(by omega)).dF := by
        rw [hbf0_eq, hcf0_eq, hbi_df 0, hci_df 0]
        have hsp0 := hsplit_O 0
        rcases hC0 with h5 | h4
        · have hu := hC5u0 h5; clear * - hu hsp0 hDm_3u_c1 hbp_le_a0; omega
        · have h4p := hC4c0 h4; clear * - h4p hDm_3u_c1 hbp_le_a0; omega
      have hC0_c4 : (cf[0]'(by omega)).deg = 4 → Dm - 2 ≤ (cf[0]'(by omega)).dF := fun h4 => by
        rw [hcf0_eq, hci_df 0]; rw [hcf0_eq] at h4; dsimp only [ci] at h4
        have h4p := hC4c0 h4; have h0 := hDm_b0 h4p.1; clear * - h4p h0; omega
      have hDm_u1 : Dm ≤ 3 + (bf[0]'(by omega)).dF + (cf[0]'(by omega)).u1 := by
        rw [hbf0_eq, hcf0_eq, hbi_df 0, hci_u1 0]
        rcases hC0 with h5 | h4
        · have hu := hC5u0 h5; clear * - hu hDm_3u_c1 hbp_le_a0; omega
        · have h4p := hC4c0 h4; clear * - h4p hDm_3u_c1 hbp_le_a0; omega
      have hbf_dom : ∀ it ∈ bf, it.dF ≤ (bf[0]'(by omega)).dF := fun it hit => by
        rcases List.mem_ofFn.mp hit with ⟨i, rfl⟩
        rw [hbf0_eq, hbi_df i, hbi_df 0]
        by_cases hi4 : B i = 4
        · by_cases hi0 : i = 0
          · subst hi0; exact le_rfl
          · have hlt : (0 : Fin (n + 3)) < i := by cases i with | mk v hv => show 0 < v; by_contra h; exact hi0 (Fin.ext (by show v = 0; omega))
            have hrel := (hlex 0 i hlt).1; clear * - hrel hB0 hi4; omega
        · have h3 : B i = 3 := by have h1 := (hBCO i).1; have h2 := (hBCO i).2.1; clear * - h1 h2 hi4; omega
          rw [hB3cl i h3]; omega
      have hcert := s5_F3A_terminal_Dmge3_e0 (d := p + q + t + sr + s5ItemsDS bf + s5ItemsDS cf)
        hM3 hp2 hpq hq3 hqt hb1 hc1 hDm3 bf cf hbfl hcfl hbflex hcflex hbf_all hcf_all hbf0
        (fun it hit => by rcases List.mem_ofFn.mp hit with ⟨i, rfl⟩; exact (hBCO i).1)
        hcf0 (fun it hit => by rcases List.mem_ofFn.mp hit with ⟨i, rfl⟩; dsimp only [ci]; have := (hBCO i).2.2.2.1; clear * - this; omega)
        hbf_op1 hcf_ops hbf_dom
        (fun it hit => by rcases List.mem_ofFn.mp hit with ⟨i, rfl⟩; rw [hcf0_eq, hci_o2 i, hci_o2 0, hci_df i, hci_df 0]; exact hOterm i)
        (fun it hit hOp => by rcases List.mem_ofFn.mp hit with ⟨i, rfl⟩; rw [hci_o2] at hOp; exact Or.inl (hOdeg i hOp))
        (fun z hz h2 => by
          rcases List.mem_ofFn.mp hz with ⟨i, rfl⟩
          refine Or.inr ⟨by rw [hci_o2]; exact (hC2 i h2).1, ?_⟩
          rw [hci_df, hcf_df]; have h1 := h2u1_d2 i h2; have hO0 := (hC2 i h2).1; have hsp := hsplit_O i
          clear * - h1 hO0 hsp hDc_ge; omega)
        hC0_lb hC0_c4 hDm_u1 hDm_c4_d00
        ⟨by rw [hbf_df, hcf_u1]; exact hCap0, fun it_b hb it_c hc => by
          rcases List.mem_ofFn.mp hb with ⟨i, rfl⟩; rcases List.mem_ofFn.mp hc with ⟨j, rfl⟩
          rw [hbi_df, hci_u1, hbf_df, hcf_u1]; have := hCap_pair i j; clear * - this; omega⟩
        ⟨ci i_dm, List.mem_ofFn.mpr ⟨i_dm, rfl⟩, by rw [hci_o2]; exact hi_dm⟩
        (by rw [hcf_u1, hcf_df]; exact hDc_ge)
        (by rw [hsb]; exact hs1) (by rw [hsb, hsc]; exact hs2) (by rw [hbf_df, hcf_df]; exact hsumf)
        hsrc hsrb (by rw [hbf_df]; exact hubb) hsr_le_dcap rfl
      rcases hcert n bf cf hbfl hcfl rfl rfl ⟨hMt1, hMpq⟩ hbf_op1 with
        ⟨π, σ, d0, eb, ec, gb, gc, m, jb, jc, r, hb, hc, P, Q, T, hQT, hd0, hj, hsr_e, hkb, hkc, hB0', hC0', hI, hm, hK0, hK1, hK2, hW⟩
      have hbf_df_get : ∀ i : Fin (n + 3), (bf[i.val]'(hbfl.symm ▸ i.isLt)).dF = a i := fun i => by simp only [bf, List.getElem_ofFn, Fin.eta, hbi_df]
      have hbf_deg_get : ∀ i : Fin (n + 3), (bf[i.val]'(hbfl.symm ▸ i.isLt)).deg = B i := fun i => by simp only [bf, List.getElem_ofFn, Fin.eta, bi]
      have hcf_deg_get : ∀ i : Fin (n + 3), (cf[i.val]'(hcfl.symm ▸ i.isLt)).deg = C i := fun i => by simp only [cf, List.getElem_ofFn, Fin.eta, ci]
      have hcf_ops_get : ∀ i : Fin (n + 3), (cf[i.val]'(hcfl.symm ▸ i.isLt)).ops.map s5OpDF = O i := fun i => by simp only [cf, List.getElem_ofFn, Fin.eta, (hci_p i).2]
      exact ⟨π, σ, d0, eb, ec, gb, gc, m, jb, jc, r, hb, hc, P, Q, T,
        fun i => ⟨by simpa only [hbf_df_get] using (hQT i).1, by simpa only [hcf_ops_get] using (hQT i).2⟩,
        hd0, hj, hsr_e, hkb, hkc, by simpa only [hbf_deg_get] using hB0', by simpa only [hcf_deg_get] using hC0',
        fun x => ⟨by simpa only [hbf_deg_get] using (hI x).1, by simpa only [hcf_deg_get] using (hI x).2.1, (hI x).2.2.1, (hI x).2.2.2⟩,
        hm, hK0, hK1, hK2, hW⟩


end OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1
