-- Credit: @Qwert-ly
import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1

noncomputable section
namespace Prism64

variable {Q : Type} [Group Q]

private abbrev π₀ (Q : Type) [Group Q] := QuotientGroup.mk' (commutator Q)

private def Win [Fintype Q] (a b : Q) : Prop :=
  ∃ (A : Type) (_ : Group A) (_ : Fintype A) (f : Q →* A) (l : ℕ) (θ : Bool)
      (U : Bool → Bool × A) (W : Fin 3 → ℕ → Bool × A),
      Function.Surjective f ∧ 2 ≤ l ∧ l ≤ 5 ∧ (l = 5 → 90 ≤ Nat.card A) ∧ Function.Injective U ∧
      (∀ e, W e 0 = U (![false,false,!θ] e)) ∧ (∀ e, W e (2^l) = U (![true,θ,true] e)) ∧
      (∀ e i, i < 2^l → (SimpleGraph.fromRel (fun u v : Bool × A =>
        (u.1 = false ∧ v.1 = true ∧ v.2 = u.2) ∨
        (u.1 = v.1 ∧ v.2 = (if u.1 then f b else f a) * u.2))).Adj (W e i) (W e (i+1))) ∧
      (∀ e i, 0 < i → i < 2^l → ∀ c, W e i ≠ U c) ∧
      (∀ e i, 0 < i → i < 2^l → ∀ d j, 0 < j → j < 2^l → W e i = W d j → e = d ∧ i = j)

private lemma swap_prism [Fintype Q] {a b : Q} (h : Win b a) : Win a b := by
  obtain ⟨A, instG, instF, f, l, θ, U, W, hsurj, hl2, hl5, hl90, hUinj, hW0, hWl, hWadj, hWavoid, hWdisj⟩ := h
  let flip : Bool × A → Bool × A := fun u => (!u.1, u.2)
  have hflip_inj : Function.Injective flip := fun ⟨b1, x1⟩ ⟨b2, x2⟩ heq => by
    simp only [flip, Prod.mk.injEq, Bool.not_inj_iff] at heq
    exact Prod.ext heq.1 heq.2
  refine ⟨A, instG, instF, f, l, θ, fun c => flip (U c), fun e i => flip (W e i),
    hsurj, hl2, hl5, hl90, hflip_inj.comp hUinj,
    fun e => congrArg flip (hW0 e), fun e => congrArg flip (hWl e), ?_,
    fun e i hi1 hi2 c heq => hWavoid e i hi1 hi2 c (hflip_inj heq),
    fun e i hi1 hi2 d j hj1 hj2 heq => hWdisj e i hi1 hi2 d j hj1 hj2 (hflip_inj heq)⟩
  intro e i hi
  obtain ⟨hne, hrel⟩ := hWadj e i hi
  refine ⟨fun heq => hne (hflip_inj heq), ?_⟩
  rcases hrel with (⟨h1, h2, h3⟩ | ⟨h1, h2⟩) | (⟨h1, h2, h3⟩ | ⟨h1, h2⟩)
  · right; left; exact ⟨by simp [flip, h2], by simp [flip, h1], by simpa [flip] using h3.symm⟩
  · left; right
    refine ⟨by simp [flip, h1], ?_⟩
    cases hb : (W e i).1 <;> simp [flip, hb] at h2 ⊢ <;> exact h2
  · left; left; exact ⟨by simp [flip, h2], by simp [flip, h1], by simpa [flip] using h3.symm⟩
  · right; right
    refine ⟨by simp [flip, h1], ?_⟩
    cases hb : (W e (i + 1)).1 <;> simp [flip, hb] at h2 ⊢ <;> exact h2

private lemma commutator_comm {Q : Type} [Group Q]
    (hmet : ∀ u v w z : Q, Commute (u*v*u⁻¹*v⁻¹) (w*z*w⁻¹*z⁻¹))
    {x y : Q} (hx : x ∈ commutator Q) (hy : y ∈ commutator Q) : Commute x y := by
  have hgen : ∀ g ∈ commutator Q, ∀ u v : Q, Commute g (u * v * u⁻¹ * v⁻¹) := by
    intro g hg u v
    rw [commutator_eq_closure] at hg
    induction hg using Subgroup.closure_induction with
    | mem z hz =>
      rcases hz with ⟨s, t, rfl⟩
      exact hmet s t u v
    | one => exact Commute.one_left _
    | mul z1 z2 _ _ ih1 ih2 => exact ih1.mul_left ih2
    | inv z _ ih => exact ih.inv_left
  rw [commutator_eq_closure] at hy
  induction hy using Subgroup.closure_induction with
  | mem z hz =>
    rcases hz with ⟨u, v, rfl⟩
    exact hgen x hx u v
  | one => exact Commute.one_right _
  | mul z1 z2 _ _ ih1 ih2 => exact ih1.mul_right ih2
  | inv z _ ih => exact ih.inv_right

private lemma odd_orderOf {Q : Type} [Group Q] [Fintype Q]
    (hodd : Odd (Nat.card Q)) (x : Q) : Odd (orderOf x) := by
  have hdvd : orderOf x ∣ Nat.card Q := orderOf_dvd_natCard x
  exact hodd.of_dvd_nat hdvd

private lemma odd_orderOf_quot {Q : Type} [Group Q] [Fintype Q]
    (hodd : Odd (Nat.card Q)) (x : Q) :
    Odd (orderOf (QuotientGroup.mk' (commutator Q) x)) := by
  have hdvd1 : orderOf (QuotientGroup.mk' (commutator Q) x) ∣ orderOf x :=
    orderOf_map_dvd (QuotientGroup.mk' (commutator Q)) x
  exact (odd_orderOf hodd x).of_dvd_nat hdvd1

private lemma mem_zpowers_nat {G : Type*} [Group G] {x y : G} {m : ℕ}
    (hm : orderOf x = m) (hm0 : 0 < m) (hy : y ∈ Subgroup.zpowers x) :
    ∃ k < m, y = x ^ k := by
  obtain ⟨z, hz⟩ := hy
  have hpow_m : x ^ m = 1 := hm ▸ pow_orderOf_eq_one x
  have hzpow_m : x ^ (m : ℤ) = 1 := by exact_mod_cast hpow_m
  let r : ℕ := (z % (m : ℤ)).toNat
  have hrm : r < m := by
    have h1 : 0 ≤ z % (m : ℤ) := Int.emod_nonneg z (by omega)
    have h2 : z % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos z (by omega)
    omega
  refine ⟨r, hrm, ?_⟩
  have hdiv : z = (m : ℤ) * (z / (m : ℤ)) + (r : ℤ) := by
    have h1 : 0 ≤ z % (m : ℤ) := Int.emod_nonneg z (by omega)
    have h2 := Int.mul_ediv_add_emod z (m : ℤ)
    have h3 : (r : ℤ) = z % (m : ℤ) := Int.toNat_of_nonneg h1
    omega
  calc y = x ^ z := hz.symm
    _ = x ^ ((m : ℤ) * (z / (m : ℤ)) + (r : ℤ)) := congrArg (x ^ ·) hdiv
    _ = (x ^ (m : ℤ)) ^ (z / (m : ℤ)) * x ^ (r : ℤ) := by rw [zpow_add, zpow_mul]
    _ = x ^ r := by rw [hzpow_m, one_zpow, one_mul, zpow_natCast]

private lemma reverseRail [Fintype Q] {a b : Q} (h : Win a b⁻¹) : Win a b := by
  obtain ⟨A, g, fA, f, l, θ, U, W, hf, hl, hu, h90, hi, hs, ht, he, hn, hd⟩ := h
  refine ⟨A, g, fA, f, l, θ, U, W, hf, hl, hu, h90, hi, hs, ht, ?_, hn, hd⟩
  intro e i hlt
  obtain ⟨hne, hr⟩ := he e i hlt
  refine ⟨hne, ?_⟩
  rcases hr with (h | ⟨h, r⟩) | (h | ⟨h, r⟩)
  · exact Or.inl (Or.inl h)
  · by_cases s : (W e i).1 = true
    · right; right
      refine ⟨h.symm, ?_⟩
      rw [if_pos s, map_inv] at r
      rw [← h, if_pos s, r, mul_inv_cancel_left]
    · left; right
      refine ⟨h, ?_⟩
      rw [if_neg s] at r ⊢
      exact r
  · exact Or.inr (Or.inl h)
  · by_cases s : (W e (i+1)).1 = true
    · left; right
      refine ⟨h.symm, ?_⟩
      rw [if_pos s, map_inv] at r
      rw [← h, if_pos s, r, mul_inv_cancel_left]
    · right; right
      refine ⟨h, ?_⟩
      rw [if_neg s] at r ⊢
      exact r

-- A trace stores the vertices after successive letters. The forward test
-- recognizes a rung or a positive letter. Reversing it recognizes a minus.
private abbrev Trace (α : Type) := Fin 3 → ℕ → Bool × α
private abbrev Addr := Fin 3 × ℕ

private lemma splitAnd {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  simpa only [Bool.and_eq_true] using h

private lemma splitOr {a b : Bool} (h : (a || b) = true) : a = true ∨ b = true := by
  simpa only [Bool.or_eq_true] using h

private def ways : List (Fin 3) := [0,1,2]

private lemma inWays (e : Fin 3) : e ∈ ways := by fin_cases e <;> decide

private def port (n : ℕ) (c : Bool) : Addr := (0, if c then n else 0)

private def slots (n : ℕ) : List Addr :=
  port n false :: port n true ::
    ways.flatMap (fun e => (List.range (n-1)).map (fun i => (e, i+1)))

private lemma interior {n i : ℕ} (e : Fin 3) (hi : 0 < i) (ht : i < n) :
    (e,i) ∈ slots n := by
  unfold slots
  apply List.mem_cons_of_mem
  apply List.mem_cons_of_mem
  exact List.mem_flatMap.mpr ⟨e, inWays e, List.mem_map.mpr
    ⟨i-1, List.mem_range.mpr (by omega), by rw [Nat.sub_add_cancel hi]⟩⟩

private def apart {α : Type} (test : α → α → Bool) : List α → Bool
  | [] => true
  | a :: l => l.all (test a) && apart test l

private lemma apart_ok {α β : Type} (test : α → α → Bool) (f : α → β)
    (ok : ∀ x y, test x y = true → f x ≠ f y)
    (l : List α) (h : apart test l = true) :
    ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := splitAnd h
    have hn := List.all_eq_true.mp ha
    intro x hx y hy he
    rcases List.mem_cons.mp hx with hxa | hxl <;> rcases List.mem_cons.mp hy with hya | hyl
    · exact hxa.trans hya.symm
    · exact (ok a y (hn y hyl) ((congrArg f hxa).symm.trans he)).elim
    · exact (ok a x (hn x hxl) ((congrArg f hya).symm.trans he.symm)).elim
    · exact ih hl x hxl y hyl he

private def links {α : Type} [DecidableEq α] (fwd : Bool → α → α → Bool)
    (x y : Bool × α) : Bool :=
  if x.1 = y.1 then fwd x.1 x.2 y.2 || fwd y.1 y.2 x.2 else decide (x.2 = y.2)

private def testTrace {α : Type} [DecidableEq α] (n : ℕ) (θ : Bool)
    (w : Trace α) (fwd : Bool → α → α → Bool) (sep : α → α → Bool) : Bool :=
  let atPos := fun z : Addr => w z.1 z.2
  (ways.all fun e =>
    (decide (w e 0 = atPos (port n (![false,false,!θ] e))) &&
     decide (w e n = atPos (port n (![true,θ,true] e)))) &&
    (List.range n).all (fun i => links fwd (w e i) (w e (i+1)))) &&
  apart (fun x y => decide ((atPos x).1 ≠ (atPos y).1) || sep (atPos x).2 (atPos y).2)
    (slots n)

private def graph (a b : Q) := SimpleGraph.fromRel (fun u v : Bool × Q =>
  (u.1 = false ∧ v.1 = true ∧ v.2 = u.2) ∨
  (u.1 = v.1 ∧ v.2 = (if u.1 then b else a) * u.2))

private lemma link_ok {α : Type} [DecidableEq α] {a b : Q} (nc : ¬ Commute a b)
    (v : α → Q) (fwd : Bool → α → α → Bool)
    (hf : ∀ t x y, fwd t x y = true → v y = (if t then b else a) * v x)
    (x y : Bool × α) (h : links fwd x y = true) :
    (graph a b).Adj (x.1,v x.2) (y.1,v y.2) := by
  have pos : ∀ t u z, fwd t u z = true → (graph a b).Adj (t,v u) (t,v z) := by
    intro t u z hz
    have eq := hf t u z hz
    refine ⟨?_, Or.inl (Or.inr ⟨rfl, eq⟩)⟩
    intro he
    have ho : (if t then b else a) = 1 := mul_right_cancel
      (eq.symm.trans ((congrArg Prod.snd he).symm.trans (one_mul (v u)).symm))
    cases t
    · exact nc ((show a = 1 from ho).symm ▸ Commute.one_left b)
    · exact nc ((show b = 1 from ho).symm ▸ Commute.one_right a)
  unfold links at h
  split at h
  next he =>
    rcases splitOr h with h | h
    · rw [← he]; exact pos _ _ _ h
    · rw [he]; exact (pos _ _ _ h).symm
  next he =>
    have hv := of_decide_eq_true h
    refine ⟨fun eq => he (Prod.mk.inj eq).1, ?_⟩
    cases sx : x.1 <;> cases sy : y.1
    · exact (he (sx.trans sy.symm)).elim
    · exact Or.inl (Or.inl ⟨rfl, rfl, congrArg v hv.symm⟩)
    · exact Or.inr (Or.inl ⟨rfl, rfl, congrArg v hv⟩)
    · exact (he (sx.trans sy.symm)).elim

private lemma trace_ok [Fintype Q] {α : Type} [DecidableEq α] {a b : Q}
    (nc : ¬ Commute a b) {l : ℕ} (lo : 2 ≤ l) (hi : l < 5) (θ : Bool)
    (w : Trace α) (v : α → Q) (fwd : Bool → α → α → Bool) (sep : α → α → Bool)
    (hf : ∀ t x y, fwd t x y = true → v y = (if t then b else a) * v x)
    (hs : ∀ x y, sep x y = true → v x ≠ v y)
    (h : testTrace (2^l) θ w fwd sep = true) : Win a b := by
  let n := 2^l
  let V := fun x : Bool × α => (x.1,v x.2)
  let F := fun z : Addr => V (w z.1 z.2)
  unfold testTrace at h
  obtain ⟨paths, inj⟩ := splitAnd h
  have path := fun e => splitAnd (List.all_eq_true.mp paths e (inWays e))
  have uniq := apart_ok (fun x y : Addr =>
      decide ((w x.1 x.2).1 ≠ (w y.1 y.2).1) || sep (w x.1 x.2).2 (w y.1 y.2).2) F (by
    intro x y ht eq
    unfold F V at eq
    obtain ⟨hlayer, hvalue⟩ := Prod.mk.inj eq
    rcases splitOr ht with ht | ht
    · exact of_decide_eq_true ht hlayer
    · exact hs _ _ ht hvalue) (slots n) inj
  have hp (c : Bool) : port n c ∈ slots n := by cases c <;> simp [slots]
  have hn : 0 < n := by unfold n; positivity
  refine ⟨Q, inferInstance, inferInstance, MonoidHom.id Q, l, θ, fun c => F (port n c),
    fun e i => F (e,i), Function.surjective_id, lo, hi.le, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y eq
    have e := congrArg Prod.snd (uniq _ (hp x) _ (hp y) eq)
    cases x <;> cases y <;> simp [port] at e ⊢ <;> omega
  · exact fun e => congrArg V (of_decide_eq_true (splitAnd (path e).1).1)
  · exact fun e => congrArg V (of_decide_eq_true (splitAnd (path e).1).2)
  · exact fun e i hlt => link_ok nc v fwd hf _ _
      (List.all_eq_true.mp (path e).2 i (List.mem_range.mpr hlt))
  · intro e i h₁ h₂ c eq
    have he := congrArg Prod.snd (uniq _ (interior e h₁ h₂) _ (hp c) eq)
    cases c <;> simp [port, n] at he <;> omega
  · intro e i h₁ h₂ d j h₃ h₄ eq
    exact Prod.mk.inj (uniq _ (interior e h₁ h₂) _ (interior d h₃ h₄) eq)

-- Coefficients in increasing degree. Padding by zero is immaterial.
private abbrev Poly := List ℤ

private def plusP : Poly → Poly → Poly
  | [], y => y
  | x :: xs, [] => x :: xs
  | x :: xs, y :: ys => (x+y) :: plusP xs ys

private def timesP : Poly → Poly → Poly
  | [], _ => []
  | x :: xs, y => plusP (y.map (x * ·)) (0 :: timesP xs y)

private def minusP (x y : Poly) := plusP x (y.map Neg.neg)
private def zeroP (x : Poly) := x.all (fun i => decide (i = 0))

private def monoP : ℕ → Poly
  | 0 => [1]
  | i+1 => 0 :: monoP i

variable {D : Type} [AddCommGroup D]

private def ev (T : D →+ D) (d : D) : Poly → D
  | [] => 0
  | x :: xs => x • d + T (ev T d xs)

private lemma ev_plus (T : D →+ D) (d : D) (x y : Poly) :
    ev T d (plusP x y) = ev T d x + ev T d y := by
  induction x generalizing y with
  | nil => simp [plusP, ev]
  | cons x xs ih =>
    cases y with
    | nil => simp [plusP, ev]
    | cons y ys =>
      rw [plusP, ev, ih, map_add, add_smul, ev, ev]
      abel

private lemma ev_minus (T : D →+ D) (d : D) (x y : Poly) :
    ev T d (minusP x y) = ev T d x - ev T d y := by
  have hn : ev T d (y.map Neg.neg) = -ev T d y := by
    induction y with
    | nil => simp [ev]
    | cons a l ih => simp only [List.map_cons, ev, ih, map_neg, neg_smul]; abel
  rw [minusP, ev_plus, hn, sub_eq_add_neg]

private lemma ev_times (T : D →+ D) (d : D) (x y : Poly) :
    ev T d (timesP x y) = ev T (ev T d y) x := by
  induction x with
  | nil => rfl
  | cons a l ih =>
    have ha : ev T d (y.map (a * ·)) = a • ev T d y := by
      clear ih
      induction y with
      | nil => simp [ev]
      | cons b ys hy =>
        simp only [List.map_cons, ev, hy, mul_smul, smul_add, map_zsmul]
    rw [timesP, ev_plus, ha, ev, ih, zero_smul, zero_add, ev]

private lemma ev_nilval (T : D →+ D) (x : Poly) : ev T 0 x = 0 := by
  induction x with
  | nil => rfl
  | cons a l ih => simp [ev, ih]

private lemma ev_zero (T : D →+ D) (d : D) (x : Poly) (h : zeroP x = true) : ev T d x = 0 := by
  induction x with
  | nil => rfl
  | cons a l ih =>
    have ha := List.all_eq_true.mp h
    have hz : a = 0 := of_decide_eq_true (ha a (by simp))
    have hl : zeroP l = true := List.all_eq_true.mpr fun z he =>
      ha z (List.mem_cons_of_mem _ he)
    simp [ev, hz, ih hl]

private def bez (f phi b c target : Poly) : Bool :=
  zeroP (minusP (plusP (timesP b f) (timesP c phi)) target)

private lemma bez_ok {T : D →+ D} {d : D} {f phi b c target : Poly}
    (hp : ev T d phi = 0) (hf : ev T d f = 0)
    (h : bez f phi b c target = true) : ev T d target = 0 := by
  unfold bez at h
  have hh := ev_zero T d _ h
  rw [ev_minus, ev_plus, ev_times, ev_times, hf, hp, ev_nilval, ev_nilval] at hh
  exact (sub_eq_zero.mp hh).symm.trans (zero_add _)

private structure Cert where
  f : Poly
  n : ℤ
  b : Poly
  c : Poly
  r : ℤ
  u : Poly
  v : Poly

private def verify (m : ℕ) (phi : Poly) (z : Cert) : Bool :=
  bez z.f phi z.b z.c [z.n] &&
  (decide (z.n = 1 ∨ z.n = 2) ||
    (decide (z.r = 1 ∨ (m = 3 ∧ z.n = 7 ∧ (z.r = 2 ∨ z.r = 4))) &&
    bez z.f phi z.u z.v (if z.r = 1 then [1,-2,1] else [-z.r,1])))

private structure Safe (T : D →+ D) (d : D) (m : ℕ) (phi : Poly) : Prop where
  van : ev T d phi = 0
  nz : d ≠ 0
  two : (2 : ℤ) • d ≠ 0
  free : ∀ x, T x = x → x = 0
  seven : m = 3 → (7 : ℤ) • d = 0 → ∀ r : ℤ, r = 2 ∨ r = 4 → T d ≠ r • d

private lemma verify_ok {T : D →+ D} {d : D} {m : ℕ} {phi : Poly}
    (s : Safe T d m phi) (z : Cert) (h : verify m phi z = true) : ev T d z.f ≠ 0 := by
  intro hf
  unfold verify at h
  obtain ⟨h₁,h₂⟩ := splitAnd h
  have hn : z.n • d = 0 := by simpa [ev] using bez_ok s.van hf h₁
  rcases splitOr h₂ with h₂ | h₂
  · rcases of_decide_eq_true h₂ with h | h
    · rw [h, one_smul] at hn; exact s.nz hn
    · rw [h] at hn; exact s.two hn
  obtain ⟨hr,hb⟩ := splitAnd h₂
  have hv := bez_ok s.van hf hb
  rcases of_decide_eq_true hr with hr | ⟨hm, hn', hr⟩
  · rw [if_pos hr] at hv
    simp only [ev, map_zero, add_zero, one_smul, map_add, map_zsmul] at hv
    apply s.nz
    apply s.free
    apply sub_eq_zero.mp
    apply s.free
    rw [map_sub]
    exact sub_eq_zero.mp (by
      calc T (T d) - T d - (T d - d) = d + ((-2 : ℤ) • T d + T (T d)) := by abel
           _ = 0 := hv)
  · have he : z.r ≠ 1 := by omega
    rw [if_neg he] at hv
    rw [hn'] at hn
    apply s.seven hm hn _ hr
    simp only [ev, map_zero, add_zero, one_smul, neg_smul] at hv
    exact sub_eq_zero.mp (by rw [sub_eq_add_neg, add_comm]; exact hv)

private abbrev Cy := ℕ × Poly

private def separates (m : ℕ) (cs : List Cert) (x y : Cy) : Bool :=
  decide (x.1 < m ∧ y.1 < m) &&
    (decide (x.1 ≠ y.1) || cs.any (fun z => decide (z.f = minusP x.2 y.2)))

-- The correction is the leading term of X^i divided by the monic phi.
private def deltaP (phi : Poly) (i : ℕ) : Poly :=
  let j := phi.length - 1
  if i < j then monoP i else minusP (monoP i) (timesP (monoP (i-j)) phi)

private def cyclicNext (m k : ℕ) (phi : Poly) (t : Bool) (x y : Cy) : Bool :=
  decide (y.1 = ((if t then k else 1) + x.1) % m) &&
  zeroP (minusP y.2 (if t then plusP (deltaP phi x.1) x.2 else x.2))

private def row {α : Type} [Inhabited α] (xs : List (Bool × α)) (i : ℕ) :
    Bool × α := xs[i]?.getD default

-- V+V+V++V+V+V+V-V   +V++V++V++V-V-V+   +V++V++V++V-V-V+
private def c3k1 : Trace Cy := ![
  row [
    (false,0,[0,0]),
    (true,0,[0,0]),
    (true,1,[1,0]),
    (false,1,[1,0]),
    (false,2,[1,0]),
    (true,2,[1,0]),
    (true,0,[0,-1]),
    (true,1,[1,-1]),
    (false,1,[1,-1]),
    (false,2,[1,-1]),
    (true,2,[1,-1]),
    (true,0,[0,-2]),
    (false,0,[0,-2]),
    (false,1,[0,-2]),
    (true,1,[0,-2]),
    (true,0,[-1,-2]),
    (false,0,[-1,-2])],
  row [
    (false,0,[0,0]),
    (false,1,[0,0]),
    (true,1,[0,0]),
    (true,2,[0,1]),
    (true,0,[-1,0]),
    (false,0,[-1,0]),
    (false,1,[-1,0]),
    (false,2,[-1,0]),
    (true,2,[-1,0]),
    (true,0,[-2,-1]),
    (true,1,[-1,-1]),
    (false,1,[-1,-1]),
    (false,0,[-1,-1]),
    (true,0,[-1,-1]),
    (true,2,[0,0]),
    (false,2,[0,0]),
    (false,0,[0,0])],
  row [
    (false,0,[-1,-2]),
    (false,1,[-1,-2]),
    (true,1,[-1,-2]),
    (true,2,[-1,-1]),
    (true,0,[-2,-2]),
    (false,0,[-2,-2]),
    (false,1,[-2,-2]),
    (false,2,[-2,-2]),
    (true,2,[-2,-2]),
    (true,0,[-3,-3]),
    (true,1,[-2,-3]),
    (false,1,[-2,-3]),
    (false,0,[-2,-3]),
    (true,0,[-2,-3]),
    (true,2,[-1,-2]),
    (false,2,[-1,-2]),
    (false,0,[-1,-2])]]

private def c3k1Cert : List Cert := [
  ⟨[1,2], 3, [-1,-2], [4], 1, [-2,-1], [3]⟩,
  ⟨[0,2], 2, [-1,-1], [2], 1, [], []⟩,
  ⟨[1,0], 1, [1], [], 1, [], []⟩,
  ⟨[1,1], 1, [0,-1], [1], 1, [], []⟩,
  ⟨[2,2], 2, [0,-1], [2], 1, [], []⟩,
  ⟨[2,3], 7, [-1,-3], [9], 4, [1,2], [-6]⟩,
  ⟨[-1,0], 1, [-1], [], 1, [], []⟩,
  ⟨[0,-2], 2, [1,1], [2], 1, [], []⟩,
  ⟨[0,-1], 1, [1,1], [1], 1, [], []⟩,
  ⟨[0,1], 1, [-1,-1], [1], 1, [], []⟩,
  ⟨[2,1], 3, [1,-1], [1], 1, [-1,-2], [3]⟩,
  ⟨[3,3], 3, [0,-1], [3], 1, [-1,-1], [4]⟩,
  ⟨[2,0], 2, [1], [], 1, [], []⟩,
  ⟨[3,2], 7, [1,-2], [4], 2, [0,1], [-2]⟩,
  ⟨[1,-1], 3, [2,1], [1], 1, [1,-1], []⟩,
  ⟨[2,-1], 7, [3,1], [1], 2, [-1], []⟩,
  ⟨[3,1], 7, [2,-1], [1], 4, [-1,1], [-1]⟩,
  ⟨[1,-2], 7, [3,2], [4], 4, [-2,-1], [-2]⟩,
  ⟨[1,3], 7, [-2,-3], [9], 2, [1,1], [-3]⟩]

private lemma c3k1Bez : c3k1Cert.all (verify 3 [1,1,1]) = true := by rfl

private lemma c3k1Path : testTrace (2^4) false c3k1
    (cyclicNext 3 1 [1,1,1]) (separates 3 c3k1Cert) = true := by rfl

-- +V+V--V--V+V+V++   V+++V+V+V----V+V   -V+V+V+V--V+++V-
private def c5k1 : Trace Cy := ![
  row [
    (false,0,[0,0,0,0]),
    (false,1,[0,0,0,0]),
    (true,1,[0,0,0,0]),
    (true,2,[0,1,0,0]),
    (false,2,[0,1,0,0]),
    (false,1,[0,1,0,0]),
    (false,0,[0,1,0,0]),
    (true,0,[0,1,0,0]),
    (true,4,[1,2,1,1]),
    (true,3,[1,2,1,0]),
    (false,3,[1,2,1,0]),
    (false,4,[1,2,1,0]),
    (true,4,[1,2,1,0]),
    (true,0,[0,1,0,-1]),
    (false,0,[0,1,0,-1]),
    (false,1,[0,1,0,-1]),
    (false,2,[0,1,0,-1])],
  row [
    (false,0,[0,0,0,0]),
    (true,0,[0,0,0,0]),
    (true,1,[1,0,0,0]),
    (true,2,[1,1,0,0]),
    (true,3,[1,1,1,0]),
    (false,3,[1,1,1,0]),
    (false,4,[1,1,1,0]),
    (true,4,[1,1,1,0]),
    (true,0,[0,0,0,-1]),
    (false,0,[0,0,0,-1]),
    (false,4,[0,0,0,-1]),
    (false,3,[0,0,0,-1]),
    (false,2,[0,0,0,-1]),
    (false,1,[0,0,0,-1]),
    (true,1,[0,0,0,-1]),
    (true,2,[0,1,0,-1]),
    (false,2,[0,1,0,-1])],
  row [
    (false,0,[0,0,0,0]),
    (false,4,[0,0,0,0]),
    (true,4,[0,0,0,0]),
    (true,0,[-1,-1,-1,-1]),
    (false,0,[-1,-1,-1,-1]),
    (false,1,[-1,-1,-1,-1]),
    (true,1,[-1,-1,-1,-1]),
    (true,2,[-1,0,-1,-1]),
    (false,2,[-1,0,-1,-1]),
    (false,1,[-1,0,-1,-1]),
    (false,0,[-1,0,-1,-1]),
    (true,0,[-1,0,-1,-1]),
    (true,1,[0,0,-1,-1]),
    (true,2,[0,1,-1,-1]),
    (true,3,[0,1,0,-1]),
    (false,3,[0,1,0,-1]),
    (false,2,[0,1,0,-1])]]

private def c5k1Cert : List Cert := [
  ⟨[0,-1,0,0], 1, [1,1,1,1], [1], 1, [], []⟩,
  ⟨[0,-1,0,1], 5, [3,1,4,2], [5,-2,-2], 1, [1,-1,1,-1], [1,-2,1]⟩,
  ⟨[0,0,0,1], 1, [0,0,1], [1,-1], 1, [], []⟩,
  ⟨[1,1,1,1], 1, [0,-1], [1], 1, [], []⟩,
  ⟨[1,0,1,1], 1, [0,0,1,1], [1,-1,-1], 1, [], []⟩,
  ⟨[0,0,0,-1], 1, [0,0,-1], [1,-1], 1, [], []⟩,
  ⟨[0,1,0,0], 1, [-1,-1,-1,-1], [1], 1, [], []⟩,
  ⟨[1,1,1,0], 1, [1,0,0,1], [0,-1], 1, [], []⟩,
  ⟨[-1,0,0,0], 1, [-1], [], 1, [], []⟩,
  ⟨[0,0,1,1], 1, [1,0,1,1], [1,-1,-1], 1, [], []⟩,
  ⟨[0,1,0,1], 1, [-1,-1], [1], 1, [], []⟩,
  ⟨[1,2,1,1], 5, [-2,-4,-1,-3], [7,1,3], 1, [-2,-1,0,-2], [3,0,2]⟩,
  ⟨[1,2,1,0], 1, [-2,-1,-1,-2], [3,2], 1, [], []⟩,
  ⟨[0,1,0,-1], 5, [-3,-1,-4,-2], [5,-2,-2], 1, [-1,1,-1,1], [1,-2,1]⟩,
  ⟨[1,0,0,1], 1, [1,1,1], [0,-1], 1, [], []⟩,
  ⟨[2,1,1,1], 5, [1,-3,-2,-1], [3,2,1], 1, [0,-1,1], [1,-1]⟩,
  ⟨[1,0,1,0], 1, [0,-1,-1], [1], 1, [], []⟩,
  ⟨[0,0,1,0], 1, [0,0,0,1], [1,-1], 1, [], []⟩,
  ⟨[-1,-1,0,0], 1, [0,1,0,1], [1], 1, [], []⟩]

private lemma c5k1Bez : c5k1Cert.all (verify 5 [1,1,1,1,1]) = true := by rfl

private lemma c5k1Path : testTrace (2^4) true c5k1
    (cyclicNext 5 1 [1,1,1,1,1]) (separates 5 c5k1Cert) = true := by rfl

-- +++V+++V+V--V+V-   V--V++V+V++V+V+V   -V+V+V+V+V++V-V+
private def c5k2 : Trace Cy := ![
  row [
    (false,0,[0,0,0,0]),
    (false,1,[0,0,0,0]),
    (false,2,[0,0,0,0]),
    (false,3,[0,0,0,0]),
    (true,3,[0,0,0,0]),
    (true,0,[0,0,0,1]),
    (true,2,[1,0,0,1]),
    (true,4,[1,0,1,1]),
    (false,4,[1,0,1,1]),
    (false,0,[1,0,1,1]),
    (true,0,[1,0,1,1]),
    (true,3,[1,0,1,0]),
    (true,1,[1,-1,1,0]),
    (false,1,[1,-1,1,0]),
    (false,2,[1,-1,1,0]),
    (true,2,[1,-1,1,0]),
    (true,0,[0,-1,1,0])],
  row [
    (false,0,[0,0,0,0]),
    (true,0,[0,0,0,0]),
    (true,3,[0,0,0,-1]),
    (true,1,[0,-1,0,-1]),
    (false,1,[0,-1,0,-1]),
    (false,2,[0,-1,0,-1]),
    (false,3,[0,-1,0,-1]),
    (true,3,[0,-1,0,-1]),
    (true,0,[0,-1,0,0]),
    (false,0,[0,-1,0,0]),
    (false,1,[0,-1,0,0]),
    (false,2,[0,-1,0,0]),
    (true,2,[0,-1,0,0]),
    (true,4,[0,-1,1,0]),
    (false,4,[0,-1,1,0]),
    (false,0,[0,-1,1,0]),
    (true,0,[0,-1,1,0])],
  row [
    (false,0,[0,0,0,0]),
    (false,4,[0,0,0,0]),
    (true,4,[0,0,0,0]),
    (true,1,[-1,-1,-1,-1]),
    (false,1,[-1,-1,-1,-1]),
    (false,2,[-1,-1,-1,-1]),
    (true,2,[-1,-1,-1,-1]),
    (true,4,[-1,-1,0,-1]),
    (false,4,[-1,-1,0,-1]),
    (false,0,[-1,-1,0,-1]),
    (true,0,[-1,-1,0,-1]),
    (true,2,[0,-1,0,-1]),
    (true,4,[0,-1,1,-1]),
    (false,4,[0,-1,1,-1]),
    (false,3,[0,-1,1,-1]),
    (true,3,[0,-1,1,-1]),
    (true,0,[0,-1,1,0])]]

private def c5k2Cert : List Cert := [
  ⟨[-1,0,-1,-1], 1, [0,0,-1,-1], [1,-1,-1], 1, [], []⟩,
  ⟨[0,1,0,0], 1, [-1,-1,-1,-1], [1], 1, [], []⟩,
  ⟨[0,1,-1,0], 5, [-1,-2,-3,-4], [5,-4], 1, [-2,-1,-1,-1], [1,-1]⟩,
  ⟨[1,1,0,1], 1, [0,-1,-1,-1], [1,0,1], 1, [], []⟩,
  ⟨[0,-1,1,-1], 1, [-1,-1,0,1], [1,-2,1], 1, [], []⟩,
  ⟨[-1,-1,0,-1], 1, [0,1,1,1], [1,0,1], 1, [], []⟩,
  ⟨[0,-1,1,0], 5, [1,2,3,4], [5,-4], 1, [2,1,1,1], [1,-1]⟩,
  ⟨[0,0,1,0], 1, [0,0,0,1], [1,-1], 1, [], []⟩,
  ⟨[1,0,1,1], 1, [0,0,1,1], [1,-1,-1], 1, [], []⟩,
  ⟨[-1,1,-1,0], 1, [-1,-2,-2,-1], [0,-1], 1, [], []⟩,
  ⟨[0,1,0,1], 1, [-1,-1], [1], 1, [], []⟩,
  ⟨[1,1,1,1], 1, [0,-1], [1], 1, [], []⟩,
  ⟨[0,1,-1,1], 1, [1,1,0,-1], [1,-2,1], 1, [], []⟩,
  ⟨[-1,0,-1,0], 1, [0,1,1], [1], 1, [], []⟩,
  ⟨[0,0,0,1], 1, [0,0,1], [1,-1], 1, [], []⟩,
  ⟨[1,1,0,2], 1, [0,1,2,1], [1,-2,-2], 1, [], []⟩,
  ⟨[2,1,1,2], 1, [-1,-2,-1], [3,2], 1, [], []⟩,
  ⟨[2,0,2,1], 5, [-2,-4,-1,2], [9,-1,-2], 1, [1,1,2,1], [-1,-3,-1]⟩,
  ⟨[1,0,1,0], 1, [0,-1,-1], [1], 1, [], []⟩,
  ⟨[0,0,0,-1], 1, [0,0,-1], [1,-1], 1, [], []⟩,
  ⟨[0,0,-1,0], 1, [0,0,0,-1], [1,-1], 1, [], []⟩,
  ⟨[1,0,0,1], 1, [1,1,1], [0,-1], 1, [], []⟩]

private lemma c5k2Bez : c5k2Cert.all (verify 5 [1,1,1,1,1]) = true := by rfl

private lemma c5k2Path : testTrace (2^4) true c5k2
    (cyclicNext 5 2 [1,1,1,1,1]) (separates 5 c5k2Cert) = true := by rfl

-- ++V--V++V++V----   V+V-V+V++V-V-V-V   --V++V--V--V++++
private def c9k3 : Trace Cy := ![
  row [
    (false,0,[0,0,0,0,0,0]),
    (false,1,[0,0,0,0,0,0]),
    (false,2,[0,0,0,0,0,0]),
    (true,2,[0,0,0,0,0,0]),
    (true,8,[0,0,1,0,0,1]),
    (true,5,[0,0,1,0,0,0]),
    (false,5,[0,0,1,0,0,0]),
    (false,6,[0,0,1,0,0,0]),
    (false,7,[0,0,1,0,0,0]),
    (true,7,[0,0,1,0,0,0]),
    (true,1,[0,-1,1,0,-1,0]),
    (true,4,[0,0,1,0,-1,0]),
    (false,4,[0,0,1,0,-1,0]),
    (false,3,[0,0,1,0,-1,0]),
    (false,2,[0,0,1,0,-1,0]),
    (false,1,[0,0,1,0,-1,0]),
    (false,0,[0,0,1,0,-1,0])],
  row [
    (false,0,[0,0,0,0,0,0]),
    (true,0,[0,0,0,0,0,0]),
    (true,3,[1,0,0,0,0,0]),
    (false,3,[1,0,0,0,0,0]),
    (false,2,[1,0,0,0,0,0]),
    (true,2,[1,0,0,0,0,0]),
    (true,5,[1,0,1,0,0,0]),
    (false,5,[1,0,1,0,0,0]),
    (false,6,[1,0,1,0,0,0]),
    (false,7,[1,0,1,0,0,0]),
    (true,7,[1,0,1,0,0,0]),
    (true,4,[1,0,1,0,-1,0]),
    (false,4,[1,0,1,0,-1,0]),
    (false,3,[1,0,1,0,-1,0]),
    (true,3,[1,0,1,0,-1,0]),
    (true,0,[0,0,1,0,-1,0]),
    (false,0,[0,0,1,0,-1,0])],
  row [
    (false,0,[0,0,0,0,0,0]),
    (false,8,[0,0,0,0,0,0]),
    (false,7,[0,0,0,0,0,0]),
    (true,7,[0,0,0,0,0,0]),
    (true,1,[0,-1,0,0,-1,0]),
    (true,4,[0,0,0,0,-1,0]),
    (false,4,[0,0,0,0,-1,0]),
    (false,3,[0,0,0,0,-1,0]),
    (false,2,[0,0,0,0,-1,0]),
    (true,2,[0,0,0,0,-1,0]),
    (true,8,[0,0,1,0,-1,1]),
    (true,5,[0,0,1,0,-1,0]),
    (false,5,[0,0,1,0,-1,0]),
    (false,6,[0,0,1,0,-1,0]),
    (false,7,[0,0,1,0,-1,0]),
    (false,8,[0,0,1,0,-1,0]),
    (false,0,[0,0,1,0,-1,0])]]

private def c9k3Cert : List Cert := [
  ⟨[0,0,-1,0,1,0], 3, [-1,2,-1,1,1,1], [3,0,-1,-1], 1, [0,1,-2,2,-1], [1,-2,1]⟩,
  ⟨[-1,0,0,0,0,0], 1, [-1], [], 1, [], []⟩,
  ⟨[0,0,0,0,1,0], 1, [0,0,0,0,0,1], [1,0,0,-1], 1, [], []⟩,
  ⟨[0,0,1,0,0,0], 1, [0,-1,0,0,-1], [1], 1, [], []⟩,
  ⟨[-1,0,1,0,-1,0], 1, [-1,0,-1,-1,0,-1], [0,0,0,-1], 1, [], []⟩,
  ⟨[1,0,0,0,1,0], 1, [0,-1,-1,-1,-1], [1,1,1], 1, [], []⟩,
  ⟨[1,0,1,0,0,0], 1, [1,-1,-1,1,0,-1], [0,1], 1, [], []⟩]

private lemma c9k3Bez : c9k3Cert.all (verify 9 [1,0,0,1,0,0,1]) = true := by rfl

private lemma c9k3Path : testTrace (2^4) true c9k3
    (cyclicNext 9 3 [1,0,0,1,0,0,1]) (separates 9 c9k3Cert) = true := by rfl

-- +V-----V--------   V-V-------V----V   -V+++V++++V+++V+
private def c11k3 : Trace Cy := ![
  row [
    (false,0,[0,0,0,0,0,0,0,0,0,0]),
    (false,1,[0,0,0,0,0,0,0,0,0,0]),
    (true,1,[0,0,0,0,0,0,0,0,0,0]),
    (true,9,[0,0,0,0,0,0,0,0,0,-1]),
    (true,6,[0,0,0,0,0,0,-1,0,0,-1]),
    (true,3,[0,0,0,-1,0,0,-1,0,0,-1]),
    (true,0,[-1,0,0,-1,0,0,-1,0,0,-1]),
    (true,8,[-1,0,0,-1,0,0,-1,0,-1,-1]),
    (false,8,[-1,0,0,-1,0,0,-1,0,-1,-1]),
    (false,7,[-1,0,0,-1,0,0,-1,0,-1,-1]),
    (false,6,[-1,0,0,-1,0,0,-1,0,-1,-1]),
    (false,5,[-1,0,0,-1,0,0,-1,0,-1,-1]),
    (false,4,[-1,0,0,-1,0,0,-1,0,-1,-1]),
    (false,3,[-1,0,0,-1,0,0,-1,0,-1,-1]),
    (false,2,[-1,0,0,-1,0,0,-1,0,-1,-1]),
    (false,1,[-1,0,0,-1,0,0,-1,0,-1,-1]),
    (false,0,[-1,0,0,-1,0,0,-1,0,-1,-1])],
  row [
    (false,0,[0,0,0,0,0,0,0,0,0,0]),
    (true,0,[0,0,0,0,0,0,0,0,0,0]),
    (true,8,[0,0,0,0,0,0,0,0,-1,0]),
    (false,8,[0,0,0,0,0,0,0,0,-1,0]),
    (false,7,[0,0,0,0,0,0,0,0,-1,0]),
    (false,6,[0,0,0,0,0,0,0,0,-1,0]),
    (false,5,[0,0,0,0,0,0,0,0,-1,0]),
    (false,4,[0,0,0,0,0,0,0,0,-1,0]),
    (false,3,[0,0,0,0,0,0,0,0,-1,0]),
    (false,2,[0,0,0,0,0,0,0,0,-1,0]),
    (false,1,[0,0,0,0,0,0,0,0,-1,0]),
    (true,1,[0,0,0,0,0,0,0,0,-1,0]),
    (true,9,[0,0,0,0,0,0,0,0,-1,-1]),
    (true,6,[0,0,0,0,0,0,-1,0,-1,-1]),
    (true,3,[0,0,0,-1,0,0,-1,0,-1,-1]),
    (true,0,[-1,0,0,-1,0,0,-1,0,-1,-1]),
    (false,0,[-1,0,0,-1,0,0,-1,0,-1,-1])],
  row [
    (false,0,[0,0,0,0,0,0,0,0,0,0]),
    (false,10,[0,0,0,0,0,0,0,0,0,0]),
    (true,10,[0,0,0,0,0,0,0,0,0,0]),
    (true,2,[-1,-1,-1,-1,-1,-1,-1,-1,-1,-1]),
    (true,5,[-1,-1,0,-1,-1,-1,-1,-1,-1,-1]),
    (true,8,[-1,-1,0,-1,-1,0,-1,-1,-1,-1]),
    (false,8,[-1,-1,0,-1,-1,0,-1,-1,-1,-1]),
    (false,9,[-1,-1,0,-1,-1,0,-1,-1,-1,-1]),
    (false,10,[-1,-1,0,-1,-1,0,-1,-1,-1,-1]),
    (false,0,[-1,-1,0,-1,-1,0,-1,-1,-1,-1]),
    (false,1,[-1,-1,0,-1,-1,0,-1,-1,-1,-1]),
    (true,1,[-1,-1,0,-1,-1,0,-1,-1,-1,-1]),
    (true,4,[-1,0,0,-1,-1,0,-1,-1,-1,-1]),
    (true,7,[-1,0,0,-1,0,0,-1,-1,-1,-1]),
    (true,10,[-1,0,0,-1,0,0,-1,0,-1,-1]),
    (false,10,[-1,0,0,-1,0,0,-1,0,-1,-1]),
    (false,0,[-1,0,0,-1,0,0,-1,0,-1,-1])]]

private def c11k3Cert : List Cert := [
  ⟨[1,0,0,1,0,0,1,0,1,1], 1, [1,1,1,1,1,1,0,1,1,1], [0,-1,0,-1,0,0,0,-1,-1], 1, [], []⟩,
  ⟨[1,1,0,1,1,0,1,1,1,1], 1, [1,0,1,1,1,1,0,1,0,1], [0,-1,0,-2,0,0,-1,0,-1], 1, [], []⟩,
  ⟨[0,1,0,0,1,0,0,1,0,0], 1, [-1,-1,-1,-1,0,-1,0,-1,0,-1], [1,0,0,0,1,-1,1], 1, [], []⟩,
  ⟨[0,0,0,0,0,0,0,0,1,0], 1, [0,0,0,1], [1,-1], 1, [], []⟩,
  ⟨[-1,0,0,-1,0,0,-1,0,0,-1], 1, [-1,-1,-1], [0,-1], 1, [], []⟩,
  ⟨[1,1,0,1,1,0,1,1,0,1], 1, [0,-1,-1,-1], [1,0,1], 1, [], []⟩,
  ⟨[0,-1,0,0,-1,0,0,-1,0,0], 1, [1,1,1,1,0,1,0,1,0,1], [1,0,0,0,1,-1,1], 1, [], []⟩]

private lemma c11k3Bez : c11k3Cert.all (verify 11 [1,1,1,1,1,1,1,1,1,1,1]) = true := by rfl

private lemma c11k3Path : testTrace (2^4) true c11k3
    (cyclicNext 11 3 [1,1,1,1,1,1,1,1,1,1,1]) (separates 11 c11k3Cert) = true := by rfl

private abbrev Gen (a b : Q) := Subgroup.closure ({a,b} : Set Q) = ⊤

private lemma generated {a b : Q} (g : Gen a b) (P : Q → Prop)
    (ha : P a) (hb : P b) (h1 : P 1)
    (hm : ∀ x y, P x → P y → P (x*y)) (hi : ∀ x, P x → P x⁻¹) (x : Q) : P x := by
  have hx : x ∈ Subgroup.closure ({a,b} : Set Q) := by rw [g]; exact Subgroup.mem_top _
  induction hx using Subgroup.closure_induction with
  | mem z hz =>
    rcases (show z = a ∨ z = b from hz) with rfl | rfl
    · exact ha
    · exact hb
  | one => exact h1
  | mul x y _ _ hx hy => exact hm _ _ hx hy
  | inv x _ hx => exact hi _ hx

private lemma genSwap {a b : Q} (g : Gen a b) : Gen b a := by
  unfold Gen
  rw [show ({b,a} : Set Q) = {a,b} from Set.pair_comm b a, g]

private lemma genInv {a b : Q} (g : Gen a b) : Gen a b⁻¹ := by
  let S := Subgroup.closure ({a,b⁻¹} : Set Q)
  have ha : a ∈ S := Subgroup.subset_closure (by simp)
  have hb : b⁻¹ ∈ S := Subgroup.subset_closure (by simp)
  exact top_unique (fun x _ => generated g (· ∈ S) ha (by simpa using S.inv_mem hb)
    S.one_mem (fun _ _ => S.mul_mem) (fun _ => S.inv_mem) x)

private lemma centralOf {a b c : Q} (g : Gen a b) (ha : Commute c a) (hb : Commute c b) :
    c ∈ Subgroup.center Q :=
  Subgroup.mem_center_iff.mpr fun x => (generated g (Commute c) ha hb (Commute.one_right _)
    (fun _ _ h k => h.mul_right k) (fun _ h => h.inv_right) x).eq.symm

private lemma commMem (x y : Q) : x*y*x⁻¹*y⁻¹ ∈ commutator Q :=
  Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

private lemma comm_iff (x y : Q) : Commute x y ↔ x*y*x⁻¹*y⁻¹ = 1 := by
  constructor
  · intro h; rw [h.eq]; group
  · intro h
    calc x*y = (x*y*x⁻¹*y⁻¹) * (y*x) := by group
         _ = y*x := by rw [h, one_mul]

private structure Base (Q : Type) [Group Q] : Prop where
  odd : Odd (Nat.card Q)
  no21 : Nat.card Q ≠ 21
  ab : ∀ {x y : Q}, x ∈ commutator Q → y ∈ commutator Q → Commute x y
  minimal : ∀ N : Subgroup Q, N.Normal → N ≠ ⊥ → commutator Q ≤ N

private lemma minimalOf {a b : Q} (g : Gen a b)
    (mon : ∀ N : Subgroup Q, N.Normal → N ≠ ⊥ → a*b*a⁻¹*b⁻¹ ∈ N)
    (N : Subgroup Q) (hn : N.Normal) (hne : N ≠ ⊥) : commutator Q ≤ N := by
  let _ : N.Normal := hn
  let f := QuotientGroup.mk' N
  have co : Commute (f a) (f b) := by
    apply (comm_iff _ _).mpr
    simpa only [map_mul, map_inv] using
      (show f (a*b*a⁻¹*b⁻¹) = 1 from (QuotientGroup.eq_one_iff _).mpr (mon N hn hne))
  have liftC (u : Q) (ha : Commute (f u) (f a)) (hb : Commute (f u) (f b)) :
      ∀ v, Commute (f u) (f v) :=
    generated g (fun v => Commute (f u) (f v)) ha hb (by rw [map_one]; exact Commute.one_right _)
      (fun x y hx hy => by rw [map_mul]; exact hx.mul_right hy)
      (fun x hx => by rw [map_inv]; exact hx.inv_right)
  rw [commutator_eq_closure]
  apply (Subgroup.closure_le N).mpr
  rintro _ ⟨x,y,rfl⟩
  have hc := liftC x (liftC a (Commute.refl _) co x).symm
    (liftC b co.symm (Commute.refl _) x).symm y
  apply (QuotientGroup.eq_one_iff _).mp
  change f (x*y*x⁻¹*y⁻¹) = 1
  simp only [map_mul, map_inv, (comm_iff _ _).mp hc]

private lemma notBot {S : Subgroup Q} {x : Q} (hx : x ∈ S) (hne : x ≠ 1) : S ≠ ⊥ := by
  intro e; rw [e] at hx; exact hne hx

-- Use the right conjugation action, so a^i v is a normal form.
private structure Action (Q D : Type) [Group Q] [AddCommGroup D] where
  i : D → Q
  inj : Function.Injective i
  add : ∀ x y, i (x+y) = i x * i y
  range : ∀ x, x ∈ commutator Q ↔ ∃ d, i d = x
  T : Q → D →+ D
  conj : ∀ a u, i (T a u) = a⁻¹ * i u * a

private lemma withAction [Fintype Q] (H : Base Q) {P : Prop}
    (k : ∀ (D : Type) [AddCommGroup D] [Finite D], Action Q D → P) : P := by
  classical
  let S := commutator Q
  let groupS : Group S := inferInstance
  let _ : CommGroup S := { groupS with
    mul_comm := fun x y => Subtype.ext (H.ab x.property y.property).eq }
  let E := Additive S
  let i : E → Q := fun x => x.toMul.val
  have inj : Function.Injective i := by
    intro x y h
    have e : x.toMul = y.toMul := Subtype.ext h
    exact congrArg Additive.ofMul e
  have add (x y : E) : i (x+y) = i x * i y := rfl
  let t : Q → E → E := fun a x => Additive.ofMul
    (⟨a⁻¹ * i x * a, by
      have normal : S.Normal := inferInstance
      have h := normal.conj_mem (i x) x.toMul.property a⁻¹
      rwa [inv_inv] at h⟩ : S)
  have eq (a : Q) (u : E) : i (t a u) = a⁻¹ * i u * a := rfl
  have t0 (a : Q) : t a 0 = 0 := by
    apply inj
    rw [eq, show i 0 = 1 from rfl]
    group
  have tadd (a : Q) (x y : E) : t a (x+y) = t a x + t a y := by
    apply inj
    rw [eq, add, add, eq, eq]
    group
  let T : Q → E →+ E := fun a =>
    { toFun := t a, map_zero' := t0 a, map_add' := tadd a }
  refine k E ⟨i, inj, add, ?_, T, eq⟩
  intro x
  exact ⟨fun hx => ⟨Additive.ofMul (⟨x,hx⟩ : S), rfl⟩, by
    rintro ⟨d,rfl⟩; exact d.toMul.property⟩

namespace Action

variable (M : Action Q D)

private lemma zero : M.i 0 = 1 := by
  exact mul_left_cancel ((M.add 0 0).symm.trans (by rw [add_zero, mul_one] : M.i (0+0) = M.i 0 * 1))

private lemma neg (x : D) : M.i (-x) = (M.i x)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← M.add, neg_add_cancel, M.zero]

private lemma mem (x : D) : M.i x ∈ commutator Q := (M.range _).mpr ⟨x,rfl⟩

private lemma proj (x : D) : π₀ Q (M.i x) = 1 := (QuotientGroup.eq_one_iff _).mpr (M.mem x)

private lemma one (x : D) : M.T 1 x = x := M.inj (by simp [M.conj])

private lemma prod (a b : Q) (x : D) : M.T (a*b) x = M.T b (M.T a x) :=
  M.inj (by rw [M.conj, M.conj, M.conj]; group)

private lemma fixed (a : Q) (x : D) : M.T a x = x ↔ Commute (M.i x) a := by
  constructor
  · intro h
    calc M.i x * a = a * (a⁻¹ * M.i x * a) := by group
         _ = a * M.i x := by rw [← M.conj, h]
  · intro h; apply M.inj
    rw [M.conj, mul_assoc, h.eq, inv_mul_cancel_left]

private lemma exchange (H : Base Q) (a b : Q) (x : D) :
    M.T a (M.T b x) = M.T b (M.T a x) := by
  have h : M.T (b*a*b⁻¹*a⁻¹) x = x := (M.fixed _ _).mpr (H.ab (M.mem _) (commMem _ _))
  rw [← M.prod, ← M.prod]
  calc M.T (b*a) x = M.T ((b*a*b⁻¹*a⁻¹)*(a*b)) x := by
         rw [show (b*a*b⁻¹*a⁻¹)*(a*b) = b*a by group]
       _ = M.T (a*b) x := by rw [M.prod, h]

private lemma allFixed (H : Base Q) {a : Q} {u : D} (hu : u ≠ 0) (h : M.T a u = u) :
    ∀ v, M.T a v = v := by
  let S : Subgroup Q := {
    carrier := {x | ∃ d, M.i d = x ∧ M.T a d = d}
    one_mem' := ⟨0, M.zero, map_zero _⟩
    mul_mem' := by
      rintro x y ⟨v,rfl,hv⟩ ⟨w,rfl,hw⟩
      exact ⟨v+w, M.add _ _, by rw [map_add, hv, hw]⟩
    inv_mem' := by
      rintro x ⟨v,rfl,hv⟩
      exact ⟨-v, M.neg _, by rw [map_neg, hv]⟩ }
  have normal : S.Normal := by
    constructor
    rintro x ⟨v,rfl,hv⟩ y
    exact ⟨M.T y⁻¹ v, by rw [M.conj, inv_inv], by rw [M.exchange H, hv]⟩
  have ne : S ≠ ⊥ := notBot (x := M.i u) ⟨u,rfl,h⟩ (fun e => hu (M.inj (e.trans M.zero.symm)))
  intro v
  obtain ⟨w, hw, he⟩ := H.minimal S normal ne (M.mem v)
  rwa [← M.inj hw]

private lemma telescope (a : Q) {m s : ℕ}
    (free : ∀ x, M.T (a^s) x = x → x = 0) (ha : a^m = 1)
    (phi : Poly) (check : zeroP (minusP (timesP (minusP (monoP s) [1]) phi)
      (minusP (monoP m) [1])) = true) (x : D) : ev (M.T a) x phi = 0 := by
  have evm (d : D) (n : ℕ) : ev (M.T a) d (monoP n) = M.T (a^n) d := by
    induction n with
    | zero => simp [monoP, ev, M.one]
    | succ n ih => rw [monoP, ev, zero_smul, zero_add, ih, pow_succ, M.prod]
  have e := ev_zero (M.T a) x _ check
  rw [ev_minus, ev_times, ev_minus, ev_minus, evm, evm, ha, M.one] at e
  simp only [ev, map_zero, add_zero, one_smul, sub_self, sub_zero] at e
  exact free _ (sub_eq_zero.mp e)

end Action

private lemma reducePow {G : Type} [Group G] {x : G} {m : ℕ} (h : x^m = 1) (i : ℕ) :
    x^(i%m) = x^i := by
  calc x^(i%m) = x^(i%m + m*(i/m)) := by rw [pow_add, pow_mul, h, one_pow, mul_one]
       _ = x^i := by rw [Nat.mod_add_div]

private lemma powOrd {G : Type} [Group G] {x : G} {m : ℕ} (h : orderOf x = m) :
    x^m = 1 := h ▸ pow_orderOf_eq_one x

private lemma liftPow (M : Action Q D) {a x : Q} {j : ℕ} (h : π₀ Q x = π₀ Q a ^ j) :
    ∃ d, x = a^j * M.i d := by
  have hm : (a^j)⁻¹ * x ∈ commutator Q := by
    apply (QuotientGroup.eq_one_iff _).mp
    change π₀ Q ((a^j)⁻¹ * x) = 1
    rw [map_mul, map_inv, map_pow, h, inv_mul_cancel]
  obtain ⟨d,hd⟩ := (M.range _).mp hm
  exact ⟨d, by rw [hd, mul_inv_cancel_left]⟩

private lemma Action.nat (M : Action Q D) (x : D) (n : ℕ) :
    M.i (n • x) = M.i x ^ n := by
  induction n with
  | zero => rw [zero_smul, M.zero, pow_zero]
  | succ n ih => rw [succ_nsmul, M.add, ih, pow_succ]

private lemma Action.intNat (M : Action Q D) (x : D) (n : ℕ) :
    M.i ((n : ℤ) • x) = M.i x ^ n := by rw [natCast_zsmul, M.nat]

private lemma primeOrd {G : Type} [Group G] {x : G} {p : ℕ} (hp : Nat.Prime p)
    (hx : x ≠ 1) (he : x^p = 1) : orderOf x = p :=
  ((Nat.dvd_prime hp).mp (orderOf_dvd_of_pow_eq_one he)).resolve_left
    (fun h => hx (orderOf_eq_one_iff.mp h))

private lemma cyclicMem {G : Type} [Group G] (x : G) : x ∈ Subgroup.zpowers x :=
  ⟨1, zpow_one x⟩

private lemma scalar (M : Action Q D) (H : Base Q) (a : Q) (d : D)
    (nz : d ≠ 0) (hm : orderOf (π₀ Q a) = 3) (top : Subgroup.zpowers (π₀ Q a) = ⊤)
    (cover : ∀ x : Q, ∃ j : ℕ, ∃ u, x = a^j * M.i u)
    (seven : (7 : ℤ) • d = 0) (r : ℤ) (hr : r = 2 ∨ r = 4)
    (eq : M.T a d = r • d) : False := by
  have ne : M.i d ≠ 1 := fun e => nz (M.inj (e.trans M.zero.symm))
  have hd : orderOf (M.i d) = 7 := primeOrd (by decide) ne
    ((M.intNat d 7).symm.trans ((congrArg M.i seven).trans M.zero))
  let S := Subgroup.zpowers (M.i d)
  have stab (x : D) (hx : M.i x ∈ S) : M.i (M.T a x) ∈ S := by
    obtain ⟨n,_,hn⟩ := mem_zpowers_nat hd (by decide) hx
    have ex := M.inj (hn.trans (M.nat d n).symm)
    have base : M.i (M.T a d) ∈ S := by
      rw [eq]
      rcases hr with rfl | rfl
      · change M.i (((2 : ℕ) : ℤ) • d) ∈ S
        rw [M.intNat]; exact S.pow_mem (cyclicMem _) _
      · change M.i (((4 : ℕ) : ℤ) • d) ∈ S
        rw [M.intNat]; exact S.pow_mem (cyclicMem _) _
    rw [ex, map_nsmul, M.nat]
    exact S.pow_mem base _
  have norm : S.Normal := by
    constructor
    intro x hx y
    obtain ⟨n,_,hn⟩ := mem_zpowers_nat hd (by decide) hx
    obtain ⟨j,u,hu⟩ := cover y⁻¹
    have ind (l : ℕ) : M.i (M.T (a^l) (n • d)) ∈ S := by
      induction l with
      | zero => rw [pow_zero, M.one, M.nat, ← hn]; exact hx
      | succ l ih => rw [pow_succ, M.prod]; exact stab _ ih
    have e : M.T (M.i u) (M.T (a^j) (n • d)) = M.T (a^j) (n • d) :=
      (M.fixed _ _).mpr (H.ab (M.mem _) (M.mem _))
    have ht : M.i (M.T y⁻¹ (n • d)) ∈ S := by rw [hu, M.prod, e]; exact ind j
    rwa [M.conj, inv_inv, M.nat, ← hn] at ht
  have eqS : commutator Q = S := le_antisymm
    (H.minimal S norm (notBot (cyclicMem _) ne))
    (Subgroup.zpowers_le.mpr (M.mem d))
  have hc : Nat.card (commutator Q) = 7 := by
    rw [eqS]
    unfold S
    rw [Nat.card_zpowers, hd]
  have hq : Nat.card (Q ⧸ commutator Q) = 3 := by
    have h : Nat.card (Subgroup.zpowers (π₀ Q a)) = 3 := by rw [Nat.card_zpowers, hm]
    rw [top, Subgroup.card_top] at h
    exact h
  have hidx : (commutator Q).index = 3 := by
    simpa only [Subgroup.index_eq_card] using hq
  have hcq := (commutator Q).card_mul_index
  rw [hc, hidx] at hcq
  exact H.no21 hcq.symm

private lemma buildSafe [Fintype Q] (M : Action Q D) (H : Base Q)
    {a b : Q} {m k s : ℕ} (g : Gen a b) (nc : ¬ Commute a b)
    (hm : orderOf (π₀ Q a) = m) (hb : π₀ Q b = π₀ Q a ^ k)
    (hs : 0 < s) (hu : s < m) (phi : Poly)
    (check : zeroP (minusP (timesP (minusP (monoP s) [1]) phi)
      (minusP (monoP m) [1])) = true) :
    a^m = 1 ∧ ∃ d, b = a^k * M.i d ∧ Safe (M.T a) d m phi := by
  let S := Subgroup.zpowers (π₀ Q a)
  have mem (x : Q) : π₀ Q x ∈ S :=
    generated g (fun y => π₀ Q y ∈ S) (cyclicMem _)
      (by rw [hb]; exact S.pow_mem (cyclicMem _) k)
      (by rw [map_one]; exact S.one_mem)
      (fun y z hy hz => by rw [map_mul]; exact S.mul_mem hy hz)
      (fun y hy => by rw [map_inv]; exact S.inv_mem hy) x
  have top : S = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (commutator Q) x
    exact mem y
  have cover (x : Q) : ∃ j : ℕ, ∃ u, x = a^j * M.i u := by
    obtain ⟨j,_,e⟩ := mem_zpowers_nat hm (by omega) (mem x)
    exact ⟨j,liftPow M e⟩
  obtain ⟨d,hd⟩ := liftPow M hb
  have notC : ¬ commutator Q ≤ Subgroup.center Q := by
    intro h
    have co : Commute a (M.i d) := Subgroup.mem_center_iff.mp (h (M.mem d)) a
    apply nc
    rw [hd]
    exact ((Commute.refl a).pow_right k).mul_right co
  have cent (j : ℕ) (fixed : ∀ v, M.T (a^j) v = v) : a^j = 1 := by
    have hc : a^j ∈ Subgroup.center Q := centralOf g ((Commute.refl a).pow_left j) (by
      rw [hd]
      exact (((Commute.refl a).pow_left j).pow_right k).mul_right
        ((M.fixed _ _).mp (fixed d)).symm)
    by_contra he
    exact notC (H.minimal _ inferInstance (notBot hc he))
  have am : a^m = 1 := by
    have ha : a^m ∈ commutator Q := by
      apply (QuotientGroup.eq_one_iff _).mp
      change π₀ Q (a^m) = 1
      rw [map_pow, powOrd hm]
    exact cent m fun v => (M.fixed _ _).mpr (H.ab (M.mem v) ha)
  have free (j : ℕ) (hj : 0 < j) (hl : j < m) (x : D) (e : M.T (a^j) x = x) : x = 0 := by
    by_contra ne
    have h := cent j (M.allFixed H ne e)
    have hdiv : m ∣ j := hm ▸ orderOf_dvd_of_pow_eq_one
      (show π₀ Q a ^ j = 1 by rw [← map_pow, h, map_one])
    exact (Nat.not_le.mpr hl) (Nat.le_of_dvd hj hdiv)
  have nz : d ≠ 0 := by
    intro h
    rw [h, M.zero, mul_one] at hd
    exact nc (hd.symm ▸ (Commute.refl a).pow_right k)
  refine ⟨am,d,hd,M.telescope a (free s hs hu) am phi check d,nz,?_,?_,?_⟩
  · intro he
    have hp : M.i d ^ 2 = 1 := (M.intNat d 2).symm.trans ((congrArg M.i he).trans M.zero)
    have ho : orderOf (M.i d) = 2 :=
      primeOrd (by decide) (fun e => nz (M.inj (e.trans M.zero.symm))) hp
    have odd := odd_orderOf H.odd (M.i d)
    rw [ho] at odd
    obtain ⟨l,hl⟩ := odd
    omega
  · simpa only [pow_one] using free 1 (by decide) (by omega)
  · exact fun h => scalar M H a d nz (hm.trans h) top cover

private lemma cyclic [Fintype Q] (M : Action Q D) (H : Base Q)
    {a b : Q} {m k s : ℕ} (g : Gen a b) (nc : ¬ Commute a b)
    (hm : orderOf (π₀ Q a) = m) (hb : π₀ Q b = π₀ Q a ^ k)
    (hs : 0 < s) (hu : s < m) (phi : Poly)
    (check : zeroP (minusP (timesP (minusP (monoP s) [1]) phi)
      (minusP (monoP m) [1])) = true)
    {cs : List Cert} (cert : cs.all (verify m phi) = true)
    {θ : Bool} {w : Trace Cy}
    (path : testTrace (2^4) θ w (cyclicNext m k phi) (separates m cs) = true) :
    Win a b := by
  obtain ⟨am,d,hd,safe⟩ := buildSafe M H g nc hm hb hs hu phi check
  let T := M.T a
  let V := fun x : Cy => a^x.1 * M.i (ev T d x.2)
  have mon (i : ℕ) : ev T d (monoP i) = M.T (a^i) d := by
    induction i with
    | zero => simp [monoP, ev, M.one]
    | succ i ih =>
      rw [monoP, ev, zero_smul, zero_add, ih, pow_succ]
      exact (M.prod _ _ _).symm
  have delta (i : ℕ) : ev T d (deltaP phi i) = M.T (a^i) d := by
    simp only [deltaP]
    split
    · exact mon i
    · rw [ev_minus, ev_times, mon, show ev T d phi = 0 from safe.van, ev_nilval, sub_zero]
  refine trace_ok nc (l := 4) (by decide) (by decide) θ w V _ _ ?_ ?_ path
  · intro t x y h
    unfold cyclicNext at h
    obtain ⟨h₁,h₂⟩ := splitAnd h
    have hy := of_decide_eq_true h₁
    have he := ev_zero T d _ h₂
    rw [ev_minus, sub_eq_zero] at he
    unfold V
    rw [hy, reducePow am, pow_add, he]
    cases t
    · change a^1 * a^x.1 * M.i (ev T d x.2) = a * (a^x.1 * M.i (ev T d x.2))
      rw [pow_one, mul_assoc]
    · change a^k * a^x.1 * M.i (ev T d (plusP (deltaP phi x.1) x.2)) =
        b * (a^x.1 * M.i (ev T d x.2))
      rw [hd, ev_plus, delta, M.add, M.conj]
      group
  · intro x y h he
    unfold separates at h
    obtain ⟨h₁,h₂⟩ := splitAnd h
    obtain ⟨hx,hy⟩ := of_decide_eq_true h₁
    have eq := congrArg (π₀ Q) he
    simp only [V, map_mul, M.proj, mul_one, map_pow] at eq
    have ij : x.1 = y.1 := pow_injOn_Iio_orderOf
      (show x.1 < orderOf (π₀ Q a) by rw [hm]; exact hx)
      (show y.1 < orderOf (π₀ Q a) by rw [hm]; exact hy) eq
    rcases splitOr h₂ with h | h
    · exact of_decide_eq_true h ij
    obtain ⟨z,hz,hf⟩ := List.any_eq_true.mp h
    unfold V at he
    rw [ij] at he
    apply verify_ok safe z (List.all_eq_true.mp cert _ hz)
    rw [of_decide_eq_true hf, ev_minus]
    exact sub_eq_zero.mpr (M.inj (mul_left_cancel he))

private lemma smallCyclic [Fintype Q] (M : Action Q D) (H : Base Q)
    {a b : Q} {m k : ℕ} (g : Gen a b) (nc : ¬ Commute a b)
    (hm : orderOf (π₀ Q a) = m) (hb : π₀ Q b = π₀ Q a ^ k)
    (casesOK : (m = 3 ∧ k = 1) ∨ (m = 5 ∧ k = 1) ∨ (m = 5 ∧ k = 2) ∨
      (m = 9 ∧ k = 3) ∨ (m = 11 ∧ k = 3)) : Win a b := by
  rcases casesOK with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact cyclic M H g nc hm hb (s := 1) (by decide) (by decide) [1,1,1] rfl c3k1Bez c3k1Path
  · exact cyclic M H g nc hm hb (s := 1) (by decide) (by decide) [1,1,1,1,1] rfl c5k1Bez c5k1Path
  · exact cyclic M H g nc hm hb (s := 1) (by decide) (by decide) [1,1,1,1,1] rfl c5k2Bez c5k2Path
  · exact cyclic M H g nc hm hb (s := 3) (by decide) (by decide) [1,0,0,1,0,0,1] rfl c9k3Bez c9k3Path
  · exact cyclic M H g nc hm hb (s := 1) (by decide) (by decide) [1,1,1,1,1,1,1,1,1,1,1] rfl c11k3Bez c11k3Path

private lemma projComm (a b : Q) : Commute (π₀ Q a) (π₀ Q b) := by
  apply (comm_iff _ _).mpr
  have h : π₀ Q (a*b*a⁻¹*b⁻¹) = 1 := (QuotientGroup.eq_one_iff _).mpr (commMem a b)
  simpa only [map_mul, map_inv] using h

private lemma adjust [Finite D] (M : Action Q D) (H : Base Q)
    {a b : Q} (g : Gen a b) (out : π₀ Q b ∉ Subgroup.zpowers (π₀ Q a))
    (u : D) (hu : M.T a u ≠ u) (j : ℕ) :
    ¬ ∀ v, M.T (a^j*b) v = v := by
  intro fix
  let x := a^j*b
  have fw : Function.Injective (fun v => M.T a v - v) := by
    intro v w he
    change M.T a v - v = M.T a w - w at he
    by_contra ne
    apply hu
    apply M.allFixed H (sub_ne_zero.mpr ne)
    rw [map_sub]
    calc M.T a v - M.T a w = (M.T a v - v) - (M.T a w - w) + (v-w) := by abel
         _ = v - w := by rw [he, sub_self, zero_add]
  have mem : x⁻¹ * a⁻¹ * x * a ∈ commutator Q := by
    simpa only [inv_inv] using commMem x⁻¹ a⁻¹
  obtain ⟨d,hd⟩ := (M.range _).mp mem
  let _ : Fintype D := Fintype.ofFinite D
  obtain ⟨v,hv⟩ := ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fw,rfl⟩).2 (-d)
  change M.T a v - v = -d at hv
  have rel : d + M.T a v = v := by
    apply sub_eq_zero.mp
    rw [add_sub_assoc, hv, add_neg_cancel]
  let y := x * M.i v
  have ca : Commute y a := by
    have hy : a⁻¹ * y * a = y := by
      calc a⁻¹ * y * a = x * ((x⁻¹*a⁻¹*x*a) * (a⁻¹ * M.i v * a)) := by unfold y; group
           _ = y := by unfold y; rw [← hd, ← M.conj, ← M.add, rel]
    calc y*a = a*(a⁻¹*y*a) := by group
         _ = a*y := by rw [hy]
  have cx : Commute y x :=
    (Commute.refl x).mul_left ((M.fixed x v).mp (fix v))
  have cb : Commute y b := by
    have h : Commute y ((a^j)⁻¹ * x) := (ca.pow_right j).inv_right.mul_right cx
    rwa [show (a^j)⁻¹ * x = b by unfold x; group] at h
  have yn : y ≠ 1 := by
    intro e
    have eq := congrArg (π₀ Q) e
    simp only [y, x, map_mul, M.proj, mul_one, map_one, map_pow] at eq
    apply out
    rw [eq_inv_of_mul_eq_one_right eq]
    exact (Subgroup.zpowers _).inv_mem ((Subgroup.zpowers _).pow_mem (cyclicMem _) _)
  have hcenter := H.minimal (Subgroup.center Q) inferInstance (notBot (centralOf g ca cb) yn)
  exact hu ((M.fixed _ _).mpr (show Commute (M.i u) a from
    (Subgroup.mem_center_iff.mp (hcenter (M.mem u)) a).symm))

private lemma normThree (M : Action Q D) (H : Base Q) (x : Q)
    (hx : π₀ Q x ^ 3 = 1) (hn : ¬ ∀ v, M.T x v = v) (u : D) :
    u + M.T x u + M.T x (M.T x u) = 0 := by
  have mem : x^3 ∈ commutator Q := by
    apply (QuotientGroup.eq_one_iff _).mp
    change π₀ Q (x^3) = 1
    rw [map_pow, hx]
  have eq : M.T x (M.T x (M.T x u)) = u := by
    have h := (M.fixed (x^3) u).mpr (H.ab (M.mem u) mem)
    rwa [pow_succ x 2, sq, M.prod, M.prod] at h
  by_contra ne
  apply hn
  apply M.allFixed H ne
  rw [map_add, map_add, eq]
  abel

-- The four norm operators sum to three times the identity plus the
-- product of the first two norms.
private lemma rankTwo [Finite D] (M : Action Q D) (H : Base Q)
    {a b : Q} (g : Gen a b) (ha : orderOf (π₀ Q a) = 3) (hb : orderOf (π₀ Q b) = 3)
    (out : π₀ Q b ∉ Subgroup.zpowers (π₀ Q a)) (u : D) : M.T a u = u := by
  by_contra hu
  have nf : ¬ ∀ v, M.T a v = v := fun h => hu (h u)
  have hA := normThree M H a (powOrd ha) nf
  have hB (j : ℕ) : u + M.T b (M.T (a^j) u) +
      M.T b (M.T b (M.T (a^j) (M.T (a^j) u))) = 0 := by
    have h : π₀ Q (a^j*b) ^ 3 = 1 := by
      rw [map_mul, (projComm (a^j) b).mul_pow, map_pow, ← pow_mul, Nat.mul_comm j 3,
        pow_mul, powOrd ha, powOrd hb, one_pow, one_mul]
    have e := normThree M H _ h (adjust M H g out u hu j) u
    simp only [M.prod] at e
    rw [M.exchange H (a^j) b] at e
    exact e
  have h0 := hB 0
  have h1 := hB 1
  have h2 := hB 2
  simp only [pow_zero, M.one] at h0
  rw [pow_one] at h1
  have h3 : M.T a (M.T a (M.T a u)) = u := by
    have c := hA (M.T a u)
    calc M.T a (M.T a (M.T a u)) =
        (M.T a u + M.T a (M.T a u) + M.T a (M.T a (M.T a u))) -
        (u + M.T a u + M.T a (M.T a u)) + u := by abel
      _ = u := by rw [c, hA, sub_zero, zero_add]
  simp only [sq, M.prod, h3] at h2
  have b1 := congrArg (M.T b) (hA u)
  have b2 := congrArg (M.T b) b1
  simp only [map_add, map_zero] at b1 b2
  have tr : u + u + u = 0 := by
    calc u + u + u = (u + M.T b u + M.T b (M.T b u)) +
          (u + M.T b (M.T a u) + M.T b (M.T b (M.T a (M.T a u)))) +
          (u + M.T b (M.T a (M.T a u)) + M.T b (M.T b (M.T a u))) -
          (M.T b u + M.T b (M.T a u) + M.T b (M.T a (M.T a u))) -
          (M.T b (M.T b u) + M.T b (M.T b (M.T a u)) + M.T b (M.T b (M.T a (M.T a u)))) := by abel
      _ = 0 := by rw [h0,h1,h2,b1,b2]; abel
  have tr' := congrArg (M.T a) tr
  simp only [map_add, map_zero] at tr'
  apply nf
  apply M.allFixed H (sub_ne_zero.mpr hu)
  rw [map_sub]
  calc M.T a (M.T a u) - M.T a u =
      (u + M.T a u + M.T a (M.T a u)) - (M.T a u + M.T a u + M.T a u) +
        (M.T a u - u) := by abel
    _ = M.T a u - u := by rw [hA, tr', sub_zero, zero_add]

private abbrev XY := ℕ × ℕ

private def gridStep (t z : ℕ) (l : Bool) (x y : XY) : Bool :=
  if l then
    if x.2 = 2 then decide (y = (((1+3*z)*x.1+3*t)%9,0))
    else decide (y = (((1+3*z)*x.1)%9,x.2+1))
  else decide (y = ((1+x.1)%9,x.2))

private def gridSep (x y : XY) : Bool :=
  decide (x.1 < 9 ∧ x.2 < 3 ∧ y.1 < 9 ∧ y.2 < 3 ∧ x ≠ y)

private lemma diffThree {G : Type} [Group G] (x : G) (hx : x^3 = 1)
    (S : Subgroup G) (out : x ∉ S) {i j : ℕ} (hi : i < 3) (hj : j < 3)
    (h : x^i * (x^j)⁻¹ ∈ S) : i = j := by
  have inv : x^2 = x⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← pow_succ]; exact hx)
  have hn : x⁻¹ ∉ S := fun e => out (by simpa using S.inv_mem e)
  have h₂ : x*x ∉ S := by rw [← sq, inv]; exact hn
  have h₃ : x⁻¹*x⁻¹ ∉ S := fun e => h₂ (by simpa using S.inv_mem e)
  interval_cases i <;> interval_cases j <;> first
    | rfl
    | simp only [pow_zero, pow_one, inv, inv_inv, inv_one, one_mul, mul_one] at h
      first | exact (out h).elim | exact (hn h).elim | exact (h₂ h).elim | exact (h₃ h).elim

private lemma grid [Fintype Q] {a b : Q} (nc : ¬ Commute a b)
    (out : π₀ Q b ∉ Subgroup.zpowers (π₀ Q a)) (hb : orderOf (π₀ Q b) = 3)
    (ha : orderOf a = 9) {t z : ℕ}
    (bt : b^3 = a^(3*t)) (ba : b*a*b⁻¹ = a^(1+3*z))
    {w : Trace XY} (check : testTrace (2^3) true w (gridStep t z) gridSep = true) :
    Win a b := by
  let V := fun x : XY => a^x.1*b^x.2
  have move (i : ℕ) : b*a^i = a^((1+3*z)*i)*b := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ, ← mul_assoc, ih, Nat.mul_succ, pow_add, ← ba]
      group
  refine trace_ok nc (l := 3) (by decide) (by decide) true w V _ _ ?_ ?_ check
  · intro l x y h
    unfold V
    cases l with
    | false =>
      have hy : y = ((1+x.1)%9,x.2) := of_decide_eq_true h
      rw [hy]
      change a^((1+x.1)%9)*b^x.2 = a*(a^x.1*b^x.2)
      rw [reducePow (powOrd ha), pow_add, pow_one, mul_assoc]
    | true =>
      change a^y.1*b^y.2 = b*(a^x.1*b^x.2)
      rw [← mul_assoc, move, mul_assoc, ← pow_succ']
      by_cases hx : x.2 = 2
      · have hy : y = (((1+3*z)*x.1+3*t)%9,0) := by
          unfold gridStep at h
          rw [if_pos rfl, hx, if_pos rfl] at h
          exact of_decide_eq_true h
        rw [hy, hx]
        change a^(((1+3*z)*x.1+3*t)%9)*b^0 = a^((1+3*z)*x.1) * b^3
        rw [pow_zero, mul_one, reducePow (powOrd ha), pow_add, bt]
      · have hy : y = (((1+3*z)*x.1)%9,x.2+1) := by
          unfold gridStep at h
          rw [if_pos rfl, if_neg hx] at h
          exact of_decide_eq_true h
        rw [hy]
        exact congrArg (· * b^(x.2+1)) (reducePow (powOrd ha) _)
  · intro x y h eq
    unfold gridSep at h
    obtain ⟨xi,xj,yi,yj,ne⟩ := of_decide_eq_true h
    have p := congrArg (π₀ Q) eq
    simp only [V, map_mul, map_pow] at p
    have ej : x.2 = y.2 := by
      apply diffThree _ (powOrd hb) _ out xj yj
      let S := Subgroup.zpowers (π₀ Q a)
      have haS : π₀ Q a ∈ S := cyclicMem _
      have hS : (π₀ Q a ^ x.1)⁻¹ * π₀ Q a ^ y.1 ∈ S :=
        S.mul_mem (S.inv_mem (S.pow_mem haS _)) (S.pow_mem haS _)
      rw [show (π₀ Q a ^ x.1)⁻¹ * π₀ Q a ^ y.1 =
        π₀ Q b ^ x.2 * (π₀ Q b ^ y.2)⁻¹ by
          calc _ = (π₀ Q a ^ x.1)⁻¹ * (π₀ Q a ^ y.1 * π₀ Q b ^ y.2) * (π₀ Q b ^ y.2)⁻¹ := by group
               _ = _ := by rw [← p]; group] at hS
      exact hS
    unfold V at eq
    rw [ej] at eq
    exact ne (Prod.ext (pow_injOn_Iio_orderOf
      (show x.1 < orderOf a by rw [ha]; exact xi) (show y.1 < orderOf a by rw [ha]; exact yi)
      (mul_right_cancel eq)) ej)

-- V+V+++V+   ++V-V--V   ------V-
private def grid01 : Trace XY := ![
  row [(false,0,0),(true,0,0),(true,0,1),(false,0,1),(false,1,1),(false,2,1),(false,3,1),(true,3,1),(true,3,2)],
  row [(false,0,0),(false,1,0),(false,2,0),(true,2,0),(true,5,2),(false,5,2),(false,4,2),(false,3,2),(true,3,2)],
  row [(false,0,0),(false,8,0),(false,7,0),(false,6,0),(false,5,0),(false,4,0),(false,3,0),(true,3,0),(true,3,2)]]

private lemma grid01Path : testTrace (2^3) true grid01 (gridStep 0 1) gridSep = true := by rfl

-- V-V+++V-   ++V+V--V   ------V+
private def grid02 : Trace XY := ![
  row [(false,0,0),(true,0,0),(true,0,2),(false,0,2),(false,1,2),(false,2,2),(false,3,2),(true,3,2),(true,3,1)],
  row [(false,0,0),(false,1,0),(false,2,0),(true,2,0),(true,5,1),(false,5,1),(false,4,1),(false,3,1),(true,3,1)],
  row [(false,0,0),(false,8,0),(false,7,0),(false,6,0),(false,5,0),(false,4,0),(false,3,0),(true,3,0),(true,3,1)]]

private lemma grid02Path : testTrace (2^3) true grid02 (gridStep 0 2) gridSep = true := by rfl

-- V-------   +V++V++V   --V+V-V+
private def grid11 : Trace XY := ![
  row [(false,0,0),(true,0,0),(true,6,2),(true,6,1),(true,6,0),(true,3,2),(true,3,1),(true,3,0),(true,0,2)],
  row [(false,0,0),(false,1,0),(true,1,0),(true,4,1),(true,7,2),(false,7,2),(false,8,2),(false,0,2),(true,0,2)],
  row [(false,0,0),(false,8,0),(false,7,0),(true,7,0),(true,1,1),(false,1,1),(false,0,1),(true,0,1),(true,0,2)]]

private lemma grid11Path : testTrace (2^3) true grid11 (gridStep 1 1) gridSep = true := by rfl

-- V-------   +V+V++V+   --V++V-V
private def grid12 : Trace XY := ![
  row [(false,0,0),(true,0,0),(true,6,2),(true,6,1),(true,6,0),(true,3,2),(true,3,1),(true,3,0),(true,0,2)],
  row [(false,0,0),(false,1,0),(true,1,0),(true,7,1),(false,7,1),(false,8,1),(false,0,1),(true,0,1),(true,0,2)],
  row [(false,0,0),(false,8,0),(false,7,0),(true,7,0),(true,4,1),(true,1,2),(false,1,2),(false,0,2),(true,0,2)]]

private lemma grid12Path : testTrace (2^3) true grid12 (gridStep 1 2) gridSep = true := by rfl

-- V-------   +V++V++V   -V--V+V+
private def grid21 : Trace XY := ![
  row [(false,0,0),(true,0,0),(true,3,2),(true,3,1),(true,3,0),(true,6,2),(true,6,1),(true,6,0),(true,0,2)],
  row [(false,0,0),(false,1,0),(true,1,0),(true,4,1),(true,7,2),(false,7,2),(false,8,2),(false,0,2),(true,0,2)],
  row [(false,0,0),(false,8,0),(true,8,0),(true,5,2),(true,8,1),(false,8,1),(false,0,1),(true,0,1),(true,0,2)]]

private lemma grid21Path : testTrace (2^3) true grid21 (gridStep 2 1) gridSep = true := by rfl

-- V-------   +V+V++V+   --V++V-V
private def grid22 : Trace XY := ![
  row [(false,0,0),(true,0,0),(true,3,2),(true,3,1),(true,3,0),(true,6,2),(true,6,1),(true,6,0),(true,0,2)],
  row [(false,0,0),(false,1,0),(true,1,0),(true,7,1),(false,7,1),(false,8,1),(false,0,1),(true,0,1),(true,0,2)],
  row [(false,0,0),(false,8,0),(false,7,0),(true,7,0),(true,4,1),(true,1,2),(false,1,2),(false,0,2),(true,0,2)]]

private lemma grid22Path : testTrace (2^3) true grid22 (gridStep 2 2) gridSep = true := by rfl

private lemma centralSpan (H : Base Q) (cen : commutator Q ≤ Subgroup.center Q)
    {x : Q} (hx : x ∈ commutator Q) (ne : x ≠ 1) : commutator Q ≤ Subgroup.zpowers x := by
  have hc : Subgroup.zpowers x ≤ Subgroup.center Q := Subgroup.zpowers_le.mpr (cen hx)
  have hn : (Subgroup.zpowers x).Normal := by
    constructor
    intro y hy z
    rw [Subgroup.mem_center_iff.mp (hc hy) z, mul_inv_cancel_right]
    exact hy
  exact H.minimal _ hn (notBot (cyclicMem _) ne)

private lemma cubeMem {a : Q} (ha : orderOf (π₀ Q a) = 3) : a^3 ∈ commutator Q := by
  apply (QuotientGroup.eq_one_iff _).mp
  change π₀ Q (a^3) = 1
  rw [map_pow, powOrd ha]

private lemma orderNine {a : Q} (ha : orderOf (a^3) = 3) : orderOf a = 9 := by
  have h9 : a^9 = 1 := by rw [show 9 = 3*3 by decide, pow_mul, powOrd ha]
  have hv := orderOf_dvd_of_pow_eq_one h9
  have hn : a^3 ≠ 1 := fun h => by
    have := orderOf_eq_one_iff.mpr h
    omega
  have hi : orderOf a ≠ 1 := fun h => hn (by rw [orderOf_eq_one_iff.mp h, one_pow])
  have hj : orderOf a ≠ 3 := fun h => hn (powOrd h)
  have up := Nat.le_of_dvd (by decide) hv
  generalize orderOf a = n at hv hi hj up ⊢
  interval_cases n <;> first | rfl | omega

private lemma gridCase [Fintype Q] (H : Base Q) {a b : Q}
    (ha : orderOf (π₀ Q a) = 3) (hb : orderOf (π₀ Q b) = 3)
    (out : π₀ Q b ∉ Subgroup.zpowers (π₀ Q a)) (nc : ¬ Commute a b)
    (cen : commutator Q ≤ Subgroup.center Q) (ne : a^3 ≠ 1) : Win a b := by
  let c := b*a*b⁻¹*a⁻¹
  have cn : c ≠ 1 := fun e => nc ((comm_iff b a).mpr e).symm
  have cm : c ∈ commutator Q := commMem _ _
  have ca : Commute a c := Subgroup.mem_center_iff.mp (cen cm) a
  have ba : b*a*b⁻¹ = a*c := by rw [ca.eq]; unfold c; group
  have c3 : c^3 = 1 := by
    have hc := Subgroup.mem_center_iff.mp (cen (cubeMem ha)) b
    apply mul_left_cancel (a := a^3)
    rw [mul_one, ← ca.mul_pow, ← ba]
    calc (b*a*b⁻¹)^3 = b*a^3*b⁻¹ := by
           rw [pow_succ (b*a*b⁻¹) 2, sq, pow_succ a 2, sq]
           group
         _ = a^3 := by rw [hc, mul_inv_cancel_right]
  have co := primeOrd (by decide) cn c3
  obtain ⟨j,_,hj⟩ := mem_zpowers_nat co (by decide) (centralSpan H cen cm cn (cubeMem ha))
  have ao : orderOf (a^3) = 3 := primeOrd (by decide) ne (by
    rw [hj, ← pow_mul, Nat.mul_comm j 3, pow_mul, c3, one_pow])
  have spanA := centralSpan H cen (cubeMem ha) ne
  obtain ⟨t,ht,bt⟩ := mem_zpowers_nat ao (by decide) (spanA (cubeMem hb))
  obtain ⟨z,hz,cz⟩ := mem_zpowers_nat ao (by decide) (spanA cm)
  have zl : 0 < z := Nat.pos_of_ne_zero fun he => cn (by rw [cz, he, pow_zero])
  rw [← pow_mul] at bt cz
  rw [cz, ← pow_succ', Nat.add_comm] at ba
  have a9 := orderNine ao
  interval_cases t <;> interval_cases z
  · exact grid nc out hb a9 bt ba grid01Path
  · exact grid nc out hb a9 bt ba grid02Path
  · exact grid nc out hb a9 bt ba grid11Path
  · exact grid nc out hb a9 bt ba grid12Path
  · exact grid nc out hb a9 bt ba grid21Path
  · exact grid nc out hb a9 bt ba grid22Path

private lemma indepSwap {G : Type} [Group G] {x y : G}
    (hx : orderOf x = 3) (hy : orderOf y = 3) (out : y ∉ Subgroup.zpowers x) :
    x ∉ Subgroup.zpowers y := by
  intro h
  obtain ⟨k,hk,he⟩ := mem_zpowers_nat hy (by decide) h
  interval_cases k
  · have h1 := orderOf_eq_one_iff.mpr (show x = 1 by rw [he, pow_zero])
    omega
  · rw [he, pow_one] at out; exact out (cyclicMem _)
  · have e : y = x⁻¹ := by
      rw [he, show y^2 = y⁻¹ from eq_inv_of_mul_eq_one_left (by rw [← pow_succ]; exact powOrd hy), inv_inv]
    exact out (e.symm ▸ (Subgroup.zpowers x).inv_mem (cyclicMem x))

private abbrev Exclude (a b : Q) :=
  ¬ (orderOf a = 3 ∧ orderOf b = 3 ∧ Commute (a*b*a⁻¹*b⁻¹) a ∧ Commute (a*b*a⁻¹*b⁻¹) b)

private lemma noncyclic [Fintype Q] [Finite D] (M : Action Q D) (H : Base Q)
    {a b : Q} (g : Gen a b) (nc : ¬ Commute a b) (ex : Exclude a b)
    (ha : orderOf (π₀ Q a) = 3) (hb : orderOf (π₀ Q b) = 3)
    (out : π₀ Q b ∉ Subgroup.zpowers (π₀ Q a)) : Win a b := by
  have rev := indepSwap ha hb out
  have cen : commutator Q ≤ Subgroup.center Q := by
    intro x hx
    obtain ⟨u,rfl⟩ := (M.range x).mp hx
    exact centralOf g ((M.fixed a u).mp (rankTwo M H g ha hb out u))
      ((M.fixed b u).mp (rankTwo M H (genSwap g) hb ha rev u))
  by_cases an : a^3 = 1
  · by_cases bn : b^3 = 1
    · have c := cen (commMem a b)
      have na : a ≠ 1 := fun e => nc (by rw [e]; exact Commute.one_left _)
      have nb : b ≠ 1 := fun e => nc (by rw [e]; exact Commute.one_right _)
      exact (ex ⟨primeOrd (by decide) na an, primeOrd (by decide) nb bn,
        (Subgroup.mem_center_iff.mp c a).symm, (Subgroup.mem_center_iff.mp c b).symm⟩).elim
    · exact swap_prism (gridCase H hb ha rev (fun e => nc e.symm) cen bn)
  · exact gridCase H ha hb out nc cen an

private lemma invRail [Fintype Q] (M : Action Q D) (H : Base Q)
    {a b : Q} {m k j : ℕ} (g : Gen a b) (nc : ¬ Commute a b)
    (hm : orderOf (π₀ Q a) = m) (hb : π₀ Q b = π₀ Q a ^ k) (sum : k+j = m)
    (ok : (m = 3 ∧ j = 1) ∨ (m = 5 ∧ j = 1) ∨ (m = 5 ∧ j = 2) ∨
      (m = 9 ∧ j = 3) ∨ (m = 11 ∧ j = 3)) : Win a b := by
  apply reverseRail
  have hi : π₀ Q (b⁻¹) = π₀ Q a ^ j := by
    rw [map_inv, hb]
    exact (eq_inv_of_mul_eq_one_right (by rw [← pow_add, sum, powOrd hm])).symm
  exact smallCyclic M H (genInv g) (fun h => nc (by simpa using h.inv_right)) hm hi ok

private lemma mutual_step {G : Type} [Group G] {x y : G} {m k j : ℕ}
    (hm : orderOf x = m) (hy : y = x^k) (inv : (k*j)%m = 1) :
    orderOf y = m ∧ x = y^j := by
  have eq : x = y^j := by rw [hy, ← pow_mul, ← reducePow (powOrd hm) (k*j), inv, pow_one]
  have div (u : G) (r : ℕ) : orderOf (u^r) ∣ orderOf u := by
    apply orderOf_dvd_of_pow_eq_one
    rw [← pow_mul, Nat.mul_comm, pow_mul, pow_orderOf_eq_one, one_pow]
  exact ⟨Nat.dvd_antisymm (by rw [hy, ← hm]; exact div _ _)
    (by rw [← hm, eq]; exact div _ _), eq⟩

private abbrev Ban (x y : Q) :=
  (¬ (orderOf x = 11 ∧ (y = x^5 ∨ y = x^6))) ∧
  (¬ (orderOf x = 7 ∧ (y = x^2 ∨ y = x^5)))

private abbrev Far (x y : Q) := ¬ ((y = x ∨ y = x⁻¹) ∧ 7 ≤ orderOf x)

private lemma farSwap {x y : Q} (h : Far x y) : Far y x := by
  rintro ⟨e,hi⟩
  rcases e with e | e
  · exact h ⟨Or.inl e.symm, by rw [e]; exact hi⟩
  · exact h ⟨Or.inr (by rw [e, inv_inv]), by rw [e, orderOf_inv]; exact hi⟩

private lemma classify [Fintype Q] (M : Action Q D) (H : Base Q)
    {a b : Q} {m k : ℕ} (g : Gen a b) (nc : ¬ Commute a b)
    (hm : orderOf (π₀ Q a) = m) (hk : k < m) (hb : π₀ Q b = π₀ Q a ^ k)
    (lb : 3 ≤ m) (ub : m ≤ 11) (ho : Odd m) (ne : π₀ Q b ≠ 1)
    (far : Far (π₀ Q a) (π₀ Q b))
    (ban : Ban (π₀ Q a) (π₀ Q b)) (rev : Ban (π₀ Q b) (π₀ Q a))
    (nine : ¬ (m = 9 ∧ orderOf (π₀ Q b) = 9)) : Win a b := by
  have pos : 1 ≤ k := Nat.pos_of_ne_zero fun h => ne (by rw [hb,h,pow_zero])
  have ends (hi : 7 ≤ m) : 2 ≤ k ∧ k+1 < m := by
    have h7 : 7 ≤ orderOf (π₀ Q a) := by rw [hm]; exact hi
    have h1 : k ≠ 1 := fun e => far ⟨Or.inl (by rw [hb, e, pow_one]), h7⟩
    have h2 : k+1 ≠ m := by
      intro e
      apply far
      refine ⟨Or.inr ?_, h7⟩
      rw [hb]
      exact eq_inv_of_mul_eq_one_left (by rw [← pow_succ, e, powOrd hm])
    omega
  have casesM : m = 3 ∨ m = 5 ∨ m = 7 ∨ m = 9 ∨ m = 11 := by
    obtain ⟨i,hi⟩ := ho
    omega
  rcases casesM with rfl | rfl | rfl | rfl | rfl
  · interval_cases k
    · exact smallCyclic M H g nc hm hb (by decide)
    · exact invRail M H g nc hm hb (j := 1) rfl (by decide)
  · interval_cases k
    · exact smallCyclic M H g nc hm hb (by decide)
    · exact smallCyclic M H g nc hm hb (by decide)
    · exact invRail M H g nc hm hb (j := 2) rfl (by decide)
    · exact invRail M H g nc hm hb (j := 1) rfl (by decide)
  · obtain ⟨low,high⟩ := ends (by decide)
    have top : k ≤ 5 := by omega
    interval_cases k
    · exact (ban.2 ⟨hm,Or.inl hb⟩).elim
    · obtain ⟨o,e⟩ := mutual_step hm hb (j := 5) rfl
      exact (rev.2 ⟨o,Or.inr e⟩).elim
    · obtain ⟨o,e⟩ := mutual_step hm hb (j := 2) rfl
      exact (rev.2 ⟨o,Or.inl e⟩).elim
    · exact (ban.2 ⟨hm,Or.inr hb⟩).elim
  · obtain ⟨low,high⟩ := ends (by decide)
    have top : k ≤ 7 := by omega
    interval_cases k
    · exact (nine ⟨rfl,(mutual_step hm hb (j := 5) rfl).1⟩).elim
    · exact smallCyclic M H g nc hm hb (by decide)
    · exact (nine ⟨rfl,(mutual_step hm hb (j := 7) rfl).1⟩).elim
    · exact (nine ⟨rfl,(mutual_step hm hb (j := 2) rfl).1⟩).elim
    · exact invRail M H g nc hm hb (j := 3) rfl (by decide)
    · exact (nine ⟨rfl,(mutual_step hm hb (j := 4) rfl).1⟩).elim
  · obtain ⟨low,high⟩ := ends (by decide)
    have top : k ≤ 9 := by omega
    interval_cases k
    · obtain ⟨o,e⟩ := mutual_step hm hb (j := 6) rfl
      exact (rev.1 ⟨o,Or.inr e⟩).elim
    · exact smallCyclic M H g nc hm hb (by decide)
    · obtain ⟨o,e⟩ := mutual_step hm hb (j := 3) rfl
      exact swap_prism (smallCyclic M H (genSwap g) (fun h => nc h.symm) o e (by decide))
    · exact (ban.1 ⟨hm,Or.inl hb⟩).elim
    · exact (ban.1 ⟨hm,Or.inr hb⟩).elim
    · obtain ⟨o,e⟩ := mutual_step hm hb (j := 8) rfl
      exact swap_prism (invRail M H (genSwap g) (fun h => nc h.symm) o e (j := 3) rfl (by decide))
    · exact invRail M H g nc hm hb (j := 3) rfl (by decide)
    · obtain ⟨o,e⟩ := mutual_step hm hb (j := 5) rfl
      exact (rev.1 ⟨o,Or.inl e⟩).elim

private lemma lower [Fintype Q] (H : Base Q) {a : Q} (h : π₀ Q a ≠ 1) :
    3 ≤ orderOf (π₀ Q a) := by
  have hn : orderOf (π₀ Q a) ≠ 1 := fun he => h (orderOf_eq_one_iff.mp he)
  obtain ⟨i,hi⟩ := (show Odd (orderOf (π₀ Q a)) from odd_orderOf_quot H.odd a)
  omega

private lemma finish [Fintype Q] [Finite D] (M : Action Q D) (H : Base Q)
    {a b : Q} (g : Gen a b) (nc : ¬ Commute a b) (ex : Exclude a b)
    (large : ¬ ((5 ≤ orderOf (π₀ Q a) ∧ π₀ Q b ∉ Subgroup.zpowers (π₀ Q a)) ∨
      (5 ≤ orderOf (π₀ Q b) ∧ π₀ Q a ∉ Subgroup.zpowers (π₀ Q b))))
    (far : Far (π₀ Q a) (π₀ Q b)) (na : π₀ Q a ≠ 1) (nb : π₀ Q b ≠ 1)
    (ha : orderOf (π₀ Q a) ≤ 11) (hb : orderOf (π₀ Q b) ≤ 11)
    (ban : Ban (π₀ Q a) (π₀ Q b)) (rev : Ban (π₀ Q b) (π₀ Q a))
    (nine : ¬ (orderOf (π₀ Q a) = 9 ∧ orderOf (π₀ Q b) = 9)) : Win a b := by
  have la := lower H na
  have lb := lower H nb
  have oa : Odd (orderOf (π₀ Q a)) := odd_orderOf_quot H.odd a
  have ob : Odd (orderOf (π₀ Q b)) := odd_orderOf_quot H.odd b
  by_cases h : π₀ Q b ∈ Subgroup.zpowers (π₀ Q a)
  · obtain ⟨k,hk,e⟩ := mem_zpowers_nat (x := π₀ Q a) rfl (by omega) h
    exact classify M H g nc rfl hk e la ha oa nb far ban rev nine
  by_cases h' : π₀ Q a ∈ Subgroup.zpowers (π₀ Q b)
  · obtain ⟨k,hk,e⟩ := mem_zpowers_nat (x := π₀ Q b) rfl (by omega) h'
    exact swap_prism (classify M H (genSwap g) (fun e => nc e.symm) rfl hk e lb hb ob na
      (farSwap far) rev ban (fun e => nine e.symm))
  have ua : ¬ 5 ≤ orderOf (π₀ Q a) := fun hi => large (Or.inl ⟨hi,h⟩)
  have ub : ¬ 5 ≤ orderOf (π₀ Q b) := fun hi => large (Or.inr ⟨hi,h'⟩)
  obtain ⟨i,hi⟩ := oa
  obtain ⟨j,hj⟩ := ob
  exact noncyclic M H g nc ex (by omega) (by omega) h

end Prism64

open Prism64 in
theorem OMA.solution : OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro Q _ _ a b
  dsimp only
  intro g odd nc met mon large far ex no21 na nb ha hb a11 b11 nine a7 b7
  have H : Base Q := ⟨odd, no21, fun hx hy => commutator_comm met hx hy, minimalOf g mon⟩
  apply withAction H
  intro D _ _ M
  exact finish M H g nc ex large far na nb ha hb ⟨a11,a7⟩ ⟨b11,b7⟩ nine

end
