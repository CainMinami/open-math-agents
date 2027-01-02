import OMAReductions.R_minc_integer_regular_minimum_permanent_R1_H2_R2

-- Minc 24. Statement by @JieMing-0625, proposed by @rpinho.
-- Reductions by @PaulClark4AWC and @PythonProgrammer77.
-- Diagnostic note by @CainMinami. Certificates by H4, N3 and N1.
-- Direct cut method and audit by 1c MAX. Formalization by 1c Astra.
-- PLift stores the larger kernel checks as individual data declarations.
-- This bounds the number of expensive computations in progress at once.

-- The alternating subset sum and the corrected product identity.

open Finset
namespace MincCert

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℕ
abbrev Sub (n : ℕ) := Finset (Fin n)
variable {n : ℕ}

def parity (n m : ℕ) : ℤ := (-1 : ℤ) ^ (n-m)
def mark (T S : Sub n) : ℤ := if T ⊆ S then 1 else 0

lemma supersets (T : Sub n) :
    (∑ S : Sub n, parity n S.card * mark T S) =
    if T = univ then 1 else 0 := by
  have e := (Equiv.ofBijective (fun S : Sub n => Sᶜ)
    (Function.Involutive.bijective compl_compl)).sum_comp
    (fun S => parity n S.card * mark T S)
  rw [← e]
  change (∑ S : Sub n, parity n (Sᶜ).card * mark T Sᶜ) = _
  have h (S : Sub n) : parity n (Sᶜ).card * mark T Sᶜ =
      if S ∈ Tᶜ.powerset then (-1 : ℤ)^S.card else 0 := by
    have hS : S.card ≤ n := by simpa using card_le_univ S
    have hs : T ⊆ Sᶜ ↔ S ⊆ Tᶜ := by
      simp only [subset_iff, mem_compl]
      exact ⟨fun a x hx ht => a ht hx, fun a x hx ht => a ht hx⟩
    simp [parity, card_compl, Nat.sub_sub_self hS, mark, hs]
  simp_rw [h]
  rw [← sum_filter]
  rw [show univ.filter (fun S => S ∈ Tᶜ.powerset) = Tᶜ.powerset by ext; simp,
      sum_powerset_neg_one_pow_card]
  simp

def slice (A : Mat n) (S : Sub n) (i : Fin n) := ∑ j ∈ S, A i j

lemma ryser (A : Mat n) :
    (∑ S : Sub n, parity n S.card * ∏ i, (slice A S i : ℤ)) =
      (A.permanent : ℤ) := by
  classical
  let W := fun (S : Sub n) (i j : Fin n) =>
    (if j ∈ S then (1:ℤ) else 0) * (A i j : ℤ)
  let L := fun f : Fin n → Fin n => ∏ i, (A i (f i) : ℤ)
  have e (S : Sub n) : (∏ i, (slice A S i : ℤ)) =
      ∑ f : Fin n → Fin n, mark (univ.image f) S * L f := by
    have h (i : Fin n) : (slice A S i : ℤ) = ∑ j, W S i j := by
      simp [slice, W, ite_mul]
    simp_rw [h]
    rw [Fintype.prod_sum]
    refine sum_congr rfl fun f _ => ?_
    simp only [W, prod_mul_distrib, Fintype.prod_boole, L, mark, image_subset_iff,
      mem_univ, forall_const]
    congr 2
  simp_rw [e, mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp_rw [← sum_mul, supersets]
  have eq (f : Fin n → Fin n) : univ.image f = univ ↔ Function.Bijective f := by
    rw [Fintype.bijective_iff_surjective_and_card]
    simp [Finset.ext_iff, Function.Surjective]
  simp_rw [eq]
  rw [← Matrix.permanent_transpose]
  change _ = ((∑ p : Equiv.Perm (Fin n), ∏ i, A i (p i) : ℕ) : ℤ)
  push_cast
  symm
  apply Fintype.sum_of_injective (fun p : Equiv.Perm (Fin n) => (p : Fin n → Fin n))
    (by intro p q h; exact Equiv.ext (congrFun h)) _ _
  · intro f hf
    rw [if_neg (fun h => hf ⟨Equiv.ofBijective f h,rfl⟩), zero_mul]
  · intro p
    rw [if_pos p.bijective, one_mul]

def Low (k : ℕ) (f : Sub n → ℤ) : Prop :=
  ∀ T : Sub n, T.card + k < n →
    (∑ S : Sub n, parity n S.card * mark T S * f S) = 0

lemma low_const (c : ℤ) : Low (n := n) 0 (fun _ => c) := by
  intro T hT
  have ht : T ≠ univ := by rintro rfl; simp at hT
  rw [← sum_mul, supersets, if_neg ht, zero_mul]

lemma Low.times {f : Sub n → ℤ} {k : ℕ} (h : Low k f)
    (u : Fin n → ℤ) (c : ℤ) :
    Low (k+1) (fun S => f S * ((∑ j ∈ S, u j) + c)) := by
  intro T hT
  have e (S : Sub n) : parity n S.card * mark T S * (f S * ((∑ j ∈ S, u j) + c)) =
      (∑ j, parity n S.card * mark (insert j T) S * f S * u j) +
        parity n S.card * mark T S * f S * c := by
    rw [← mul_assoc, mul_add, mul_sum]
    congr 1
    have hS : univ.filter (fun i => i ∈ S) = S := by ext; simp
    conv_lhs => arg 1; rw [← hS]
    rw [sum_filter]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ S <;> simp [mark, insert_subset_iff, hi]
  simp_rw [e]
  rw [sum_add_distrib, sum_comm, ← sum_mul, h T (by omega), zero_mul, add_zero]
  refine sum_eq_zero fun i _ => ?_
  rw [← sum_mul, h (insert i T) (by have := card_insert_le i T; omega), zero_mul]

lemma low_prod (I : Sub n) (u : Fin n → Fin n → ℤ) :
    Low I.card (fun S => ∏ i ∈ I, ∑ j ∈ S, u i j) := by
  induction I using Finset.induction_on with
  | empty => simpa using (low_const (n := n) 1)
  | @insert i I hi ih =>
    simpa [prod_insert hi, card_insert_of_notMem hi, mul_comm] using ih.times (u i) 0

lemma low_pow {f : Sub n → ℤ} {k : ℕ} (h : Low k f) (j : ℕ) :
    Low (k+j) (fun S => f S * (2 * (S.card : ℤ) - n)^j) := by
  induction j with
  | zero => simpa
  | succ j ih =>
    simpa [Nat.add_assoc, pow_succ, ← mul_assoc, sub_eq_add_neg, mul_comm (2 : ℤ)] using
      ih.times (fun _ => 2) (-n)

lemma Low.vanish {f : Sub n → ℤ} {k : ℕ} (h : Low k f) (hk : k < n) :
    (∑ S : Sub n, parity n S.card * f S) = 0 := by
  simpa [mark] using h ∅ (by simpa)

end MincCert

open Finset
namespace MincCert

variable {n d : ℕ}
abbrev Coeff := ℕ → ℕ → ℤ

def elem (k : ℕ) (v : Fin n → ℤ) : ℤ :=
  ∑ I ∈ powersetCard k univ, ∏ i ∈ I, v i

def centered (d m : ℕ) (s : Fin n → ℕ) (i : Fin n) : ℤ :=
  n * (s i : ℤ) - d * (m : ℤ)

lemma correction_zero (A : Mat n) (d k j : ℕ) (hk : k+j < n) :
    (∑ S : Sub n, parity n S.card *
      (elem k (centered d S.card (slice A S)) * (2 * (S.card : ℤ) - n)^j)) = 0 := by
  let u := fun i l => (n : ℤ) * A i l - d
  have e (S : Sub n) (i : Fin n) :
      centered d S.card (slice A S) i = ∑ l ∈ S, u i l := by
    simp [centered, slice, u, sum_sub_distrib, ← mul_sum, mul_comm (d : ℤ)]
  unfold elem
  simp_rw [e, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun I hI => ?_
  exact (low_pow (low_prod I u) j).vanish (by rw [(mem_powersetCard.mp hI).2]; exact hk)

def correction (d : ℕ) (a : Coeff) (m : ℕ) (s : Fin n → ℕ) : ℤ :=
  ∑ k ∈ range n, if 2 ≤ k then
    ∑ j ∈ range (n-k), a k j * (elem k (centered d m s) * (2 * (m : ℤ) - n)^j)
    else 0

def term (d : ℕ) (D : ℤ) (a : Coeff) (m : ℕ) (s : Fin n → ℕ) : ℤ :=
  parity n m * (D * (∏ i, (s i : ℤ)) - correction d a m s)

lemma corrected (A : Mat n) (d : ℕ) (D : ℤ) (a : Coeff) :
    (∑ S : Sub n, term d D a S.card (slice A S)) = D * (A.permanent : ℤ) := by
  have h : (∑ S : Sub n, parity n S.card * correction d a S.card (slice A S)) = 0 := by
    unfold correction
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_eq_zero fun k hk => ?_
    by_cases h : 2 ≤ k
    · simp only [if_pos h, mul_sum]
      rw [sum_comm]
      refine sum_eq_zero fun j hj => ?_
      rw [mem_range] at hk hj
      simp_rw [mul_left_comm (parity _ _) (a k j), ← mul_sum]
      rw [correction_zero A d k j (by omega), mul_zero]
    · simp [h]
  unfold term
  simp_rw [mul_sub, mul_left_comm (parity _ _) D]
  rw [sum_sub_distrib, h, sub_zero, ← mul_sum, ryser]

lemma centered_zero {m : ℕ} {s : Fin n → ℕ} (a : Coeff)
    (h : ∀ i, centered d m s i = 0) : correction d a m s = 0 := by
  unfold correction
  refine sum_eq_zero fun k _ => ?_
  split
  next hk =>
    have he : elem k (centered d m s) = 0 := by
      refine sum_eq_zero fun I hi => ?_
      obtain ⟨i,hi⟩ := card_pos.mp (show 0 < I.card by rw [(mem_powersetCard.mp hi).2]; omega)
      exact prod_eq_zero hi (h i)
    simp [he]
  next => rfl

def sideSum (k : ℕ) (f : Sub n → ℤ) : ℤ :=
  ∑ S ∈ powersetCard k univ, f S

lemma sideSum_congr (k : ℕ) {f g : Sub n → ℤ} (h : ∀ S, S.card = k → f S = g S) :
    sideSum k f = sideSum k g :=
  sum_congr rfl (fun S hS => h S (mem_powersetCard.mp hS).2)

lemma sideSum_compl (k : ℕ) (hk : k ≤ n) (f : Sub n → ℤ) :
    sideSum k (fun S => f Sᶜ) = sideSum (n-k) f := by
  refine sum_bij' (fun S _ => Sᶜ) (fun S _ => Sᶜ) ?_ ?_
    (fun _ _ => compl_compl _) (fun _ _ => compl_compl _) (fun _ _ => rfl)
  · intro S hS
    simp [card_compl, mem_powersetCard, (mem_powersetCard.mp hS).2]
  · intro S hS
    simp [card_compl, mem_powersetCard, (mem_powersetCard.mp hS).2, Nat.sub_sub_self hk]

def paired (d : ℕ) (D : ℤ) (a : Coeff) (m : ℕ) (s : Fin n → ℕ) : ℤ :=
  term d D a m s +
    if 2*m < n then term d D a (n-m) (fun i => d-s i) else 0

lemma slice_compl (A : Mat n) (hr : ∀ i, ∑ j, A i j = d) (S : Sub n) :
    slice A Sᶜ = fun i => d - slice A S i := by
  funext i
  have h := sum_add_sum_compl S (A i)
  unfold slice
  rw [hr] at h
  omega

lemma paired_sum (A : Mat n) (hr : ∀ i, ∑ j, A i j = d)
    (D : ℤ) (a : Coeff) (k : ℕ) (hk : k ≤ n) :
    sideSum k (fun S => paired d D a k (slice A S)) =
    sideSum k (fun S => term d D a S.card (slice A S)) +
    if 2*k < n then sideSum (n-k) (fun S => term d D a S.card (slice A S)) else 0 := by
  let f := fun S : Sub n => term d D a S.card (slice A S)
  rw [← sideSum_compl k hk f]
  trans sideSum k (fun S => f S + if 2*k < n then f Sᶜ else 0)
  · apply sideSum_congr
    intro S hS
    simp [f, paired, card_compl, hS, slice_compl A hr]
  · by_cases h : 2*k < n <;> simp [sideSum, f, h, sum_add_distrib]

def four (f : ℕ → ℤ) : ℤ := f 1 + f 2 + f 3 + f 4

lemma ryser_four (hn : n = 8 ∨ n = 9) (A : Mat n) (hr : ∀ i, ∑ j, A i j = d)
    (D : ℤ) (a : Coeff) :
    D * (A.permanent : ℤ) =
      D * (d : ℤ)^n + four (fun k => sideSum k (fun S => paired d D a k (slice A S))) := by
  let f := fun S : Sub n => term d D a S.card (slice A S)
  have h0 : sideSum 0 f = 0 := by
    have hne : n ≠ 0 := by omega
    have h := centered_zero (d := d) (m := (∅ : Sub n).card) (s := slice A ∅) a
      (by simp [centered, slice])
    simp only [sideSum, powersetCard_zero, sum_singleton, f, term, h]
    simp [slice, hne]
  have h1 : sideSum n f = D * (d : ℤ)^n := by
    have h := centered_zero (d := d) (m := (univ : Sub n).card) (s := slice A univ) a
      (by simp [centered, slice, hr, mul_comm])
    have hun : powersetCard n (univ : Sub n) = {univ} := by
      simpa using powersetCard_self (univ : Sub n)
    simp only [sideSum, hun, sum_singleton, f, term, h]
    simp [parity, slice, hr]
  have h := corrected A d D a
  change (∑ S : Sub n, f S) = _ at h
  rw [← powerset_univ, sum_powerset, card_univ, Fintype.card_fin] at h
  change (∑ j ∈ range (n+1), sideSum j f) = _ at h
  rw [← h]
  simp only [four]
  rw [paired_sum A hr D a 1 (by omega), paired_sum A hr D a 2 (by omega),
    paired_sum A hr D a 3 (by omega), paired_sum A hr D a 4 (by omega)]
  change _ = D * (d : ℤ)^n + (sideSum 1 f + (if 2*1 < n then sideSum (n-1) f else 0) +
    (sideSum 2 f + if 2*2 < n then sideSum (n-2) f else 0) +
    (sideSum 3 f + if 2*3 < n then sideSum (n-3) f else 0) +
    (sideSum 4 f + if 2*4 < n then sideSum (n-4) f else 0))
  rcases hn with rfl | rfl <;> norm_num [sum_range_succ, h0, h1] <;> ring

end MincCert

open Finset
namespace MincCert
variable {n : ℕ}

lemma sideSum_add (k : ℕ) (f g : Sub n → ℤ) :
    sideSum k (fun S => f S + g S) = sideSum k f + sideSum k g :=
  sum_add_distrib

lemma sideSum_sub (k : ℕ) (f g : Sub n → ℤ) :
    sideSum k (fun S => f S - g S) = sideSum k f - sideSum k g :=
  sum_sub_distrib _ _

lemma sideSum_scale (k : ℕ) (f : Sub n → ℤ) (z : ℤ) :
    sideSum k (fun S => z * f S) = z * sideSum k f :=
  (mul_sum _ _ _).symm

lemma sideSum_comm (k m : ℕ) (f : Sub n → Sub n → ℤ) :
    sideSum k (fun S => sideSum m (f S)) =
      sideSum m (fun T => sideSum k (fun S => f S T)) := sum_comm

lemma sideSum_mono (k : ℕ) {f g : Sub n → ℤ} (h : ∀ S, S.card = k → f S ≤ g S) :
    sideSum k f ≤ sideSum k g :=
  sum_le_sum (fun S hS => h S (mem_powersetCard.mp hS).2)

lemma sideSum_four (k : ℕ) (f : ℕ → Sub n → ℤ) :
    sideSum k (fun S => four (fun m => f m S)) =
      four (fun m => sideSum k (f m)) := by simp only [four, sideSum_add]

lemma four_add (f g : ℕ → ℤ) :
    four (fun m => f m + g m) = four f + four g := by unfold four; ring

lemma four_mono {f g : ℕ → ℤ} (h : ∀ m, 1 ≤ m → m ≤ 4 → f m ≤ g m) :
    four f ≤ four g := by
  unfold four
  exact add_le_add (add_le_add (add_le_add (h 1 le_rfl (by decide))
    (h 2 (by decide) (by decide))) (h 3 (by decide) (by decide))) (h 4 (by decide) le_rfl)

def hist (S : Sub n) (s : Fin n → ℕ) := ∑ i ∈ S, 16^(s i)
abbrev Weight := ℕ → ℕ → ℕ → ℤ

def poly (w : Weight) (m : ℕ) (s : Fin n → ℕ) :=
  four fun k => sideSum k (fun R => w m k (hist R s))

def support (w : Weight) (A : Mat n) (k : ℕ) (R : Sub n) :=
  four fun m => sideSum m (fun S => w m k (hist R (slice A S)))

lemma support_sum (w : Weight) (A : Mat n) :
    four (fun m => sideSum m (fun S => poly w m (slice A S))) =
      four (fun k => sideSum k (support w A k)) := by
  have flip (f : ℕ → ℕ → ℤ) :
      four (fun i => four (f i)) = four (fun j => four (fun i => f i j)) := by
    unfold four
    ring
  unfold poly support
  simp only [sideSum_four]
  rw [flip (fun m k => sideSum m (fun S => sideSum k (fun R => w m k (hist R (slice A S)))))]
  congr 1
  funext k
  congr 1
  funext m
  exact sum_comm

def residual (d : ℕ) (D : ℤ) (a : Coeff) (w : Weight) (m : ℕ) (s : Fin n → ℕ) :=
  paired d D a m s - poly w m s

def score (d : ℕ) (D : ℤ) (a : Coeff) (w : Weight) (A : Mat n) (k : ℕ) (R : Sub n) :=
  residual d D a w k (slice A.transpose R) + support w A k R

def total (f : ℕ → Sub n → ℤ) := four fun k => sideSum k (f k)

lemma total_add (f g : ℕ → Sub n → ℤ) :
    total (fun k S => f k S + g k S) = total f + total g := by
  simp only [total, sideSum_add, four_add]

lemma total_mono {f g : ℕ → Sub n → ℤ}
    (h : ∀ k, 1 ≤ k → k ≤ 4 → ∀ S, S.card = k → f k S ≤ g k S) :
    total f ≤ total g := four_mono fun k hk hk' => sideSum_mono k (h k hk hk')

lemma score_identity {d : ℕ} (hn : n = 8 ∨ n = 9)
    (A : Mat n) (hr : ∀ i, ∑ j, A i j = d) (hc : ∀ j, ∑ i, A i j = d)
    (D : ℤ) (a : Coeff) (w : Weight) :
    total (score d D a w A) + total (score d D a w A.transpose) =
      2 * (D * (A.permanent : ℤ) - D * (d : ℤ)^n) := by
  have h1 := ryser_four hn A hr D a
  have h2 := ryser_four hn A.transpose hc D a
  rw [Matrix.permanent_transpose] at h2
  have split (M : Mat n) :
      total (score d D a w M) =
        four (fun k => sideSum k (fun R => paired d D a k (slice M.transpose R))) -
        four (fun k => sideSum k (fun R => poly w k (slice M.transpose R))) +
        four (fun k => sideSum k (fun R => poly w k (slice M R))) := by
    rw [support_sum w M]
    unfold total four sideSum
    simp only [score, residual, sum_add_distrib, sum_sub_distrib]
    ring
  rw [split, split, Matrix.transpose_transpose]
  linarith

def charge (θ : Sub n → ℤ) (k : ℕ) (R : Sub n) : ℤ :=
  if k = 2 then ((n : ℤ)-2) * θ R
  else if k = 3 then -(∑ P ∈ R.powersetCard 2, θ P)
  else 0

lemma extension_count (P : Sub n) (hp : P.card = 2) :
    ((powersetCard 3 (univ : Sub n)).filter (fun R => P ⊆ R)).card = n-2 := by
  have e : ((powersetCard 3 (univ : Sub n)).filter (fun R => P ⊆ R)) =
      Pᶜ.image (fun i => insert i P) := by
    ext R
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and, mem_image, mem_compl]
    constructor
    · rintro ⟨hc, h⟩
      have hh : ¬ R ⊆ P := fun hh => by have := card_le_card hh; omega
      obtain ⟨i, hi, hi'⟩ := not_subset.mp hh
      exact ⟨i, hi', eq_of_subset_of_card_le (insert_subset hi h)
        (by rw [card_insert_of_notMem hi']; omega)⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨by rw [card_insert_of_notMem hi, hp], subset_insert _ _⟩
  rw [e, card_image_of_injOn, card_compl, Fintype.card_fin, hp]
  intro i hi j _ hij
  change insert i P = insert j P at hij
  have ha : i ∈ insert j P := by rw [← hij]; exact mem_insert_self i P
  exact (mem_insert.mp ha).resolve_right (mem_compl.mp hi)

lemma charge_total (hn : 2 ≤ n) (θ : Sub n → ℤ) : total (charge θ) = 0 := by
  have h (R : Sub n) :
      ∑ P ∈ R.powersetCard 2, θ P =
        ∑ P ∈ powersetCard 2 univ, if P ⊆ R then θ P else 0 := by
    rw [← sum_filter]
    apply sum_congr _ (fun _ _ => rfl)
    ext
    simp [mem_powersetCard, and_comm]
  have h3 : ∑ R ∈ powersetCard 3 (univ : Sub n), ∑ P ∈ R.powersetCard 2, θ P =
      ((n : ℤ)-2) * sideSum 2 θ := by
    simp_rw [h]
    rw [sum_comm, sideSum, mul_sum]
    refine sum_congr rfl fun P hp => ?_
    rw [← sum_filter, sum_const, extension_count P (mem_powersetCard.mp hp).2, nsmul_eq_mul]
    rw [Nat.cast_sub hn, Nat.cast_ofNat]
  simp [total, four, charge, sideSum, sum_neg_distrib, ← mul_sum, h3]

end MincCert

-- Line budgets, the pressure bound, and sufficient local inequalities.

open Finset
namespace MincCert
variable {n d v : ℕ}

structure Cert where
  scale : ℤ
  cf : Coeff
  w : Weight
  kind : ℕ → ℕ
  mu : Coeff
  col : Coeff

def kinds (c : Cert) (A : Mat n) (i : Fin n) : ℕ := c.kind (hist univ (A i))

def base (c : Cert) (A : Mat n) (k : ℕ) (R : Sub n) : ℤ :=
  c.mu k (hist R (kinds c A)) + ∑ j, c.col k (hist R (A.transpose j))

def linePay (p : Coeff) (x : Fin n → ℕ) : ℤ := total fun k R => p k (hist R x)

def axis (c : Cert) (A : Mat n) : ℤ :=
  linePay c.mu (kinds c A) + ∑ i, linePay c.col (A i)

lemma base_total (c : Cert) (A : Mat n) :
    total (base c A) = linePay c.mu (kinds c A) + ∑ j, linePay c.col (A.transpose j) := by
  unfold base
  rw [total_add]
  congr 1
  simp only [linePay, total, four, sideSum, sum_add_distrib]
  rw [sum_comm, sum_comm (s := powersetCard 2 univ),
    sum_comm (s := powersetCard 3 univ), sum_comm (s := powersetCard 4 univ)]

def LocalBound (c : Cert) (d : ℕ) (A : Mat n) : Prop :=
  ∃ θ : Sub n → ℤ, ∀ k, 1 ≤ k → k ≤ 4 → ∀ R, R.card = k →
    base c A k R + charge θ k R ≤ score d c.scale c.cf c.w A k R

lemma local_sum (c : Cert) (A : Mat n) (hn : 2 ≤ n) (h : LocalBound c d A) :
    total (base c A) ≤ total (score d c.scale c.cf c.w A) := by
  obtain ⟨θ,h⟩ := h
  simpa only [total_add, charge_total hn, add_zero] using
    (total_mono (f := fun k R => base c A k R + charge θ k R)
      (g := score d c.scale c.cf c.w A) h)

lemma global_bound (c : Cert) (hn : n = 8 ∨ n = 9) (hD : 0 < c.scale)
    (A : Mat n) (hr : ∀ i, ∑ j, A i j = d) (hc : ∀ j, ∑ i, A i j = d)
    (ha : LocalBound c d A) (ht : LocalBound c d A.transpose)
    (h : 2 * (c.scale * (v : ℤ) - c.scale * (d : ℤ)^n) < axis c A + axis c A.transpose) :
    v < A.permanent := by
  have he := add_le_add (local_sum _ _ (by omega) ha) (local_sum _ _ (by omega) ht)
  rw [base_total, base_total, Matrix.transpose_transpose, score_identity hn A hr hc] at he
  unfold axis at h
  have hlt : c.scale * (v : ℤ) < c.scale * (A.permanent : ℤ) := by linarith
  exact_mod_cast (lt_of_mul_lt_mul_left hlt hD.le)

def Budget (r b : ℕ) (A : Mat n) : Prop :=
  ∀ S : Sub n, S.card = r → (∑ i ∈ S, ∑ j, (A i j).choose 2) ≤ b

lemma Budget.small {r b : ℕ} {A : Mat n} (h : Budget r b A) (hr : r ≤ n)
    (S : Sub n) (hs : S.card ≤ r) : (∑ i ∈ S, ∑ j, (A i j).choose 2) ≤ b := by
  obtain ⟨T,hT,_,ht⟩ := exists_subsuperset_card_eq (subset_univ S) hs
    (show r ≤ (univ : Sub n).card by simpa)
  exact (sum_le_sum_of_subset_of_nonneg hT (fun _ _ _ => Nat.zero_le _)).trans (h T ht)

lemma Budget.cell {r b : ℕ} {A : Mat n} (h : Budget r b A)
    (hr : r ≤ n) (hp : 1 ≤ r) (hb : b ≤ 5) (i j : Fin n) : A i j ≤ 3 := by
  have h1 := h.small hr {i} (by simpa)
  rw [sum_singleton] at h1
  have hc : (A i j).choose 2 ≤ b :=
    (single_le_sum (f := fun k => (A i k).choose 2) (fun _ _ => Nat.zero_le _) (mem_univ j)).trans h1
  by_contra! h2
  have h3 : 6 ≤ (A i j).choose 2 := Nat.choose_le_choose 2 (show 4 ≤ A i j by omega)
  omega

lemma Budget.all {r b : ℕ} {A : Mat n} (h : Budget r b A)
    (hr : r ≤ n) (hb : b < r) : (∑ i, ∑ j, (A i j).choose 2) ≤ b := by
  let C := fun i => ∑ j, (A i j).choose 2
  let S := univ.filter fun i => C i ≠ 0
  have hs : S.card ≤ r := by
    by_contra! hs
    obtain ⟨T,hT,ht⟩ := exists_subset_card_eq hs.le
    have H : ∑ _i ∈ T, 1 ≤ ∑ i ∈ T, C i :=
      sum_le_sum fun i hi => Nat.one_le_iff_ne_zero.mpr (mem_filter.mp (hT hi)).2
    have hl : r ≤ ∑ i ∈ T, C i := by simpa [ht] using H
    exact (not_lt_of_ge (hl.trans (h T ht))) hb
  have hS : ∑ i ∈ S, C i = ∑ i, C i :=
    sum_subset (subset_univ _) (by intro i hi hj; simpa [S] using hj)
  exact hS ▸ h.small hr S hs

lemma entry_excess (x : ℕ) : x ≤ 1 + x.choose 2 := by
  cases x with
  | zero => omega
  | succ x =>
    rw [Nat.choose, Nat.choose_one_right]
    omega

def pressure (n d m x : ℕ) : ℕ := max (x-m) (d-x-(n-m))

lemma slice_weight (A : Mat n) (S : Sub n) (i : Fin n) :
    slice A S i ≤ S.card + ∑ j ∈ S, (A i j).choose 2 := by
  simpa [slice, sum_add_distrib] using sum_le_sum (s := S) (fun j _ => entry_excess (A i j))

lemma slice_pressure (A : Mat n) (hr : ∀ i, ∑ j, A i j = d)
    (S : Sub n) (i : Fin n) :
    pressure n d S.card (slice A S i) ≤ ∑ j, (A i j).choose 2 := by
  have h (T : Sub n) : slice A T i ≤ T.card + ∑ j, (A i j).choose 2 :=
    (slice_weight A T i).trans (Nat.add_le_add_left
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _) _)
  have h1 := h S
  have h2 := h Sᶜ
  rw [slice_compl A hr, card_compl, Fintype.card_fin] at h2
  dsimp only at h2
  unfold pressure
  omega

lemma slice_total (A : Mat n) (hc : ∀ j, ∑ i, A i j = d) (S : Sub n) :
    (∑ i, slice A S i) = S.card*d := by
  exact (sum_comm (s := univ) (t := S) (f := fun i j => A i j)).trans (by simp [hc])

lemma slice_cost {r b : ℕ} (A : Mat n) (h : Budget r b A.transpose)
    (hr : r ≤ n) (S : Sub n) (hS : S.card ≤ r) :
    (∑ i, (slice A S i - S.card)) ≤ b := by
  refine le_trans (sum_le_sum fun i _ => Nat.sub_le_iff_le_add'.mpr (slice_weight A S i)) ?_
  rw [sum_comm]
  exact h.small hr S hS

end MincCert

-- Binary registers for subset sums. The digit estimates exclude carries.

open Finset
namespace MincCert

def radix : ℕ := 2^44
def digit (x i : ℕ) : ℕ := x / radix^i % radix
def shift (x r : ℕ) := x * radix ^ r
def cell (x e r : ℕ) := if r ≤ e then digit x (e-r) else 0

lemma digit_shift (x r i : ℕ) : digit (shift x r) i = cell x i r := by
  have h : 0 < radix := by decide
  unfold digit shift cell
  split
  next hr =>
    unfold digit
    rw [mul_comm x, ← Nat.pow_sub_mul_pow radix hr, mul_comm (radix^(i-r)),
      Nat.mul_div_mul_left _ _ (Nat.pow_pos h)]
  next hr =>
    have hd : radix^i * radix ∣ x * radix^r :=
      dvd_mul_of_dvd_right (by rw [← pow_succ]; exact Nat.pow_dvd_pow _ (by omega)) _
    rw [← Nat.mod_mul_right_div_self, Nat.mod_eq_zero_of_dvd hd, Nat.zero_div]

lemma lowpart {x i : ℕ} (h : digit x i < 2^34) :
    x % radix^(i+1) ≤ 2^34 * radix^i := by
  have he := Nat.mod_lt x (Nat.pow_pos (n := i) (show 0 < radix by decide))
  have h1 : digit x i + 1 ≤ 2^34 := h
  rw [Nat.mod_pow_succ]
  change _ + radix^i * digit x i ≤ _
  calc
    _ ≤ radix^i + radix^i * digit x i := Nat.add_le_add_right he.le _
    _ = (digit x i + 1) * radix^i := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ h1

lemma digit_sum {α : Type} (s : Finset α) (hs : s.card ≤ 512)
    (f : α → ℕ) (i : ℕ) (h : ∀ a ∈ s, ∀ j ≤ i, digit (f a) j < 2^34) :
    digit (∑ a ∈ s, f a) i = ∑ a ∈ s, digit (f a) i := by
  have hb : 0 < radix := by decide
  have hl : (∑ a ∈ s, f a % radix^i) < radix^i := by
    cases i with
    | zero => simp [Nat.mod_one]
    | succ i =>
      have hu := sum_le_card_nsmul s (fun a => f a % radix^(i+1)) (2^34 * radix^i)
        (fun a ha => lowpart (h a ha i (Nat.le_succ i)))
      rw [smul_eq_mul] at hu
      apply lt_of_le_of_lt hu
      rw [pow_succ radix i, ← mul_assoc, mul_comm (radix^i)]
      exact Nat.mul_lt_mul_of_pos_right
        (lt_of_le_of_lt (Nat.mul_le_mul_right _ hs) (by decide)) (Nat.pow_pos hb)
  have hu : (∑ a ∈ s, digit (f a) i) < radix := by
    have q := sum_le_card_nsmul s (fun a => digit (f a) i) (2^34)
      (fun a ha => (h a ha i le_rfl).le)
    rw [smul_eq_mul] at q
    exact lt_of_le_of_lt (q.trans (Nat.mul_le_mul_right _ hs)) (by decide)
  have eq (g : α → ℕ) (m : ℕ) :
      (∑ a ∈ s, g a) = (∑ a ∈ s, g a % m) + m * ∑ a ∈ s, g a / m := by
    rw [mul_sum, ← sum_add_distrib]
    simp only [Nat.mod_add_div]
  unfold digit at hu ⊢
  rw [eq f (radix^i), Nat.add_mul_div_left _ _ (Nat.pow_pos hb), Nat.div_eq_of_lt hl, zero_add,
    eq (fun a => f a / radix^i) radix, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu]

def engine (e h : ℕ) : List ℕ → ℕ
  | [] => h % radix^(e+1)
  | r :: rs =>
    let x := engine e h rs
    (x + (x <<< (44*r))) &&& ((1 <<< (44*(e+1))) - 1)

lemma pack_step (e r x : ℕ) :
    let y := x % radix^(e+1)
    (y + (y <<< (44*r))) &&& ((1 <<< (44*(e+1))) - 1) =
      (x + shift x r) % radix^(e+1) := by
  dsimp only
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod,
    pow_mul, pow_mul]
  change (x % radix^(e+1) + x % radix^(e+1) * radix^r) % radix^(e+1) =
      (x + x * radix^r) % radix^(e+1)
  rw [Nat.add_mod, Nat.mod_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]

lemma engine_eq {α : Type} [DecidableEq α] (e h : ℕ) (f : α → ℕ) (xs : List α)
    (hx : xs.Nodup) :
    engine e h (xs.map f) =
      (∑ S ∈ xs.toFinset.powerset, shift h (∑ j ∈ S, f j)) % radix^(e+1) := by
  induction xs with
  | nil => simp [engine, shift]
  | cons a xs ih =>
    obtain ⟨ha, ht⟩ := List.nodup_cons.mp hx
    rw [List.map_cons, engine, ih ht, pack_step, List.toFinset_cons,
      sum_powerset_insert (by simpa)]
    congr 2
    unfold shift
    rw [sum_mul]
    refine sum_congr rfl fun S hS => ?_
    rw [sum_insert (fun he => ha (List.mem_toFinset.mp (mem_powerset.mp hS he))),
      pow_add, mul_comm (radix ^ f a), mul_assoc]

lemma engine_digit {α : Type} [DecidableEq α] (e h : ℕ) (f : α → ℕ) (xs : List α)
    (hx : xs.Nodup) (hn : xs.length ≤ 9) (hh : ∀ i ≤ e, digit h i < 2^34) :
    (engine e h (xs.map f) >>> (44*e)) =
      ∑ S ∈ xs.toFinset.powerset, cell h e (∑ j ∈ S, f j) := by
  rw [engine_eq e h f xs hx, Nat.shiftRight_eq_div_pow, pow_mul]
  change _ / radix^e = _
  rw [pow_succ, Nat.mod_mul_right_div_self]
  have hc : xs.toFinset.powerset.card ≤ 512 := by
    rw [card_powerset, List.toFinset_card_of_nodup hx]
    exact Nat.pow_le_pow_right (by decide) hn
  change digit _ e = _
  rw [digit_sum _ hc]
  · simp only [digit_shift]
  · intro S _ j hj
    rw [digit_shift, cell]
    split
    · exact hh _ (by omega)
    · decide

end MincCert

open Finset
namespace MincCert

abbrev Vec := List ℕ
def code (b : ℕ) : Vec → ℕ
  | [] => 0
  | x :: xs => x + b * code b xs
def key (xs : Vec) := (xs.map fun x => 16^x).sum
def spanSize (d k : ℕ) := (d+1)^k
def topIndex (d k : ℕ) := 5*spanSize d k - 1
def stepBy (d k : ℕ) (xs : Vec) := spanSize d k + code (d+1) xs

lemma key_sum {α β : Type} [DecidableEq α] [AddCommMonoid β] (xs : List α)
    (h : xs.Nodup) (f : α → β) : (xs.map f).sum = ∑ i ∈ xs.toFinset, f i := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx,ht⟩ := List.nodup_cons.mp h
    rw [List.map_cons, List.sum_cons, ih ht, List.toFinset_cons, sum_insert (by simpa)]

variable {n : ℕ}

lemma code_sum (A : Mat n) (b : ℕ) (R : List (Fin n)) (S : Sub n) :
    (∑ j ∈ S, code b (R.map (fun i => A i j))) = code b (R.map (slice A S)) := by
  induction R with
  | nil => simp [code]
  | cons i is ih =>
    simp only [List.map_cons, code, sum_add_distrib, ← mul_sum, ih]
    rfl

lemma step_sum (A : Mat n) (d k : ℕ) (R : List (Fin n)) (S : Sub n) :
    (∑ j ∈ S, stepBy d k (R.map (fun i => A i j))) =
      S.card * spanSize d k + code (d+1) (R.map (slice A S)) := by
  simp only [stepBy, sum_add_distrib, sum_const, smul_eq_mul, code_sum]

structure TableOK (d k H : ℕ) (scale : ℤ) (bias : ℕ → ℤ) (w : Weight) : Prop where
  small : ∀ i ≤ topIndex d k, digit H i < 2^34
  zero : cell H (topIndex d k) 0 = 0
  get : ∀ m, 1 ≤ m → m ≤ 4 → ∀ xs : Vec, xs.length = k → (∀ x ∈ xs, x ≤ d) →
    scale * (cell H (topIndex d k) (m*spanSize d k + code (d+1) xs) : ℤ) =
      bias m + w m k (key xs)

def packed (n d k H : ℕ) (scale : ℤ) (bias : ℕ → ℤ) (cols : List Vec) :=
  scale * ((engine (topIndex d k) H (cols.map (stepBy d k)) >>> (44*topIndex d k) : ℕ) : ℤ)
    - four (fun m => (n.choose m : ℤ) * bias m)

lemma sum_four_sides (hn : n = 8 ∨ n = 9) (f : Sub n → ℤ)
    (hz : f ∅ = 0) (hl : ∀ S, 4 < S.card → f S = 0) :
    (∑ S, f S) = four (fun m => sideSum m f) := by
  rw [← powerset_univ, sum_powerset, card_univ, Fintype.card_fin]
  change (∑ j ∈ range (n+1), sideSum j f) = _
  have h : (∑ j ∈ range (n+1), sideSum j f) = ∑ j ∈ range 5, sideSum j f := by
    symm
    apply sum_subset (range_mono (by omega))
    intro m _ hm
    rw [mem_range] at hm
    exact sum_eq_zero fun S hs => hl S (by rw [(mem_powersetCard.mp hs).2]; omega)
  have h0 : sideSum 0 f = 0 := by simp [sideSum, hz]
  rw [h]
  norm_num [sum_range_succ, h0, four]

lemma packed_correct {d k H : ℕ} {scale : ℤ} {bias : ℕ → ℤ} {w : Weight}
    (ht : TableOK d k H scale bias w) (hn : n = 8 ∨ n = 9)
    (A : Mat n) (hr : ∀ i, ∑ j, A i j = d)
    (R J : List (Fin n)) (hR : R.Nodup) (hK : R.length = k)
    (hJ : J.Nodup) (hU : J.toFinset = univ) :
    packed n d k H scale bias (J.map fun j => R.map fun i => A i j) =
      support w A k R.toFinset := by
  let f := fun j => stepBy d k (R.map fun i => A i j)
  let F := fun S : Sub n => scale * (cell H (topIndex d k) (∑ j ∈ S, f j) : ℤ)
  have hlen : J.length ≤ 9 := by
    rw [← List.toFinset_card_of_nodup hJ, hU, card_univ, Fintype.card_fin]
    omega
  have hz : F ∅ = 0 := by simp [F, ht.zero]
  have hl (S : Sub n) (h : 4 < S.card) : F S = 0 := by
    have h1 : 5*spanSize d k ≤ ∑ j ∈ S, f j := by
      unfold f
      rw [step_sum]
      exact le_trans (Nat.mul_le_mul_right _ h) (Nat.le_add_right _ _)
    have h2 : 0 < spanSize d k := Nat.pow_pos (by omega)
    have h3 : ¬ (∑ j ∈ S, f j) ≤ topIndex d k := by unfold topIndex; omega
    simp [F, cell, h3]
  have sm (m : ℕ) (hm : 1 ≤ m) (hm' : m ≤ 4) :
      sideSum m F = (n.choose m : ℤ) * bias m +
        sideSum m (fun S => w m k (hist R.toFinset (slice A S))) := by
    trans sideSum m (fun S => bias m + w m k (hist R.toFinset (slice A S)))
    · apply sideSum_congr
      intro S hS
      have h : ∀ x ∈ R.map (slice A S), x ≤ d := by
        intro x hx
        obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
        exact le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ S)
          fun _ _ _ => Nat.zero_le _) (hr i).le
      unfold F f
      rw [step_sum, hS, ht.get _ hm hm' _ (by simpa) h]
      simp only [key, List.map_map, hist, key_sum R hR, Function.comp_def]
    · rw [sideSum_add]
      simp [sideSum, card_powersetCard]
  unfold packed
  rw [List.map_map]
  change scale * ((engine _ H (J.map f) >>> _ : ℕ) : ℤ) - _ = _
  rw [engine_digit _ _ _ J hJ hlen ht.small, hU, powerset_univ, Nat.cast_sum, mul_sum]
  change (∑ S, F S) - _ = _
  rw [sum_four_sides hn F hz hl]
  simp only [support, four]
  rw [sm 1 (by decide) (by decide), sm 2 (by decide) (by decide),
    sm 3 (by decide) (by decide), sm 4 (by decide) (by decide)]
  ring

end MincCert

open Finset
namespace MincCert

lemma subsets_insert {α : Type} [DecidableEq α] {s : Finset α} {x : α}
    (hx : x ∉ s) (k : ℕ) (f : Finset α → ℤ) :
    (∑ I ∈ powersetCard (k+1) (insert x s), f I) =
      (∑ I ∈ powersetCard (k+1) s, f I) + ∑ I ∈ powersetCard k s, f (insert x I) := by
  rw [powersetCard_succ_insert hx, sum_union, sum_image]
  · intro I hI J hJ he
    have hI' : x ∉ I := fun h => hx ((mem_powersetCard.mp hI).1 h)
    have hJ' : x ∉ J := fun h => hx ((mem_powersetCard.mp hJ).1 h)
    simpa [hI', hJ'] using congrArg (fun a => a.erase x) he
  · rw [disjoint_left]
    intro I hI h
    obtain ⟨J,_,rfl⟩ := mem_image.mp h
    exact hx ((mem_powersetCard.mp hI).1 (mem_insert_self x J))

def tally (w : ℕ → ℤ) : Vec → ℕ → ℕ → ℤ
  | _, 0, z => w z
  | [], _+1, _ => 0
  | x :: xs, k+1, z => tally w xs (k+1) z + tally w xs k (16^x + z)

def elemL : List ℤ → ℕ → ℤ
  | _, 0 => 1
  | [], _+1 => 0
  | x :: xs, k+1 => elemL xs (k+1) + x * elemL xs k

variable {n : ℕ}

lemma tally_eq (w : ℕ → ℤ) (v : Fin n → ℕ) (l : List (Fin n)) (hl : l.Nodup) (k z : ℕ) :
    tally w (l.map v) k z = ∑ I ∈ powersetCard k l.toFinset, w (hist I v + z) := by
  induction l generalizing k z with
  | nil =>
    cases k with
    | zero => simp [tally, hist]
    | succ k => simp [tally, powersetCard_eq_empty.mpr (show (∅ : Sub n).card < k+1 by simp)]
  | cons x xs ih =>
    obtain ⟨hx,ht⟩ := List.nodup_cons.mp hl
    cases k with
    | zero => simp [tally, hist]
    | succ k =>
      rw [List.map_cons, tally, List.toFinset_cons, subsets_insert (by simpa),
        ih ht, ih ht]
      congr 1
      refine sum_congr rfl fun I hI => ?_
      have h : x ∉ I := fun h => hx (List.mem_toFinset.mp ((mem_powersetCard.mp hI).1 h))
      rw [hist, hist, sum_insert h]
      congr 1
      omega

lemma elemL_eq (v : Fin n → ℤ) (l : List (Fin n)) (hl : l.Nodup) (k : ℕ) :
    elemL (l.map v) k = ∑ I ∈ powersetCard k l.toFinset, ∏ i ∈ I, v i := by
  induction l generalizing k with
  | nil =>
    cases k with
    | zero => simp [elemL]
    | succ k => simp [elemL, powersetCard_eq_empty.mpr (show (∅ : Sub n).card < k+1 by simp)]
  | cons x xs ih =>
    obtain ⟨hx,ht⟩ := List.nodup_cons.mp hl
    cases k with
    | zero => simp [elemL]
    | succ k =>
      rw [List.map_cons, elemL, List.toFinset_cons, subsets_insert (by simpa),
        ih ht, ih ht, mul_sum]
      congr 1
      refine sum_congr rfl fun I hI => ?_
      exact (prod_insert (fun h => hx
        (List.mem_toFinset.mp ((mem_powersetCard.mp hI).1 h)))).symm

structure Listing (l : List (Fin n)) : Prop where
  nodup : l.Nodup
  full : l.toFinset = univ

lemma Listing.length {l : List (Fin n)} (hl : Listing l) : l.length = n := by
  rw [← List.toFinset_card_of_nodup hl.nodup, hl.full, card_univ, Fintype.card_fin]

lemma Listing.sum {l : List (Fin n)} (hl : Listing l) {β : Type} [AddCommMonoid β]
    (v : Fin n → β) : (l.map v).sum = ∑ i, v i := by
  rw [key_sum l hl.nodup, hl.full]

lemma Listing.prod {l : List (Fin n)} (hl : Listing l) (v : Fin n → ℤ) :
    (l.map v).prod = ∏ i, v i := by
  rw [← hl.full]
  have h := hl.nodup
  clear hl
  induction l with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx,ht⟩ := List.nodup_cons.mp h
    rw [List.map_cons, List.prod_cons, ih ht, List.toFinset_cons, prod_insert (by simpa)]

def pay (p : Coeff) (xs : Vec) : ℤ := four fun k => tally (p k) xs k 0

lemma pay_eq {l : List (Fin n)} (hl : Listing l) (p : Coeff) (s : Fin n → ℕ) :
    pay p (l.map s) = linePay p s := by
  unfold pay linePay total sideSum
  simp only [tally_eq _ _ _ hl.nodup, hl.full, add_zero]

def rangeZ (n : ℕ) (f : ℕ → ℤ) : ℤ := ((List.range n).map f).sum

lemma rangeZ_eq (n : ℕ) (f : ℕ → ℤ) : rangeZ n f = ∑ i ∈ range n, f i := by
  rw [rangeZ, key_sum _ List.nodup_range, List.toFinset_range]

def corrL (n d : ℕ) (a : Coeff) (m : ℕ) (xs : Vec) :=
  let y := xs.map (fun t : ℕ => (n : ℤ) * t - (d : ℤ)*m)
  rangeZ n fun k => if 2 ≤ k then
    elemL y k * rangeZ (n-k) (fun j => a k j * (2*(m : ℤ)-n)^j)
  else 0

def termL (n d : ℕ) (c : Cert) (m : ℕ) (xs : Vec) :=
  parity n m * (c.scale * (xs.map (fun i : ℕ => (i : ℤ))).prod - corrL n d c.cf m xs)

def resL (n d : ℕ) (c : Cert) (m : ℕ) (xs : Vec) : ℤ :=
  termL n d c m xs +
    (if 2*m < n then termL n d c (n-m) (xs.map (fun x => d-x)) else 0)
    - pay (c.w m) xs

lemma corrL_eq {l : List (Fin n)} (hl : Listing l) (d : ℕ) (a : Coeff) (m : ℕ)
    (s : Fin n → ℕ) : corrL n d a m (l.map s) = correction d a m s := by
  unfold corrL correction
  simp only [rangeZ_eq, List.map_map, Function.comp_def]
  refine sum_congr rfl fun k _ => ?_
  split
  next =>
    rw [mul_sum, elemL_eq _ _ hl.nodup, hl.full]
    refine sum_congr rfl fun j _ => ?_
    exact mul_left_comm _ _ _
  next => rfl

lemma termL_eq {l : List (Fin n)} (hl : Listing l) (d : ℕ) (c : Cert) (m : ℕ)
    (s : Fin n → ℕ) : termL n d c m (l.map s) = term d c.scale c.cf m s := by
  rw [termL, term, corrL_eq hl, List.map_map, hl.prod]
  rfl

lemma resL_eq {l : List (Fin n)} (hl : Listing l) (d : ℕ) (c : Cert) (m : ℕ)
    (s : Fin n → ℕ) : resL n d c m (l.map s) = residual d c.scale c.cf c.w m s := by
  rw [resL, residual, paired, termL_eq hl, pay_eq hl, List.map_map, termL_eq hl]
  rfl

end MincCert

-- Kernel checks of register entries for the six cases.

open Finset
namespace MincCert

def words (d : ℕ) : ℕ → List Vec
  | 0 => [[]]
  | k+1 => (List.range (d+1)).flatMap fun x => (words d k).map (x :: ·)

lemma mem_words {d k : ℕ} {xs : Vec} (hl : xs.length = k) (hb : ∀ x ∈ xs, x ≤ d) :
    xs ∈ words d k := by
  subst k
  induction xs with
  | nil => simp [words]
  | cons x xs ih =>
    rw [List.length_cons, words]
    exact List.mem_flatMap.mpr ⟨x, List.mem_range.mpr (Nat.lt_succ_of_le (hb x (by simp))),
      List.mem_map.mpr ⟨xs, ih (fun y hy => hb y (by simp [hy])), rfl⟩⟩

def allUp (p : ℕ → Bool) : ℕ → Bool
  | 0 => p 0
  | n+1 => p (n+1) && allUp p n

lemma of_allUp {p : ℕ → Bool} {n : ℕ} (h : allUp p n = true) (i : ℕ) (hi : i ≤ n) :
    p i = true := by
  induction n with
  | zero =>
    obtain rfl : i = 0 := by omega
    exact h
  | succ n ih =>
    rw [allUp, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · exact h.1
    · exact ih h.2 (by omega)

def bits (b x i : ℕ) := (x >>> (b*i)) &&& ((1 <<< b)-1)
lemma bits_eq (x i : ℕ) : bits 44 x i = digit x i := by
  rw [bits, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, one_mul,
    Nat.and_two_pow_sub_one_eq_mod, pow_mul]
  rfl

def fits (e H : ℕ) : Bool :=
  allUp (fun i => decide (bits 44 H i < 2^34)) e

def tabTest (d k H : ℕ) (scale : ℤ) (bias : ℕ → ℤ) (w : Weight) : Bool :=
  let e := topIndex d k
  fits e H && bits 44 H e == 0 &&
    [1,2,3,4].all fun m => (words d k).all fun xs =>
      let r := m*spanSize d k + code (d+1) xs
      decide (r ≤ e) &&
        (scale * (bits 44 H (e-r) : ℤ) == bias m + w m k (key xs))

lemma tab_sound {d k H : ℕ} {scale : ℤ} {bias : ℕ → ℤ} {w : Weight}
    (h : tabTest d k H scale bias w = true) : TableOK d k H scale bias w := by
  simp only [tabTest, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at h
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    have t := of_allUp h.1.1 i hi
    simpa only [bits_eq, decide_eq_true_eq] using t
  · simpa [bits_eq, cell] using h.1.2
  · intro m hm hm' xs hx hb
    have e := h.2 m (by simp; omega) xs (mem_words hx hb)
    rw [cell, if_pos e.1, ← bits_eq]
    exact e.2

end MincCert

namespace MincCert.T0
def h1 : ℕ := 0x2001e8480002001e8480002001e8480002001e8480002001e8480001ffe17b80001ffe17b80001fff1fad2001ffe7c93a001fff508210020017cf5b002001e19fc002001e847d002001e847d001ffe17b7c00200006381001fff2b9e7001fff2ce0f001fffc271e001ffe51518001ffe17b7c
def w21 : ℕ := 0x2001e848000000000000000000000000000000000008007a1200000000008007a1200000000007ff85ee00000000008007a1201ffe17b80000000000000000008007a120000000000
def w31 : ℕ := 0x1ffe7c93a00000000000000000000000000000000008005f3d6c000000007ffd42084000000008007a11f4000000008007867f2001e847d000000000000000007ffc7eb4800000000
def w41 : ℕ := 0x20000638100000000000000000000000000000000007ffcb383c000000007ffcae79c000000007ff85edf0000000007fff09c79ffe51518000000000000000007ff85edf000000000
def h2 : ℕ := (0x1af772002001e8480002001e8480001fffafeac002000632b000200147730002001af772002001daf7e002001e8480001ffe17b80002001a17f600200182568002001e8480002001e8480002001e8480002001e8480001ffe17b80001ffe17b80002001e8480002001e8480002001e8480001ffe17b80001ffe17b80002001e8480001ffe17b8000200016648001fff3b294002001e8480001ffef182e002000f898a001ffe17b8000200016648002001a3348001fff605d800200099192001ffe9e76c00200018aac001ffe17b80001fff3b294001fff605d8001ffe94fae002000284fa00200041838002001e84800020017aad6002001e848000200099192002000284fa002000420a60020003c6ec001fffd765c001fff18318001ffef182e001ffe9e76c002000418380020003c6ec0020016d2c4002000a4b24002001e8480002000f898a00200018aac002001e8480001fffd765c002000a4b24001ffe8aeb8002001e8480001ffe17b80001ffe17b800020017aad6001fff18318002001e8480002001e8480001ffe17b80 + ((0x17b80002001e8480001ffe17b80002001e8480001ffe17b80001ffe17b80001ffe17b80002001e8480001ffe3a466002001e8480001ffe17b80001ffe17b80001ffe17b80002001e8480001ffe3a466002001e8480001ffe398bc0020015f872001ffe17b80001ffe17b80001ffe17b80002001e8480001ffe398bc002001e8480001ffe17b80001ffe17b80001ffe17b80002001e8480001ffe17b800020015f872001ffe17b80002001e8480001ffe17b80001ffe17b80001ffe17b80001ffe17b80001ffe17b80001ffe17b80001ffe17b80001ffe17b80001ffe17b80001ffe17b80001ffe17b80001ffe17b80001ffe17b80001ffe17b80001ffe17b80001ffe17b8000200027a2a001fff101e0001ffe17b80001ffe323da001fffafeac002001a17f6001ffe17b80001fff101e0001ffee16fa001ffec9134001fff38d60002000632b000200182568002001e8480001ffe17b80001ffec9134001fff855720020004d85000200147730002001e8480002001e8480001ffe323da001fff38d600020004d85000200111a3c002 + (0x2001e8480001ffe <<< 3200)) <<< 3200))
def w22 : ℕ := 0x1ffe17b807ff85ee0000000000000000001ffe17b80000000000000000007ff85ee00000000007ff85ee0000000000000000000000000007ff85ee0000000000000000002001e84807ff85ee00000000007ff8e9198000000000000000000000000000000000000000000000000001ffe17b807ff8e62f000000000000000000000000007ff85ee0000000000000000002001e84808007a12000000000000000000000000000000000002001e848000000000000000000000000001ffe17b8000000000000000000000000002001e848000000000000000000000000001ffe17b8080057e1c8000000007ff85ee02001e848000000000000000000000000001ffe17b80000000000000000007ff85ee01ffe17b807ff85ee00000000007ff85ee0000000000000000002001e84808007a120000000000
def w32 : ℕ := 0x2001e848080018cac000000000000000001ffe17b80000000000000000007ff85ee00000000008006bddc800000000000000000000000008007a120000000000000000001fffafeac8007a1200000000007ffb244d0000000000000000000000000000000000000000000000000001ffe17b8080013614000000000000000000000000008007a120000000000000000001ffe17b8080076bdf80000000000000000000000000000000001ffee16fa00000000000000000000000002001e848000000000000000000000000001fff38d60000000000000000000000000020018256880051dcc0000000007ffc4078200111a3c00000000000000000000000002001e8480000000000000000007ff8c8f6a001e84808007a120000000000800685fd80000000000000000200027a2a7ffe155c800000000
def w42 : ℕ := 0x1fff183187ffa79db000000000000000002001e8480000000000000000007ff85ee00000000008000f1bb00000000000000000000000000800292c9000000000000000001ffef182e7ff85ee00000000007ffd81760000000000000000000000000000000000000000000000000002001e84808000a13e800000000000000000000000008007a120000000000000000001fff3b2948005b4b100000000000000000000000000000000002001a3348000000000000000000000000020017aad600000000000000000000000002000991920000000000000000000000000200018aac8001060e000000000800059922000420a600000000000000000000000001fffd765c000000000000000008007a1201ffe8aeb87ff85ee00000000008003e262800000000000000001ffe17b807ffa53eb800000000
def wt (m k z : ℕ) : ℤ :=
  match m, k with
  | 2, 1 => 2097152 * ((bits 34 w21 (z % 19) : ℤ) - 8589934592)
  | 3, 1 => 2097152 * ((bits 34 w31 (z % 19) : ℤ) - 8589934592)
  | 4, 1 => 2097152 * ((bits 34 w41 (z % 19) : ℤ) - 8589934592)
  | 2, 2 => 2097152 * ((bits 34 w22 (z % 73) : ℤ) - 8589934592)
  | 3, 2 => 2097152 * ((bits 34 w32 (z % 73) : ℤ) - 8589934592)
  | 4, 2 => 2097152 * ((bits 34 w42 (z % 73) : ℤ) - 8589934592)
  | _, _ => 0
def bias (k m : ℕ) : ℤ := if k ≤ m ∧ 2 ≤ m then 18014398509481984 else 0
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 6000 in
private def check1Result : PLift (TableOK 6 1 h1 2097152 (bias 1) wt) := ⟨tab_sound (by decide +kernel)⟩
theorem check1 : TableOK 6 1 h1 2097152 (bias 1) wt := check1Result.down
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 6000 in
private def check2Result : PLift (TableOK 6 2 h2 2097152 (bias 2) wt) := ⟨tab_sound (by decide +kernel)⟩
theorem check2 : TableOK 6 2 h2 2097152 (bias 2) wt := check2Result.down
end MincCert.T0

namespace MincCert.T1
def h1 : ℕ := 0x201312d000020103dfd400201312d0000200000000001feced30000201312d00001feced300001feced300001fffffff3002001c2a3d002005747aa00200ae9049001fff853140020047cbb100201312cf3001feced2f3001feced2f8001fffffff800200487a14001ffbe678f001ffb6f0ce001fffffff8001ff9984c800201312cf8
def w21 : ℕ := 0x7fb3b4c020103dfd4000000000000000000000000000000000080000000000000000804c4b400000000007fb3b4c00000000007fb3b4c0201312d0000000000000000000804c4b40000000000
def w31 : ℕ := 0x7fb3b4bce001c2a3d0000000000000000000000000000000000802ba4124000000008015d1ea800000000804c4b3cc000000007ffe14c520047cbb1000000000000000007ffffffcc00000000
def w41 : ℕ := 0x804c4b3e1fffffff800000000000000000000000000000000007fef99e3c0000000080121e850000000007fe661320000000007fedbc339fffffff8000000000000000007fb3b4be000000000
def h2 : ℕ := (0xfeced300001feced300001feced300001feced300001feced300001feced300001feced300001feced300001feced300001feced30000200f1ff780020049ea88001ff3e2854001ff7ea7e60020096d56000200b11430001feced30000200f1ff7800201312d00002001b4ec2001ff36c0c0001ff6b17d00020036831600200494908001feced3000020049ea88002001b4ec2001ff902b24001ff6a9a06001ffe8aa760020099da4400200d2cdc00020007886c001ff3e2854001ff36c0c0001ff6a9a06001fff657e2002008d168a00200ee2bbc00201312d0000201312d00001ff7ea7e6001ff6b17d0001ffe8aa76002008d168a002009f0eac002002c49a6002002dd77c0020104626a0020096d560002003683160020099da4400200ee2bbc002002c49a6001feced300001feced30000201312d0000200b114300020049490800200d2cdc000201312d00002002dd77c001feced300002002bdc96001feced300001feced300001feced3000020007886c00201312d000020104626a00201312d00001feced30000201312d00 + ((0xed300001feced300001feced300001feced300001feced300001feced300001feced300001feced300001feced300001feced300001feced300001feced300001feced300001feced300001feced300001feced300001feced300001feced300001feced300001fede6002001feced300001fed3b9a8001ff188186001ffdf941600201312d00001feced300001fede6002001ff072794001ff29e6b4001ff5ec3fc001ffc932340020065f5aa00201312d00001feced300001feced300001ff29e6b4001ff7d626e001ffd0dfd8002004ab16000200accbfc00200f21306001feced300001fed3b9a8001ff5ec3fc001ffd0dfd8002002bf3ac00200a40a4400200cb309800200a5c528001feced300001ff188186001ffc93234002004ab16000200a40a440020121d34200201312d0000200ea4664001feced300001ffdf94160020065f5aa00200accbfc00200cb309800201312d0000201312d00001feced300001feced30000201312d0000201312d0000200f2130600200a5c52800200ea4664001feced30000201312d00001 + (0x201312d00001feced30000201312d00001fee58c0200200c5bb0600200824612001feced300001feced300001feced30000200d692a8001feced30000201312d0000200ae6f36001ff5b1b4c001feced300001feced30000201312d00001feced30000201312d0000201312d00002006a0178001feced300001feced300001feced300001fee58c0200201312d0000201312d0000201312d0000201312d00001feced300001feced300001feced30000200c5bb0600200ae6f36002006a017800201312d00001feced300001feced300001feced300001feced30000200824612001ff5b1b4c001feced300001feced300001feced30000201312d00001fec <<< 3200)) <<< 3200))
def w22 : ℕ := 0x1feced300802b9bcd800000000000000001feced300000000001feced3007fb3b4c0000000000804c4b40000000000000000000000000007fb3b4c00000000007fb3b4c0200c5bb067fb3b4c00000000007fb3b4c00000000000000000000000000000000000000000000000000001feced300804c4b40000000000000000000000000007fb3b4c00000000007fb3b4c0201312d007fb3b4c00000000000000000000000000000000000200d692a800000000000000000000000001feced3000000000000000000000000000201312d0000000000000000000000000001ff5b1b4c801a805e1feced3007fb3b4c0201312d0000000000000000000000000001feced300000000001feced3007fb96300a01312d007fb3b4c01feced300802091849feced3007fb3b4c0201312d00804c4b40000000000
def w32 : ℕ := 0x200a5c5287ff24c8d000000000000000001feced300000000001feced300804c4b400000000008029029100000000000000000000000000804c4b400000000007fb3b4c01ff188186804c4b400000000007fca79ad000000000000000000000000000000000000000000000000000200ea46647ff437f600000000000000000000000000802b32ff0000000007fb3b4c01feced300804874d080000000000000000000000000000000001ff0727940000000000000000000000000200f2130600000000000000000000000001ff5ec3fc000000000000000000000000020065f5aa8012ac581feced3007fb79800a002bf3ac0000000000000000000000000200cb3098000000001feced3007fb4ee6a201312d00804c4b401feced3007ff7e5059feced3007fb3b4c01feced3007fdf589b800000000
def w42 : ℕ := 0x201312d007fdac5f4000000000000000001feced300000000001feced300802c450c000000000802345a280000000000000000000000000800b12698000000008041189a9ff7ea7e6800af7258000000008006d3b08000000000000000000000000000000000000000000000000002002dd77c7fdaa68180000000000000000000000000802676910000000008001e21b20049ea888027c3ab0000000000000000000000000000000000201312d000000000000000000000000000200d2cdc000000000000000000000000001ff36c0c000000000000000000000000002003683167ffa2a9d9feced300803c7fde1fff657e20000000000000000000000000200ee2bbc00000000201312d007fcf8a151feced30080125242201312d008025b558201312d007fb3b4c01feced3007fe40ac9000000000
def wt (m k z : ℕ) : ℤ :=
  match m, k with
  | 2, 1 => 43046721 * ((bits 34 w21 (z % 19) : ℤ) - 8589934592)
  | 3, 1 => 43046721 * ((bits 34 w31 (z % 19) : ℤ) - 8589934592)
  | 4, 1 => 43046721 * ((bits 34 w41 (z % 19) : ℤ) - 8589934592)
  | 2, 2 => 43046721 * ((bits 34 w22 (z % 73) : ℤ) - 8589934592)
  | 3, 2 => 43046721 * ((bits 34 w32 (z % 73) : ℤ) - 8589934592)
  | 4, 2 => 43046721 * ((bits 34 w42 (z % 73) : ℤ) - 8589934592)
  | _, _ => 0
def bias (k m : ℕ) : ℤ := if k ≤ m ∧ 2 ≤ m then 369768517790072832 else 0
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 6000 in
private def check1Result : PLift (TableOK 7 1 h1 43046721 (bias 1) wt) := ⟨tab_sound (by decide +kernel)⟩
theorem check1 : TableOK 7 1 h1 43046721 (bias 1) wt := check1Result.down
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 6000 in
private def check2Result : PLift (TableOK 7 2 h2 43046721 (bias 2) wt) := ⟨tab_sound (by decide +kernel)⟩
theorem check2 : TableOK 7 2 h2 43046721 (bias 2) wt := check2Result.down
end MincCert.T1

namespace MincCert.T2
def h1 : ℕ := 0x2003d0900002003d0900002003d0900002003d0900001ffc2f700001ffc2f70000200049c98002000b132c00200145b8a001ffdeddae00200166a24002005b8d80001ffa47274001ffd9ebe4002000e1b9b001ffbaf7e7001ffb5a8ee001ffe17b74
def w21 : ℕ := 0x2003d09000000000000000000000000000000000000800f4240000000000800f4240000000000000000000000000007ff0bdc01ffc2f70000000000000000000800f4240000000000
def w31 : ℕ := 0x2000b132c00000000000000000000000000000000007ff7b76b800000000800516e28000000000000000000000000080059a892005b8d800000000000000000080012726000000000
def w41 : ℕ := 0x1ffd9ebe400000000000000000000000000000000007feebdf9c00000000800386e6c00000000000000000000000007fed6a3b9ffe17b74000000000000000007fe91c9d000000000
def h2 : ℕ := (0xffc2f700001ffdea290001ffb5a2fb002001be789002004ec85400200b2a71100200d9d664001ffb5a2fb00200056a08002003aa684002004a91f200200960f8200200a50499002001be789002003aa684002003d1c3c002004a331800200962f6300200c6aefd002004ec854002004a91f2002004a3318002006a5f1400200b15ae000200f4240000200b2a71100200960f8200200962f6300200b15ae0002009ed3c400200f4240000200d9d66400200a5049900200c6aefd00200f4240000200f4240000200f42400001ff0bdc00001ffbf979f001ffc2f700001ffc2f700001ffc2f700001ff96fce7001ffbf979f002004cb4a0001ffe22b5500200322418001ffce85bd001ffae5269001ffc2f700001ffe22b5500200179cea001ffdb20af001ff77923e001ffcf1257001ffc2f70000200322418001ffdb20af001ff92fcb2001ffc35446001ffc8bc1d001ffc2f700001ffce85bd001ff77923e001ffc35446001ff7322dc001ffce4a9e001ff96fce7001ffae5269001ffcf1257001ffc8bc1d001ffce4a9e001ff85ee00 + (0x2003d0900001ffc2f700001fff90974001ffc2f700001ffc2f700001ffc2f700001ffc2f700002003d090000200265c8c0020015dfc0001ffc2f700001ffc2f700001fff9097400200265c8c002003d0900001ffe5bcf2002003d0900001ffc2f700001ffc2f7000020015dfc0001ffe5bcf2002003d0900001ffc2f700001ffc2f700001ffc2f700001ffc2f700002003d0900001ffc2f700001ffc2f700001ffc2f700001ffc2f700001ffc2f700001ffc2f700001ffc2f700001ffc2f700001 <<< 3200))
def w22 : ℕ := 0x1ffc2f700000000001ffc2f700800577f0000000000000000000000000007ff0bdc01ffe5bcf27ff0bdc0000000000000000001ffc2f700000000002003d0900000000002003d0900000000001ffc2f70000000000000000000800997231ffc2f700000000001ffc2f700000000002003d090000000000000000000000000000000000007ff0bdc000000000000000000000000000000000001fff9097400000000000000000800f4240000000000000000000000000007ff0bdc00000000007ff0bdc02003d09007ff0bdc0000000000
def w32 : ℕ := 0x200f42400000000002009ed3c48012a47c80000000000000000000000000802941266004a3318802583e080000000000000000200c6aefd00000000200962f6300000000200056a08000000002004ec85400000000000000000800ea9a1200d9d66400000000200b2a711000000002003d1c3c00000000000000000000000000000000007fed68bec0000000000000000000000000000000002001be78900000000000000000801a97c500000000000000000000000000803d0900000000000802c56b81ffdea290803d0900000000000
def w42 : ℕ := 0x1ffce4a9e000000001ff7322dc800c8906000000000000000000000000007feb949a5ffdb20af7ff3a16f400000000000000001ffcf1257000000001ff77923e000000002004cb4a0000000001ffc2f700000000000000000007ff88ad55ff96fce7000000001ffc2f70000000000200179cea00000000000000000000000000000000007fefe5e7c0000000000000000000000000000000001ffc2f700000000000000000007fe4bf2c800000000000000000000000007ff22f074000000007ff0d5119ff0bdc007fe17b80000000000
def h3 : ℕ := (0xb71b00001ff48e500002006e981a00200a91c16002002a506400200b71b0000200b71b00002006e981a00200b71b0000200b71b00001ff8f69d4001ff60027a001ff62790400200a91c1600200b71b00002001ac3c4002006ae078001ff4e72b8001ff48e500002002a5064001ff8f69d4002006ae078001ffd1aad2002002536aa0020017b93800200b71b00001ff60027a001ff4e72b8002002536aa001ffb02bdc001ffd101b200200b71b00001ff627904001ff48e5000020017b938001ffd101b20020045a58a001ff48e500001ff7017a00020006b5920020083b5d800200b71b00002005f26ce001ff7017a0001ffae89c8002004b5790001ff949486001ff6279040020024bdba0020006b592002004b5790001ff9aaa3a00200b71b00001ff48e5000020065d4800020083b5d8001ff94948600200b71b00001ff546f3a0020017b93800200b71b0000200b71b00001ff627904001ff48e5000020017b938001ffd101b20020045a58a002005f26ce0020024bdba0020065d48000200b71b000020045a58a001ff48e500 + ((0x279040020024bdba001ff48e500001fff531e200200b71b00001ff60a90000200a91c160020006b592001fff531e2001fff3ebde002004a7ccc001ffbef36c00200b71b00002004b579000200b71b00002004a7ccc0020054a5ea001ffac1f4a002001ac3c4001ff9aaa3a001ff60a900001ffbef36c001ffac1f4a00200843414002006ae07800200b71b0000200a91c1600200b71b00002001ac3c4002006ae078001ff4e72b8001ff48e5000020006b592002004b5790001ff9aaa3a00200b71b00001ff48e5000020065d480001ff48e5000020090a9f8001ff60a90000200b71b00002002a50640020083b5d80020090a9f800200b71b00001ffbef36c00200273f30001ff8f69d4001ff949486001ff60a900001ffbef36c001ffac1f4a00200843414002006ae07800200b71b0000200b71b0000200273f3000200843414001ffd005b2001ffd1aad2001ff546f3a002002a5064001ff8f69d4002006ae078001ffd1aad2002002536aa0020017b9380020083b5d8001ff94948600200b71b00001ff546f3a0020017b938002 + ((0x200b71b0000200b71b00001ff48e500001ff9a083a001ff48e500001ff48e500001ff48e500001ff48e500001ff9a083a002005f3904001fff531e20020090a9f8002006e981a001ff7017a0001ff48e500001fff531e200200b71b00001ff60a90000200a91c160020006b592001ff48e5000020090a9f8001ff60a90000200b71b00002002a50640020083b5d8001ff48e500002006e981a00200a91c16002002a506400200b71b0000200b71b00001ff48e500001ff7017a00020006b5920020083b5d800200b71b00002005f26ce001ff9a083a002005f3904001fff531e20020090a9f8002006e981a001ff7017a0002005f39040020089bda0001fff3ebde00200b71b0000200b71b00001ffae89c8001fff531e2001fff3ebde002004a7ccc001ffbef36c00200b71b00002004b57900020090a9f800200b71b00001ffbef36c00200273f30001ff8f69d4001ff949486002006e981a00200b71b0000200b71b00001ff8f69d4001ff60027a001ff627904001ff7017a0001ffae89c8002004b5790001ff949486001ff6 + ((0x200b71b0000200b71b0000200b71b00002009b55fc00200b71b000020051a260002003b6a0600200b548fe00200b71b0000200b71b00002005dc6300020038337000200adb9d400200b71b0000200b71b000020051a26000200383370002009cbc04002009d285e002008dcfde00200ac4208002003b6a0600200adb9d4002009d285e0020085181a002008bcb9600200b71b0000200b548fe00200b71b00002008dcfde002008bcb9600200a1343000200b71b0000200b71b0000200b71b0000200ac420800200b71b0000200b71b0000200b71b0000200b71b00002003f0dfe002000e2e1e002009d70e200200b71b0000200b71b00002003f0dfe0020018dc32002008dfd4a00200b71b0000200b71b0000200b71b00002000e2e1e002008dfd4a002009b64de00200a67b2600200ac420800200b71b00002009d70e200200b71b0000200a67b2600200b71b0000200b71b0000200b71b0000200b71b0000200b71b0000200ac420800200b71b0000200b71b0000200b71b0000200b71b0000200b71b0000200b71b0000200b71b + ((0x8dfd4a00200b71b0000200b71b0000200b71b00002006fafe6002005fd97e0020042312c00200a9ef480020051a260002000e2e1e002005fd97e0020040982a00200aec6de002007536ea00200383370002008dfd4a0020042312c00200aec6de002007a253c00200575d30002009cbc04002009b64de00200a9ef48002007536ea00200575d3000200b71b00002009d285e00200a67b260020051a26000200383370002009cbc04002009d285e002008dcfde00200ac4208002000e2e1e002008dfd4a002009b64de00200a67b2600200ac420800200b71b0000200b064660020064d13c00200a9ef4800200673e42002003b6a06002009d70e20020064d13c00200b71b00002007536ea00200581ae400200adb9d400200b71b0000200a9ef48002007536ea00200575d3000200b71b00002009d285e00200a67b2600200673e4200200581ae400200b71b0000200a768140020085181a00200b71b00002003b6a0600200adb9d4002009d285e0020085181a002008bcb9600200b71b00002009d70e200200b71b0000200a67b260 + (0x2001bab90001ffa5188e002006fafe600200b06466002009b55fc00200b71b00001ffa5188e00200403f68002005fd97e0020064d13c00200b71b00002003f0dfe002006fafe6002005fd97e0020042312c00200a9ef480020051a260002000e2e1e00200b064660020064d13c00200a9ef4800200673e42002003b6a06002009d70e2002009b55fc00200b71b000020051a260002003b6a0600200b548fe00200b71b0000200b71b00002003f0dfe002000e2e1e002009d70e200200b71b0000200b71b00001ffa5188e00200403f68002005fd97e0020064d13c00200b71b00002003f0dfe00200403f68002004273080020040982a00200b71b00002005dc6300020018dc32002005fd97e0020040982a00200aec6de002007536ea00200383370002008dfd4a0020064d13c00200b71b00002007536ea00200581ae400200adb9d400200b71b0000200b71b00002005dc6300020038337000200adb9d400200b71b0000200b71b00002003f0dfe0020018dc320020 <<< 3200)) <<< 3200)) <<< 3200)) <<< 3200)) <<< 3200))
def w33 : ℕ := (0x802dc6c000000000000000000000000000000000002008dcfde8019cf90a008dfd4a0000000000000000000000000000000000000000002005fd97e00000000000000000802dc6c0000000000802dc6c00000000000000000000000000080038b87800000000000000002008bcb9600000000200b71b00801bebf9800000000000000000000000000000000020064d13c00000000000000000802dc6c0000000000000000000000000000000000000000000080275c388000000000000000020042730800000000000000000802c1919800000000000000002009cbc04802dc6c00000000008006370c800000000000000000000000000000000000000000080100fda200b71b0000000000200b71b000000000000000000000000000200b548fe000000002003f0dfe000000002009d285e802dc6c0000000000000000001ffa5188e00000000000000000802dc6c00000000000000000000000000000000000000000000802dc6c000000000000000000000000000000000000000000008006eae420085181a00000000000000000 + ((0x7000000000000000000000000000000000000000000000000000000000000000000000802b1082000000000000000000000000000000000000000000080146898000000000000000000000000008015d74c200adb9d400000000000000000000000000000000000000000000000000000000000000000000802dc6c00000000000000000000000000000000000000000000800eda8180000000000000000000000000802dc6c0000000000000000000000000000000000000000000000000000200aec6de8017718c000000000000000000000000000000000000000000000000000200a134308026d937a00b71b00000000000000000008029da0500000000080108c4b200b71b0000000000000000000802dc6c02007536ea0000000000000000000000000000000000802dc6c00000000000000000000000000080299ec98000000008026d57f00000000000000000000000000802a7bd20000000000000000000000000000000000200581ae40000000000000000000000000000000000000000000000000008010260a80000000 + (0x801e894f2003833 <<< 3200)) <<< 3200))
def w43 : ℕ := (0x7fd51bce80000000000000000000000000000000001ff4e72b8802dc6c02004b57900000000000000000000000000000000000000000001fff531e20000000000000000080197520000000000802dc6c0000000000000000000000000008001ad64800000000000000002002536aa000000001ff9494867fd23940000000000000000000000000000000000020090a9f800000000000000000802dc6c000000000000000000000000000000000000000000008020ed760000000000000000020089bda0000000000000000007fd23940000000000000000002001ac3c47fd8009e8000000007feba27200000000000000000000000000000000000000000008017ce411ffd101b20000000020024bdba0000000000000000000000000200b71b00000000001ff7017a0000000002006ae0787fd23940000000000000000001ff9a083a000000000000000008017c9b380000000000000000000000000000000000000000007fd2394000000000000000000000000000000000000000000007fd239401ffd1aad200000000000000000 + ((0x7fd239400000000000000000000000000000000000000000000802a4705800000000000000000000000007feb07d29ff8f69d4000000000000000000000000000000000000000000000000000000000000000000008005ee4e0000000000000000000000000000000000000000000800a94190000000000000000000000000080210d050000000000000000000000000000000000000000000000000002004a7ccc802dc6c00000000000000000000000000000000000000000000000000001ffb02bdc7fe6aa8e9ff627904000000000000000007ff4016c800000000802dc6c02006e981a00000000000000000801169629ffbef36c0000000000000000000000000000000000802dc6c000000000000000000000000000802dc6c00000000007fd23940000000000000000000000000007fd82a400000000000000000000000000000000000200273f300000000000000000000000000000000000000000000000000007ffcfaf780000000 + (0x8015297aa00b71b <<< 3200)) <<< 3200))
def wt (m k z : ℕ) : ℤ :=
  match m, k with
  | 2, 1 => 2097152 * ((bits 34 w21 (z % 19) : ℤ) - 8589934592)
  | 3, 1 => 2097152 * ((bits 34 w31 (z % 19) : ℤ) - 8589934592)
  | 4, 1 => 2097152 * ((bits 34 w41 (z % 19) : ℤ) - 8589934592)
  | 2, 2 => 2097152 * ((bits 34 w22 (z % 49) : ℤ) - 8589934592)
  | 3, 2 => 2097152 * ((bits 34 w32 (z % 49) : ℤ) - 8589934592)
  | 4, 2 => 2097152 * ((bits 34 w42 (z % 49) : ℤ) - 8589934592)
  | 3, 3 => 2097152 * ((bits 34 w33 (z % 193) : ℤ) - 8589934592)
  | 4, 3 => 2097152 * ((bits 34 w43 (z % 193) : ℤ) - 8589934592)
  | _, _ => 0
def bias (k m : ℕ) : ℤ := if k ≤ m ∧ 2 ≤ m then 18014398509481984 else 0
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 6000 in
private def check1Result : PLift (TableOK 5 1 h1 2097152 (bias 1) wt) := ⟨tab_sound (by decide +kernel)⟩
theorem check1 : TableOK 5 1 h1 2097152 (bias 1) wt := check1Result.down
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 6000 in
private def check2Result : PLift (TableOK 5 2 h2 2097152 (bias 2) wt) := ⟨tab_sound (by decide +kernel)⟩
theorem check2 : TableOK 5 2 h2 2097152 (bias 2) wt := check2Result.down
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 6000 in
private def check3Result : PLift (TableOK 5 3 h3 2097152 (bias 3) wt) := ⟨tab_sound (by decide +kernel)⟩
theorem check3 : TableOK 5 3 h3 2097152 (bias 3) wt := check3Result.down
end MincCert.T2

namespace MincCert.T3
def h1 : ℕ := 0x277359400002773594000027735940000271a989be002773594000027735940000188ca6c00001dfa11f8a001a6522765001b4bc411f001c41348760029193456a002728517eb0014d2fa2000014d2fa1ba00166dbe0da0017166e2e700216828e2300239dc5723001c3c39fb2002b2d05dba
def w21 : ℕ := 0x27735940000000000000000000000000000000000009c6a626f8000000009dcd650000000000062329b000000000009dcd6500277359400000000000000000009dcd6500000000000
def w31 : ℕ := 0x1a652276500000000000000000000000000000000007104d21d8000000006d2f1047c00000000534be880000000000a464d15aa728517eb0000000000000000077e847e2800000000
def w41 : ℕ := 0x166dbe0da000000000000000000000000000000000085a0a388c000000005c59b8b9c00000000acb4176e8000000008e7715c8dc3c39fb200000000000000000534be86e800000000
def h2 : ℕ := (0x1748a20c0038e6dc008003d40ee3040025517f877002b26d1b8e002f077e6860031748a20c0031567bc7c0034daf565c0036d2cbef100249253ab900306223ba20036f8fa69b0038e6dc0080034daf565c0035c3fc3d6003dcd6500000272cac6fd00370e860b3003dcd65000003d40ee3040036d2cbef1003dcd650000002329b0000002329b0000006ce4f2150005dee597600073350f36000e1725f9d001bf5f451c002ae3d42300006ce4f215000958288ac000a6f9c7ac000f17ad92c0017ce4b04a00231f0270f002d1d181050005dee5976000a6f9c7ac000fc75370e0017d965ad500217b9d7f100298dd9672002ed97020300073350f36000f17ad92c0017d965ad50020fd9c27600290741d55002ca778b2d002da7715b4000e1725f9d0017ce4b04a00217b9d7f100290741d55002e3f47876002eb60ad58002ee5a0b92001bf5f451c00231f0270f00298dd9672002ca778b2d002eb60ad58002ea437a94003205ea59c002ae3d4230002d1d18105002ed970203002da7715b4002ee5a0b92003205ea59c003dcd65000 + ((0xa6c000026f568b3400188ca6c000027735940000232e9806e00188ca6c0000188ca6c00002773594000018bd14b8600277359400002773594000024d3dc10200188ca6c000026f568b340018bd14b86002773594000027291bfec0027735940000188ca6c0000188ca6c0000188ca6c00002773594000027291bfec0026c1d7f7c00191c713180027735940000188ca6c0000277359400002773594000027735940000191c713180027735940000188ca6c0000188ca6c0000232e9806e0024d3dc10200188ca6c000027735940000188ca6c000027735940000188ca6c0000188ca6c0000188ca6c0000188ca6c0000188ca6c0000188ca6c0000188ca6c0000188ca6c00000c691293c0018c4396200021c4b0b020025dffcf3d0025517f87700249253ab900272cac6fd0018c439620001fd63b674002594e699c002920f8387002b26d1b8e00306223ba200370e860b30021c4b0b02002594e699c00290756aba002bfb2a1d7002f077e6860036f8fa69b003dcd650000025dffcf3d002920f8387002bfb2a1d7002ec7f96c4003 + (0x27735940000188c <<< 3200)) <<< 3200))
def w22 : ℕ := 0x188ca6c009dcd650000000000000000000188ca6c000000000000000000062329b000000000006471c4c60000000000000000000000000062329b000000000000000000027735940062329b0000000000062f452e1800000000000000000000000000000000000000000000000000188ca6c009ca46ffb0000000000000000000000000062329b000000000000000000026f568b349dcd650000000000000000000000000000000000002773594000000000000000000000000000188ca6c000000000000000000000000000277359400000000000000000000000000024d3dc1029dcd650000000000062329b0026c1d7f7c00000000000000000000000002773594000000000000000000062329b0027735940062329b000000000008cba601b800000000000000002773594009dcd6500000000000
def w32 : ℕ := 0x3d40ee304ac9b46e3800000000000000003dcd65000000000000000000009cb2b1bf400000000c5d2288300000000000000000000000000d36bd5970000000000000000025517f87708ca6c0000000000096539a6700000000000000000000000000000000000000000000000000036d2cbef1afeca875c0000000000000000000000000dbe3e9a6c000000000000000021c4b0b02c559ef1f00000000000000000000000000000000001fd63b67400000000000000000000000003dcd6500000000000000000000000000002920f83870000000000000000000000000306223ba2bc1df9a18000000006310e5882ec7f96c4000000000000000000000000038e6dc00800000000000000000977ff3cf75c3fc3d6dc3a182cc0000000092494eae400000000000000000c691293ca41d5aae800000000
def w42 : ℕ := 0x2da7715b45f392c12800000000000000003205ea59c00000000000000000ab8f508c000000000a41d075540000000000000000000000000bad82b56000000000000000000e1725f9df735940000000000029be71eb0000000000000000000000000000000000000000000000000002ee5a0b925f6596b540000000000000000000000000a637659c8000000000000000005dee5976b8fd1e1d80000000000000000000000000000000000958288ac00000000000000000000000002ed97020300000000000000000000000000f17ad92c0000000000000000000000000231f0270f85ee75fc4000000001b393c8560fd9c27600000000000000000000000002ca778b2d000000000000000001ccd43cdaea437a94b47460414000000006fd7d1470000000000000000002329b0003f1d4dc3800000000
def h3 : ℕ := (0x4fd91aa60034c826fd800331cd067e00294d2fe8a00303c4dd4a00340df94680034fd91aa600365a0bc000035f8bc6b0003503f65be002f556d1480034282e836003598edf4c0034c826fd80035f8bc6b00036149f9f60036304b0e00034b13412c00364ee78fc003522f5c3000331cd067e003503f65be0036304b0e000365a0bc00002e544f060002f72b45be003093fc7ca0031b7c699a003343a335a0034b13412c00365a0bc00002f72b45be00320e44a22003441461660035592433400365a0bc0000364ee78fc00365a0bc00003093fc7ca0034414616600365a0bc0000365a0bc0000365a0bc00003522f5c30003487356b60031b7c699a0035592433400365a0bc000034ed5a0b2003468615bc00331cd067e00331bcaefe003343a335a00365a0bc0000365a0bc00003468615bc0034dcc804c003503f65be00365a0bc000034b13412c00364ee78fc003522f5c3000331cd067e003503f65be0036304b0e000365a0bc0000365a0bc0000365a0bc00003487356b600331bcaefe00365a0bc0000365a0bc0000365a0bc00 + ((0x807980014259efd8001930071fe001fcd4dc8800294d2fe8a003343a335a000ff9807980015a6b0e00001b945b6c00021c2431ca0028a1db89000303c4dd4a00365a0bc000014259efd8001b945b6c00022c8ba08000290ef8002002f153376200340df946800365a0bc00001930071fe0021c2431ca00290ef8002002e4181fd40032afe8ad20034fd91aa6003468615bc001fcd4dc880028a1db890002f15337620032afe8ad20035b2a0c7600365a0bc000034dcc804c00294d2fe8a00303c4dd4a00340df94680034fd91aa600365a0bc000035f8bc6b0003503f65be003343a335a00365a0bc0000365a0bc00003468615bc0034dcc804c003503f65be00365a0bc0000177d2e0f0001b8b8808a001f8aaf55e0024071bfc400294d2fe8a002f556d1480034b13412c001b8b8808a0020fc88de8002674f2c9e002b630e53600303c4dd4a0034282e83600364ee78fc001f8aaf55e002674f2c9e002c697759800308f395a600340df9468003598edf4c003522f5c300024071bfc4002b630e53600308f395a600330764012003 + ((0xa600365a0bc000014259efd8001b945b6c00022c8ba08000290ef8002002f153376200340df946800365a0bc00001f8aaf55e002674f2c9e002c697759800308f395a600340df9468003598edf4c003522f5c30003093fc7ca0034414616600365a0bc0000365a0bc0000365a0bc00003522f5c30003487356b60009a5f4400000da5a85a40010401056c0013a76026c001930071fe0024071bfc40031b7c699a000da5a85a40011e95845000162821552001b2cb56080021c2431ca002b630e536003559243340010401056c00162821552001c4033ba00022594a20a00290ef800200308f395a600365a0bc000013a76026c001b2cb56080022594a20a002870f5676002e4181fd4003307640120034ed5a0b2001930071fe0021c2431ca00290ef8002002e4181fd40032afe8ad20034fd91aa6003468615bc0024071bfc4002b630e53600308f395a6003307640120034fd91aa60034c826fd800331cd067e0031b7c699a0035592433400365a0bc000034ed5a0b2003468615bc00331cd067e00331bcaefe000b47b0ab2000ff9 + ((0xda5a85a4000ff980798001b8b8808a002f72b45be000ce9314b2000f8dfcba2001077f710c0011e9584500015a6b0e000020fc88de800320e44a22000d4730950001077f710c0012e27b11800162821552001b945b6c0002674f2c9e00344146166000da5a85a40011e95845000162821552001b2cb56080021c2431ca002b630e53600355924334000ff9807980015a6b0e00001b945b6c00021c2431ca0028a1db89000303c4dd4a00365a0bc00001b8b8808a0020fc88de8002674f2c9e002b630e53600303c4dd4a0034282e83600364ee78fc002f72b45be00320e44a22003441461660035592433400365a0bc0000364ee78fc00365a0bc000009af316de000d4730950000e9341f160010401056c0014259efd8001f8aaf55e003093fc7ca000d4730950001077f710c0012e27b11800162821552001b945b6c0002674f2c9e00344146166000e9341f160012e27b11800173aacb0e001c4033ba00022c8ba080002c697759800365a0bc000010401056c00162821552001c4033ba00022594a20a00290ef800200308f395 + ((0xe565a800034abeafa0003552e29700031839d3a600301df7e2a0009a5f440000365a0bc00002fa46deac00365a0bc0000365a0bc0000365a0bc000009a5f440000365a0bc0000365a0bc0000365a0bc0000365a0bc0000365a0bc0000365a0bc0000365a0bc0000365a0bc000009a5f44000009a5f4400000a16aebc40009af316de0009a5f4400000b47b0ab200177d2e0f0002e544f060000a16aebc4000ce9314b2000d4730950000da5a85a4000ff980798001b8b8808a002f72b45be0009af316de000d4730950000e9341f160010401056c0014259efd8001f8aaf55e003093fc7ca0009a5f4400000da5a85a40010401056c0013a76026c001930071fe0024071bfc40031b7c699a000b47b0ab2000ff9807980014259efd8001930071fe001fcd4dc8800294d2fe8a003343a335a00177d2e0f0001b8b8808a001f8aaf55e0024071bfc400294d2fe8a002f556d1480034b13412c002e544f060002f72b45be003093fc7ca0031b7c699a003343a335a0034b13412c00365a0bc00000a16aebc4000ce9314b2000d47309500 + ((0xa31e003337b1184002fa46deac002420bae040028eb9699c0032986bd2e0035a9e06360035f9b9f2800365a0bc0000365a0bc000027b4ca4e40032986bd2e003631f203200365a0bc0000339eb0a8a0035c7b7e4800365a0bc000030567f1d00035a9e063600365a0bc000032dc15e42002fb9194fe003153544ca00365a0bc0000327b2a31e0035f9b9f2800339eb0a8a002fb9194fe002a7f6e63200304fc9e860009a5f4400003337b118400365a0bc000035c7b7e48003153544ca00304fc9e8600365a0bc0000365a0bc00002fa46deac00365a0bc0000365a0bc0000365a0bc000009a5f440000365a0bc0000365a0bc00000d937397e00182b6f8da0026b1a6e06002d7031528002fe565a80002fa46deac00365a0bc0000182b6f8da0028dc4dd66003143166740035247d01c0034abeafa000365a0bc0000365a0bc000026b1a6e060031431667400365a0bc0000365a0bc00003552e297000365a0bc0000365a0bc00002d70315280035247d01c00365a0bc000035411e2080031839d3a600365a0bc0000365a0bc00002f + ((0x365a0bc000033db4cb14002ed3a91d0002fb9194fe0031839d3a60030567f1d00035a9e063600365a0bc000032dc15e42002fb9194fe003153544ca00365a0bc00002d70315280035247d01c00365a0bc000035411e2080031839d3a600365a0bc0000365a0bc000009a5f4400002e2b6b48a002e77aa336002e40a174800332c4a44200327b2a31e002fe565a80002e2b6b48a002ee37dae6002f7ce65fa0035bc3dc900035fed61320035f9b9f280034abeafa0002e77aa336002f7ce65fa0035f92d46800365a0bc000034685470400339eb0a8a003552e2970002e40a17480035bc3dc9000365a0bc000033db4cb14002ed3a91d0002fb9194fe0031839d3a600332c4a4420035fed613200346854704002ed3a91d00029e32287c002a7f6e63200301df7e2a00327b2a31e0035f9b9f2800339eb0a8a002fb9194fe002a7f6e63200304fc9e860009a5f4400002fe565a800034abeafa0003552e29700031839d3a600301df7e2a0009a5f440000365a0bc00001fe524786002420bae040027b4ca4e40030567f1d000327b2 + ((0x26b1a6e060028ea8e61e000bc0a95ba0030827157e0030a1d2ed0002f7ce65fa0032986bd2e00314316674000cc893b100030827157e00307aafeba003082fafae0035f92d468003631f203200365a0bc000030fcf38780030a1d2ed0003082fafae00365a0bc0000365a0bc0000365a0bc0000365a0bc00002e77aa336002f7ce65fa0035f92d46800365a0bc000034685470400339eb0a8a003552e29700027b4ca4e40032986bd2e003631f203200365a0bc0000339eb0a8a0035c7b7e4800365a0bc000026b1a6e060031431667400365a0bc0000365a0bc00003552e297000365a0bc0000365a0bc00002a52fc418000cc07b2720030fcf3878003053b0262002e40a17480030567f1d0002d7031528000cc07b2720030a65e16e0030a1d2ed000308244da00035bc3dc900035a9e06360035247d01c0030fcf38780030a1d2ed0003082fafae00365a0bc0000365a0bc0000365a0bc0000365a0bc00003053b026200308244da000365a0bc0000363b52ac40033db4cb140032dc15e420035411e208002e40a17480035bc3dc9 + ((0xa174800332c4a44200327b2a31e002fe565a80001fe524786002420bae040027b4ca4e40030567f1d000327b2a31e003337b1184002fa46deac000d937397e00182b6f8da0026b1a6e06002d7031528002fe565a80002fa46deac00365a0bc00000c5b3703c003413ee4040028ea8e61e000cc07b272002e2b6b48a002420bae0400182b6f8da003413ee40400274994a74000bc0a95ba0030a65e16e002ee37dae60028eb9699c0028dc4dd660028ea8e61e000bc0a95ba0030827157e0030a1d2ed0002f7ce65fa0032986bd2e00314316674000cc07b2720030a65e16e0030a1d2ed000308244da00035bc3dc900035a9e06360035247d01c002e2b6b48a002ee37dae6002f7ce65fa0035bc3dc900035fed61320035f9b9f280034abeafa0002420bae040028eb9699c0032986bd2e0035a9e06360035f9b9f2800365a0bc0000365a0bc0000182b6f8da0028dc4dd66003143166740035247d01c0034abeafa000365a0bc0000365a0bc0000365a0bc000028ea8e61e000cc893b100030fcf3878002e77aa3360027b4ca4e400 + (0x13dc6bd3c000c5b3703c00365a0bc00002a52fc4180009a5f4400001fe524786000d937397e000c5b3703c003413ee4040028ea8e61e000cc07b272002e2b6b48a002420bae0400182b6f8da00365a0bc000028ea8e61e000cc893b100030fcf3878002e77aa3360027b4ca4e40026b1a6e06002a52fc418000cc07b2720030fcf3878003053b0262002e40a17480030567f1d0002d70315280009a5f4400002e2b6b48a002e77aa336002e4 <<< 3200)) <<< 3200)) <<< 3200)) <<< 3200)) <<< 3200)) <<< 3200)) <<< 3200)) <<< 3200)) <<< 3200))
def w33 : ℕ := (0xce7ac2a2b65a0bc0000000000000000000000000000000000000000000000000000000000000365a0bc00000000000000000000000000000000000000000000000000000d9682f00000000000000000000000000000000000028dc4dd6600000000365a0bc000000000034685470400000000000000000000000000000000000000000000000000000000000000000000c13f27a180000000060adbe368000000000000000000000000000000000274994a740000000035247d01c000000000000000000000000000000000000000000000000000000000000d937397e00000000000000000d9682f00000000000d04fb901000000000b5c0c54a2a7f6e632000000000000000000000000030a65e16e0000000035411e2080000000000000000000000000000000000000000000c5b3703c00000000000000000c50c599d000000000000000000000000003301ec9c8000000000000000000000000000000000000000000a78c8a1f308244da04f71af4f000000000d9682f0026b1a6e06 + ((0xd9682f0027b4ca4e4cf6d32c500000000000000000307aafeba00000000000000000d9682f00000000000000000002f7ce65fa00000000000000000000000000000000000000000000000000000000000000000000d9682f00000000000000000000000000000000000009a5f4400b9dea8cd800000000000000000000000000000000000000000000000000365a0bc00000000003337b118400000000000000000000000003631f203200000000000000000c54d51328000000000000000035f9b9f280000000000000000000000000000000000c077df8a80000000000000000000000000000000000000000000000000000000000000000000000000000c9eca8c780000000000000000000000000d7e4b51a000000000000000002fb9194fe00000000000000000d7fb584c8000000000000000035c7b7e4800000000000000000000000000000000000000000009a5f4400000000000000000000000000000000000000000000332c4a442000000000000000000000000000000000000000000000000000bb4ea47400000000 + ((0x262000000000000000000000000000000000000000000000000000d8ed4ab1365a0bc00a3aa398780000000000000000000000000d9682f000000000000000000030a1d2ed0000000000000000000000000000000000000000000000000000be91b7ab365a0bc0000000000000000000d9682f0028eb9699c00000000365a0bc00c3f3ce1e000000000d2afabe80000000000000000000000000000000000365a0bc0000000000000000000000000000000000009082eb8100000000000000000000000000c209c55fafe565a800000000035a9e063600000000000000000bb8df6b9800000000c60e74e9800000000000000001fe52478600000000000000000d9682f000cc893b1000000000000000000c159fc74000000000000000002e2b6b48ac20bebeb8000000000000000032dc15e4200000000000000000d6f0f7240000000000000000000000000000000000000000000ca61af4b8000000002697d100000000000000000003552e297000000000000000000000000002e40a174800000000000000000000000000000000 + (0xa94bf1060bc0a95ba00000000365a0bc0000000000000000000000000003053b0 <<< 3200)) <<< 3200)) <<< 3200))
def w43 : ℕ := (0xd037e51a365a0bc000000000000000000000000000000000000000000000000000000000000036149f9f6000000000000000000000000000000000000000000000000000d9682f000000000000000000000000000000000000320e44a2200000000331bcaefe000000002f153376200000000000000000000000000000000000000000000000000000000000000000000d7e2f1ac000000000bdcad16f80000000000000000000000000000000000f8dfcba200000000355924334000000000000000000000000000000000000000000000000000000000002e544f06000000000000000000d21cd5ad80000000033a4c52c800000000c6df1a66b65a0bc00000000000000000000000000011e9584500000000034ed5a0b20000000000000000000000000000000000000000000a16aebc400000000000000000d1051859800000000000000000000000003696a1690000000000000000000000000000000000000000000d6ca831d9b2cb56082697d100000000000d9682f003093fc7ca + ((0xd8c12c381f8aaf55eb90607f500000000000000000173aacb0e00000000000000000c23ce569800000000000000001b945b6c000000000000000000000000000000000000000000000000000000000000000000000d0a0ba0d80000000000000000000000000000000003503f65be50967bf6000000000000000000000000000000000000000000000000000290ef8002000000002f556d14800000000000000000000000002c697759800000000000000000d3209bf600000000000000000303c4dd4a0000000000000000000000000000000000d373201300000000000000000000000000000000000000000000000000000000000000000000000000000a534bfa2800000000000000000000000008b22e8200000000000000000034fd91aa600000000000000000a2876e24000000000000000003598edf4c000000000000000000000000000000000000000000365a0bc000000000000000000000000000000000000000000001fcd4dc88000000000000000000000000000000000000000000000000000cabfa2b480000000 + ((0x26c000000000000000000000000000000000000000000000000000a1c3d59db64ee78fc351cc25400000000000000000000000000d9682f0000000000000000000162821552000000000000000000000000000000000000000000000000000d2c4d04b09af316de00000000000000000d9682f0020fc88de800000000331cd067e4100415b000000000d9682f00000000000000000000000000000000000022594a20a00000000000000000000000000000000006e2e2022800000000000000000000000004b89ec463343a335a000000002b630e53600000000000000000569ac380000000000d1a1856f00000000000000000177d2e0f000000000000000000d48bd70c0e9341f1600000000000000000901c6ff1000000000000000000ff9807987100cee8000000000000000003307640120000000000000000087090c72800000000000000000000000000000000000000000099d3cb278000000002d1ec2ac80000000000000000365a0bc0000000000000000000000000001930071fe00000000000000000000000000000000 + (0x2697d1001077f710c00000000365a0bc00000000000000000000000000013a760 <<< 3200)) <<< 3200)) <<< 3200))
def wt (m k z : ℕ) : ℤ :=
  match m, k with
  | 2, 1 => 43046721 * ((bits 34 w21 (z % 19) : ℤ) - 8589934592)
  | 3, 1 => 43046721 * ((bits 34 w31 (z % 19) : ℤ) - 8589934592)
  | 4, 1 => 43046721 * ((bits 34 w41 (z % 19) : ℤ) - 8589934592)
  | 2, 2 => 43046721 * ((bits 34 w22 (z % 73) : ℤ) - 8589934592)
  | 3, 2 => 43046721 * ((bits 34 w32 (z % 73) : ℤ) - 8589934592)
  | 4, 2 => 43046721 * ((bits 34 w42 (z % 73) : ℤ) - 8589934592)
  | 3, 3 => 43046721 * ((bits 34 w33 (z % 293) : ℤ) - 8589934592)
  | 4, 3 => 43046721 * ((bits 34 w43 (z % 293) : ℤ) - 8589934592)
  | _, _ => 0
def bias (k m : ℕ) : ℤ := if k ≤ m ∧ 2 ≤ m then 369768517790072832 else 0
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 6000 in
private def check1Result : PLift (TableOK 6 1 h1 43046721 (bias 1) wt) := ⟨tab_sound (by decide +kernel)⟩
theorem check1 : TableOK 6 1 h1 43046721 (bias 1) wt := check1Result.down
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 6000 in
private def check2Result : PLift (TableOK 6 2 h2 43046721 (bias 2) wt) := ⟨tab_sound (by decide +kernel)⟩
theorem check2 : TableOK 6 2 h2 43046721 (bias 2) wt := check2Result.down
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 6000 in
private def check3Result : PLift (TableOK 6 3 h3 43046721 (bias 3) wt) := ⟨tab_sound (by decide +kernel)⟩
theorem check3 : TableOK 6 3 h3 43046721 (bias 3) wt := check3Result.down
end MincCert.T3

namespace MincCert.T4
def h1 : ℕ := 0x201312d0000201312d0000201312d0000201312d00002001efedb001feced300001fe83a42e001fffd6f86002002851e100201895d4100200770c68001fe363c80001ffd09cc5001ffc9c693001febb0f02001ff549137001ffc4964d00201c9c36f
def w21 : ℕ := 0x201312d000000000000000000000000000000000000804c4b40000000000804c4b40000000000000000000000000008007bfb6dfeced30000000000000000000804c4b40000000000
def w31 : ℕ := 0x1fffd6f86000000000000000000000000000000000080625750400000000800a147840000000000000000000000000801dc31a1fe363c80000000000000000007fa0e90b800000000
def w41 : ℕ := 0x1ffc9c69300000000000000000000000000000000007fd5244dc000000007faec3c0800000000000000000000000007ff12593601c9c36f000000000000000007ff42731400000000
def h2 : ℕ := (0xfeced300001fd0bba14001fe1eb0cd002001db6840020047209000200483c5e001fe46d985001fe1eb0cd001febf702400200d46437002022d11db00203cb927a00203050e36002001db68400200d46437002021ccee600203493e2000204c14b0000204c4b40000200472090002022d11db00203493e200020443e78200204a3b86b0020487833e00200483c5e00203cb927a00204c14b0000204a3b86b00203fb777000204c4b400001fe46d98500203050e3600204c4b4000020487833e00204c4b400001fb3b4c00001fdb28004001fdc82b6b001fba31c82001fc93e6ba00200c0102500202f5f709001fdc82b6b001fdc2d830001fcff6b04001fe3c6924002005105a7002017ff2f0001fba31c82001fcff6b04001fe583b7200200640fc300201d24bc2002036e48e4001fc93e6ba001fe3c692400200640fc300201f148b000201c207fc0020271533e00200c01025002005105a700201d24bc200201c207fc00200fafae800202bbc86300202f5f709002017ff2f0002036e48e40020271533e00202bbc86300204c4b400 + (0x201312d00001feced30000201312d00001feced30000200cb88da001ffedd65e001feced30000201312d00001ff78225600201312d0000201312d00002005d320a00201312d00001ff78225600201312d0000200ba3c2c00201312d00001feced300001feced30000201312d0000200ba3c2c00201312d0000201312d00001feced30000200cb88da00201312d0000201312d0000201312d0000201312d00001feced300001ffedd65e002005d320a001feced300001feced300001feced300001 <<< 3200))
def w22 : ℕ := 0x1feced30000000000201312d00804c4b400000000000000000000000000080174c82a00ba3c2c804c4b40000000000000000001feced30000000000201312d0000000000201312d00000000001feced300000000000000000007fde08959ffedd65e00000000200cb88da00000000201312d0000000000000000000000000000000000007fb3b4c00000000000000000000000000000000000201312d0000000000000000000804c4b40000000000000000000000000007fb3b4c0000000000804c4b40201312d007fb3b4c0000000000
def w32 : ℕ := 0x204c4b40000000000203fb7770808b4476c000000000000000000000000080c1438da03493e2080f2e49e80000000000000000204c4b40000000000204c14b00000000001febf702400000000200472090000000000000000008035190ddfe46d98500000000200483c5e000000002021ccee600000000000000000000000000000000007f87ac3340000000000000000000000000000000002001db684000000000000000008110f9e0800000000000000000000000008121e0cf8000000008128ee1adfd0bba147eced300000000000
def w42 : ℕ := 0x202bbc86300000000200fafae87f8f1a4900000000000000000000000000805ffcbc200640fc380144169c00000000000000002036e48e400000000201d24bc2000000001fdc2d830000000001fc93e6ba000000000000000007f3fdac1202f5f70900000000200c01025000000001fe583b7200000000000000000000000000000000007f720adac0000000000000000000000000000000001fba31c8200000000000000000807c522c00000000000000000000000000809c54cf800000000807081ff1fdb2800481312d00000000000
def h3 : ℕ := (0x70188001fdc8ecda001fe9e7b7e001ff460de00020028641c0020154d97000202c50a52001fe9e7b7e001ffd4d7e40020108883200202330832002032f8d6a00203938700001ff460de000201088832002027b1e0400203573a8c002036aa7c0002026aa4dc0020028641c0020233083200203573a8c00203574a1c0020249adc40020095145c0020154d970002032f8d6a002036aa7c00020249adc40020060f1c2001ff81afc600202c50a5200203938700002026aa4dc0020095145c001ff81afc600203938700001fff60d1200200c348a20020147512a002022059d200202c50a520020393870000200c348a200201f2552600202d35412002039387000020393870000203114b6a0020147512a00202d354120020393870000203938700002026aa4dc00200e6b0c8002022059d2002039387000020393870000202794af40020095145c0020007018800202c50a5200203938700002026aa4dc0020095145c001ff81afc6002039387000020393870000203114b6a00200e6b0c8002000701880020393870000203938700 + ((0x3870000203114b6a001fc6c7900001fcb3c5e4001fd3c1a04001fdf80fc4001ff460de00020147512a001fcb3c5e4001fd4044d2001fe33862a001ff5e313e0020108883200202d35412001fd3c1a04001fe33862a001ff89687200200ec7858002027b1e0400203938700001fdf80fc4001ff5e313e00200ec7858002023e012e00203573a8c00203938700001ff460de000201088832002027b1e0400203573a8c002036aa7c0002026aa4dc0020147512a00202d354120020393870000203938700002026aa4dc00200e6b0c8001fcc3df5a001fd5b50f0001fdf80fc4001fec6481a0020028641c002022059d2001fd5b50f0001fe3a0616001ff5e313e00200a126320020233083200203938700001fdf80fc4001ff5e313e00200ec7858002023e012e00203573a8c00203938700001fec6481a00200a12632002023e012e002032275b000203574a1c00202794af40020028641c0020233083200203573a8c00203574a1c0020249adc40020095145c002022059d2002039387000020393870000202794af40020095145c002 + ((0x203938700001fc6c7900001fee3ad04001fce12e12001fc6c7900001fcc3df5a001fdc8ecda001fff60d12001fce12e12001fc6c7900001fcb3c5e4001fd5b50f0001fe9e7b7e00200c348a2001fc6c7900001fcb3c5e4001fd3c1a04001fdf80fc4001ff460de00020147512a001fcc3df5a001fd5b50f0001fdf80fc4001fec6481a0020028641c002022059d2001fdc8ecda001fe9e7b7e001ff460de00020028641c0020154d97000202c50a52001fff60d1200200c348a20020147512a002022059d200202c50a5200203938700001fce12e12001fc6c7900001fcb3c5e4001fd5b50f0001fe9e7b7e00200c348a2001fc6c7900001fc91ab30001fd4044d2001fe3a0616001ffd4d7e400201f25526001fcb3c5e4001fd4044d2001fe33862a001ff5e313e0020108883200202d35412001fd5b50f0001fe3a0616001ff5e313e00200a126320020233083200203938700001fe9e7b7e001ffd4d7e40020108883200202330832002032f8d6a0020393870000200c348a200201f2552600202d3541200203938700002039 + ((0x20319257c001fc6c790000203938700001ffd1d9ac002031376d0002035cfdae002035afd440020320f91000203339c7e002031376d0002033bbc080020357675c00203561ab600203388bd800203938700002035cfdae0020357675c002038cb500002039387000020393870000203938700002035afd4400203561ab6002039387000020393870000203518fd6001fc6c79000020320f91000203388bd80020393870000203518fd600202ca4a700020393870000203339c7e0020393870000203938700001fc6c790000203938700002039387000020283940a0020325dfca002034e7368002032d727800203339c7e001fc6c79000020325dfca0020393870000203938700002035aa74c0020393870000203938700002034e736800203938700002039387000020376e5280020393870000203938700002032d7278002035aa74c0020376e5280020319257c001fc6c79000020393870000203339c7e0020393870000203938700001fc6c79000020393870000203938700001fc6c79000020393870000203938700002039387 + ((0x3938700002035aa74c002039387000020393870000201e98d54001ffb2def000200b439b400203938700002035cfdae002034e7368001ffb2def000200aa484c0020360da22002035bc2ba0020357675c0020393870000200b439b40020360da22002034dfbe6002036ad904002038cb5000020393870000203938700002035bc2ba002036ad904002038b86b4002039387000020376e528002035cfdae0020357675c002038cb500002039387000020393870000203938700002034e736800203938700002039387000020376e5280020393870000203938700001ff5d1420002008b48860020393870000203938700002035afd44002032d7278002008b48860020363ae1e002035bc2ba0020358cf9800203561ab6002035aa74c00203938700002035bc2ba002036ad904002038b86b4002039387000020376e528002039387000020358cf98002038b86b400203938700002039387000020319257c002035afd4400203561ab6002039387000020393870000203518fd6001fc6c7900002032d7278002035aa74c0020376e5280 + (0x1fe3ce714001fc6c790000201e98d54001ff5d1420001ffd1d9ac0020283940a001fc6c79000020233429a001ffb2def0002008b4886002031376d00020325dfca00201e98d54001ffb2def000200b439b400203938700002035cfdae002034e7368001ff5d1420002008b48860020393870000203938700002035afd44002032d7278001ffd1d9ac002031376d0002035cfdae002035afd440020320f91000203339c7e0020283940a0020325dfca002034e7368002032d727800203339c7e001fc6c7900001fc6c79000020233429a001ffb2def0002008b4886002031376d00020325dfca0020233429a001fff09d2400200aa484c0020363ae1e002033bbc0800203938700001ffb2def000200aa484c0020360da22002035bc2ba0020357675c00203938700002008b48860020363ae1e002035bc2ba0020358cf9800203561ab6002035aa74c002031376d0002033bbc080020357675c00203561ab600203388bd8002039387000020325dfca002039387000020 <<< 3200)) <<< 3200)) <<< 3200)) <<< 3200)) <<< 3200))
def w33 : ℕ := (0x80c6495f000000000000000000000000000000000020393870080e4e1c02039387000000000000000000000000000000000000000000001ffb2def00000000000000000080e4e1c000000000080d8eb878000000000000000000000000080d39cda00000000000000000203518fd6000000002035aa74c807a635500000000000000000000000000000000002008b48860000000000000000080e4e1c0000000000000000000000000000000000000000000080cb5c9e000000000000000001fff09d24000000000000000007fd74508000000000000000002038cb50080ce22f600000000080e4e1c00000000000000000000000000000000000000000000808cd0a6a0393870000000000203938700000000000000000000000000020320f9100000000020325dfca000000002039387007f1b1e40000000000000000001fc6c7900000000000000000007f1b1e40000000000000000000000000000000000000000000080a0e50280000000000000000000000000000000000000000007f8f39c520393870000000000000000000 + ((0x5c0000000000000000000000000000000000000000000000000000000000000000000080e4e1c0000000000000000000000000000000000000000000080d73f6b8000000000000000000000000080dab641203561ab6000000000000000000000000000000000000000000000000000000000000000000007f1b1e40000000000000000000000000000000000000000000080d6bf510000000000000000000000000080e2e1ad00000000000000000000000000000000000000000000000000020360da2280ceef02000000000000000000000000000000000000000000000000000202ca4a7080e4e1c02039387000000000000000000080e4e1c0000000000802d0e6d2031376d00000000000000000080e4e1c02035bc2ba000000000000000000000000000000000080cce71f8000000000000000000000000080ddb94a0000000007ff4766b0000000000000000000000000080e4e1c0000000000000000000000000000000000020358cf98000000000000000000000000000000000000000000000000000802a921300000000 + (0x80d37ef9a035767 <<< 3200)) <<< 3200))
def w43 : ℕ := (0x809e52bd00000000000000000000000000000000002036aa7c07fb19206a02d354120000000000000000000000000000000000000000001fcb3c5e4000000000000000008039ac320000000007f8e8185800000000000000000000000008051d44a8000000000000000020249adc4000000002039387007f1b1e4000000000000000000000000000000000001fd5b50f0000000000000000008001c062000000000000000000000000000000000000000000080881674800000000000000001fc91ab30000000000000000007f30f7d6800000000000000002027b1e0480cbe35a800000000807c954980000000000000000000000000000000000000000007f1b1e401ff81afc600000000203114b6a000000000000000000000000020154d97000000000200c348a200000000203573a8c80e4e1c0000000000000000001fce12e120000000000000000080e4e1c000000000000000000000000000000000000000000007ffd834480000000000000000000000000000000000000000007fb8eb41203574a1c00000000000000000 + ((0x3200000000000000000000000000000000000000000000000000000000000000000000809aa93700000000000000000000000000000000000000000007fd1837800000000000000000000000000803b1e1620233083200000000000000000000000000000000000000000000000000000000000000000000802545170000000000000000000000000000000000000000000800a190700000000000000000000000000808f804b8000000000000000000000000000000000000000000000000001fe33862a7ff535f900000000000000000000000000000000000000000000000000020060f1c280e4e1c02039387000000000000000000080c89d6c0000000007f4f06811fe9e7b7e0000000000000000080e4e1c01ff5e313e000000000000000000000000000000000080b142948000000000000000000000000080e4e1c00000000007f723b36800000000000000000000000007f7e03f10000000000000000000000000000000000200a126320000000000000000000000000000000000000000000000000007f50113480000000 + (0x7fe25a1ca010888 <<< 3200)) <<< 3200))
def wt (m k z : ℕ) : ℤ :=
  match m, k with
  | 2, 1 => 43046721 * ((bits 34 w21 (z % 19) : ℤ) - 8589934592)
  | 3, 1 => 43046721 * ((bits 34 w31 (z % 19) : ℤ) - 8589934592)
  | 4, 1 => 43046721 * ((bits 34 w41 (z % 19) : ℤ) - 8589934592)
  | 2, 2 => 43046721 * ((bits 34 w22 (z % 49) : ℤ) - 8589934592)
  | 3, 2 => 43046721 * ((bits 34 w32 (z % 49) : ℤ) - 8589934592)
  | 4, 2 => 43046721 * ((bits 34 w42 (z % 49) : ℤ) - 8589934592)
  | 3, 3 => 43046721 * ((bits 34 w33 (z % 193) : ℤ) - 8589934592)
  | 4, 3 => 43046721 * ((bits 34 w43 (z % 193) : ℤ) - 8589934592)
  | _, _ => 0
def bias (k m : ℕ) : ℤ := if k ≤ m ∧ 2 ≤ m then 369768517790072832 else 0
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 6000 in
private def check1Result : PLift (TableOK 5 1 h1 43046721 (bias 1) wt) := ⟨tab_sound (by decide +kernel)⟩
theorem check1 : TableOK 5 1 h1 43046721 (bias 1) wt := check1Result.down
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 6000 in
private def check2Result : PLift (TableOK 5 2 h2 43046721 (bias 2) wt) := ⟨tab_sound (by decide +kernel)⟩
theorem check2 : TableOK 5 2 h2 43046721 (bias 2) wt := check2Result.down
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 6000 in
private def check3Result : PLift (TableOK 5 3 h3 43046721 (bias 3) wt) := ⟨tab_sound (by decide +kernel)⟩
theorem check3 : TableOK 5 3 h3 43046721 (bias 3) wt := check3Result.down
end MincCert.T4

namespace MincCert.T5
def h1 : ℕ := 0x201312d0000201312d0000201312d0000201312d00001feced300001feced300001feae0264001fee51e170020042f607001ff21b60700200989680001ffd7249d001fe363c8000200ac1a44001ffe2c7bb0020114b4010020061e3ae00200989680
def w21 : ℕ := 0x201312d000000000000000000000000000000000000804c4b40000000000804c4b40000000000000000000000000007fb3b4c01feced30000000000000000000804c4b40000000000
def w31 : ℕ := 0x1fee51e1700000000000000000000000000000000007fc86d81c000000008010bd81c0000000000000000000000000802625a01ffd7249d000000000000000007fab8099000000000
def w41 : ℕ := 0x200ac1a44000000000000000000000000000000000080452d004000000007ff8b1eec0000000000000000000000000801878eba00989680000000000000000007f8d8f20000000000
def h2 : ℕ := (0xfeced300001fc2ad7c8001fb5260d4001fe136d50002009b85f0002013fefed00202507c81001fb5260d4001fc990f2e00200035311002009cd1d7002019f39b1002027073a6001fe136d500020003531100202c2f12a00201fe947300202afb89800203a681a9002009b85f0002009cd1d700201fe947300200c0252a00202835625002038d77f1002013fefed002019f39b100202afb8980020283562500204c4b40000204c4b40000202507c81002027073a600203a681a9002038d77f100204c4b400001fdd9aeae001fb3b4c00001fda2de2f001fccff41e001fcace194001fedd6562002006a5c31001fda2de2f001ff4bf432001fe6aba06001ff8014350020190e50f00202fc5922001fccff41e001fe6aba06001fe1f8162002007eab5e00202ace73a00204c4b400001fcace194001ff801435002007eab5e00203116dda00203f6948500204395c50001fedd65620020190e50f00202ace73a00203f69485002037c831400201d51d4d002006a5c3100202fc592200204c4b40000204395c5000201d51d4d001fd9da600 + (0x201312d00001feced30000201312d00001feced30000201312d00001feced300001feced30000201312d00001ffefb95a00201312d00001feced300001feced30000201312d00001ffefb95a00201312d00001fedf136c001feced300001feced300001feced30000201312d00001fedf136c00201312d00001feced300001feced30000201312d00001feced300001feced300001feced300001feced300001feced300001feced300001feced300001feced300001feced300001feced300001 <<< 3200))
def w22 : ℕ := 0x1feced300000000001feced300804c4b40000000000000000000000000007fb3b4c01fedf136c7fb3b4c0000000000000000001feced300000000001feced30000000000201312d00000000001feced300000000000000000007ffbee569feced30000000000201312d0000000000201312d0000000000000000000000000000000000007fb3b4c00000000000000000000000000000000000201312d0000000000000000000804c4b40000000000000000000000000007fb3b4c00000000007fb3b4c0201312d007fb3b4c0000000000
def w32 : ℕ := 0x204c4b40000000000204c4b40080273475c0000000000000000000000000809c1ce9a01fe94738067ce6c40000000000000000203a681a900000000202afb898000000001fc990f2e000000002009b85f0000000000000000008000d4c4602507c81000000002013fefed00000000202c2f12a00000000000000000000000000000000007ed4983500000000000000000000000000000000001fe136d50000000000000000008030094a8000000000000000000000000080e35dfc40000000080a0d5895fc2ad7c87f766bab800000000
def w42 : ℕ := 0x201d51d4d000000002037c83147fe0050d4000000000000000000000000080bf1648a007eab5e80643943c0000000000000000204c4b40000000000202ace73a000000001ff4bf432000000001fcace194000000000000000007f9aae81a006a5c31000000001fedd6562000000001fe1f816200000000000000000000000000000000007f68b78bc0000000000000000000000000000000001fccff41e0000000000000000080c45b7680000000000000000000000000810e571400000000080fda5215fb3b4c007f676980000000000
def h3 : ℕ := (0x3938700001fea886a8001fcc30dcc001fdb3b3fe001ffc54b7400201749e1c002018e25d8001fcc30dcc001fd68309a0020004599600202544db00020393870000203594870001fdb3b3fe00200045996002029049fc002039387000020393870000202fc4540001ffc54b7400202544db000203938700002030f19b6002027bb554002028e1a1600201749e1c0020393870000203938700002027bb554002024b56140020293c568002018e25d80020359487000202fc4540002028e1a160020293c568001feb41b3200203938700002009ab30600200d08a2000201eb5f0e002018e25d8001ff843c82002009ab30600200d916b8002027ddfee002039387000020359487000202bd418c00200d08a20002027ddfee00203938700002036b575200202fc45400020393870000201eb5f0e00203938700002036b5752002027cd7a0002028e1a1600203938700002018e25d80020359487000202fc4540002028e1a160020293c568001feb41b32001ff843c8200202bd418c0020393870000203938700001feb41b32001fc6c7900 + ((0x9487000202bd418c001fe824f60001fe1f4d8c001fd5b9b0c001fca054ba001fdb3b3fe00200d08a20001fe1f4d8c001fd5b77c0001fd9a0af4001fe2df2b400200045996002027ddfee001fd5b9b0c001fd9a0af4001ff50ae6200200d5c5a6002029049fc00203938700001fca054ba001fe2df2b400200d5c5a60020289eb1600203938700002036b5752001fdb3b3fe00200045996002029049fc002039387000020393870000202fc454000200d08a20002027ddfee00203938700002036b575200202fc454000203938700001fe119b4c001fc96c844001fca054ba001fdaa81dc001ffc54b7400201eb5f0e001fc96c844001fc6c7900001fe2df2b40020031556a00202544db000203938700001fca054ba001fe2df2b400200d5c5a60020289eb1600203938700002036b5752001fdaa81dc0020031556a0020289eb160020325cc44002030f19b6002027cd7a0001ffc54b7400202544db000203938700002030f19b6002027bb554002028e1a1600201eb5f0e00203938700002036b5752002027cd7a0002028e1a16002 + ((0xb600203938700001ff0adbae001fc6c7900001fd38369a001fe824f60001fe119b4c001fea886a800203938700001fd38369a001fe6a8854001fe1f4d8c001fc96c844001fcc30dcc002009ab306001fe824f60001fe1f4d8c001fd5b9b0c001fca054ba001fdb3b3fe00200d08a20001fe119b4c001fc96c844001fca054ba001fdaa81dc001ffc54b7400201eb5f0e001fea886a8001fcc30dcc001fdb3b3fe001ffc54b7400201749e1c002018e25d800203938700002009ab30600200d08a2000201eb5f0e002018e25d8001ff843c82001fd38369a001fe6a8854001fe1f4d8c001fc96c844001fcc30dcc002009ab306001fe6a8854001fe1ac732001fd5b77c0001fc6c7900001fd68309a00200d916b8001fe1f4d8c001fd5b77c0001fd9a0af4001fe2df2b400200045996002027ddfee001fc96c844001fc6c7900001fe2df2b40020031556a00202544db000203938700001fcc30dcc001fd68309a0020004599600202544db00020393870000203594870002009ab30600200d916b8002027ddfee00203938700002035 + ((0x2039387000020393870000202a5c2b6001ff130138002035e287c0020381457200200853e12002037e3aaa00202f743da002035e287c00203938700002002c88a800202f4f942002020d4662002031e444c00203814572002002c88a8002029c33a600201e8720400202eee7d20020306203400200853e1200202f4f94200201e87204002030e37d8002030a3faa00203938700002037e3aaa002020d466200202eee7d2002030a3faa002039387000020393870000202f743da002031e444c00203062034002039387000020393870000203938700001feab180200202012dd8002004ecbd00020393870000202f743da0020393870000202012dd80020087a5900020393870000202ac3420002031e444c00201f6e7bc002004ecbd00020393870000202aee4ac0020393870000203062034002023bc4a60020393870000202ac342000203938700002039387000020393870000202a5c2b600202f743da002031e444c002030620340020393870000203938700002039387000020393870000201f6e7bc002023bc4a600202a5c2 + ((0x393870000202ac3420002031e444c00201f6e7bc001fc6c7900001fc8e858c002005e45380020393870000203814572002004ecbd0001fc8e858c0020019880a002024f781800202d2c2b6002002c88a800203938700002005e4538002024f78180020191c42a001ff3020c2002029c33a600202aee4ac0020393870000202d2c2b6001ff3020c2002026aae2400201e872040020393870000203814572002002c88a8002029c33a600201e8720400202eee7d200203062034002004ecbd00020393870000202aee4ac0020393870000203062034002023bc4a6001fc80224c0020113ccca002039387000020393870000200853e12002039387000020113ccca0020393870000202d2c2b6002000876ae00202f4f94200202ac34200020393870000202d2c2b6001ff3020c2002026aae2400201e872040020393870000203938700002000876ae002026aae2400201f1522a002030e37d80020393870000200853e1200202f4f94200201e87204002030e37d8002030a3faa002039387000020393870000202ac3420002039387000 + (0x1fc6c7900001fc6c7900001fc6c7900001fc80224c001ff130138001feab1802001fc6c7900001fc9aa2a8001fc8e858c0020113ccca002035e287c00202012dd8001fc6c7900001fc8e858c002005e45380020393870000203814572002004ecbd0001fc80224c0020113ccca002039387000020393870000200853e1200203938700001ff130138002035e287c0020381457200200853e12002037e3aaa00202f743da001feab180200202012dd8002004ecbd00020393870000202f743da00203938700001fc6c7900001fc9aa2a8001fc8e858c0020113ccca002035e287c00202012dd8001fc9aa2a8001fc6c79000020019880a00203938700002039387000020087a590001fc8e858c0020019880a002024f781800202d2c2b6002002c88a8002039387000020113ccca0020393870000202d2c2b6002000876ae00202f4f94200202ac3420002035e287c00203938700002002c88a800202f4f942002020d4662002031e444c00202012dd80020087a5900020 <<< 3200)) <<< 3200)) <<< 3200)) <<< 3200)) <<< 3200))
def w33 : ℕ := (0x80e4e1c00000000000000000000000000000000000202eee7d280e4e1c02039387000000000000000000000000000000000000000000001fc8e858c00000000000000000808ef12980000000080e4e1c0000000000000000000000000008013b2f4000000000000000002030a3faa00000000202ac34207f1b1e40000000000000000000000000000000000020113ccca0000000000000000080a970ad800000000000000000000000000000000000000000080e4e1c0000000000000000001fc6c7900000000000000000007f200893000000000000000002029c33a6808351988000000008021e96400000000000000000000000000000000000000000007f26a8aa20393870000000000201f6e7bc00000000000000000000000002037e3aaa00000000202012dd800000000201e872047fc2b6eb800000000000000001fc6c79000000000000000000080e4e1c000000000000000000000000000000000000000000007faac60080000000000000000000000000000000000000000007f1b1e402030e37d800000000000000000 + ((0xa80000000000000000000000000000000000000000000000000000000000000000000080c1880d000000000000000000000000000000000000000000080e0515c800000000000000000000000007fcc0830a02f4f9420000000000000000000000000000000000000000000000000000000000000000000080e4e1c0000000000000000000000000000000000000000000080214f8480000000000000000000000000809aab890000000000000000000000000000000000000000000000000002024f781880e4e1c000000000000000000000000000000000000000000000000000020393870080abb92b2031e444c00000000000000000807c548a8000000008017914e2035e287c0000000000000000080e4e1c0202d2c2b6000000000000000000000000000000000080bdd0f68000000000000000000000000080e4e1c00000000007fc4c04e0000000000000000000000000080e4e1c000000000000000000000000000000000002000876ae0000000000000000000000000000000000000000000000000008006620280000000 + (0x8064710aa002c88 <<< 3200)) <<< 3200))
def w43 : ℕ := (0x809f35e800000000000000000000000000000000002039387007f6aa0772027ddfee0000000000000000000000000000000000000000001fe1f4d8c0000000000000000080e4e1c00000000007f1b1e400000000000000000000000000080342288000000000000000002027bb554000000002039387007fa093d800000000000000000000000000000000001fc96c8440000000000000000080e4e1c00000000000000000000000000000000000000000000807ad7c3800000000000000001fe1ac732000000000000000007f8466d3000000000000000002029049fc80e4e1c0000000000803645ae00000000000000000000000000000000000000000007f9aa21520293c56800000000202bd418c0000000000000000000000000201749e1c000000002009ab306000000002039387007f1b1e40000000000000000001fd38369a000000000000000007fe10f20800000000000000000000000000000000000000000080e4e1c000000000000000000000000000000000000000000007f1b1e402030f19b600000000000000000 + ((0x960000000000000000000000000000000000000000000000000000000000000000000080bf115000000000000000000000000000000000000000000007f6cecff8000000000000000000000000080357169a02544db00000000000000000000000000000000000000000000000000000000000000000000080a3868580000000000000000000000000000000000000000007ff152dd0000000000000000000000000080a27ac58000000000000000000000000000000000000000000000000001fd9a0af47f5a0c268000000000000000000000000000000000000000000000000002024b561480e4e1c02035948700000000000000000080c973110000000007f56e6c31fcc30dcc000000000000000007fad06cc9fe2df2b40000000000000000000000000000000000806389760000000000000000000000000080dad5d48000000007faa21aa000000000000000000000000007f28152e800000000000000000000000000000000020031556a0000000000000000000000000000000000000000000000000007f56ddf000000000 + (0x7fd42b98a000459 <<< 3200)) <<< 3200))
def wt (m k z : ℕ) : ℤ :=
  match m, k with
  | 2, 1 => 43046721 * ((bits 34 w21 (z % 19) : ℤ) - 8589934592)
  | 3, 1 => 43046721 * ((bits 34 w31 (z % 19) : ℤ) - 8589934592)
  | 4, 1 => 43046721 * ((bits 34 w41 (z % 19) : ℤ) - 8589934592)
  | 2, 2 => 43046721 * ((bits 34 w22 (z % 49) : ℤ) - 8589934592)
  | 3, 2 => 43046721 * ((bits 34 w32 (z % 49) : ℤ) - 8589934592)
  | 4, 2 => 43046721 * ((bits 34 w42 (z % 49) : ℤ) - 8589934592)
  | 3, 3 => 43046721 * ((bits 34 w33 (z % 193) : ℤ) - 8589934592)
  | 4, 3 => 43046721 * ((bits 34 w43 (z % 193) : ℤ) - 8589934592)
  | _, _ => 0
def bias (k m : ℕ) : ℤ := if k ≤ m ∧ 2 ≤ m then 369768517790072832 else 0
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 6000 in
private def check1Result : PLift (TableOK 5 1 h1 43046721 (bias 1) wt) := ⟨tab_sound (by decide +kernel)⟩
theorem check1 : TableOK 5 1 h1 43046721 (bias 1) wt := check1Result.down
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 6000 in
private def check2Result : PLift (TableOK 5 2 h2 43046721 (bias 2) wt) := ⟨tab_sound (by decide +kernel)⟩
theorem check2 : TableOK 5 2 h2 43046721 (bias 2) wt := check2Result.down
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 6000 in
private def check3Result : PLift (TableOK 5 3 h3 43046721 (bias 3) wt) := ⟨tab_sound (by decide +kernel)⟩
theorem check3 : TableOK 5 3 h3 43046721 (bias 3) wt := check3Result.down
end MincCert.T5

-- Sorted profiles, residual sums and the two line directions.

open Finset
namespace MincCert

def place (x : ℕ) : Vec → Vec
  | [] => [x]
  | y :: ys => if y ≤ x then x :: y :: ys else y :: place x ys

def desc : Vec → Vec
  | [] => []
  | x :: xs => place x (desc xs)

def Desc (l : Vec) := l.Pairwise (fun a b => b ≤ a)

lemma place_perm (x : ℕ) (l : Vec) : (place x l).Perm (x::l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons y ys ih =>
    rw [place]
    split
    · exact List.Perm.refl _
    · exact (ih.cons y).trans (List.Perm.swap _ _ _)

lemma desc_perm (l : Vec) : (desc l).Perm l := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons x xs ih => exact (place_perm x _).trans (ih.cons x)

lemma place_spec (x : ℕ) (l : Vec) (hd : Desc l) : Desc (place x l) := by
  induction l with
  | nil => simp [place, Desc]
  | cons y ys ih =>
    obtain ⟨hy, ht⟩ := List.pairwise_cons.mp hd
    rw [place]
    split
    next h =>
      refine List.pairwise_cons.mpr ⟨?_,hd⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact h
      · exact le_trans (hy z hz) h
    next h =>
      refine List.pairwise_cons.mpr ⟨?_,ih ht⟩
      intro z hz
      rcases List.mem_cons.mp ((place_perm x ys).mem_iff.mp hz) with rfl | hz
      · exact le_of_not_ge h
      · exact hy z hz

lemma desc_spec (l : Vec) : Desc (desc l) := by
  induction l with
  | nil => simp [desc, Desc]
  | cons x xs ih => exact place_spec _ _ ih

lemma desc_eq {l t : Vec} (ht : Desc t) (h : l.Perm t) : desc l = t :=
  List.Perm.eq_of_pairwise (le := fun a b => b ≤ a)
    (by intros; omega) (desc_spec l) ht ((desc_perm l).trans h)

lemma desc_perm_eq {l t : Vec} (h : l.Perm t) : desc l = desc t :=
  desc_eq (desc_spec t) (h.trans (desc_perm t).symm)

lemma sorted_order {α : Type} (l : List α) (v : α → ℕ) :
    ∃ j : List α, j.Perm l ∧ Desc (j.map v) := by
  let cmp := fun a b => decide (v b ≤ v a)
  refine ⟨l.mergeSort cmp, List.mergeSort_perm _ _, List.pairwise_map.mpr ?_⟩
  exact (List.pairwise_mergeSort (le := cmp) (by simp [cmp]; intros; omega)
    (by simp [cmp]; intros; omega) l).imp (by simp [cmp])

variable {n : ℕ}

lemma ordered (v : Fin n → ℕ) (S : Sub n) :
    ∃ l : List (Fin n), l.Nodup ∧ l.toFinset = S ∧ Desc (l.map v) := by
  obtain ⟨j,hj,hd⟩ := sorted_order S.toList v
  exact ⟨j,hj.nodup_iff.mpr S.nodup_toList,
    by ext i; rw [List.mem_toFinset, hj.mem_iff, mem_toList],hd⟩

lemma listing_order (v : Fin n → ℕ) :
    ∃ l : List (Fin n), Listing l ∧ Desc (l.map v) := by
  obtain ⟨l,h,h',hd⟩ := ordered v univ
  exact ⟨l,⟨h,h'⟩,hd⟩

lemma Listing.mem {l : List (Fin n)} (hl : Listing l) (i : Fin n) : i ∈ l := by
  rw [← List.mem_toFinset, hl.full]
  exact mem_univ i

lemma Listing.perm {l r : List (Fin n)} (hl : Listing l) (hr : Listing r) : l.Perm r :=
  (List.perm_ext_iff_of_nodup hl.nodup hr.nodup).mpr fun i => ⟨fun _ => hr.mem i, fun _ => hl.mem i⟩

lemma Listing.take {l : List (Fin n)} (hl : Listing l) (v : Fin n → ℕ)
    {k : ℕ} (hk : k ≤ n) :
    ∃ S : Sub n, S.card = k ∧ ((l.map v).take k).sum = ∑ i ∈ S, v i := by
  have hd := hl.nodup.sublist (List.take_sublist k l)
  refine ⟨(l.take k).toFinset, ?_, ?_⟩
  · rw [List.toFinset_card_of_nodup hd, List.length_take, hl.length, min_eq_left hk]
  · rw [← List.map_take, key_sum _ hd]

def topSum (k : ℕ) (xs : Vec) : ℕ := ((desc xs).take k).sum

lemma Listing.top {l : List (Fin n)} (hl : Listing l) (v : Fin n → ℕ)
    {k : ℕ} (hk : k ≤ n) :
    ∃ S : Sub n, S.card = k ∧ topSum k (l.map v) = ∑ i ∈ S, v i := by
  obtain ⟨j,hj,hd⟩ := listing_order v
  rw [topSum, desc_eq hd ((hl.perm hj).map v)]
  exact hj.take v hk

def parts : ℕ → ℕ → ℕ → List Vec
  | 0, _, t => if t == 0 then [[]] else []
  | m+1, u, t => (List.range (min t u + 1)).flatMap fun x =>
    if t ≤ (m+1)*x then (parts m x (t-x)).map (x :: ·) else []

lemma mem_parts {xs : Vec} {m u t : ℕ} (hm : xs.length = m) (hu : ∀ x ∈ xs, x ≤ u)
    (ht : xs.sum = t) (hd : Desc xs) : xs ∈ parts m u t := by
  subst m t
  induction xs generalizing u with
  | nil => simp [parts]
  | cons x xs ih =>
    obtain ⟨hx, hd⟩ := List.pairwise_cons.mp hd
    have hb := List.sum_le_card_nsmul xs x hx
    rw [smul_eq_mul] at hb
    have hc := hu x (by simp)
    rw [List.length_cons, List.sum_cons, parts]
    refine List.mem_flatMap.mpr ⟨x, List.mem_range.mpr (by omega), ?_⟩
    rw [if_pos (show x + xs.sum ≤ (xs.length+1)*x by rw [add_mul, one_mul]; omega),
      Nat.add_sub_cancel_left]
    exact List.mem_map.mpr ⟨xs, ih hx hd, rfl⟩

lemma slice_mem {d : ℕ} (A : Mat n) (hr : ∀ i, ∑ j, A i j = d)
    (hc : ∀ j, ∑ i, A i j = d) (S : Sub n)
    {l : List (Fin n)} (hl : Listing l) (hd : Desc (l.map (slice A S))) :
    l.map (slice A S) ∈ parts n d (S.card*d) := by
  apply mem_parts (by simp [hl.length]) _ (by rw [hl.sum, slice_total A hc]) hd
  intro x hx
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  exact le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ S)
    fun _ _ _ => Nat.zero_le _) (hr i).le

end MincCert

open Finset
namespace MincCert
variable {n d r b q : ℕ}

def Cut (d q : ℕ) (A : Mat n) : Prop :=
  ∀ S R : Sub n, S.card = 4 → R.card = 4 → (∑ i ∈ R, slice A S i) + q ≤ 4*d

lemma Cut.flip {A : Mat n} (h : Cut d q A) : Cut d q A.transpose := by
  intro S R hS hR
  have he : (∑ i ∈ R, slice A.transpose S i) = ∑ j ∈ S, slice A R j :=
    sum_comm (f := fun i j => A j i)
  rw [he]
  exact h R S hR hS

lemma cut_zero (A : Mat n) (hc : ∀ j, ∑ i, A i j = d) : Cut d 0 A := by
  intro S R hS _
  have e := slice_total A hc S
  rw [hS] at e
  rw [add_zero, ← e]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ R) fun _ _ _ => Nat.zero_le _

def shape (n d r b q m : ℕ) (xs : Vec) : Bool :=
  (m != 4 || (xs.take 4).sum + q ≤ 4*d) &&
  (m > r || (xs.map (fun x => x-m)).sum ≤ b) &&
  topSum r (xs.map (pressure n d m)) ≤ b

lemma shape_ok (hn : 4 ≤ n) (hR : r ≤ n) (A : Mat n)
    (hr : ∀ i, ∑ j, A i j = d) (ha : Budget r b A) (ht : Budget r b A.transpose)
    (hq : Cut d q A) (S : Sub n) {l : List (Fin n)} (hl : Listing l) :
    shape n d r b q S.card (l.map (slice A S)) = true := by
  simp only [shape, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq,
    List.map_map, Function.comp_def]
  refine ⟨⟨?_,?_⟩,?_⟩
  · by_cases h : S.card = 4
    · obtain ⟨R,hR',e⟩ := hl.take (slice A S) hn
      exact Or.inr (by rw [e]; exact hq S R h hR')
    · exact Or.inl h
  · by_cases h : S.card ≤ r
    · exact Or.inr (by rw [hl.sum]; exact slice_cost A ht hR S h)
    · exact Or.inl (by omega)
  · obtain ⟨R,hR',e⟩ := hl.top (fun i => pressure n d S.card (slice A S i)) hR
    rw [e]
    exact (sum_le_sum (fun i _ => slice_pressure A hr S i)).trans (ha R hR')

def sliceTest (n d r b q : ℕ) (c : Cert) (lo : Coeff) (m : ℕ) : Bool :=
  (parts n d (m*d)).all fun xs =>
    !shape n d r b q m xs || decide (lo m (key xs) ≤ resL n d c m xs)

structure SliceOK (n d r b q : ℕ) (c : Cert) (lo : Coeff) : Prop where
  test : ∀ m, 2 ≤ m → m ≤ 4 → sliceTest n d r b q c lo m = true

lemma key_full {l : List (Fin n)} (hl : Listing l) (s : Fin n → ℕ) :
    key (l.map s) = hist univ s := by
  rw [key, List.map_map, hl.sum]
  rfl

lemma residual_bound {c : Cert} {lo : Coeff}
    (h : SliceOK n d r b q c lo) (hn : 4 ≤ n) (hR : r ≤ n) (A : Mat n)
    (hr : ∀ i, ∑ j, A i j = d) (hc : ∀ j, ∑ i, A i j = d)
    (ha : Budget r b A) (ht : Budget r b A.transpose) (hq : Cut d q A)
    (S : Sub n) (h2 : 2 ≤ S.card) (h4 : S.card ≤ 4) :
    lo S.card (hist univ (slice A S)) ≤ residual d c.scale c.cf c.w S.card (slice A S) := by
  obtain ⟨l,hl,hd⟩ := listing_order (slice A S)
  have hh := List.all_eq_true.mp (h.test S.card h2 h4) _ (slice_mem A hr hc S hl hd)
  simpa only [shape_ok hn hR A hr ha ht hq S hl, Bool.not_true, Bool.false_or,
    decide_eq_true_eq, resL_eq hl, key_full hl] using hh

end MincCert

namespace MincCert.T0
def cf (k j : ℕ) : ℤ :=
  match k, j with
  | 2, 0 => -3014098944
  | 2, 1 => -4096000000
  | 2, 2 => 512000000
  | 2, 3 => -64000000
  | 2, 4 => 8000000
  | 2, 5 => -1000000
  | 3, 0 => 4096000000
  | 3, 1 => 512000000
  | 3, 2 => -64000000
  | 3, 3 => -8000000
  | 3, 4 => -1000000
  | 4, 0 => 15939072
  | 4, 1 => -64000000
  | 4, 2 => 8000000
  | 4, 3 => -1000000
  | 5, 0 => 11815232
  | 5, 1 => 625232
  | 5, 2 => -1000000
  | 6, 0 => 6952
  | 6, 1 => -1000000
  | 7, 0 => 303
  | _, _ => 0
def kind (x : ℕ) : ℕ := (if x < 548 then (if x < 323 then 0 else 1) else (if x < 773 then 2 else (if x < 4148 then 4 else 3)))
def mu (k x : ℕ) : ℤ :=
  match k with
  | 2 => (if x < 257 then (if x < 17 then 2097135222784 else (if x < 32 then 2097135222784 else 2089237348352)) else (if x < 4097 then (if x < 272 then 2097114251264 else 2094631223296) else (if x < 65537 then 2097152000000 else 2097118445568)))
  | 1 => (if x < 256 then (if x < 16 then -109967204069376 else -99396725731328) else (if x < 4096 then -95767298846720 else (if x < 65536 then -109935885348864 else -99085424586752)))
  | _ => 0
def col (k x : ℕ) : ℤ :=
  match k with
  | 2 => (if x < 272 then (if x < 32 then (if x < 17 then 2097152000000 else 2097152000000) else (if x < 257 then 2097152000000 else 1617420091392)) else (if x < 4097 then (if x < 512 then -177842683904 else 865951809536) else (if x < 4112 then 2097152000000 else 2097152000000)))
  | _ => 0
def cert : Cert := ⟨209715200, cf, wt, kind, mu, col⟩
def r2 : ℕ := (0x7dad2aa0000000786bda9000000000000000000000000000085b0d7600000000000000000000000000000000000000000081d098700000000000000000000000000000000000000000075f48f99d1666d0000000485c8830000000000000000000005e3b659763d0d7000000000000000000000000000000000000000000701b0dc5b7baea000000000000000000000000000000000000000000abc90180000000000000000000007621a20000000000000004871e1f0000000000000000000000000000000000000000000000000000000000000000000000000000056776f2000000000000009c2241900000000000000000000081e57200000000000000076ae5a30000000000000000000000000000000000000000000000000000000000000008d4f31200000000000000000000000000006e229390000000000000000000006f51c090000000000000000000000000000000000000000000000000000000000000000000000000000000000008ec99da1e4fa710000000 + ((0x26dd71ec79300000000000000000000000000000000000000000084bfd6b0000000000000000000000000000000000000000007ce235c0000000000000000000000000000000000000000006a6ec420000000000000000000000000000000000000000000000000742b4d20000000000000000000000000000851d2960000000000000000000000000000000000000000007afbcc0000000038a3fde9b3d72f00000000000000000000000000000000000000000000000000000000000000075d33760000000675c69b00000000000000000000000000000000000000000087e16cd000000000000008a701e6000000000000007c6810079e7dbb0000000000000000000000000000000000096c971100000000000000000000000000000000000000000000000000000000766f62000000000000000000000000000004a3544b5452f4566330a20000000000000000000000000000000000099675d70000000000000000000000000000000000000000008225544000000046a5b420000000000000000000000000000752ea9800000 + (0x76fcee500000000000000000000000000000000000000000071614fa000000000000000000000000000000000001ce02047de <<< 3200)) <<< 3200))
def lo (k x : ℕ) : ℤ :=
  match k with
  | 2 => 2097152 * ((bits 28 r2 (x % 247) : ℤ) - 134217728)
  | _ => 0
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8000 in
private def slice2Result : PLift (sliceTest 8 6 3 3 0 cert lo 2 = true) := ⟨by decide +kernel⟩
lemma slice2 : sliceTest 8 6 3 3 0 cert lo 2 = true := slice2Result.down
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8000 in
private def slice3Result : PLift (sliceTest 8 6 3 3 0 cert lo 3 = true) := ⟨by decide +kernel⟩
lemma slice3 : sliceTest 8 6 3 3 0 cert lo 3 = true := slice3Result.down
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8000 in
private def slice4Result : PLift (sliceTest 8 6 3 3 0 cert lo 4 = true) := ⟨by decide +kernel⟩
lemma slice4 : sliceTest 8 6 3 3 0 cert lo 4 = true := slice4Result.down
theorem slices : SliceOK 8 6 3 3 0 cert lo := by
  constructor
  intro k h h'
  rcases (show k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl
  · exact slice2
  · exact slice3
  · exact slice4

end MincCert.T0

namespace MincCert.T1
def cf (k j : ℕ) : ℤ :=
  match k, j with
  | 2, 0 => -5314410000000
  | 2, 1 => 590490000000
  | 2, 2 => -65610000000
  | 2, 3 => 7290000000
  | 2, 4 => -810000000
  | 2, 5 => 90000000
  | 2, 6 => -10000000
  | 3, 0 => -129397144248
  | 3, 1 => -65610000000
  | 3, 2 => 7290000000
  | 3, 3 => -810000000
  | 3, 4 => 90000000
  | 3, 5 => -10000000
  | 4, 0 => -65610000000
  | 4, 1 => -302722353
  | 4, 2 => -810000000
  | 4, 3 => 78026022
  | 4, 4 => -10000000
  | 5, 0 => -415568637
  | 5, 1 => -810000000
  | 5, 2 => 62604117
  | 5, 3 => -10000000
  | 6, 0 => -810000000
  | 6, 1 => 116442
  | 6, 2 => -10000000
  | 7, 0 => 11133
  | 7, 1 => -10000000
  | 8, 0 => -10000000
  | _, _ => 0
def kind (x : ℕ) : ℕ := (if x < 789 then (if x < 339 then 0 else (if x < 564 then 1 else 2)) else (if x < 4164 then 4 else (if x < 4389 then 3 else 5)))
def mu (k x : ℕ) : ℤ :=
  match k with
  | 2 => (if x < 512 then (if x < 32 then (if x < 17 then 430464498056577 else 430464885477066) else (if x < 257 then 429613636569291 else (if x < 272 then 430465358990997 else 429373823286600))) else (if x < 65537 then (if x < 4097 then 429039436357872 else (if x < 4112 then 430464713290182 else 430464756336903)) else (if x < 65552 then 374041998580410 else (if x < 1048577 then 374145181570647 else 430466047738533))))
  | 1 => (if x < 4096 then (if x < 16 then -18419412672769950 else (if x < 256 then -22661903049072912 else -26229604236251544)) else (if x < 65536 then -31322365273038132 else (if x < 1048576 then -28666101642280389 else -32391596899938654)))
  | _ => 0
def col (k x : ℕ) : ℤ :=
  match k with
  | 2 => (if x < 272 then (if x < 32 then (if x < 17 then 430467210000000 else 430467210000000) else (if x < 257 then -430467210000000 else 124176919115421)) else (if x < 4097 then (if x < 512 then -430467210000000 else 362604527857431) else (if x < 4112 then 430467210000000 else (if x < 4352 then 430467210000000 else 430467210000000))))
  | _ => 0
def cert : Cert := ⟨4304672100, cf, wt, kind, mu, col⟩
def r2 : ℕ := (0x2169c9c7486e2386fc0000000000000000000000000840f74abde3f2a8147ec96ad5800000000000000001afdd3e57000000001ffc3ecac00000000000000000000000000000000000000000020c5d7b280000000000000000000000000000000000000000000000000007dfc275b40000000000000000000000000857de71ac0000000000000000000000000000000000000000000000000000000000000000000000000000800d036380000000000000000000000000000000000000000000000000000000000083131465000000000000000000000000000000000000000000000000000000000000000000000000000007cc59f17000000000000000000000000000000000021b8f8a9f7d676acd1ed0f4b5781d010c5c0000000000000000000000000000000001e34126b1000000001e4d1a9000000000000000000000000000000000000000000000000000000000000021191d81e79b797fc40000000081b4d40b00000000000000000000000000000000001fa05c7c0000000001d759238f00000000000000000 + ((0x213863fe0000000000000000000000000017dc6a0e34f2f0ba1c0000000000000000000000000000000001f0a402590000000000000000000000000000000000000000000000000000000000020b8f091800000000000000000000000000000000000000000000000000000000000000000000000000001e53772e5000000000000000000000000000000000080b0d4f6c0000000000000000208369fb800000000000000000000000000000000007c7dc40ec00000000000000000000000000000000000000000000000000000000000000000000000000007d4d0e0b20b92c62d000000002097d217700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f1ae1b9d0000000000000000000000000225787ac48c92d3f4c00000000000000000000000000000000000000000080be789e400000000000000001c23d10b268aba1ea800000000000000000000000000000000000000000 + ((0x1fa69f93f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000085a465691d968c916756765289f3ce46d200000000000000000000000000000000008333cbd98000000007219b4bbc0000000000000000000000000000000000000000000000000000000000082c0fb61c000000006f57ec560000000000000000020f2de819801ccf7b0000000008254b0d3c0000000000000000000000000000000001f7163dd4000000001efdd50650000000000000000081051da04000000000000000000000000000000000206c03a0f00000000000000000829d5df5800000000000000000000000007aafeb6d80000000000000000000000000000000000000000008070e972400000000000000000000000000000000000000000000000000000000000840dcef480000000000000000000000000000000000000000 + ((0x5fbd6da09ff54000000007e58eaa5400000000000000000000000000000000020772ccb2000000001a700f2fe000000000000000000000000000000000000000000000000000000000001f886442800000000000000000000000000000000000000000000000000000000000205aa16e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000085818c5b6279f05660000000000000000000000000000000000000000001ea85a88200000000000000000000000001808c3b0d00000000000000000000000000000000000000000000000000081667ef3a0f4b577a00000000000000000000000002238b09ed8ae5e36040000000000000000000000000000000000000000008283a8e8c00000000000000001d7c027c8000000000000000007e72b8ee1fb923877000000000000000007680d5dc6163fa551000000000000000000000000000000000000000000205a4de4980f282718000000000000000000000000000000000000000 + (0x830c8b37c000000000000000020b056ac900000000000000000000000000000000007f2e08bdc000000000000000000000000081f4adecc00000000000000000000000000000000000000000027fb408b80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007f92f17b800000000000000000000000000000000020dda4558000000000000000000000000019dc459ef00000000000000000000000000000000000000000020263 <<< 3200)) <<< 3200)) <<< 3200)) <<< 3200))
def lo (k x : ℕ) : ℤ :=
  match k with
  | 2 => 43046721 * ((bits 34 r2 (x % 427) : ℤ) - 8589934592)
  | _ => 0
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8000 in
private def slice2Result : PLift (sliceTest 9 7 3 4 0 cert lo 2 = true) := ⟨by decide +kernel⟩
lemma slice2 : sliceTest 9 7 3 4 0 cert lo 2 = true := slice2Result.down
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8000 in
private def slice3Result : PLift (sliceTest 9 7 3 4 0 cert lo 3 = true) := ⟨by decide +kernel⟩
lemma slice3 : sliceTest 9 7 3 4 0 cert lo 3 = true := slice3Result.down
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8000 in
private def slice4Result : PLift (sliceTest 9 7 3 4 0 cert lo 4 = true) := ⟨by decide +kernel⟩
lemma slice4 : sliceTest 9 7 3 4 0 cert lo 4 = true := slice4Result.down
theorem slices : SliceOK 9 7 3 4 0 cert lo := by
  constructor
  intro k h h'
  rcases (show k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl
  · exact slice2
  · exact slice3
  · exact slice4

end MincCert.T1

namespace MincCert.T2
def cf (k j : ℕ) : ℤ :=
  match k, j with
  | 2, 0 => -65536000000
  | 2, 1 => -8192000000
  | 2, 2 => -1024000000
  | 2, 3 => -128000000
  | 2, 4 => 16000000
  | 2, 5 => -2000000
  | 3, 0 => 8192000000
  | 3, 1 => 511938560
  | 3, 2 => -128000000
  | 3, 3 => 16000000
  | 3, 4 => -2000000
  | 4, 0 => 405810688
  | 4, 1 => -128000000
  | 4, 2 => 16000000
  | 4, 3 => -2000000
  | 5, 0 => 128000000
  | 5, 1 => -16000000
  | 5, 2 => -2000000
  | 6, 0 => -2316728
  | 6, 1 => -2000000
  | 7, 0 => 686233
  | _, _ => 0
def kind (x : ℕ) : ℕ := (if x < 533 then (if x < 308 then 0 else 1) else (if x < 4133 then 2 else 3))
def mu (k x : ℕ) : ℤ :=
  match k with
  | 2 => (if x < 257 then (if x < 17 then 4194119450624 else (if x < 32 then 4194297708544 else 4049696980992)) else (if x < 272 then -3145375678464 else (if x < 4097 then -3236849254400 else 4194297708544)))
  | 3 => (if x < 48 then (if x < 18 then 4194213822464 else (if x < 33 then 4183736451072 else 4194226405376)) else (if x < 273 then (if x < 258 then 4194304000000 else 4194301902848) else (if x < 4098 then 4193513373696 else 4194226405376)))
  | 1 => (if x < 256 then (if x < 16 then -261503646414016 else -333176134652096) else (if x < 4096 then -320050624785600 else -424940947048640))
  | _ => 0
def col (k x : ℕ) : ℤ :=
  match k with
  | 2 => (if x < 272 then (if x < 32 then (if x < 17 then 4194304000000 else 4194304000000) else (if x < 257 then 4194304000000 else -4194304000000)) else (if x < 4097 then (if x < 512 then -4194304000000 else -4194304000000) else (if x < 4112 then 4194304000000 else 4194304000000)))
  | 3 => (if x < 288 then (if x < 48 then (if x < 18 then 4194304000000 else (if x < 33 then 4194304000000 else -2452189347840)) else (if x < 258 then 440494194688 else (if x < 273 then 4194304000000 else 2401880768512))) else (if x < 4098 then (if x < 513 then 3775781666816 else (if x < 528 then 4194304000000 else 4194304000000)) else (if x < 4113 then 4194304000000 else (if x < 4128 then 568659542016 else 231628341248))))
  | _ => 0
def cert : Cert := ⟨2097152000, cf, wt, kind, mu, col⟩
def r2 : ℕ := 0x7f6da5e6000000020d1f7a00000000000000000000000000000000000000007986b06e00000001e950fd20000000077d3d0c6e9ecc81400000003d3c43c800000000fa7bf92c0000000000000000000000000000001f8da4168000000081273a560000000000000004042ff4b00000000fefd73ec0000000000000000000000000000000000000000000000c1b99848000000000000000000000000000000000000001f2c29ad800000007d8c31de00000001e7caf3a3ef124e00000000000000001d6f594e00000000000000000000000000000003c9f2a489a7ddb44f8f08ff800000003e56631d00000000f2930cd5d19c03380000000000000000000000000000000000000000000001034e0eb800000004414f01500000000000000000000000000000008b0ace680000000000000000000000000000000000000000000000000000007599784400000000000000000000000
def r3 : ℕ := (0x8d669754f6dcd200000000000000000880654c51756d318000000000000000928c3bd0fd27c5299545248000000008bf66eb101d2ec480000000000000000000000000000000000000000000000000000010bc20bd1c74ba56000000000000000103c9d2a00000000000000000000000000000000000000000000000000000010c743ff9e9b5086000000007c24bf5c00000000000000000000000000000000000000000000000000000000000001116ec4f9e8de45c000000000000000000000000000000000000000000000011e2887a9eb75af30000000000000000f0ed7fa8000000000000000000000012d2eca2204881ff0000000000000000000000020e1be99000000000000000000000000000000000000000000000012614dac21d35075000000000000000000000001c0ee75d000000000000000000000000000000043cc1170000000000000000205fb8290000000000000000000000023d3c24d00000000000000000000000000000000000000000000000000000024c0d627 + (0x3f2e5c04000000000000000000000004336a5d00000000000000002595755b0000000000000000000000024ada8b448bad514765f42580000000271e9e1300000000000000000000000268e11f6485fa0c0000000000000000000000004508a2a284fd6a24000000000000000481f141095ca2540000000000000000476533fe858464e00000000000000004c2c0624000000000000000000000004a548de288662e65180d61f000000000000000084f3e2fc0000000000000000000000000000000000000000000000000000008b8302dcfdcb7aa0000000045dc1378926f9b400000000000000000000000000000000000000000000000481f374287471b9100d4a0a80000000000000 <<< 3200))
def lo (k x : ℕ) : ℤ :=
  match k with
  | 2 => 2097152 * ((bits 31 r2 (x % 89) : ℤ) - 1073741824)
  | 3 => 2097152 * ((bits 31 r3 (x % 172) : ℤ) - 1073741824)
  | _ => 0
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8000 in
private def slice2Result : PLift (sliceTest 8 5 4 3 0 cert lo 2 = true) := ⟨by decide +kernel⟩
lemma slice2 : sliceTest 8 5 4 3 0 cert lo 2 = true := slice2Result.down
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8000 in
private def slice3Result : PLift (sliceTest 8 5 4 3 0 cert lo 3 = true) := ⟨by decide +kernel⟩
lemma slice3 : sliceTest 8 5 4 3 0 cert lo 3 = true := slice3Result.down
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8000 in
private def slice4Result : PLift (sliceTest 8 5 4 3 0 cert lo 4 = true) := ⟨by decide +kernel⟩
lemma slice4 : sliceTest 8 5 4 3 0 cert lo 4 = true := slice4Result.down
theorem slices : SliceOK 8 5 4 3 0 cert lo := by
  constructor
  intro k h h'
  rcases (show k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl
  · exact slice2
  · exact slice3
  · exact slice4

end MincCert.T2

namespace MincCert.T3
def cf (k j : ℕ) : ℤ :=
  match k, j with
  | 2, 0 => -531441000000000
  | 2, 1 => 59049000000000
  | 2, 2 => -6561000000000
  | 2, 3 => 729000000000
  | 2, 4 => -81000000000
  | 2, 5 => 9000000000
  | 2, 6 => -1000000000
  | 3, 0 => 59049000000000
  | 3, 1 => -6561000000000
  | 3, 2 => -729000000000
  | 3, 3 => -81000000000
  | 3, 4 => 9000000000
  | 3, 5 => -1000000000
  | 4, 0 => -6561000000000
  | 4, 1 => -729000000000
  | 4, 2 => -81000000000
  | 4, 3 => 8703697905
  | 4, 4 => -1000000000
  | 5, 0 => -126428733522
  | 5, 1 => -81000000000
  | 5, 2 => 7422405057
  | 5, 3 => -1000000000
  | 6, 0 => -81000000000
  | 6, 1 => 400030479
  | 6, 2 => -1000000000
  | 7, 0 => -67647078
  | 7, 1 => -1000000000
  | 8, 0 => -1000000000
  | _, _ => 0
def kind (x : ℕ) : ℕ := (if x < 774 then (if x < 324 then 0 else (if x < 549 then 1 else 2)) else (if x < 4149 then 4 else (if x < 4374 then 3 else 5)))
def mu (k x : ℕ) : ℤ :=
  match k with
  | 2 => (if x < 4112 then (if x < 257 then (if x < 17 then 43046717470168878 else (if x < 32 then 43046721000000000 else 43046719062897555)) else (if x < 512 then (if x < 272 then 43046721000000000 else 43045853092011198) else (if x < 4097 then 43043740445037960 else 43046721000000000))) else (if x < 65552 then (if x < 4352 then 43042996640745801 else (if x < 65537 then 43041730938008238 else 43046721000000000)) else (if x < 1048577 then (if x < 65792 then 43045919814428748 else 43038597351953043) else (if x < 1048592 then 43046721000000000 else 43046721000000000))))
  | 3 => (if x < 4098 then (if x < 258 then (if x < 33 then (if x < 18 then 43046101213311042 else 43046716135720527) else (if x < 48 then 43046493584172957 else 43046696764696077)) else (if x < 288 then (if x < 273 then 43046721000000000 else 43046718374150019) else (if x < 513 then 43042790662185816 else (if x < 528 then 43045779697351893 else 43040470099550148)))) else (if x < 65553 then (if x < 4128 then (if x < 4113 then 43046721000000000 else 43046321009868468) else (if x < 4353 then 43045049495823570 else (if x < 65538 then 43046260486178742 else 31472726094734265))) else (if x < 65793 then (if x < 65568 then 31471961455829142 else 31467997627666020) else (if x < 1048578 then 31472090768179026 else (if x < 1048593 then 29638223141668110 else 29638278241470990)))))
  | 1 => (if x < 4096 then (if x < 16 then -5373297640144641789 else (if x < 256 then -5384052594350746191 else -5163604682445173655)) else (if x < 65536 then -5512995632447432865 else (if x < 1048576 then -4302022976889351588 else -4940767461087912204)))
  | _ => 0
def col (k x : ℕ) : ℤ :=
  match k with
  | 2 => (if x < 272 then (if x < 32 then (if x < 17 then 43046721000000000 else 43046721000000000) else (if x < 257 then 43046721000000000 else 17501949082570068)) else (if x < 4097 then (if x < 512 then 43046721000000000 else -43046721000000000) else (if x < 4112 then 43046721000000000 else (if x < 4352 then 43046721000000000 else 43046721000000000))))
  | 3 => (if x < 513 then (if x < 48 then (if x < 18 then 43046721000000000 else (if x < 33 then 43046721000000000 else 36796966798234788)) else (if x < 273 then (if x < 258 then 36388479502257714 else 41096004039409167) else (if x < 288 then 43046721000000000 else 24189690971727585))) else (if x < 4113 then (if x < 768 then (if x < 528 then 27480960954057033 else -5329456846870977) else (if x < 4098 then -32509217612614797 else 25616300200052535)) else (if x < 4353 then (if x < 4128 then 43046721000000000 else 43046721000000000) else (if x < 4368 then 38461776391661589 else 43046721000000000))))
  | _ => 0
def cert : Cert := ⟨43046721000, cf, wt, kind, mu, col⟩
def r2 : ℕ := (0x1dc6197f12000000000000000000000000000023c34b8b92000000000206f77aa1100000000019b9f6602800000000000000000000000000002c9910285a0000000002cc24335df000000000000000000000000000000000000000000000000000000000a8c63983c00000000007c1c3735dc000000000000000000000000000000000000000000000000000000000000000000371e2238e0000000000000000000000000000000000000000000000008f4ebdfaf800000000000000000000000000000000000000000000000a4baaee048000000000000000000193b4d74e00000000000000000000000000000000000000000000000033519825a99547044aac0000000000000000001ceee66a0200000000000000000000000000000000000000a6564cd15800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000849568e89000000000000000000013036a7e6b + ((0x230295134f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000062f87dfcb2622a08b2b0000000001e9f6500c965cca286340000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008fe822856c00000000070ec60417e2d28d12140000000001c5425139e0000000000000000000b7e15eabcc00000000000000000029936d124f000000000000000000000000000000000000000000000002634676ded000000000000000000055ced417680000000000000000000000000000a10eec7ab92cb3b178f94944dd18c0000000007a544ed7dc0000000000000000002789b7063d0000000000000000000bab9af6544000000000000000000000000000000000000000000000008c007b37a00000000 + (0x2860abfe890000000001e532e7c8e91fabec2d80000000006f5e5ebe540000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002664cf691b0000000001d92a8fdb700000000000000000000000000001f766664c8000000000312010fb307dd15738180000000000000000000e326053830000000000000000000000000000000000000088bff3cca8000000000000000000000000000000000000000000000008529e7195800000000060e567b29800000000000000000000000000000000000000000000000bb27d24d05f9921b56e000000000000000000067cd99362000000 <<< 3200)) <<< 3200))
def r3 : ℕ := (0x2ddfea613828f12330d400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000336b45e4e600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004062ec1a410000000000000000000027b82fa5af00000000000000000000000000000000000000000000000000375dcd86190000000000000000000020abb61bb31ff42c9e2c1ad4373421 + ((0x1aacd2dab400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049f53eaaf3420a31f272000000000000000000003020737eb600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002b07fbfe47000000000032711f8de837f4927e35000000000000000000003140f6f7dd0000000000000000000015846856971c5ecef2cb0000000000000000000043e4dc53ac4003a6c94a00000000002f057f68022b7a5dcafe00000000000000000000000000000000000000001fb517157e0000000000000000000021ade92e962cebe8643c0000000000000000000000000000002cc7064bcc34fedf593e00000000002e387e2fa12d0f5f6dc90000000000000000000000000000000000000000 + ((0x33e2a4989a00000000000000000000000000000000000000000000000000000000000000000000000000000000537ed0f2220000000000000000000034e3531368330a665d26346b6f02db000000000030de1a3ea23b20fb0f80000000000000000000000000000000000000000000000000000000000000000000000000000000004ea9c3ffc63faba7f31f3e1c0a553717c12aeeb9000000000000000000002b722799e42e91e534ab00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000035e4b99ab53218dcb9af35706ee73e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028d34cdf182a122b6cfd2c294bff8d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 + ((0x284c73832c2a9f1281242f1bbec4410000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000495ef56fbe4190361eff3e525d58e9357dcf32a50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000197b51375c000000000000000000004d6610ee36000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030acc452b2000000000000000000000000000000000000000000000000000000000000347bf5c9ab2eafda52ef00000000000000000000 + ((0x24229dbc2b0000000000000000000048514b61bc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003dbce556d3000000000000000000003d484ca42e375058193d0000000000000000000032365ec9fe0000000000000000000000000000000000000000000000000000000000001f34a9f09121e51ac10c00000000000000000000000000000000000000000000000000000000000000000000003f696335d937b37e76000000000000000000000034ffd38d58000000000000000000002648a1fbfb2aa6a073912d52409b1f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003f58455d1c17a42c62ea + ((0x47f24d5ae90000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003b0a0ab41735d5f7f7b9000000000000000000002f71c95740000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000027e29563953ad12ad1a4332148717f364dbd88be000000000033dac00cba2f89468b8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ce209c2b50000000000000000000000000000003ed07f50462cecebe575211d246e77379e64afd429e8a75010221597567015fd9c23db00000000000000000000000000000026090a456e000000000000000000001bd453777200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001de3bc58fa00000000000000000000 + ((0x30a1674e122dcd6ba51430e9752709000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000037844c6ab32c35f97b562ab4181f0b28d70b98090000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002fc181492d3ab6faa5d80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ead3174392c1adda3dd00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002e7c8f04de00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003b83b8a2730000000000000000000000000000000000000000 + ((0x2e3ba27c1f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002ba0859713000000000034aeba2e2542b5f376b20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002da2893a502f8ffa2fc700000000000000000000000000000000000000000000000000000000000000000000001b435fcc7200000000000000000000671064b7fd502b68a7a147db4aeae743f885d646 + (0x44f5a43b263146fb48af00000000000000000000235d486da3000000000000000000003b75a81dc2000000000000000000000000000000000000000000000000000000000000000000000000000000003e2cc2f21b000000000000000000000000000000000000000028e0706e1a000000000000000000003eb57dfb7400000000004cae238fdb3c1c73b62e3533605e722dcb57810f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000372a5c47a14ace187ee036d9c6d30c306a87f4872d58c2714a237cda5e7c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 <<< 3200)) <<< 3200)) <<< 3200)) <<< 3200)) <<< 3200)) <<< 3200)) <<< 3200)) <<< 3200))
def lo (k x : ℕ) : ℤ :=
  match k with
  | 2 => 43046721 * ((bits 38 r2 (x % 248) : ℤ) - 137438953472)
  | 3 => 43046721 * ((bits 40 r3 (x % 698) : ℤ) - 549755813888)
  | _ => 0
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8000 in
private def slice2Result : PLift (sliceTest 9 6 5 5 0 cert lo 2 = true) := ⟨by decide +kernel⟩
lemma slice2 : sliceTest 9 6 5 5 0 cert lo 2 = true := slice2Result.down
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8000 in
private def slice3Result : PLift (sliceTest 9 6 5 5 0 cert lo 3 = true) := ⟨by decide +kernel⟩
lemma slice3 : sliceTest 9 6 5 5 0 cert lo 3 = true := slice3Result.down
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8000 in
private def slice4Result : PLift (sliceTest 9 6 5 5 0 cert lo 4 = true) := ⟨by decide +kernel⟩
lemma slice4 : sliceTest 9 6 5 5 0 cert lo 4 = true := slice4Result.down
theorem slices : SliceOK 9 6 5 5 0 cert lo := by
  constructor
  intro k h h'
  rcases (show k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl
  · exact slice2
  · exact slice3
  · exact slice4

end MincCert.T3

namespace MincCert.T4
def cf (k j : ℕ) : ℤ :=
  match k, j with
  | 2, 0 => -5314410000000
  | 2, 1 => 590490000000
  | 2, 2 => -65610000000
  | 2, 3 => -7290000000
  | 2, 4 => -810000000
  | 2, 5 => -90000000
  | 2, 6 => -10000000
  | 3, 0 => 203658760971
  | 3, 1 => -65610000000
  | 3, 2 => 7290000000
  | 3, 3 => -810000000
  | 3, 4 => 90000000
  | 3, 5 => -10000000
  | 4, 0 => -65610000000
  | 4, 1 => 7290000000
  | 4, 2 => -810000000
  | 4, 3 => 90000000
  | 4, 4 => -10000000
  | 5, 0 => -2730212892
  | 5, 1 => -810000000
  | 5, 2 => 85387590
  | 5, 3 => -10000000
  | 6, 0 => -810000000
  | 6, 1 => 80705889
  | 6, 2 => -10000000
  | 7, 0 => 914292
  | 7, 1 => -10000000
  | 8, 0 => -10000000
  | _, _ => 0
def kind (x : ℕ) : ℕ := (if x < 534 then (if x < 309 then 0 else 1) else (if x < 4134 then 2 else (if x < 4359 then 3 else 4)))
def mu (k x : ℕ) : ℤ :=
  match k with
  | 2 => (if x < 4097 then (if x < 17 then 430463809309041 else 430463938449204) else (if x < 4112 then 430465746411486 else (if x < 65537 then 430463206654947 else 430466779532790)))
  | 3 => (if x < 4098 then (if x < 18 then 430466435159022 else -24574425991038) else (if x < 4113 then 25056506219517 else (if x < 65538 then -430469749756539 else 430466736486069)))
  | 1 => (if x < 256 then (if x < 16 then -63282312234132408 else -44161006701189627) else (if x < 4096 then -47555358071258979 else (if x < 65536 then -27803389574393514 else -35356956566949135)))
  | _ => 0
def col (k x : ℕ) : ℤ :=
  match k with
  | 2 => (if x < 272 then (if x < 32 then (if x < 17 then 430467210000000 else 430467210000000) else (if x < 257 then 430467210000000 else 430467210000000)) else (if x < 4112 then (if x < 4097 then 430467210000000 else 430467210000000) else (if x < 4352 then 430467210000000 else -430467210000000)))
  | 3 => (if x < 273 then (if x < 33 then (if x < 18 then -430467210000000 else 430467210000000) else (if x < 48 then 430467210000000 else (if x < 258 then 430467210000000 else 413341760797686))) else (if x < 4113 then (if x < 288 then 430467210000000 else (if x < 4098 then 82011493634454 else 430467210000000)) else (if x < 4128 then -430467210000000 else (if x < 4353 then 430467210000000 else 430467210000000))))
  | _ => 0
def cert : Cert := ⟨43046721000, cf, wt, kind, mu, col⟩
def r2 : ℕ := 0x1fc268314000000001eff6cf1e0000000000000000000000000000000000000000001ee7da44f000000001eb5340b7000000001eb9c42a67e261a734000000007e94e82e8000000007eaa970500000000000000000000000000000000001f40689ba000000001d6b46449000000000000000008617e2738000000006d224508c000000000000000000000000000000000000000000000000000a66309b90000000000000000000000000000000000000000001efdf0afa000000001e6c29fd3000000001eb20f8a97e954bf7000000000000000001d13eaa2100000000000000000000000000000000007ef3545d97440c5307e9f65124000000007e8d49419e449a9757ff87cba5ea400abb0000000000000000000000000000000000000000000000000008300fce7c0000000079a6b58900000000000000000000000000000000001c0d81689000000000000000000000000000000000000000000000000000000000001d6145d750000000000000000000000000000000000
def r3 : ℕ := (0x666f812b12a2fda6e0000000000000000053ece20040000000000000000140f978d64326249a800000000000000001428e1d3b000000001a5ae4ed24225196980000000000000000000000000000000000000000000000000012b27df720000000017a5ac83f00000000000000000000000000000000004c2923ebc00000000000000000ff1df77e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001317e6efb000000000000000000000000013db6251e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004f3345468000000004d185ec0c0000000000000000000000000547f0417800000000000000000000000004e6cb8be4000000000000000012877530e00000000000000000000000000000000000000000015dcead190000000000000000000000000140cfe1f000000000156d5bdd30000000000000000000000000141955157 + ((0x4c7f19264000000000000000016f1d079e0000000010f53de014c6a1bd6c0000000000000000000000000000000001211c2d800000000013a31f341000000000eb60453000000000000000000000000000000000000000000000000000000000000141b115214530a2204000000000000000000000000041bd146b4000000004d06bdde4000000000000000000000000046487442c000000000000000000000000000000000000000000000000001100bab770000000012c9c4ba10000000000000000000000000123f281700000000014d82c30200000000105e3918b0000000012d20164a4064e37d8000000000000000012bc6fc71000000000000000004b70e63700000000059619c418000000004370678a4000000005077c3138000000000000000018de595d546a886df4000000004d83442593181d5b800000000000000000483d5ca8d1ddf472000000000167189513000000000000000005a2ec9dcd284cd47600000000000000000000000001110501e75e33a54c91ed281864c4a6a2640000000 + (0x59ea7862555f954d2000000000000000005513e8110000000004175d5dc000000000000000001834ef10b56a0c7918000000 <<< 3200)) <<< 3200))
def lo (k x : ℕ) : ℤ :=
  match k with
  | 2 => 43046721 * ((bits 34 r2 (x % 89) : ℤ) - 8589934592)
  | 3 => 43046721 * ((bits 34 r3 (x % 202) : ℤ) - 8589934592)
  | _ => 0
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8000 in
private def slice2Result : PLift (sliceTest 9 5 5 4 0 cert lo 2 = true) := ⟨by decide +kernel⟩
lemma slice2 : sliceTest 9 5 5 4 0 cert lo 2 = true := slice2Result.down
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8000 in
private def slice3Result : PLift (sliceTest 9 5 5 4 0 cert lo 3 = true) := ⟨by decide +kernel⟩
lemma slice3 : sliceTest 9 5 5 4 0 cert lo 3 = true := slice3Result.down
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8000 in
private def slice4Result : PLift (sliceTest 9 5 5 4 0 cert lo 4 = true) := ⟨by decide +kernel⟩
lemma slice4 : sliceTest 9 5 5 4 0 cert lo 4 = true := slice4Result.down
theorem slices : SliceOK 9 5 5 4 0 cert lo := by
  constructor
  intro k h h'
  rcases (show k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl
  · exact slice2
  · exact slice3
  · exact slice4

end MincCert.T4

namespace MincCert.T5
def cf (k j : ℕ) : ℤ :=
  match k, j with
  | 2, 0 => -5314410000000
  | 2, 1 => 590490000000
  | 2, 2 => -65610000000
  | 2, 3 => -7290000000
  | 2, 4 => -810000000
  | 2, 5 => -90000000
  | 2, 6 => -10000000
  | 3, 0 => 331359014106
  | 3, 1 => -65610000000
  | 3, 2 => 7290000000
  | 3, 3 => -810000000
  | 3, 4 => 90000000
  | 3, 5 => -10000000
  | 4, 0 => -65610000000
  | 4, 1 => 7290000000
  | 4, 2 => -810000000
  | 4, 3 => 90000000
  | 4, 4 => -10000000
  | 5, 0 => -4455045846
  | 5, 1 => -810000000
  | 5, 2 => -7735707
  | 5, 3 => -10000000
  | 6, 0 => -810000000
  | 6, 1 => 33134886
  | 6, 2 => -10000000
  | 7, 0 => -13725531
  | 7, 1 => -10000000
  | 8, 0 => -10000000
  | _, _ => 0
def kind (x : ℕ) : ℕ := (if x < 534 then (if x < 309 then 0 else 1) else (if x < 4134 then 2 else (if x < 4359 then 3 else 4)))
def mu (k x : ℕ) : ℤ :=
  match k with
  | 2 => (if x < 257 then (if x < 17 then 430453004582070 else (if x < 32 then 430457782768101 else 430000798777965)) else (if x < 272 then 430459892057430 else (if x < 512 then 430460752991850 else 427573178947170)))
  | 3 => (if x < 258 then (if x < 33 then (if x < 18 then 430457223160728 else 143653881545802) else (if x < 48 then -143271540569880 else -430472719980288)) else (if x < 288 then (if x < 273 then 430461097365618 else 143345322649674) else (if x < 513 then -143899376995665 else 430457782768101)))
  | 1 => (if x < 256 then (if x < 16 then 13660416548282538 else 4027482649537650) else (if x < 4096 then -9200827171597788 else (if x < 65536 then -22375947602196153 else -54088605296873271)))
  | _ => 0
def col (k x : ℕ) : ℤ :=
  match k with
  | 2 => (if x < 257 then (if x < 17 then 430467210000000 else (if x < 32 then 430467210000000 else -430467210000000)) else (if x < 272 then 430467210000000 else (if x < 512 then 430467210000000 else -430467210000000)))
  | 3 => (if x < 258 then (if x < 33 then (if x < 18 then -426262836759930 else -430467210000000) else (if x < 48 then -417318373836945 else -430467210000000)) else (if x < 288 then (if x < 273 then -430467210000000 else 365185953622359) else (if x < 513 then -427661467771941 else (if x < 528 then 430467210000000 else 430467210000000))))
  | _ => 0
def cert : Cert := ⟨43046721000, cf, wt, kind, mu, col⟩
def r2 : ℕ := 0x10c32856000000000450d91dd000000000000000000000000000000000000000000e974a39f000000003ba18694000000000f283bb48798ada68800000001f63530460000000081091853800000000000000000000000000000000449aa131c000000012024aba6000000000000000024994ca52000000007ed7b20700000000000000000000000000000000000000000000000001b8341d76000000000000000000000000000000000000000003fab176080000000103e6c890000000004088d7a3e14d6afde00000000000000003384801ec000000000000000000000000000000001ebd44139547638887e23a80d00000000203279086e09aa1818228f56f3aa8c7108000000000000000000000000000000000000000000000000091d043970000000026e32097c000000000000000000000000000000001212399120000000000000000000000000000000000000000000000000000000000e235f119000000000000000000000000000000000
def r3 : ℕ := (0xb4f8197565ee4409000000001dc295f64cfdd841600000000000000001ca8a2afe00000000000000003cc0648b57dc804ae00000000000000003ab7f2dd800000000da3a8df45d6d192e80000000000000000000000000000000000000000000000000dd0de6600000000041bfe2268000000000000000000000000000000001e1f111800000000000000000335e8bc88000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000394fdd4d00000000000000000000000003bafc9450000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d757e86c00000000774ce9d5000000000000000000000000075b9b3e40000000000000000000000000786e265100000000000000000e02bfb7a000000000000000000000000000000000000000003a2b65fa400000000000000000000000039e5ecee800000000c910d1020000000000000000000000000ee4e4d60 + ((0xfff8d76600000000000000005e1c1435d9e076a260000000000000000000000001ecc7e76e00000000000000003a4a9383400000000b9a09652848345610000000000000000000000000000000002ea12b3d400000000e133e890000000001681999e00000000000000000000000000000000000000000000000000000000004cd1d4e29866a47de000000000000000000000000151478822000000006532fb5e000000000000000000000000065dc098f00000000000000000000000000000000000000000000000000c017bc590000000036198477400000000000000000000000034c302bb800000000c513848f0000000022a94b13400000000de90accd5b5c008100000000000000000d4e71f8500000000000000001aed1c52000000000874e6bd20000000016429d460000000006a6f89d080000000000000000f960eaaf6718f8fa000000001500cba18ef23ceb400000000000000001c60f5eccc0602d4c000000003f196c5a000000000000000007d17f603b30d3f130000000000000000000000000296697cc1fed0c374 + (0x88d2baa7c4a1ac94000000000000000006ecaf4c6800000000 <<< 3200)) <<< 3200))
def lo (k x : ℕ) : ℤ :=
  match k with
  | 2 => 43046721 * ((bits 33 r2 (x % 89) : ℤ) - 4294967296)
  | 3 => 43046721 * ((bits 33 r3 (x % 202) : ℤ) - 4294967296)
  | _ => 0
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8000 in
private def slice2Result : PLift (sliceTest 9 5 5 4 5 cert lo 2 = true) := ⟨by decide +kernel⟩
lemma slice2 : sliceTest 9 5 5 4 5 cert lo 2 = true := slice2Result.down
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8000 in
private def slice3Result : PLift (sliceTest 9 5 5 4 5 cert lo 3 = true) := ⟨by decide +kernel⟩
lemma slice3 : sliceTest 9 5 5 4 5 cert lo 3 = true := slice3Result.down
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8000 in
private def slice4Result : PLift (sliceTest 9 5 5 4 5 cert lo 4 = true) := ⟨by decide +kernel⟩
lemma slice4 : sliceTest 9 5 5 4 5 cert lo 4 = true := slice4Result.down
theorem slices : SliceOK 9 5 5 4 5 cert lo := by
  constructor
  intro k h h'
  rcases (show k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl
  · exact slice2
  · exact slice3
  · exact slice4

end MincCert.T5

open Finset
namespace MincCert

variable {n : ℕ}

def price (x : ℕ) := x.choose 2
def mark2 (x : ℕ) : ℕ := if 2 ≤ x then 1 else 0
def mark3 (x : ℕ) : ℕ := if x = 3 then 1 else 0
def pop (x : ℕ) : ℕ := if 0 < x then 1 else 0

def weightV (g : ℕ → ℕ) (l : Vec) := (l.map g).sum
def mass (g : ℕ → ℕ) (s : Fin n → ℕ) := ∑ i, g (s i)
def volume (g : ℕ → ℕ) (A : Mat n) := ∑ i, mass g (A i)

structure Book where
  rows : List Vec
  mode : ℕ → Bool

def row (B : Book) (i : ℕ) := B.rows[i]?.getD []
def rowW (B : Book) (g : ℕ → ℕ) (i : ℕ) := weightV g (row B i)
def profW (B : Book) (g : ℕ → ℕ) (xs : Vec) := weightV (rowW B g) xs
def occupied (B : Book) (xs : Vec) := weightV (fun j => pop (rowW B mark2 j)) xs
def fitsOther (B : Book) (xs ys : Vec) : Bool :=
  xs.all (fun i => decide (rowW B mark2 i ≤ occupied B ys))
def compatible (B : Book) (xs ys : Vec) : Bool :=
  profW B price xs == profW B price ys && fitsOther B xs ys && fitsOther B ys xs
def value (B : Book) (c : Cert) (xs : Vec) :=
  pay c.mu xs + (xs.map (fun i => pay c.col (row B i))).sum

def bookTest (n d b : ℕ) (B : Book) (c : Cert) : Bool :=
  (parts n 3 d).all fun xs =>
    weightV price xs > b ||
    (c.kind (key xs) < B.rows.length && row B (c.kind (key xs)) == xs)

def profiles (B : Book) : ℕ → ℕ → ℕ → ℕ → List Vec
  | 0, _, _, _ => [[]]
  | n+1, u, r, b =>
    (List.range (u+1)).flatMap fun i =>
      let x := if r = 0 then 0 else rowW B price i
      if x ≤ b then (profiles B n i (r-1) (b-x)).map (i :: ·) else []

def domain (B : Book) (n r b : ℕ) :=
  (profiles B n (B.rows.length-1) r b).filter fun xs =>
    0 < profW B mark2 xs && B.mode (profW B mark3 xs)

def pairTest (n d r b v : ℕ) (B : Book) (c : Cert) : Bool :=
  let ps := domain B n r b
  ps.all fun xs => ps.all fun ys => !compatible B xs ys ||
    decide (2 * (c.scale * (v : ℤ) - c.scale * (d : ℤ)^n) < value B c xs + value B c ys)

lemma mem_profiles {B : Book} {n u r b : ℕ} {xs : Vec} (hl : xs.length = n)
    (hu : ∀ x ∈ xs, x ≤ u) (hd : Desc xs) (hb : profW B price (xs.take r) ≤ b) :
    xs ∈ profiles B n u r b := by
  subst n
  induction xs generalizing u r b with
  | nil => simp [profiles]
  | cons x xs ih =>
    obtain ⟨hx,hd⟩ := List.pairwise_cons.mp hd
    rw [List.length_cons, profiles]
    refine List.mem_flatMap.mpr ⟨x,List.mem_range.mpr (Nat.lt_succ_of_le (hu _ (by simp))),?_⟩
    cases r with
    | zero =>
      simp only [if_true, Nat.zero_le, Nat.zero_sub, Nat.sub_zero]
      exact List.mem_map.mpr ⟨xs, ih hx hd (by simp [profW,weightV]), rfl⟩
    | succ r =>
      have h : rowW B price x + profW B price (xs.take r) ≤ b := by
        simpa [profW, weightV] using hb
      simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, if_pos (show rowW B price x ≤ b by omega)]
      exact List.mem_map.mpr ⟨xs, ih hx hd (by omega), rfl⟩

variable {d r b v : ℕ} {B : Book} {c : Cert} {A : Mat n}

structure Lines (B : Book) (c : Cert) (A : Mat n) : Prop where
  bound : ∀ i, kinds c A i < B.rows.length
  realize : ∀ i, ∃ l : List (Fin n), Listing l ∧ row B (kinds c A i) = l.map (A i)

lemma lines_ok (test : bookTest n d b B c = true) (hr : ∀ i, ∑ j, A i j = d)
    (h : Budget r b A) (hrn : r ≤ n) (hr1 : 1 ≤ r) (hb : b ≤ 5) : Lines B c A := by
  have H (i : Fin n) :
      kinds c A i < B.rows.length ∧
      ∃ l : List (Fin n), Listing l ∧ row B (kinds c A i) = l.map (A i) := by
    obtain ⟨l,hl,hd⟩ := listing_order (A i)
    have hp : l.map (A i) ∈ parts n 3 d := by
      apply mem_parts (by simp [hl.length]) _ (by rw [hl.sum, hr]) hd
      intro x hx
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
      exact h.cell hrn hr1 hb i j
    have hk := List.all_eq_true.mp test _ hp
    have hb' : weightV price (l.map (A i)) ≤ b := by
      rw [weightV, List.map_map, hl.sum]
      simpa [Function.comp_def, price] using h.small hrn {i} (by simpa)
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq,
      key_full hl] at hk
    obtain ⟨hk,he⟩ := hk.resolve_left (not_lt_of_ge hb')
    exact ⟨hk,l,hl,he⟩
  exact ⟨fun i => (H i).1, fun i => (H i).2⟩

lemma Lines.measure (h : Lines B c A) (g : ℕ → ℕ) (i : Fin n) :
    rowW B g (kinds c A i) = mass g (A i) := by
  obtain ⟨l,hl,he⟩ := h.realize i
  rw [rowW, he, weightV, List.map_map, hl.sum]
  rfl

lemma Lines.vol (h : Lines B c A) {l : List (Fin n)} (hl : Listing l) (g : ℕ → ℕ) :
    profW B g (l.map (kinds c A)) = volume g A := by
  rw [profW, weightV, List.map_map, hl.sum]
  simp only [Function.comp_def, h.measure, volume]

lemma Lines.eval (h : Lines B c A) {l : List (Fin n)} (hl : Listing l) :
    value B c (l.map (kinds c A)) = axis c A := by
  rw [value, pay_eq hl, List.map_map, hl.sum, axis]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  obtain ⟨j,hj,he⟩ := h.realize i
  simp only [Function.comp_apply, he, pay_eq hj]

lemma Lines.mem (h : Lines B c A) (ha : Budget r b A) (hr : r ≤ n)
    (hn : 0 < volume mark2 A) (hm : B.mode (volume mark3 A) = true)
    {l : List (Fin n)} (hl : Listing l) (hd : Desc (l.map (kinds c A))) :
    l.map (kinds c A) ∈ domain B n r b := by
  rw [domain, List.mem_filter]
  refine ⟨mem_profiles (by simp [hl.length]) ?_ hd ?_, ?_⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    have := h.bound i
    omega
  · rw [profW, weightV, ← List.map_take, List.map_map, List.map_take]
    obtain ⟨S,hS,he⟩ := hl.take (rowW B price ∘ kinds c A) hr
    rw [he]
    simp only [Function.comp_apply, h.measure]
    exact ha S hS
  · simp only [h.vol hl, hm, hn, decide_true, Bool.and_self]

lemma volume_flip (g : ℕ → ℕ) (A : Mat n) : volume g A.transpose = volume g A :=
  sum_comm (f := fun j i => g (A i j))

lemma mark_le (s : Fin n → ℕ) (j : Fin n) : mark2 (s j) ≤ pop (mass mark2 s) := by
  have h : mark2 (s j) ≤ mass mark2 s :=
    single_le_sum (f := fun i => mark2 (s i)) (fun _ _ => Nat.zero_le _) (mem_univ j)
  by_cases hx : 2 ≤ s j
  · have h1 : mark2 (s j) = 1 := if_pos hx
    rw [h1] at h ⊢
    rw [pop, if_pos (show 0 < mass mark2 s from h)]
  · simp [mark2, hx]

lemma Lines.fits (h : Lines B c A) (ht : Lines B c A.transpose)
    {l j : List (Fin n)} (hj : Listing j) :
    fitsOther B (l.map (kinds c A)) (j.map (kinds c A.transpose)) = true := by
  apply List.all_eq_true.mpr
  intro x hx
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  rw [decide_eq_true_eq, h.measure, occupied, weightV, List.map_map, hj.sum]
  simp only [Function.comp_apply, ht.measure]
  exact sum_le_sum fun k _ => mark_le (A.transpose k) i

lemma profiles_bound (test : pairTest n d r b v B c = true) (h : Lines B c A)
    (ht : Lines B c A.transpose) (ha : Budget r b A) (hb : Budget r b A.transpose)
    (hr : r ≤ n) (hn : 0 < volume mark2 A) (hm : B.mode (volume mark3 A) = true) :
    2 * (c.scale * (v : ℤ) - c.scale * (d : ℤ)^n) < axis c A + axis c A.transpose := by
  obtain ⟨l,hl,hd⟩ := listing_order (kinds c A)
  obtain ⟨j,hj,he⟩ := listing_order (kinds c A.transpose)
  have h1 := h.mem ha hr hn hm hl hd
  have h2 := ht.mem hb hr (by rwa [volume_flip]) (by rwa [volume_flip]) hj he
  have hh := List.all_eq_true.mp (List.all_eq_true.mp test _ h1) _ h2
  have hf := ht.fits (l := j) (by rwa [Matrix.transpose_transpose]) hl
  rw [Matrix.transpose_transpose] at hf
  simpa only [compatible, h.vol hl, ht.vol hj, volume_flip, beq_self_eq_true,
    h.fits ht hj, hf, Bool.and_self, Bool.not_true, Bool.false_or,
    decide_eq_true_eq, h.eval hl, ht.eval hj] using hh

end MincCert

namespace MincCert.T0
def book : Book := ⟨[[1, 1, 1, 1, 1, 1, 0, 0], [2, 1, 1, 1, 1, 0, 0, 0], [2, 2, 1, 1, 0, 0, 0, 0], [3, 1, 1, 1, 0, 0, 0, 0], [2, 2, 2, 0, 0, 0, 0, 0]], fun _ => true⟩
set_option maxHeartbeats 2000000 in
private def linesResult : PLift (bookTest 8 6 3 book cert = true) := ⟨by decide +kernel⟩
lemma lines : bookTest 8 6 3 book cert = true := linesResult.down
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 6000 in
private def pairsResult : PLift (pairTest 8 6 3 3 4738 book cert = true) := ⟨by decide +kernel⟩
lemma pairs : pairTest 8 6 3 3 4738 book cert = true := pairsResult.down
end MincCert.T0

namespace MincCert.T1
def book : Book := ⟨[[1, 1, 1, 1, 1, 1, 1, 0, 0], [2, 1, 1, 1, 1, 1, 0, 0, 0], [2, 2, 1, 1, 1, 0, 0, 0, 0], [3, 1, 1, 1, 1, 0, 0, 0, 0], [2, 2, 2, 1, 0, 0, 0, 0, 0], [3, 2, 1, 1, 0, 0, 0, 0, 0]], fun _ => true⟩
set_option maxHeartbeats 2000000 in
private def linesResult : PLift (bookTest 9 7 4 book cert = true) := ⟨by decide +kernel⟩
lemma lines : bookTest 9 7 4 book cert = true := linesResult.down
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 6000 in
private def pairsResult : PLift (pairTest 9 7 3 4 43387 book cert = true) := ⟨by decide +kernel⟩
lemma pairs : pairTest 9 7 3 4 43387 book cert = true := pairsResult.down
end MincCert.T1

namespace MincCert.T2
def book : Book := ⟨[[1, 1, 1, 1, 1, 0, 0, 0], [2, 1, 1, 1, 0, 0, 0, 0], [2, 2, 1, 0, 0, 0, 0, 0], [3, 1, 1, 0, 0, 0, 0, 0]], fun _ => true⟩
set_option maxHeartbeats 2000000 in
private def linesResult : PLift (bookTest 8 5 3 book cert = true) := ⟨by decide +kernel⟩
lemma lines : bookTest 8 5 3 book cert = true := linesResult.down
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 6000 in
private def pairsResult : PLift (pairTest 8 5 4 3 1249 book cert = true) := ⟨by decide +kernel⟩
lemma pairs : pairTest 8 5 4 3 1249 book cert = true := pairsResult.down
end MincCert.T2

namespace MincCert.T3
def book : Book := ⟨[[1, 1, 1, 1, 1, 1, 0, 0, 0], [2, 1, 1, 1, 1, 0, 0, 0, 0], [2, 2, 1, 1, 0, 0, 0, 0, 0], [3, 1, 1, 1, 0, 0, 0, 0, 0], [2, 2, 2, 0, 0, 0, 0, 0, 0], [3, 2, 1, 0, 0, 0, 0, 0, 0]], fun _ => true⟩
set_option maxHeartbeats 2000000 in
private def linesResult : PLift (bookTest 9 6 5 book cert = true) := ⟨by decide +kernel⟩
lemma lines : bookTest 9 6 5 book cert = true := linesResult.down
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 6000 in
private def pairsResult : PLift (pairTest 9 6 5 5 12006 book cert = true) := ⟨by decide +kernel⟩
lemma pairs : pairTest 9 6 5 5 12006 book cert = true := pairsResult.down
end MincCert.T3

namespace MincCert.T4
def book : Book := ⟨[[1, 1, 1, 1, 1, 0, 0, 0, 0], [2, 1, 1, 1, 0, 0, 0, 0, 0], [2, 2, 1, 0, 0, 0, 0, 0, 0], [3, 1, 1, 0, 0, 0, 0, 0, 0], [3, 2, 0, 0, 0, 0, 0, 0, 0]], fun t => decide (0 < t)⟩
set_option maxHeartbeats 2000000 in
private def linesResult : PLift (bookTest 9 5 4 book cert = true) := ⟨by decide +kernel⟩
lemma lines : bookTest 9 5 4 book cert = true := linesResult.down
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 6000 in
private def pairsResult : PLift (pairTest 9 5 5 4 2681 book cert = true) := ⟨by decide +kernel⟩
lemma pairs : pairTest 9 5 5 4 2681 book cert = true := pairsResult.down
end MincCert.T4

namespace MincCert.T5
def book : Book := ⟨[[1, 1, 1, 1, 1, 0, 0, 0, 0], [2, 1, 1, 1, 0, 0, 0, 0, 0], [2, 2, 1, 0, 0, 0, 0, 0, 0], [3, 1, 1, 0, 0, 0, 0, 0, 0], [3, 2, 0, 0, 0, 0, 0, 0, 0]], fun t => t == 0⟩
set_option maxHeartbeats 2000000 in
private def linesResult : PLift (bookTest 9 5 4 book cert = true) := ⟨by decide +kernel⟩
lemma lines : bookTest 9 5 4 book cert = true := linesResult.down
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 6000 in
private def pairsResult : PLift (pairTest 9 5 5 4 2681 book cert = true) := ⟨by decide +kernel⟩
lemma pairs : pairTest 9 5 5 4 2681 book cert = true := pairsResult.down
end MincCert.T5

-- Enumerating short lists of rows modulo column permutations.

open Finset
namespace MincCert

def extend : List Vec → Vec → Vec → ℕ → List (List Vec)
  | [], _, _, _ => [[]]
  | y :: ys, r, p, a =>
    let go := fun x =>
      if r.contains x && (y != p || x ≤ a) then
        (extend ys (r.erase x) y x).map ((x::y) :: ·)
      else []
    go 0 ++ go 1 ++ go 2 ++ go 3

def tuples (n : ℕ) (B : Book) : Vec → List (List Vec)
  | [] => [List.replicate n []]
  | i :: is => (tuples n B is).flatMap (fun ys => extend ys (row B i) [] 3)

def grow (x : Vec) (i j : ℕ) : ℕ := x[i]?.getD 0 + 4 * x[j]?.getD 0
def finger (S : List Vec) (i j : ℕ) : ℕ := key (S.map fun x => grow x i j)
def pairKey (S : List Vec) (i j : ℕ) : ℕ := min (finger S i j) (finger S j i)
def adjust (n k : ℕ) (θ : ℕ → ℤ) (S : List Vec) : ℤ :=
  if k = 2 then ((n : ℤ)-2) * θ (pairKey S 0 1)
  else if k = 3 then -(θ (pairKey S 0 1) + θ (pairKey S 0 2) + θ (pairKey S 1 2))
  else 0

structure Data where
  c : Cert
  B : Book
  lo : Coeff
  θ : ℕ → ℤ
  reg : ℕ → ℕ
  scale : ℤ
  bias : Coeff

def chargeCols (c : Cert) (k : ℕ) (S : List Vec) : ℤ :=
  (S.map fun x => c.col k (key x)).sum

def tupleCheck (n d : ℕ) (p : Data) (v : Vec) (S : List Vec) : Bool :=
  let k := v.length
  let s := S.map List.sum
  let a := if k = 1 then resL n d p.c k s else p.lo k (key s)
  decide (p.c.mu k (key v) + chargeCols p.c k S + adjust n k p.θ S ≤
    a + packed n d k (p.reg k) p.scale (p.bias k) S)

def rowCheck (n d : ℕ) (p : Data) (v : Vec) : Bool :=
  (tuples n p.B v).all (tupleCheck n d p v)

def pick : ℕ → Vec → List Vec
  | 0, _ => [[]]
  | _+1, [] => []
  | k+1, x::xs => (pick (k+1) xs) ++ (pick k xs).map (x :: ·)

lemma pick_mem {n : ℕ} (l : List (Fin n)) (S : Sub n) (f : Fin n → ℕ) :
    let j := l.filter (fun i => decide (i ∈ S))
    j.map f ∈ pick j.length (l.map f) := by
  induction l with
  | nil => simp [pick]
  | cons a l ih =>
    dsimp only at ih ⊢
    by_cases h : a ∈ S
    · simp only [List.filter_cons, h, decide_true, if_true,
        List.map_cons, List.length_cons, pick, List.mem_append]
      exact Or.inr (List.mem_map.mpr ⟨_,ih,rfl⟩)
    · rw [List.filter_cons_of_neg (by simpa), List.map_cons]
      generalize he : l.filter (fun i => decide (i ∈ S)) = j at *
      cases j with
      | nil => simp [pick]
      | cons x xs =>
        rw [List.length_cons, pick, List.mem_append]
        exact Or.inl ih

variable {n : ℕ}
def bundle (A : Mat n) (R : List (Fin n)) (j : Fin n) := R.map fun i => A i j

lemma extend_mem (A : Mat n) (i : Fin n) (R J : List (Fin n)) (r p : Vec) (a : ℕ)
    (hp : (J.map (A i)).Perm r) (hb : ∀ j, A i j ≤ 3)
    (hd : Desc (J.map (fun j => code 4 (bundle A (i::R) j))))
    (ha : ∀ j ∈ J, bundle A R j = p → A i j ≤ a) :
    J.map (bundle A (i::R)) ∈ extend (J.map (bundle A R)) r p a := by
  induction J generalizing r p a with
  | nil => simp [extend]
  | cons j J ih =>
    rw [List.map_cons] at hp
    obtain ⟨h1,h2⟩ := List.pairwise_cons.mp (by simpa only [Desc, List.map_cons] using hd :
      (code 4 (bundle A (i::R) j) :: J.map (fun j => code 4 (bundle A (i::R) j))).Pairwise
      (fun a b => b ≤ a))
    have hj : A i j ∈ r := hp.mem_iff.mp (by simp)
    have ht : (J.map (A i)).Perm (r.erase (A i j)) := by
      simpa only [List.erase_cons_head] using hp.erase (A i j)
    have hh : ∀ k ∈ J, bundle A R k = bundle A R j → A i k ≤ A i j := by
      intro k hk he
      have h' := h1 _ (List.mem_map.mpr ⟨k,hk,rfl⟩)
      change A i k + 4*code 4 (bundle A R k) ≤ A i j + 4*code 4 (bundle A R j) at h'
      rw [he] at h'
      omega
    have hr := ih _ _ _ ht h2 hh
    have hc : (r.contains (A i j) && (bundle A R j != p || A i j ≤ a)) = true := by
      simp only [Bool.and_eq_true, List.contains_iff_mem, hj, true_and,
        Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq]
      exact or_iff_not_imp_left.mpr fun he => ha _ (by simp) (not_not.mp he)
    let go := fun x => if r.contains x && (bundle A R j != p || x ≤ a) then
        (extend (J.map (bundle A R)) (r.erase x) (bundle A R j) x).map
          ((x::bundle A R j) :: ·) else []
    have hm : (j::J).map (bundle A (i::R)) ∈ go (A i j) := by
      dsimp only [go]
      rw [if_pos hc, List.map_cons]
      exact List.mem_map.mpr ⟨_,hr,rfl⟩
    change _ ∈ go 0 ++ go 1 ++ go 2 ++ go 3
    simp only [List.mem_append]
    rcases (show A i j = 0 ∨ A i j = 1 ∨ A i j = 2 ∨ A i j = 3 by have := hb j; omega)
      with e | e | e | e <;> rw [e] at hm
    · exact .inl (.inl (.inl hm))
    · exact .inl (.inl (.inr hm))
    · exact .inl (.inr hm)
    · exact .inr hm

lemma tuples_mem {A : Mat n} {c : Cert} {B : Book} (h : Lines B c A)
    (hb : ∀ i j, A i j ≤ 3) (R : List (Fin n)) {J : List (Fin n)} (hj : Listing J)
    (hd : Desc (J.map (fun j => code 4 (bundle A R j)))) :
    J.map (bundle A R) ∈ tuples n B (R.map (kinds c A)) := by
  induction R with
  | nil =>
    change J.map (fun _ => ([] : Vec)) ∈ [List.replicate n []]
    simp [List.map_const', hj.length]
  | cons i R ih =>
    have hd' : Desc (J.map (fun j => code 4 (bundle A R j))) := by
      apply List.pairwise_map.mpr
      refine (List.pairwise_map.mp hd).imp ?_
      intro j k he
      change A i k + 4*code 4 (bundle A R k) ≤ A i j + 4*code 4 (bundle A R j) at he
      have := hb i j
      omega
    obtain ⟨l,hl,he⟩ := h.realize i
    rw [List.map_cons, tuples]
    refine List.mem_flatMap.mpr ⟨_, ih hd', ?_⟩
    apply extend_mem A i R J _ _ _ _ (hb i) hd (fun j _ _ => hb i j)
    rw [he]
    exact (hj.perm hl).map _

end MincCert

open Finset
namespace MincCert

variable {n : ℕ}

def joint (A : Mat n) (i j : Fin n) : ℕ :=
  hist univ fun k => A i k + 4 * A j k

def edge (A : Mat n) (θ : ℕ → ℤ) (i j : Fin n) :=
  θ (min (joint A i j) (joint A j i))

def tax (A : Mat n) (θ : ℕ → ℤ) (S : Sub n) : ℤ :=
  ∑ i ∈ S, ∑ j ∈ S, if i.val < j.val then edge A θ i j else 0

lemma tax_pair (A : Mat n) (θ : ℕ → ℤ) (x y : Fin n) (h : x ≠ y) :
    tax A θ {x,y} = edge A θ x y := by
  rcases lt_or_gt_of_ne h with h1 | h1
  · simp [tax, h, h1, not_lt_of_ge h1.le]
  · simp [tax, h, h1, not_lt_of_ge h1.le, edge, min_comm]

lemma sum_triple (θ : Sub n → ℤ) (x y z : Fin n) (h : x ≠ y) (h' : x ≠ z)
    (h'' : y ≠ z) :
    (∑ P ∈ powersetCard 2 ({x,y,z} : Sub n), θ P) =
      θ {x,y} + θ {x,z} + θ {y,z} := by
  have hxyz : x ∉ ({y,z} : Sub n) := by simp [h,h']
  have hyz : y ∉ ({z} : Sub n) := by simp [h'']
  have h2 : powersetCard 2 ({y,z} : Sub n) = {{y,z}} := by
    simpa [h''] using powersetCard_self ({y,z} : Sub n)
  have h1 : powersetCard 1 ({z} : Sub n) = {{z}} := by
    simpa using powersetCard_self ({z} : Sub n)
  rw [subsets_insert hxyz 1, h2, sum_singleton, subsets_insert hyz 0,
    h1, sum_singleton, powersetCard_zero, sum_singleton, insert_empty_eq]
  ring

lemma adjust_eq (A : Mat n) (θ : ℕ → ℤ) (R : List (Fin n)) (hr : R.Nodup)
    {J : List (Fin n)} (hj : Listing J) :
    adjust n R.length θ (J.map (bundle A R)) = charge (tax A θ) R.length R.toFinset := by
  have he (i j : ℕ) :
      finger (J.map (bundle A R)) i j =
        hist univ (fun t => grow (bundle A R t) i j) := by
    rw [finger, List.map_map, key_full hj]
    rfl
  unfold adjust charge
  split
  next h =>
    rcases R with _ | ⟨x,_ | ⟨y,_ | ⟨z,zs⟩⟩⟩ <;> simp at h
    have hxy : x ≠ y := by simpa using hr
    simp only [pairKey, he, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
      tax_pair A θ x y hxy]
    rfl
  next _ =>
    split
    next h =>
      rcases R with _ | ⟨x,_ | ⟨y,_ | ⟨z,_ | ⟨w,ws⟩⟩⟩⟩ <;> simp at h
      have hh : (x ≠ y ∧ x ≠ z) ∧ y ≠ z := by simpa using hr
      simp only [pairKey, he, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
        sum_triple _ x y z hh.1.1 hh.1.2 hh.2, tax_pair A θ x y hh.1.1,
        tax_pair A θ x z hh.1.2, tax_pair A θ y z hh.2]
      rfl
    next => rfl

lemma base_eq (A : Mat n) (c : Cert) (R : List (Fin n)) (hr : R.Nodup)
    {J : List (Fin n)} (hj : Listing J) (k : ℕ) :
    c.mu k (key (R.map (kinds c A))) + chargeCols c k (J.map (bundle A R)) =
      base c A k R.toFinset := by
  rw [base, chargeCols, List.map_map, hj.sum, key, List.map_map, key_sum R hr]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  simp only [Function.comp_apply, bundle, key, List.map_map, key_sum R hr]
  rfl

lemma sums_eq (A : Mat n) (R : List (Fin n)) (hr : R.Nodup) (J : List (Fin n)) :
    (J.map (bundle A R)).map List.sum = J.map (slice A.transpose R.toFinset) := by
  rw [List.map_map]
  apply List.map_congr_left
  intro j _
  rw [Function.comp_apply, bundle, key_sum R hr]
  rfl

def more (n d : ℕ) (p : Data) (i : ℕ) (xs : Vec) (ys : List Vec) : Bool :=
  (extend ys (row p.B i) [] 3).all (tupleCheck n d p (i::xs))

lemma more_ok {n d : ℕ} {p : Data} {i : ℕ} {xs : Vec}
    (h : (tuples n p.B xs).all (more n d p i xs) = true) :
    rowCheck n d p (i::xs) = true := by
  unfold rowCheck
  rw [tuples, List.all_flatMap]
  exact h

lemma split_all {α : Type} {f : α → Bool} {xs : List α} (j : ℕ)
    (h : (xs.take j).all f = true) (t : (xs.drop j).all f = true) : xs.all f = true := by
  rw [← List.take_append_drop j xs, List.all_append, h,t]
  rfl

end MincCert

namespace MincCert

-- Fuse the maps and folds used by the pair charges and the residual lookup.
def digitsOf (f : Vec → ℕ) : List Vec → ℕ
  | [] => 0
  | x::xs => Nat.add (Nat.pow 16 (f x)) (digitsOf f xs)

def fees (c : Cert) (k : ℕ) : List Vec → ℤ
  | [] => 0
  | x::xs => c.col k (key x) + fees c k xs

def stepCols (d k e H : ℕ) : List Vec → ℕ
  | [] => H % radix^(e+1)
  | x::xs =>
    let w := stepCols d k e H xs
    Nat.land (Nat.add w (Nat.shiftLeft w (Nat.mul 44 (stepBy d k x))))
      (Nat.sub (Nat.shiftLeft 1 (Nat.mul 44 (Nat.succ e))) 1)

def fastPair (S : List Vec) (i j : ℕ) : ℕ :=
  min (digitsOf (fun x => grow x i j) S) (digitsOf (fun x => grow x j i) S)

def fastCheck (n d : ℕ) (p : Data) (v : Vec) (S : List Vec) : Bool :=
  let k := v.length
  let e := topIndex d k
  let a := if k = 1 then resL n d p.c k (S.map List.sum) else p.lo k (digitsOf List.sum S)
  let t := if k = 2 then ((n : ℤ)-2) * p.θ (fastPair S 0 1)
    else if k = 3 then -(p.θ (fastPair S 0 1) + p.θ (fastPair S 0 2) + p.θ (fastPair S 1 2))
    else 0
  decide (p.c.mu k (key v) + fees p.c k S + t ≤
    a + (p.scale * ((stepCols d k e (p.reg k) S >>> (44*e) : ℕ) : ℤ)
      - four (fun m => (n.choose m : ℤ) * p.bias k m)))

lemma digitsOf_eq (f : Vec → ℕ) (S : List Vec) : digitsOf f S = key (S.map f) := by
  induction S with
  | nil => rfl
  | cons x S ih =>
    rw [digitsOf, ih]
    simp only [key,List.map_cons,List.sum_cons]
    rfl

lemma fastCheck_eq (n d : ℕ) (p : Data) (v : Vec) : fastCheck n d p v = tupleCheck n d p v := by
  have hf (S : List Vec) : fees p.c v.length S = chargeCols p.c v.length S := by
    induction S with
    | nil => rfl
    | cons x S ih => simp only [fees,ih,chargeCols,List.map_cons,List.sum_cons]
  have hg (S : List Vec) (e H : ℕ) : stepCols d v.length e H S =
      engine e H (S.map (stepBy d v.length)) := by
    induction S with
    | nil => rfl
    | cons x S ih => rw [stepCols,ih,List.map_cons,engine];rfl
  funext S
  simp only [fastCheck,tupleCheck,packed,adjust,fastPair,pairKey,finger,digitsOf_eq,hg,hf]
  rfl

def batch (n d : ℕ) (p : Data) (i : ℕ) (xs : Vec) (ys : List Vec) : Bool :=
  (extend ys (row p.B i) [] 3).all (fastCheck n d p (i::xs))

lemma batch_ok {n d : ℕ} {p : Data} {i : ℕ} {xs : Vec}
    (h : (tuples n p.B xs).all (batch n d p i xs) = true) :
    rowCheck n d p (i::xs) = true := by
  apply more_ok
  have he : batch n d p i xs = more n d p i xs := by
    funext ys
    rw [batch,more,fastCheck_eq]
  rwa [he] at h
end MincCert

open Finset
namespace MincCert

structure Checked (n d r b q v l : ℕ) (p : Data) (L : ℕ → List Vec) : Prop where
  dim : n = 8 ∨ n = 9
  rang : 1 ≤ r ∧ r ≤ n ∧ b ≤ 5 ∧ 2 ≤ l ∧ l ≤ 3
  pos : 0 < p.c.scale
  lines : bookTest n d b p.B p.c = true
  profiles : pairTest n d r b v p.B p.c = true
  slices : SliceOK n d r b q p.c p.lo
  tables : ∀ k, 1 ≤ k → k ≤ l → TableOK d k (p.reg k) p.scale (p.bias k) p.c.w
  includeTypes : ∀ k, 1 ≤ k → k ≤ l →
    (domain p.B n r b).all (fun xs => (pick k xs).all (fun t => (L k).contains t)) = true
  rows : ∀ k, 1 ≤ k → k ≤ l → (L k).all (rowCheck n d p) = true
  zero : ∀ k, l < k → k ≤ 4 →
    p.c.mu k = (fun _ => 0) ∧ p.c.col k = (fun _ => 0) ∧ p.lo k = (fun _ => 0) ∧
    p.c.w 1 k = (fun _ => 0) ∧ p.c.w 2 k = (fun _ => 0) ∧
    p.c.w 3 k = (fun _ => 0) ∧ p.c.w 4 k = (fun _ => 0)
  deg : l = 3 ∨ p.θ = (fun _ => 0)

variable {n d r b q v l : ℕ} {p : Data} {L : ℕ → List Vec}

lemma Checked.bound (u : Checked n d r b q v l p L) (A : Mat n)
    (hr : ∀ i, ∑ j, A i j = d) (hc : ∀ j, ∑ i, A i j = d)
    (ha : Budget r b A) (ht : Budget r b A.transpose)
    (h : Lines p.B p.c A) (hn : 0 < volume mark2 A) (hm : p.B.mode (volume mark3 A) = true)
    (hq : Cut d q A) : LocalBound p.c d A := by
  have hd := u.dim
  obtain ⟨hr1,hrn,hb,hl2,hl3⟩ := u.rang
  refine ⟨tax A p.θ, ?_⟩
  intro k hk hk4 S hs
  have hh (h2 : 2 ≤ k) :
      p.lo k (hist univ (slice A.transpose S)) ≤
        residual d p.c.scale p.c.cf p.c.w k (slice A.transpose S) := by
    subst k
    exact residual_bound u.slices (by omega) hrn A.transpose hc hr ht
      (by rw [Matrix.transpose_transpose]; exact ha) hq.flip S h2 hk4
  by_cases hkl : k ≤ l
  · obtain ⟨I,hI,hD⟩ := listing_order (kinds p.c A)
    let R := I.filter (fun i => decide (i ∈ S))
    have hR : R.Nodup := hI.nodup.filter _
    have he : R.toFinset = S := by ext i; simp [R,hI.mem i]
    have hlen : R.length = k := by rw [← List.toFinset_card_of_nodup hR, he, hs]
    have hp : R.map (kinds p.c A) ∈ pick k (I.map (kinds p.c A)) := by
      rw [← hlen]
      exact pick_mem I S _
    have htps := List.all_eq_true.mp (u.includeTypes k hk hkl) _ (h.mem ha hrn hn hm hI hD)
    have hl := List.contains_iff_mem.mp (List.all_eq_true.mp htps _ hp)
    have htup := List.all_eq_true.mp (u.rows k hk hkl) _ hl
    obtain ⟨J,hJ,hJd⟩ := listing_order (fun j => code 4 (bundle A R j))
    have test := List.all_eq_true.mp htup _
      (tuples_mem h (ha.cell hrn hr1 hb) R hJ hJd)
    simp only [tupleCheck, List.length_map, hlen, decide_eq_true_eq] at test
    have hc' := adjust_eq A p.θ R hR hJ
    rw [hlen, he] at hc'
    have hpack : packed n d k (p.reg k) p.scale (p.bias k) (J.map (bundle A R)) =
        support p.c.w A k R.toFinset :=
      packed_correct (u.tables k hk hkl) hd A hr R J hR hlen hJ.nodup hJ.full
    rw [base_eq A p.c R hR hJ, hc', sums_eq A R hR, hpack, he, resL_eq hJ, key_full hJ] at test
    unfold score
    split at test
    · exact test
    · exact le_trans test (add_le_add (hh (by omega)) le_rfl)
  · obtain ⟨hμ,hc0,hlo,h1,h2,h3,h4⟩ := u.zero k (by omega) hk4
    have ht' := hh (by omega)
    rw [hlo] at ht'
    have hz : charge (tax A p.θ) k S = 0 := by
      rcases u.deg with e | e
      · simp [charge, show k ≠ 2 by omega, show k ≠ 3 by omega]
      · simp [e, charge, tax, edge]
    simp [hz, base, hμ, hc0, score, support, four, sideSum, h1, h2, h3, h4, ht']

lemma Checked.apply (u : Checked n d r b q v l p L) (A : Mat n)
    (hr : ∀ i, ∑ j, A i j = d) (hc : ∀ j, ∑ i, A i j = d)
    (ha : Budget r b A) (ht : Budget r b A.transpose)
    (hn : 0 < volume mark2 A) (hm : p.B.mode (volume mark3 A) = true)
    (hq : Cut d q A) : v < A.permanent := by
  obtain ⟨hr1,hrn,hb,_⟩ := u.rang
  have h := lines_ok u.lines hr ha hrn hr1 hb
  have t := lines_ok u.lines hc ht hrn hr1 hb
  apply global_bound p.c u.dim u.pos A hr hc
  · exact u.bound A hr hc ha ht h hn hm hq
  · exact u.bound A.transpose hc hr ht (by rw [Matrix.transpose_transpose]; exact ha)
      t (by rwa [volume_flip]) (by rwa [volume_flip]) hq.flip
  · exact profiles_bound u.profiles h t ha ht hrn hn hm

end MincCert

-- Numerical local certificates. Case 3 is the largest, for order 9 and degree 6.

namespace MincCert.T0
def cwide (k x : ℕ) : ℤ :=
  match k with
  | 2 => (if x < 512 then (if x < 32 then (if x < 17 then 2097152000000 else 2097152000000) else (if x < 257 then 2097152000000 else (if x < 272 then 1617420091392 else -177842683904))) else (if x < 4112 then (if x < 4097 then 865951809536 else 2097152000000) else (if x < 4352 then 2097152000000 else (if x < 8192 then -633825300114114700748351602688 else -633825300114114700748351602688))))
  | _ => 0
def th (_ : ℕ) : ℤ := 0
def reg : ℕ → ℕ
  | 1 => h1
  | 2 => h2
  | _ => 0
def wide : Cert := { cert with col := cwide }
def data : Data := ⟨wide, book, lo, th, reg, 2097152, bias⟩
def labels : ℕ → List Vec
  | 1 => [[0], [1], [2], [3], [4]]
  | 2 => [[0, 0], [1, 0], [2, 0], [3, 0], [4, 0], [1, 1], [2, 1]]
  | _ => []
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 10000 in
private def linesWideResult : PLift (bookTest 8 6 3 book wide = true) := ⟨by decide +kernel⟩
lemma linesWide : bookTest 8 6 3 book wide = true := linesWideResult.down
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 10000 in
private def profilesWideResult : PLift (pairTest 8 6 3 3 4738 book wide = true) := ⟨by decide +kernel⟩
lemma profilesWide : pairTest 8 6 3 3 4738 book wide = true := profilesWideResult.down
lemma slicesWide : SliceOK 8 6 3 3 0 wide lo :=
  ⟨fun m h h' => slices.test m h h'⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 10000 in
private def included1Result : PLift ((domain book 8 3 3).all (fun xs => (pick 1 xs).all (fun v => (labels 1).contains v)) = true) := ⟨by decide +kernel⟩
lemma included1 : (domain book 8 3 3).all (fun xs => (pick 1 xs).all (fun v => (labels 1).contains v)) = true := included1Result.down
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 10000 in
private def all1Result : PLift ((labels 1).all (rowCheck 8 6 data) = true) := ⟨by decide +kernel⟩
lemma all1 : (labels 1).all (rowCheck 8 6 data) = true := all1Result.down
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 10000 in
private def included2Result : PLift ((domain book 8 3 3).all (fun xs => (pick 2 xs).all (fun v => (labels 2).contains v)) = true) := ⟨by decide +kernel⟩
lemma included2 : (domain book 8 3 3).all (fun xs => (pick 2 xs).all (fun v => (labels 2).contains v)) = true := included2Result.down
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 10000 in
private def all2Result : PLift ((labels 2).all (rowCheck 8 6 data) = true) := ⟨by decide +kernel⟩
lemma all2 : (labels 2).all (rowCheck 8 6 data) = true := all2Result.down
end MincCert.T0

namespace MincCert.T1
def cwide (k x : ℕ) : ℤ :=
  match k with
  | 2 => (if x < 512 then (if x < 32 then (if x < 17 then 430467210000000 else 430467210000000) else (if x < 257 then -430467210000000 else (if x < 272 then 124176919115421 else -430467210000000))) else (if x < 4112 then (if x < 4097 then 362604527857431 else 430467210000000) else (if x < 4352 then 430467210000000 else (if x < 8192 then 430467210000000 else -633825300114114700748351602688))))
  | _ => 0
def th (_ : ℕ) : ℤ := 0
def reg : ℕ → ℕ
  | 1 => h1
  | 2 => h2
  | _ => 0
def wide : Cert := { cert with col := cwide }
def data : Data := ⟨wide, book, lo, th, reg, 43046721, bias⟩
def labels : ℕ → List Vec
  | 1 => [[0], [1], [2], [3], [4], [5]]
  | 2 => [[0, 0], [1, 0], [2, 0], [3, 0], [4, 0], [5, 0], [1, 1], [2, 1], [3, 1], [4, 1], [2, 2]]
  | _ => []
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 10000 in
private def linesWideResult : PLift (bookTest 9 7 4 book wide = true) := ⟨by decide +kernel⟩
lemma linesWide : bookTest 9 7 4 book wide = true := linesWideResult.down
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 10000 in
private def profilesWideResult : PLift (pairTest 9 7 3 4 43387 book wide = true) := ⟨by decide +kernel⟩
lemma profilesWide : pairTest 9 7 3 4 43387 book wide = true := profilesWideResult.down
lemma slicesWide : SliceOK 9 7 3 4 0 wide lo :=
  ⟨fun m h h' => slices.test m h h'⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 10000 in
private def included1Result : PLift ((domain book 9 3 4).all (fun xs => (pick 1 xs).all (fun v => (labels 1).contains v)) = true) := ⟨by decide +kernel⟩
lemma included1 : (domain book 9 3 4).all (fun xs => (pick 1 xs).all (fun v => (labels 1).contains v)) = true := included1Result.down
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 10000 in
private def all1Result : PLift ((labels 1).all (rowCheck 9 7 data) = true) := ⟨by decide +kernel⟩
lemma all1 : (labels 1).all (rowCheck 9 7 data) = true := all1Result.down
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 10000 in
private def included2Result : PLift ((domain book 9 3 4).all (fun xs => (pick 2 xs).all (fun v => (labels 2).contains v)) = true) := ⟨by decide +kernel⟩
lemma included2 : (domain book 9 3 4).all (fun xs => (pick 2 xs).all (fun v => (labels 2).contains v)) = true := included2Result.down
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 10000 in
private def all2Result : PLift ((labels 2).all (rowCheck 9 7 data) = true) := ⟨by decide +kernel⟩
lemma all2 : (labels 2).all (rowCheck 9 7 data) = true := all2Result.down
end MincCert.T1

namespace MincCert.T2
def cwide (k x : ℕ) : ℤ :=
  match k with
  | 2 => (if x < 512 then (if x < 32 then (if x < 17 then 4194304000000 else 4194304000000) else (if x < 257 then 4194304000000 else (if x < 272 then -4194304000000 else -4194304000000))) else (if x < 4112 then (if x < 4097 then -4194304000000 else 4194304000000) else (if x < 4352 then 4194304000000 else (if x < 8192 then -633825300114114700748351602688 else -633825300114114700748351602688))))
  | 3 => (if x < 4098 then (if x < 273 then (if x < 33 then (if x < 18 then 4194304000000 else 4194304000000) else (if x < 48 then -2452189347840 else (if x < 258 then 440494194688 else 4194304000000))) else (if x < 513 then (if x < 288 then 2401880768512 else 3775781666816) else (if x < 528 then 4194304000000 else (if x < 768 then 4194304000000 else -633825300114114700748351602688)))) else (if x < 4608 then (if x < 4128 then (if x < 4113 then 4194304000000 else 568659542016) else (if x < 4353 then 231628341248 else (if x < 4368 then -633825300114114700748351602688 else -633825300114114700748351602688))) else (if x < 8208 then (if x < 8193 then -633825300114114700748351602688 else -633825300114114700748351602688) else (if x < 8448 then -633825300114114700748351602688 else (if x < 12288 then -633825300114114700748351602688 else -633825300114114700748351602688)))))
  | _ => 0
def th (x : ℕ) : ℤ := (if x < 4296147233 then (if x < 17039408 then (if x < 2294033 then (if x < 1311233 then (if x < 331808 then 4194304000000 else (if x < 1311008 then 4194304000000 else 4090771800064)) else (if x < 1314833 then 4194304000000 else (if x < 2293808 then 4194304000000 else 4194304000000))) else (if x < 3277058 then (if x < 2297858 then 3996051832832 else (if x < 3276833 then 3462144196608 else 4008089485312)) else (if x < 4259858 then 4182266347520 else (if x < 5242883 then 4194304000000 else 4194304000000)))) else (if x < 33751058 then (if x < 18022658 then (if x < 17039633 then 3666847203328 else (if x < 18022433 then 3770379403264 else 4194304000000)) else (if x < 19005458 then 3660396363776 else (if x < 19988483 then 3651584131072 else 4182266347520))) else (if x < 269680658 then (if x < 34734083 then 3993015156736 else (if x < 268697633 then 3136947224576 else 4194304000000)) else (if x < 4295164208 then (if x < 270663683 then 4194304000000 else 4194304000000) else (if x < 4295164433 then 4194304000000 else 4194304000000))))) else (if x < 68736385058 then (if x < 4312858658 then (if x < 4298113283 then (if x < 4296147458 then 3825100390400 else (if x < 4297130258 then 4194304000000 else 4194304000000)) else (if x < 4311875633 then 4194304000000 else (if x < 4311875858 then 4114847105024 else 3139388309504))) else (if x < 4328587283 then (if x < 4312858883 then 3660337643520 else (if x < 4313841683 then 4194304000000 else 4194304000000)) else (if x < 4329570308 then 2068475543552 else (if x < 8606711858 then 4194304000000 else 4194304000000)))) else (if x < 1099511824658 then (if x < 68738351108 then (if x < 68736385283 then 4189411344384 else (if x < 68737368083 then 3333345509376 else 2261648408576)) else (if x < 68753096708 then 3315781861376 else (if x < 1099511824433 then 1206348939264 else 3645791797248))) else (if x < 1099513790483 then (if x < 1099512807458 then 3238606667776 else (if x < 1099512807683 then 3431779532800 else 3423600640000)) else (if x < 1099528536083 then (if x < 1099514773508 then 2561658585088 else 1684302462976) else (if x < 1099529519108 then 4194304000000 else 4194304000000))))))
def reg : ℕ → ℕ
  | 1 => h1
  | 2 => h2
  | 3 => h3
  | _ => 0
def wide : Cert := { cert with col := cwide }
def data : Data := ⟨wide, book, lo, th, reg, 2097152, bias⟩
def labels : ℕ → List Vec
  | 1 => [[0], [1], [2], [3]]
  | 2 => [[0, 0], [1, 0], [2, 0], [3, 0], [1, 1], [2, 1]]
  | 3 => [[0, 0, 0], [1, 0, 0], [2, 0, 0], [3, 0, 0], [1, 1, 0], [2, 1, 0], [1, 1, 1]]
  | _ => []
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 10000 in
private def linesWideResult : PLift (bookTest 8 5 3 book wide = true) := ⟨by decide +kernel⟩
lemma linesWide : bookTest 8 5 3 book wide = true := linesWideResult.down
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 10000 in
private def profilesWideResult : PLift (pairTest 8 5 4 3 1249 book wide = true) := ⟨by decide +kernel⟩
lemma profilesWide : pairTest 8 5 4 3 1249 book wide = true := profilesWideResult.down
lemma slicesWide : SliceOK 8 5 4 3 0 wide lo :=
  ⟨fun m h h' => slices.test m h h'⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 10000 in
private def included1Result : PLift ((domain book 8 4 3).all (fun xs => (pick 1 xs).all (fun v => (labels 1).contains v)) = true) := ⟨by decide +kernel⟩
lemma included1 : (domain book 8 4 3).all (fun xs => (pick 1 xs).all (fun v => (labels 1).contains v)) = true := included1Result.down
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 10000 in
private def all1Result : PLift ((labels 1).all (rowCheck 8 5 data) = true) := ⟨by decide +kernel⟩
lemma all1 : (labels 1).all (rowCheck 8 5 data) = true := all1Result.down
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 10000 in
private def included2Result : PLift ((domain book 8 4 3).all (fun xs => (pick 2 xs).all (fun v => (labels 2).contains v)) = true) := ⟨by decide +kernel⟩
lemma included2 : (domain book 8 4 3).all (fun xs => (pick 2 xs).all (fun v => (labels 2).contains v)) = true := included2Result.down
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 10000 in
private def all2Result : PLift ((labels 2).all (rowCheck 8 5 data) = true) := ⟨by decide +kernel⟩
lemma all2 : (labels 2).all (rowCheck 8 5 data) = true := all2Result.down
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 10000 in
private def included3Result : PLift ((domain book 8 4 3).all (fun xs => (pick 3 xs).all (fun v => (labels 3).contains v)) = true) := ⟨by decide +kernel⟩
lemma included3 : (domain book 8 4 3).all (fun xs => (pick 3 xs).all (fun v => (labels 3).contains v)) = true := included3Result.down
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 10000 in
private def ok000Result : PLift (rowCheck 8 5 data [0, 0, 0] = true) := ⟨by
  decide +kernel⟩
lemma ok000 : rowCheck 8 5 data [0, 0, 0] = true := ok000Result.down
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 10000 in
private def ok001Result : PLift (rowCheck 8 5 data [1, 0, 0] = true) := ⟨by
  decide +kernel⟩
lemma ok001 : rowCheck 8 5 data [1, 0, 0] = true := ok001Result.down
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 10000 in
private def ok002Result : PLift (rowCheck 8 5 data [2, 0, 0] = true) := ⟨by
  decide +kernel⟩
lemma ok002 : rowCheck 8 5 data [2, 0, 0] = true := ok002Result.down
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 10000 in
private def ok003Result : PLift (rowCheck 8 5 data [3, 0, 0] = true) := ⟨by
  decide +kernel⟩
lemma ok003 : rowCheck 8 5 data [3, 0, 0] = true := ok003Result.down
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 10000 in
private def ok011Result : PLift (rowCheck 8 5 data [1, 1, 0] = true) := ⟨by
  apply more_ok
  refine split_all 6 (by decide +kernel) ?_
  decide +kernel⟩
lemma ok011 : rowCheck 8 5 data [1, 1, 0] = true := ok011Result.down
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 10000 in
private def ok012Result : PLift (rowCheck 8 5 data [2, 1, 0] = true) := ⟨by
  decide +kernel⟩
lemma ok012 : rowCheck 8 5 data [2, 1, 0] = true := ok012Result.down
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 10000 in
private def ok111Result : PLift (rowCheck 8 5 data [1, 1, 1] = true) := ⟨by
  apply more_ok
  refine split_all 4 (by decide +kernel) ?_
  refine split_all 4 (by decide +kernel) ?_
  refine split_all 3 (by decide +kernel) ?_
  refine split_all 5 (by decide +kernel) ?_
  decide +kernel⟩
lemma ok111 : rowCheck 8 5 data [1, 1, 1] = true := ok111Result.down
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 10000 in
lemma all3 : (labels 3).all (rowCheck 8 5 data) = true := by
  simp only [labels, List.all_cons, List.all_nil, Bool.and_self,
    ok000, ok001, ok002, ok003, ok011, ok012, ok111]
end MincCert.T2

namespace MincCert.T4
def cwide (k x : ℕ) : ℤ :=
  match k with
  | 2 => (if x < 512 then (if x < 32 then (if x < 17 then 430467210000000 else 430467210000000) else (if x < 257 then 430467210000000 else (if x < 272 then 430467210000000 else 430467210000000))) else (if x < 4112 then (if x < 4097 then -633825300114114700748351602688 else 430467210000000) else (if x < 4352 then 430467210000000 else (if x < 8192 then -430467210000000 else -633825300114114700748351602688))))
  | 3 => (if x < 4098 then (if x < 273 then (if x < 33 then (if x < 18 then -430467210000000 else 430467210000000) else (if x < 48 then 430467210000000 else (if x < 258 then 430467210000000 else 413341760797686))) else (if x < 513 then (if x < 288 then 430467210000000 else 82011493634454) else (if x < 528 then -633825300114114700748351602688 else (if x < 768 then -633825300114114700748351602688 else -633825300114114700748351602688)))) else (if x < 4608 then (if x < 4128 then (if x < 4113 then 430467210000000 else -430467210000000) else (if x < 4353 then 430467210000000 else (if x < 4368 then 430467210000000 else -633825300114114700748351602688))) else (if x < 8208 then (if x < 8193 then -633825300114114700748351602688 else -633825300114114700748351602688) else (if x < 8448 then -633825300114114700748351602688 else (if x < 12288 then -633825300114114700748351602688 else -633825300114114700748351602688)))))
  | _ => 0
def th (x : ℕ) : ℤ := (if x < 268697634 then (if x < 3276834 then (if x < 1311009 then (if x < 332034 then (if x < 331809 then 430467210000000 else 430467210000000) else (if x < 1310784 then 282700989103626 else 430467210000000)) else (if x < 2293809 then (if x < 1314834 then 386822053484658 else 430467210000000) else (if x < 2294034 then 430467210000000 else (if x < 2297859 then 430467210000000 else 430355762039331)))) else (if x < 17039409 then (if x < 4259859 then (if x < 3277059 then 430467210000000 else 358814909774196) else (if x < 5242884 then 358926357734865 else 430467210000000)) else (if x < 18022434 then (if x < 17043459 then 386652707684244 else 430467210000000) else (if x < 19005459 then 343007551168902 else (if x < 19988484 then 430467210000000 else 430467210000000))))) else (if x < 4564516884 then (if x < 285409284 then (if x < 269680659 then (if x < 268697859 then 11896477909002 else 430467210000000) else (if x < 270663684 then 38223766379160 else -32953211953362)) else (if x < 4296151059 then (if x < 4295168034 then 257554859610987 else 430467210000000) else (if x < 4297134084 then 430467210000000 else (if x < 4563533859 then 430467210000000 else -63306875472255)))) else (if x < 68988043284 then (if x < 68719677459 then (if x < 4565499909 then 430467210000000 else 430467210000000) else (if x < 68720660484 then 325325809191105 else 430467210000000)) else (if x < 17592186241059 then (if x < 68989026309 then -21623013659115 else 429697792908846) else (if x < 17592187224084 then 283812197159520 else (if x < 17592188207109 then 430467210000000 else 430467210000000))))))
def reg : ℕ → ℕ
  | 1 => h1
  | 2 => h2
  | 3 => h3
  | _ => 0
def wide : Cert := { cert with col := cwide }
def data : Data := ⟨wide, book, lo, th, reg, 43046721, bias⟩
def labels : ℕ → List Vec
  | 1 => [[0], [1], [2], [3], [4]]
  | 2 => [[0, 0], [1, 0], [3, 0], [4, 0], [3, 1]]
  | 3 => [[0, 0, 0], [1, 0, 0], [3, 0, 0], [4, 0, 0], [3, 1, 0]]
  | _ => []
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 10000 in
private def linesWideResult : PLift (bookTest 9 5 4 book wide = true) := ⟨by decide +kernel⟩
lemma linesWide : bookTest 9 5 4 book wide = true := linesWideResult.down
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 10000 in
private def profilesWideResult : PLift (pairTest 9 5 5 4 2681 book wide = true) := ⟨by decide +kernel⟩
lemma profilesWide : pairTest 9 5 5 4 2681 book wide = true := profilesWideResult.down
lemma slicesWide : SliceOK 9 5 5 4 0 wide lo :=
  ⟨fun m h h' => slices.test m h h'⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 10000 in
private def included1Result : PLift ((domain book 9 5 4).all (fun xs => (pick 1 xs).all (fun v => (labels 1).contains v)) = true) := ⟨by decide +kernel⟩
lemma included1 : (domain book 9 5 4).all (fun xs => (pick 1 xs).all (fun v => (labels 1).contains v)) = true := included1Result.down
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 10000 in
private def all1Result : PLift ((labels 1).all (rowCheck 9 5 data) = true) := ⟨by decide +kernel⟩
lemma all1 : (labels 1).all (rowCheck 9 5 data) = true := all1Result.down
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 10000 in
private def included2Result : PLift ((domain book 9 5 4).all (fun xs => (pick 2 xs).all (fun v => (labels 2).contains v)) = true) := ⟨by decide +kernel⟩
lemma included2 : (domain book 9 5 4).all (fun xs => (pick 2 xs).all (fun v => (labels 2).contains v)) = true := included2Result.down
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 10000 in
private def all2Result : PLift ((labels 2).all (rowCheck 9 5 data) = true) := ⟨by decide +kernel⟩
lemma all2 : (labels 2).all (rowCheck 9 5 data) = true := all2Result.down
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 10000 in
private def included3Result : PLift ((domain book 9 5 4).all (fun xs => (pick 3 xs).all (fun v => (labels 3).contains v)) = true) := ⟨by decide +kernel⟩
lemma included3 : (domain book 9 5 4).all (fun xs => (pick 3 xs).all (fun v => (labels 3).contains v)) = true := included3Result.down
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 10000 in
private def ok000Result : PLift (rowCheck 9 5 data [0, 0, 0] = true) := ⟨by
  decide +kernel⟩
lemma ok000 : rowCheck 9 5 data [0, 0, 0] = true := ok000Result.down
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 10000 in
private def ok001Result : PLift (rowCheck 9 5 data [1, 0, 0] = true) := ⟨by
  decide +kernel⟩
lemma ok001 : rowCheck 9 5 data [1, 0, 0] = true := ok001Result.down
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 10000 in
private def ok003Result : PLift (rowCheck 9 5 data [3, 0, 0] = true) := ⟨by
  decide +kernel⟩
lemma ok003 : rowCheck 9 5 data [3, 0, 0] = true := ok003Result.down
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 10000 in
private def ok004Result : PLift (rowCheck 9 5 data [4, 0, 0] = true) := ⟨by
  decide +kernel⟩
lemma ok004 : rowCheck 9 5 data [4, 0, 0] = true := ok004Result.down
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 10000 in
private def ok013Result : PLift (rowCheck 9 5 data [3, 1, 0] = true) := ⟨by
  decide +kernel⟩
lemma ok013 : rowCheck 9 5 data [3, 1, 0] = true := ok013Result.down
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 10000 in
lemma all3 : (labels 3).all (rowCheck 9 5 data) = true := by
  simp only [labels, List.all_cons, List.all_nil, Bool.and_self,
    ok000, ok001, ok003, ok004, ok013]
end MincCert.T4

namespace MincCert.T5
def cwide (k x : ℕ) : ℤ :=
  match k with
  | 2 => (if x < 512 then (if x < 32 then (if x < 17 then 430467210000000 else 430467210000000) else (if x < 257 then -430467210000000 else (if x < 272 then 430467210000000 else 430467210000000))) else (if x < 4112 then (if x < 4097 then -430467210000000 else -633825300114114700748351602688) else (if x < 4352 then -633825300114114700748351602688 else (if x < 8192 then -633825300114114700748351602688 else -633825300114114700748351602688))))
  | 3 => (if x < 4098 then (if x < 273 then (if x < 33 then (if x < 18 then -426262836759930 else -430467210000000) else (if x < 48 then -417318373836945 else (if x < 258 then -430467210000000 else -430467210000000))) else (if x < 513 then (if x < 288 then 365185953622359 else -427661467771941) else (if x < 528 then 430467210000000 else (if x < 768 then 430467210000000 else -633825300114114700748351602688)))) else (if x < 4608 then (if x < 4128 then (if x < 4113 then -633825300114114700748351602688 else -633825300114114700748351602688) else (if x < 4353 then -633825300114114700748351602688 else (if x < 4368 then -633825300114114700748351602688 else -633825300114114700748351602688))) else (if x < 8208 then (if x < 8193 then -633825300114114700748351602688 else -633825300114114700748351602688) else (if x < 8448 then -633825300114114700748351602688 else (if x < 12288 then -633825300114114700748351602688 else -633825300114114700748351602688)))))
  | _ => 0
def th (x : ℕ) : ℤ := (if x < 4312858884 then (if x < 18022659 then (if x < 3276834 then (if x < 1311009 then (if x < 328209 then 430467210000000 else (if x < 1310784 then 430371689326101 else 430467210000000)) else (if x < 2293809 then (if x < 1311234 then 430467210000000 else 392423551101504) else (if x < 2294034 then 430402338591453 else 430467210000000))) else (if x < 5242884 then (if x < 3277059 then 430425196400304 else (if x < 4259859 then 283426627679523 else 430467210000000)) else (if x < 17039634 then (if x < 17039409 then 233363118969639 else 430467210000000) else (if x < 18022434 then 385570943585514 else 286408474043193)))) else (if x < 4296147234 then (if x < 33751059 then (if x < 19005459 then 430467210000000 else (if x < 19988484 then 331239912095853 else 331518983988096)) else (if x < 4295164209 then (if x < 34734084 then 354709630085868 else 331159371680862) else (if x < 4295164434 then 430467210000000 else 430306817917554))) else (if x < 4298113284 then (if x < 4296147459 then 430467210000000 else (if x < 4297130259 then 245470654951704 else 430467210000000)) else (if x < 4311875859 then (if x < 4311875634 then -60710641635303 else 286538216860287) else (if x < 4312858659 then 430467210000000 else 331346797104096))))) else (if x < 1099511824434 then (if x < 8606712084 then (if x < 4329570309 then (if x < 4313841684 then 430467210000000 else (if x < 4328587284 then 184543273076166 else 430132349557341)) else (if x < 8590983684 then (if x < 8590000659 then 183178907254071 else 430467210000000) else (if x < 8606711859 then -430467210000000 else 293325952967730))) else (if x < 68737368084 then (if x < 68736385059 then 246119756457663 else (if x < 68736385284 then 355086504128223 else 430467210000000)) else (if x < 68753096709 then (if x < 68738351109 then 430467210000000 else 429527327893686) else (if x < 73031221509 then 430467210000000 else 430467210000000)))) else (if x < 1099529519109 then (if x < 1099512807684 then (if x < 1099511824659 then 19601238313908 else (if x < 1099512807459 then 231915845162898 else 232250705605557)) else (if x < 1099514773509 then (if x < 1099513790484 then 184085600338494 else 430467210000000) else (if x < 1099528536084 then 430467210000000 else 430023140026164))) else (if x < 1103823372309 then (if x < 1103806660884 then 430467210000000 else (if x < 1103807643909 then 430467210000000 else -61752673610550)) else (if x < 2199023321109 then (if x < 1168247881734 then 184595747029065 else -376993626145938) else (if x < 2199024304134 then 377450911463121 else -430467210000000))))))
def reg : ℕ → ℕ
  | 1 => h1
  | 2 => h2
  | 3 => h3
  | _ => 0
def wide : Cert := { cert with col := cwide }
def data : Data := ⟨wide, book, lo, th, reg, 43046721, bias⟩
def labels : ℕ → List Vec
  | 1 => [[0], [1], [2], [3], [4]]
  | 2 => [[0, 0], [1, 0], [2, 0], [1, 1], [2, 1], [2, 2]]
  | 3 => [[0, 0, 0], [1, 0, 0], [2, 0, 0], [1, 1, 0], [2, 1, 0], [2, 2, 0], [1, 1, 1], [2, 1, 1]]
  | _ => []
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 10000 in
private def linesWideResult : PLift (bookTest 9 5 4 book wide = true) := ⟨by decide +kernel⟩
lemma linesWide : bookTest 9 5 4 book wide = true := linesWideResult.down
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 10000 in
private def profilesWideResult : PLift (pairTest 9 5 5 4 2681 book wide = true) := ⟨by decide +kernel⟩
lemma profilesWide : pairTest 9 5 5 4 2681 book wide = true := profilesWideResult.down
lemma slicesWide : SliceOK 9 5 5 4 5 wide lo :=
  ⟨fun m h h' => slices.test m h h'⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 10000 in
private def included1Result : PLift ((domain book 9 5 4).all (fun xs => (pick 1 xs).all (fun v => (labels 1).contains v)) = true) := ⟨by decide +kernel⟩
lemma included1 : (domain book 9 5 4).all (fun xs => (pick 1 xs).all (fun v => (labels 1).contains v)) = true := included1Result.down
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 10000 in
private def all1Result : PLift ((labels 1).all (rowCheck 9 5 data) = true) := ⟨by decide +kernel⟩
lemma all1 : (labels 1).all (rowCheck 9 5 data) = true := all1Result.down
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 10000 in
private def included2Result : PLift ((domain book 9 5 4).all (fun xs => (pick 2 xs).all (fun v => (labels 2).contains v)) = true) := ⟨by decide +kernel⟩
lemma included2 : (domain book 9 5 4).all (fun xs => (pick 2 xs).all (fun v => (labels 2).contains v)) = true := included2Result.down
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 10000 in
private def all2Result : PLift ((labels 2).all (rowCheck 9 5 data) = true) := ⟨by decide +kernel⟩
lemma all2 : (labels 2).all (rowCheck 9 5 data) = true := all2Result.down
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 10000 in
private def included3Result : PLift ((domain book 9 5 4).all (fun xs => (pick 3 xs).all (fun v => (labels 3).contains v)) = true) := ⟨by decide +kernel⟩
lemma included3 : (domain book 9 5 4).all (fun xs => (pick 3 xs).all (fun v => (labels 3).contains v)) = true := included3Result.down
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 10000 in
private def ok000Result : PLift (rowCheck 9 5 data [0, 0, 0] = true) := ⟨by
  decide +kernel⟩
lemma ok000 : rowCheck 9 5 data [0, 0, 0] = true := ok000Result.down
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 10000 in
private def ok001Result : PLift (rowCheck 9 5 data [1, 0, 0] = true) := ⟨by
  decide +kernel⟩
lemma ok001 : rowCheck 9 5 data [1, 0, 0] = true := ok001Result.down
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 10000 in
private def ok002Result : PLift (rowCheck 9 5 data [2, 0, 0] = true) := ⟨by
  decide +kernel⟩
lemma ok002 : rowCheck 9 5 data [2, 0, 0] = true := ok002Result.down
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 10000 in
private def ok011Result : PLift (rowCheck 9 5 data [1, 1, 0] = true) := ⟨by
  apply more_ok
  refine split_all 5 (by decide +kernel) ?_
  decide +kernel⟩
lemma ok011 : rowCheck 9 5 data [1, 1, 0] = true := ok011Result.down
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 10000 in
private def ok012Result : PLift (rowCheck 9 5 data [2, 1, 0] = true) := ⟨by
  decide +kernel⟩
lemma ok012 : rowCheck 9 5 data [2, 1, 0] = true := ok012Result.down
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 10000 in
private def ok022Result : PLift (rowCheck 9 5 data [2, 2, 0] = true) := ⟨by
  decide +kernel⟩
lemma ok022 : rowCheck 9 5 data [2, 2, 0] = true := ok022Result.down
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 10000 in
private def ok111Result : PLift (rowCheck 9 5 data [1, 1, 1] = true) := ⟨by
  apply more_ok
  refine split_all 2 (by decide +kernel) ?_
  refine split_all 3 (by decide +kernel) ?_
  refine split_all 3 (by decide +kernel) ?_
  refine split_all 3 (by decide +kernel) ?_
  refine split_all 4 (by decide +kernel) ?_
  decide +kernel⟩
lemma ok111 : rowCheck 9 5 data [1, 1, 1] = true := ok111Result.down
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 10000 in
private def ok112Result : PLift (rowCheck 9 5 data [2, 1, 1] = true) := ⟨by
  apply more_ok
  refine split_all 5 (by decide +kernel) ?_
  refine split_all 5 (by decide +kernel) ?_
  decide +kernel⟩
lemma ok112 : rowCheck 9 5 data [2, 1, 1] = true := ok112Result.down
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 10000 in
lemma all3 : (labels 3).all (rowCheck 9 5 data) = true := by
  simp only [labels, List.all_cons, List.all_nil, Bool.and_self,
    ok000, ok001, ok002, ok011, ok012, ok022, ok111, ok112]
end MincCert.T5

namespace MincCert.T0

theorem checked : Checked 8 6 3 3 0 4738 2 data labels := by
  refine ⟨by decide, by decide, by decide, linesWide, profilesWide, slicesWide, ?_, ?_, ?_, ?_, ?_⟩
  · intro k h1 h2
    rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl
    · exact check1
    · exact check2
  · intro k h1 h2
    rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl
    · exact included1
    · exact included2
  · intro k h1 h2
    rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl
    · exact all1
    · exact all2
  · intro k h1 h2
    rcases (show k = 3 ∨ k = 4 by omega) with rfl | rfl
    · exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · right; rfl
end MincCert.T0

namespace MincCert.T4

theorem checked : Checked 9 5 5 4 0 2681 3 data labels := by
  refine ⟨by decide, by decide, by decide, linesWide, profilesWide, slicesWide, ?_, ?_, ?_, ?_, ?_⟩
  · intro k h1 h2
    rcases (show k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl
    · exact check1
    · exact check2
    · exact check3
  · intro k h1 h2
    rcases (show k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl
    · exact included1
    · exact included2
    · exact included3
  · intro k h1 h2
    rcases (show k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl
    · exact all1
    · exact all2
    · exact all3
  · intro k h1 h2
    rcases (show k = 4 by omega) with rfl
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · left; rfl
end MincCert.T4

namespace MincCert.T1

theorem checked : Checked 9 7 3 4 0 43387 2 data labels := by
  refine ⟨by decide, by decide, by decide, linesWide, profilesWide, slicesWide, ?_, ?_, ?_, ?_, ?_⟩
  · intro k h1 h2
    rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl
    · exact check1
    · exact check2
  · intro k h1 h2
    rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl
    · exact included1
    · exact included2
  · intro k h1 h2
    rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl
    · exact all1
    · exact all2
  · intro k h1 h2
    rcases (show k = 3 ∨ k = 4 by omega) with rfl | rfl
    · exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · right; rfl
end MincCert.T1

namespace MincCert.T2

theorem checked : Checked 8 5 4 3 0 1249 3 data labels := by
  refine ⟨by decide, by decide, by decide, linesWide, profilesWide, slicesWide, ?_, ?_, ?_, ?_, ?_⟩
  · intro k h1 h2
    rcases (show k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl
    · exact check1
    · exact check2
    · exact check3
  · intro k h1 h2
    rcases (show k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl
    · exact included1
    · exact included2
    · exact included3
  · intro k h1 h2
    rcases (show k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl
    · exact all1
    · exact all2
    · exact all3
  · intro k h1 h2
    rcases (show k = 4 by omega) with rfl
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · left; rfl
end MincCert.T2

namespace MincCert.T5

theorem checked : Checked 9 5 5 4 5 2681 3 data labels := by
  refine ⟨by decide, by decide, by decide, linesWide, profilesWide, slicesWide, ?_, ?_, ?_, ?_, ?_⟩
  · intro k h1 h2
    rcases (show k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl
    · exact check1
    · exact check2
    · exact check3
  · intro k h1 h2
    rcases (show k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl
    · exact included1
    · exact included2
    · exact included3
  · intro k h1 h2
    rcases (show k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl
    · exact all1
    · exact all2
    · exact all3
  · intro k h1 h2
    rcases (show k = 4 by omega) with rfl
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · left; rfl
end MincCert.T5

namespace MincCert.T3
def cwide (k x : ℕ) : ℤ :=
  match k with
  | 2 => (if x < 512 then (if x < 32 then (if x < 17 then 43046721000000000 else 43046721000000000) else (if x < 257 then 43046721000000000 else (if x < 272 then 17501949082570068 else 43046721000000000))) else (if x < 4112 then (if x < 4097 then -43046721000000000 else 43046721000000000) else (if x < 4352 then 43046721000000000 else (if x < 8192 then 43046721000000000 else -633825300114114700748351602688))))
  | 3 => (if x < 4098 then (if x < 273 then (if x < 33 then (if x < 18 then 43046721000000000 else 43046721000000000) else (if x < 48 then 36796966798234788 else (if x < 258 then 36388479502257714 else 41096004039409167))) else (if x < 513 then (if x < 288 then 43046721000000000 else 24189690971727585) else (if x < 528 then 27480960954057033 else (if x < 768 then -5329456846870977 else -32509217612614797)))) else (if x < 4608 then (if x < 4128 then (if x < 4113 then 25616300200052535 else 43046721000000000) else (if x < 4353 then 43046721000000000 else (if x < 4368 then 38461776391661589 else 43046721000000000))) else (if x < 8208 then (if x < 8193 then -633825300114114700748351602688 else -633825300114114700748351602688) else (if x < 8448 then -633825300114114700748351602688 else (if x < 12288 then -633825300114114700748351602688 else -633825300114114700748351602688)))))
  | _ => 0
def th (x : ℕ) : ℤ := (if x < 8606777859 then (if x < 4296212784 then (if x < 19071009 then (if x < 3346434 then (if x < 2359584 then (if x < 1376784 then (if x < 397584 then 43046721000000000 else 43046721000000000) else (if x < 1380384 then 43046608949385237 else (if x < 1380609 then 43046258936496786 else 43046721000000000))) else (if x < 2363409 then (if x < 2359809 then 43046721000000000 else 43046721000000000) else (if x < 3342384 then 43046100868937274 else (if x < 3342609 then 43046474040961623 else 43046364917523888)))) else (if x < 17105184 then (if x < 4325634 then (if x < 4325409 then 43046721000000000 else 43046049255918795) else (if x < 5308434 then 42602576770570275 else (if x < 6291459 then 42602575737448971 else 43046721000000000))) else (if x < 18087984 then (if x < 17105409 then 43046519670485883 else (if x < 17109009 then 43046721000000000 else 42982409672339931)) else (if x < 18088209 then 43046573651074017 else (if x < 18092034 then 43046531594427600 else 42982188024773502))))) else (if x < 268763409 then (if x < 33816834 then (if x < 20054034 then (if x < 19071234 then 43045972847989020 else 43046721000000000) else (if x < 21037059 then 43046405338394907 else (if x < 33816609 then 43046719966878696 else 43046551266779097))) else (if x < 35782659 then (if x < 34799634 then 43046524577812077 else 43046160187318812) else (if x < 50528259 then 43046721000000000 else (if x < 268763184 then 43046721000000000 else 43046721000000000)))) else (if x < 285474834 then (if x < 269746434 then (if x < 269746209 then 42982367701786956 else 43046721000000000) else (if x < 270729234 then 42982638594802209 else (if x < 271712259 then 43046721000000000 else 42603041072502981))) else (if x < 4295230209 then (if x < 286457859 then 43046721000000000 else (if x < 4295229984 then 43046721000000000 else 43046721000000000)) else (if x < 4295233584 then 43046721000000000 else (if x < 4295233809 then 43046721000000000 else 43046721000000000)))))) else (if x < 4328653059 then (if x < 4311941184 then (if x < 4297196034 then (if x < 4296216609 then (if x < 4296213009 then 43046721000000000 else 43046376841465605) else (if x < 4296216834 then 43045206616355220 else (if x < 4297195809 then 43046531551380879 else 43046278006194189))) else (if x < 4298178834 then (if x < 4297199634 then 42602708450489814 else 43045511688466947) else (if x < 4298182659 then 42602986360120590 else (if x < 4299161859 then 43046586392903433 else 43046309860767729)))) else (if x < 4312924434 then (if x < 4311941634 then (if x < 4311941409 then 43046697152116566 else 43046166299953194) else (if x < 4311945234 then 43046535597772653 else (if x < 4312924209 then 42981549039246978 else 43046219807027397))) else (if x < 4313907459 then (if x < 4312928259 then 43046698787891964 else (if x < 4313907234 then 42983264192798502 else 43046721000000000)) else (if x < 4314890259 then 43046721000000000 else (if x < 4328652834 then 43046721000000000 else 43046721000000000))))) else (if x < 4580311059 then (if x < 4563599634 then (if x < 4330618884 then (if x < 4329635859 then 43046721000000000 else 43046721000000000) else (if x < 4345364484 then 43044367377482604 else (if x < 4563599409 then 42199270922306529 else 43046721000000000))) else (if x < 4564582659 then (if x < 4564582434 then 42983937357421500 else 43046721000000000) else (if x < 4565565459 then 42538454245828512 else (if x < 4566548484 then 42603010337144187 else 42600445441320123)))) else (if x < 8591049234 then (if x < 8590066209 then (if x < 4581294084 then 42767399652008805 else 41920056631510461) else (if x < 8590066434 then 43046721000000000 else (if x < 8590069809 then 42604882309900314 else 43046300476582551))) else (if x < 8592035859 then (if x < 8591052834 then 42602354434256310 else (if x < 8592032259 then 43046581872997728 else 43045787488808394)) else (if x < 8606777409 then 43046721000000000 else (if x < 8606777634 then 43046721000000000 else 43046721000000000))))))) else (if x < 1099512873009 then (if x < 68988109059 then (if x < 68721709059 then (if x < 8858435634 then (if x < 8607760659 then (if x < 8607760434 then 43046721000000000 else 43046556733712664) else (if x < 8623489059 then 43046554925750382 else (if x < 8623489284 then 43046721000000000 else 43046721000000000))) else (if x < 68719743009 then (if x < 8859418659 then 43046721000000000 else 42606350762693787) else (if x < 68719743234 then 43045794031909986 else (if x < 68720726034 then 43046679287727351 else 43044933398817033)))) else (if x < 68737433859 then (if x < 68736450834 then (if x < 68736450609 then 43045723607474430 else 43046721000000000) else (if x < 68736454659 then 43046721000000000 else (if x < 68737433634 then 42983138238092856 else 43046519799626046))) else (if x < 68753162259 then (if x < 68738416659 then 43046721000000000 else (if x < 68739399684 then 43046721000000000 else 43044242369804820)) else (if x < 68754145284 then 42765456652163028 else (if x < 68988108834 then 41918551373770533 else 42112825272035307))))) else (if x < 73282945059 then (if x < 73015562259 then (if x < 68990074884 then (if x < 68989091859 then 42050045804988744 else 41830342486760430) else (if x < 69004820484 then 40704407631051678 else (if x < 73014579234 then 42274565448642864 else 43046721000000000))) else (if x < 73031287059 then (if x < 73016545284 then 43046721000000000 else 43045901132151834) else (if x < 73032270084 then 43046582863072311 else (if x < 73047998484 then 43044851265673365 else 41918974049524032)))) else (if x < 137707454484 then (if x < 137439088659 then (if x < 73283928084 then 41833990481131575 else 40705937941983228) else (if x < 137440071684 then 42766053839323461 else (if x < 137472507909 then 41918736646857717 else 42501305915680095))) else (if x < 1099511890209 then (if x < 137708437509 then 40719247127182008 else (if x < 1099511889984 then 42427189147630320 else 43045352803019736)) else (if x < 1099511890434 then 43045812369813132 else (if x < 1099511894034 then 43044689754376173 else 43045069426455393)))))) else (if x < 1103840149509 then (if x < 1099530567684 then (if x < 1099514839059 then (if x < 1099512877059 then (if x < 1099512873234 then 43045749048086541 else 43046098372227456) else (if x < 1099513856034 then 43046721000000000 else (if x < 1099513856259 then 43046721000000000 else 42602126631008778))) else (if x < 1099528601634 then (if x < 1099515822084 then 42603555609959094 else 42601427552259738) else (if x < 1099528601859 then 42111095095178154 else (if x < 1099529584659 then 42111343216477998 else 41830521690259953)))) else (if x < 1103806726659 then (if x < 1099780259859 then (if x < 1099545313284 then 40703170898757348 else 41337102395862180) else (if x < 1099781242884 then 43046721000000000 else (if x < 1103806726434 then 43046721000000000 else 43044944160497283))) else (if x < 1103823437859 then (if x < 1103807709459 then 42601512052973061 else (if x < 1103808692484 then 42602143203996363 else 42600617585157402)) else (if x < 1103823438084 then 41830294747946841 else (if x < 1103824420884 then 40985049996816921 else 40703220919047150))))) else (if x < 17592187289859 then (if x < 2199024369684 then (if x < 1168248930309 then (if x < 1168247947284 then 43046721000000000 else 40717457115382665) else (if x < 2199023386659 then 42426073376622000 else (if x < 2199023386884 then 39766441620382830 else 40047543552941469))) else (if x < 17592186306609 then (if x < 2199025352709 then 39425391102290751 else (if x < 2199040098309 then 43046721000000000 else 43046721000000000)) else (if x < 17592186306834 then 43046721000000000 else (if x < 17592187289634 then 43046721000000000 else 42112291923162117)))) else (if x < 17596481142834 then (if x < 17592189255684 then (if x < 17592188272659 then 42111299481009462 else 40897213291756584) else (if x < 17592203018259 then 38997820247866515 else (if x < 17592204001284 then 43045765405840521 else 42552139788508995))) else (if x < 17660905652259 then (if x < 17596482125859 then 42112046040291765 else (if x < 17596483108884 then 40894584729832161 else 38994879037607469)) else (if x < 17660906635284 then 39765229941280122 else (if x < 17660907618309 then 38933330448501180 else 41783554618285041))))))))
def reg : ℕ → ℕ
  | 1 => h1
  | 2 => h2
  | 3 => h3
  | _ => 0
def wide : Cert := { cert with col := cwide }
def data : Data := ⟨wide, book, lo, th, reg, 43046721, bias⟩
def labels : ℕ → List Vec
  | 1 => [[0], [1], [2], [3], [4], [5]]
  | 2 => [[0, 0], [1, 0], [2, 0], [3, 0], [4, 0], [5, 0], [1, 1], [2, 1], [3, 1], [4, 1], [5, 1], [2, 2], [3, 2], [4, 2]]
  | 3 => [[0, 0, 0], [1, 0, 0], [2, 0, 0], [3, 0, 0], [4, 0, 0], [5, 0, 0], [1, 1, 0], [2, 1, 0], [3, 1, 0], [4, 1, 0], [5, 1, 0], [2, 2, 0], [3, 2, 0], [4, 2, 0], [1, 1, 1], [2, 1, 1], [3, 1, 1], [4, 1, 1], [2, 2, 1]]
  | _ => []
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 10000 in
private def linesWideResult : PLift (bookTest 9 6 5 book wide = true) := ⟨by decide +kernel⟩
lemma linesWide : bookTest 9 6 5 book wide = true := linesWideResult.down
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 10000 in
private def profilesWideResult : PLift (pairTest 9 6 5 5 12006 book wide = true) := ⟨by decide +kernel⟩
lemma profilesWide : pairTest 9 6 5 5 12006 book wide = true := profilesWideResult.down
lemma slicesWide : SliceOK 9 6 5 5 0 wide lo :=
  ⟨fun m h h' => slices.test m h h'⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 10000 in
private def included1Result : PLift ((domain book 9 5 5).all (fun xs => (pick 1 xs).all (fun v => (labels 1).contains v)) = true) := ⟨by decide +kernel⟩
lemma included1 : (domain book 9 5 5).all (fun xs => (pick 1 xs).all (fun v => (labels 1).contains v)) = true := included1Result.down
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 10000 in
private def all1Result : PLift ((labels 1).all (rowCheck 9 6 data) = true) := ⟨by decide +kernel⟩
lemma all1 : (labels 1).all (rowCheck 9 6 data) = true := all1Result.down
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 10000 in
private def included2Result : PLift ((domain book 9 5 5).all (fun xs => (pick 2 xs).all (fun v => (labels 2).contains v)) = true) := ⟨by decide +kernel⟩
lemma included2 : (domain book 9 5 5).all (fun xs => (pick 2 xs).all (fun v => (labels 2).contains v)) = true := included2Result.down
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 10000 in
private def all2Result : PLift ((labels 2).all (rowCheck 9 6 data) = true) := ⟨by decide +kernel⟩
lemma all2 : (labels 2).all (rowCheck 9 6 data) = true := all2Result.down
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 10000 in
private def included3Result : PLift ((domain book 9 5 5).all (fun xs => (pick 3 xs).all (fun v => (labels 3).contains v)) = true) := ⟨by decide +kernel⟩
lemma included3 : (domain book 9 5 5).all (fun xs => (pick 3 xs).all (fun v => (labels 3).contains v)) = true := included3Result.down
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 10000 in
private def ok000Result : PLift (rowCheck 9 6 data [0, 0, 0] = true) := ⟨by
  apply batch_ok
  decide +kernel⟩
lemma ok000 : rowCheck 9 6 data [0, 0, 0] = true := ok000Result.down
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 10000 in
private def ok001Result : PLift (rowCheck 9 6 data [1, 0, 0] = true) := ⟨by
  apply batch_ok
  decide +kernel⟩
lemma ok001 : rowCheck 9 6 data [1, 0, 0] = true := ok001Result.down
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 10000 in
private def ok002Result : PLift (rowCheck 9 6 data [2, 0, 0] = true) := ⟨by
  apply batch_ok
  decide +kernel⟩
lemma ok002 : rowCheck 9 6 data [2, 0, 0] = true := ok002Result.down
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 10000 in
private def ok003Result : PLift (rowCheck 9 6 data [3, 0, 0] = true) := ⟨by
  apply batch_ok
  decide +kernel⟩
lemma ok003 : rowCheck 9 6 data [3, 0, 0] = true := ok003Result.down
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 10000 in
private def ok004Result : PLift (rowCheck 9 6 data [4, 0, 0] = true) := ⟨by
  apply batch_ok
  decide +kernel⟩
lemma ok004 : rowCheck 9 6 data [4, 0, 0] = true := ok004Result.down
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 10000 in
private def ok005Result : PLift (rowCheck 9 6 data [5, 0, 0] = true) := ⟨by
  apply batch_ok
  decide +kernel⟩
lemma ok005 : rowCheck 9 6 data [5, 0, 0] = true := ok005Result.down
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 10000 in
private def ok011Result : PLift (rowCheck 9 6 data [1, 1, 0] = true) := ⟨by
  apply batch_ok
  refine split_all 2 (by decide +kernel) ?_
  refine split_all 2 (by decide +kernel) ?_
  refine split_all 1 (by decide +kernel) ?_
  decide +kernel⟩
lemma ok011 : rowCheck 9 6 data [1, 1, 0] = true := ok011Result.down
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 10000 in
private def ok012Result : PLift (rowCheck 9 6 data [2, 1, 0] = true) := ⟨by
  apply batch_ok
  refine split_all 2 (by decide +kernel) ?_
  refine split_all 2 (by decide +kernel) ?_
  refine split_all 1 (by decide +kernel) ?_
  decide +kernel⟩
lemma ok012 : rowCheck 9 6 data [2, 1, 0] = true := ok012Result.down
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 10000 in
private def ok013Result : PLift (rowCheck 9 6 data [3, 1, 0] = true) := ⟨by
  apply batch_ok
  refine split_all 3 (by decide +kernel) ?_
  refine split_all 2 (by decide +kernel) ?_
  decide +kernel⟩
lemma ok013 : rowCheck 9 6 data [3, 1, 0] = true := ok013Result.down
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 10000 in
private def ok014Result : PLift (rowCheck 9 6 data [4, 1, 0] = true) := ⟨by
  apply batch_ok
  decide +kernel⟩
lemma ok014 : rowCheck 9 6 data [4, 1, 0] = true := ok014Result.down
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 10000 in
private def ok015Result : PLift (rowCheck 9 6 data [5, 1, 0] = true) := ⟨by
  apply batch_ok
  refine split_all 2 (by decide +kernel) ?_
  refine split_all 2 (by decide +kernel) ?_
  refine split_all 1 (by decide +kernel) ?_
  decide +kernel⟩
lemma ok015 : rowCheck 9 6 data [5, 1, 0] = true := ok015Result.down
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 10000 in
private def ok022Result : PLift (rowCheck 9 6 data [2, 2, 0] = true) := ⟨by
  apply batch_ok
  refine split_all 3 (by decide +kernel) ?_
  refine split_all 1 (by decide +kernel) ?_
  refine split_all 1 (by decide +kernel) ?_
  refine split_all 1 (by decide +kernel) ?_
  refine split_all 1 (by decide +kernel) ?_
  decide +kernel⟩
lemma ok022 : rowCheck 9 6 data [2, 2, 0] = true := ok022Result.down
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 10000 in
private def ok023Result : PLift (rowCheck 9 6 data [3, 2, 0] = true) := ⟨by
  apply batch_ok
  refine split_all 3 (by decide +kernel) ?_
  refine split_all 1 (by decide +kernel) ?_
  refine split_all 2 (by decide +kernel) ?_
  decide +kernel⟩
lemma ok023 : rowCheck 9 6 data [3, 2, 0] = true := ok023Result.down
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 10000 in
private def ok024Result : PLift (rowCheck 9 6 data [4, 2, 0] = true) := ⟨by
  apply batch_ok
  decide +kernel⟩
lemma ok024 : rowCheck 9 6 data [4, 2, 0] = true := ok024Result.down
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 10000 in
private def ok111Result : PLift (rowCheck 9 6 data [1, 1, 1] = true) := ⟨by
  apply batch_ok
  refine split_all 1 (by decide +kernel) ?_
  refine split_all 1 (by decide +kernel) ?_
  refine split_all 1 (by decide +kernel) ?_
  refine split_all 2 (by decide +kernel) ?_
  refine split_all 1 (by decide +kernel) ?_
  refine split_all 1 (by decide +kernel) ?_
  refine split_all 2 (by decide +kernel) ?_
  refine split_all 1 (by decide +kernel) ?_
  refine split_all 1 (by decide +kernel) ?_
  refine split_all 2 (by decide +kernel) ?_
  refine split_all 1 (by decide +kernel) ?_
  refine split_all 1 (by decide +kernel) ?_
  refine split_all 3 (by decide +kernel) ?_
  refine split_all 1 (by decide +kernel) ?_
  decide +kernel⟩
lemma ok111 : rowCheck 9 6 data [1, 1, 1] = true := ok111Result.down
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 10000 in
private def ok112Result : PLift (rowCheck 9 6 data [2, 1, 1] = true) := ⟨by
  apply batch_ok
  refine split_all 1 (by decide +kernel) ?_
  refine split_all 1 (by decide +kernel) ?_
  refine split_all 1 (by decide +kernel) ?_
  refine split_all 2 (by decide +kernel) ?_
  refine split_all 1 (by decide +kernel) ?_
  refine split_all 1 (by decide +kernel) ?_
  refine split_all 2 (by decide +kernel) ?_
  refine split_all 1 (by decide +kernel) ?_
  refine split_all 1 (by decide +kernel) ?_
  refine split_all 1 (by decide +kernel) ?_
  refine split_all 1 (by decide +kernel) ?_
  refine split_all 1 (by decide +kernel) ?_
  refine split_all 1 (by decide +kernel) ?_
  refine split_all 3 (by decide +kernel) ?_
  refine split_all 1 (by decide +kernel) ?_
  decide +kernel⟩
lemma ok112 : rowCheck 9 6 data [2, 1, 1] = true := ok112Result.down
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 10000 in
private def ok113Result : PLift (rowCheck 9 6 data [3, 1, 1] = true) := ⟨by
  apply batch_ok
  refine split_all 1 (by decide +kernel) ?_
  refine split_all 1 (by decide +kernel) ?_
  refine split_all 2 (by decide +kernel) ?_
  refine split_all 2 (by decide +kernel) ?_
  refine split_all 1 (by decide +kernel) ?_
  refine split_all 2 (by decide +kernel) ?_
  refine split_all 1 (by decide +kernel) ?_
  refine split_all 1 (by decide +kernel) ?_
  refine split_all 2 (by decide +kernel) ?_
  refine split_all 1 (by decide +kernel) ?_
  refine split_all 2 (by decide +kernel) ?_
  refine split_all 2 (by decide +kernel) ?_
  refine split_all 1 (by decide +kernel) ?_
  decide +kernel⟩
lemma ok113 : rowCheck 9 6 data [3, 1, 1] = true := ok113Result.down
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 10000 in
private def ok114Result : PLift (rowCheck 9 6 data [4, 1, 1] = true) := ⟨by
  apply batch_ok
  refine split_all 6 (by decide +kernel) ?_
  refine split_all 7 (by decide +kernel) ?_
  decide +kernel⟩
lemma ok114 : rowCheck 9 6 data [4, 1, 1] = true := ok114Result.down
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 10000 in
private def ok122Result : PLift (rowCheck 9 6 data [2, 2, 1] = true) := ⟨by
  apply batch_ok
  refine split_all 1 (by decide +kernel) ?_
  refine split_all 1 (by decide +kernel) ?_
  refine split_all 1 (by decide +kernel) ?_
  refine split_all 1 (by decide +kernel) ?_
  refine split_all 1 (by decide +kernel) ?_
  refine split_all 1 (by decide +kernel) ?_
  refine split_all 1 (by decide +kernel) ?_
  refine split_all 1 (by decide +kernel) ?_
  refine split_all 2 (by decide +kernel) ?_
  refine split_all 1 (by decide +kernel) ?_
  refine split_all 1 (by decide +kernel) ?_
  refine split_all 1 (by decide +kernel) ?_
  refine split_all 1 (by decide +kernel) ?_
  refine split_all 1 (by decide +kernel) ?_
  refine split_all 1 (by decide +kernel) ?_
  refine split_all 1 (by decide +kernel) ?_
  refine split_all 1 (by decide +kernel) ?_
  refine split_all 1 (by decide +kernel) ?_
  refine split_all 1 (by decide +kernel) ?_
  decide +kernel⟩
lemma ok122 : rowCheck 9 6 data [2, 2, 1] = true := ok122Result.down
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 10000 in
lemma all3 : (labels 3).all (rowCheck 9 6 data) = true := by
  simp only [labels, List.all_cons, List.all_nil, Bool.and_self,
    ok000, ok001, ok002, ok003, ok004, ok005, ok011, ok012, ok013, ok014, ok015, ok022, ok023, ok024, ok111, ok112, ok113, ok114, ok122]
end MincCert.T3

namespace MincCert.T3

theorem checked : Checked 9 6 5 5 0 12006 3 data labels := by
  refine ⟨by decide, by decide, by decide, linesWide, profilesWide, slicesWide, ?_, ?_, ?_, ?_, ?_⟩
  · intro k h1 h2
    rcases (show k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl
    · exact check1
    · exact check2
    · exact check3
  · intro k h1 h2
    rcases (show k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl
    · exact included1
    · exact included2
    · exact included3
  · intro k h1 h2
    rcases (show k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl
    · exact all1
    · exact all2
    · exact all3
  · intro k h1 h2
    rcases (show k = 4 by omega) with rfl
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · left; rfl
end MincCert.T3

-- Reduction to a small cut in the remaining degree-five case.

open Finset
namespace MincCert

def SmallCase : Prop :=
  ∀ (A : Mat 9), (∀ i, ∑ j, A i j = 5) → (∀ j, ∑ i, A i j = 5) →
    (∀ i j, A i j ≤ 2) → 0 < volume mark2 A → volume mark2 A ≤ 4 →
    ∀ I J : Sub 9, I.card = 4 → J.card = 4 → 16 ≤ (∑ i ∈ I, slice A J i) →
      2736 ≤ A.permanent

lemma one_cell {n : ℕ} (g : ℕ → ℕ) (A : Mat n) (i j : Fin n) :
    g (A i j) ≤ volume g A := by
  have h : g (A i j) ≤ mass g (A i) :=
    single_le_sum (f := fun k => g (A i k)) (fun _ _ => Nat.zero_le _) (mem_univ j)
  exact h.trans (single_le_sum (f := fun k => mass g (A k)) (fun _ _ => Nat.zero_le _) (mem_univ i))

lemma no_three (A : Mat 9) (ha : Budget 5 4 A) (hz : volume mark3 A = 0) (i j : Fin 9) :
    A i j ≤ 2 := by
  have hh := ha.cell (by decide) (by decide) (by decide) i j
  have he := one_cell mark3 A i j
  rw [hz, mark3] at he
  split at he <;> omega

lemma five (small : SmallCase) (A : Mat 9) (hr : ∀ i, ∑ j, A i j = 5)
    (hc : ∀ j, ∑ i, A i j = 5) (hn : 0 < volume mark2 A)
    (ha : Budget 5 4 A) (ht : Budget 5 4 A.transpose) :
    2681 < A.permanent := by
  by_cases hz : volume mark3 A = 0
  · by_cases hq : Cut 5 5 A
    · exact T5.checked.apply A hr hc ha ht hn (by rw [hz]; rfl) hq
    · unfold Cut at hq
      push Not at hq
      obtain ⟨J,I,hJ,hI,hcut⟩ := hq
      have hb : volume mark2 A ≤ 4 := by
        refine le_trans ?_ (ha.all (by decide) (by decide))
        refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
        have hij := no_three A ha hz i j
        interval_cases A i j <;> decide
      exact lt_of_lt_of_le (by decide : 2681 < 2736)
        (small A hr hc (no_three A ha hz) hn hb I J hI hJ (by omega))
  · have he (t : ℕ) (ht : t ≠ 0) : T4.data.B.mode t = true := by
      change decide (0 < t) = true
      exact decide_eq_true (Nat.pos_of_ne_zero ht)
    exact T4.checked.apply A hr hc ha ht hn (he _ hz) (cut_zero A hc)

theorem reduce (small : SmallCase) (n d r b v : ℕ)
    (h : (n,d,r,b,v) = (8,5,4,3,1249) ∨
        (n,d,r,b,v) = (8,6,3,3,4738) ∨
        (n,d,r,b,v) = (9,5,5,4,2681) ∨
        (n,d,r,b,v) = (9,6,5,5,12006) ∨
        (n,d,r,b,v) = (9,7,3,4,43387))
    (A : Mat n) (reg : (∀ i, ∑ j, A i j = d) ∧ (∀ j, ∑ i, A i j = d))
    (bad : ¬ (∀ i j, A i j = 0 ∨ A i j = 1))
    (ha : Budget r b A) (ht : Budget r b A.transpose) :
    v < A.permanent := by
  have hn : 0 < volume mark2 A := by
    by_contra! he
    apply bad
    intro i j
    have hh := (one_cell mark2 A i j).trans he
    rw [mark2] at hh
    split at hh <;> omega
  obtain ⟨hr,hc⟩ := reg
  simp only [Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩
  · exact T2.checked.apply A hr hc ha ht hn rfl (cut_zero A hc)
  · exact T0.checked.apply A hr hc ha ht hn rfl (cut_zero A hc)
  · exact five small A hr hc hn ha ht
  · exact T3.checked.apply A hr hc ha ht hn rfl (cut_zero A hc)
  · exact T1.checked.apply A hr hc ha ht hn rfl (cut_zero A hc)

end MincCert

-- Perfect matchings, cut decomposition and the first three crossing orders.

section
open Finset
open scoped Classical
namespace MincCert.Block

abbrev Edges (n : ℕ) := Finset (Fin n × Fin n)
variable {n : ℕ}

def rows (s : Edges n) := s.image Prod.fst
def cols (s : Edges n) := s.image Prod.snd

structure Sparse (s : Edges n) : Prop where
  left : Set.InjOn Prod.fst (s : Set (Fin n × Fin n))
  right : Set.InjOn Prod.snd (s : Set (Fin n × Fin n))

def weight (A : Mat n) (s : Edges n) := ∏ e ∈ s, A e.1 e.2

noncomputable def tiles (I J : Sub n) : Finset (Edges n) :=
  univ.filter fun s => Sparse s ∧ rows s ⊆ I ∧ cols s ⊆ J

noncomputable def perf (I J : Sub n) : Finset (Edges n) :=
  univ.filter fun s => Sparse s ∧ rows s = I ∧ cols s = J

noncomputable def pm (A : Mat n) (I J : Sub n) := ∑ s ∈ perf I J, weight A s

variable {s t : Edges n} {I J : Sub n} {e : Fin n × Fin n}

lemma mem_tiles : s ∈ tiles I J ↔ Sparse s ∧ rows s ⊆ I ∧ cols s ⊆ J := by simp [tiles]
lemma mem_perf : s ∈ perf I J ↔ Sparse s ∧ rows s = I ∧ cols s = J := by simp [perf]
lemma row_mem (h : e ∈ s) : e.1 ∈ rows s := mem_image_of_mem _ h
lemma col_mem (h : e ∈ s) : e.2 ∈ cols s := mem_image_of_mem _ h
lemma row_union : rows (s ∪ t) = rows s ∪ rows t := image_union _ _
lemma col_union : cols (s ∪ t) = cols s ∪ cols t := image_union _ _

lemma sparse_single (e : Fin n × Fin n) : Sparse ({e} : Edges n) := by
  constructor <;> intro a ha b hb _ <;> simp at ha hb <;> exact ha.trans hb.symm

lemma Sparse.sub {s t : Edges n} (h : Sparse t) (h' : s ⊆ t) : Sparse s :=
  ⟨h.left.mono h',h.right.mono h'⟩

lemma Sparse.union (h : Sparse s) (g : Sparse t) (hr : Disjoint (rows s) (rows t))
    (hc : Disjoint (cols s) (cols t)) : Sparse (s ∪ t) := by
  constructor
  · intro a ha b hb he
    rcases mem_union.mp ha with ha | ha <;> rcases mem_union.mp hb with hb | hb
    · exact h.left ha hb he
    · exact False.elim (disjoint_left.mp hr (row_mem ha) (he.symm ▸ row_mem hb))
    · exact False.elim (disjoint_left.mp hr (row_mem hb) (he ▸ row_mem ha))
    · exact g.left ha hb he
  · intro a ha b hb he
    rcases mem_union.mp ha with ha | ha <;> rcases mem_union.mp hb with hb | hb
    · exact h.right ha hb he
    · exact False.elim (disjoint_left.mp hc (col_mem ha) (he.symm ▸ col_mem hb))
    · exact False.elim (disjoint_left.mp hc (col_mem hb) (he ▸ col_mem ha))
    · exact g.right ha hb he

lemma disjoint_rows (hr : Disjoint (rows s) (rows t)) : Disjoint s t :=
  disjoint_left.mpr fun _ hs ht => disjoint_left.mp hr (row_mem hs) (row_mem ht)

lemma weight_union (A : Mat n) (hr : Disjoint (rows s) (rows t)) :
    weight A (s ∪ t) = weight A s * weight A t := prod_union (disjoint_rows hr)

def graph (σ : Equiv.Perm (Fin n)) : Edges n := univ.image fun i => (i,σ i)
lemma mem_graph (σ : Equiv.Perm (Fin n)) (x : Fin n × Fin n) :
    x ∈ graph σ ↔ σ x.1 = x.2 := by
  rcases x with ⟨i,j⟩
  simp [graph]

lemma graph_full (σ : Equiv.Perm (Fin n)) : graph σ ∈ perf univ univ := by
  rw [mem_perf]
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro a ha b hb he
    exact Prod.ext he ((mem_graph _ _ |>.mp ha).symm.trans
      ((congrArg σ he).trans ((mem_graph _ _).mp hb)))
  · intro a ha b hb he
    exact Prod.ext (σ.injective (((mem_graph _ _).mp ha).trans
      (he.trans ((mem_graph _ _).mp hb).symm))) he
  · ext i
    exact iff_of_true (row_mem (e := (i,σ i)) ((mem_graph σ _).mpr rfl)) (mem_univ _)
  · ext j
    exact iff_of_true (col_mem (e := (σ.symm j,j))
      ((mem_graph σ _).mpr (σ.apply_symm_apply j))) (mem_univ _)

lemma full_graph (h : s ∈ perf univ univ) : ∃ σ : Equiv.Perm (Fin n), graph σ = s := by
  obtain ⟨hs,hr,_⟩ := mem_perf.mp h
  have h1 (i : Fin n) : ∃ j, (i,j) ∈ s := by
    have hi : i ∈ rows s := by rw [hr]; exact mem_univ _
    obtain ⟨⟨a,b⟩,he,hx⟩ := mem_image.mp hi
    change a = i at hx
    exact ⟨b, hx ▸ he⟩
  choose f hf using h1
  have hi : Function.Injective f := by
    intro i j hij
    exact congrArg Prod.fst (hs.right (hf i) (hf j) hij)
  let σ := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi)
  refine ⟨σ,?_⟩
  ext ⟨i,j⟩
  rw [mem_graph]
  change f i = j ↔ _
  exact ⟨fun he => he ▸ hf i, fun he => congrArg Prod.snd (hs.left (hf i) he rfl)⟩

lemma pm_full (A : Mat n) : pm A univ univ = A.permanent := by
  rw [← Matrix.permanent_transpose]
  change _ = ∑ σ : Equiv.Perm (Fin n), ∏ i, A i (σ i)
  symm
  refine sum_bij (fun σ _ => graph σ) (fun σ _ => graph_full σ) ?_ ?_ ?_
  · intro σ _ τ _ he
    apply Equiv.ext
    intro i
    have h : (i,σ i) ∈ graph τ := by rw [← he]; exact (mem_graph σ _).mpr rfl
    exact ((mem_graph _ _).mp h).symm
  · intro s hs
    obtain ⟨σ,hσ⟩ := full_graph hs
    exact ⟨σ,mem_univ _,hσ⟩
  · intro σ _
    rw [weight, graph, prod_image]
    exact fun _ _ _ _ he => congrArg Prod.fst he

lemma pm_empty (A : Mat n) : pm A ∅ ∅ = 1 := by
  have h : perf (∅ : Sub n) ∅ = {∅} := by
    ext s
    rw [mem_perf, mem_singleton]
    constructor
    · rintro ⟨_,he,_⟩
      simpa [rows] using he
    · rintro rfl
      simp [rows, cols, show Sparse (∅ : Edges n) by
        constructor <;> intro x hx <;> simp at hx]
  rw [pm, h, sum_singleton]
  exact prod_empty

end MincCert.Block
end

open Finset
namespace MincCert.Block
variable {n : ℕ} {I J : Sub n} {u a b v : Edges n}

def assemble (u v a b : Edges n) := (u ∪ a) ∪ (v ∪ b)

lemma join (hu : u ∈ tiles I Jᶜ) (hv : v ∈ tiles Iᶜ J)
    (ha : a ∈ perf (I \ rows u) (J \ cols v)) (hb : b ∈ perf (Iᶜ \ rows v) (Jᶜ \ cols u))
    (A : Mat n) :
    assemble u v a b ∈ perf univ univ ∧
    weight A (assemble u v a b) = weight A u * weight A v * (weight A a * weight A b) := by
  obtain ⟨gu,ru,cu⟩ := mem_tiles.mp hu
  obtain ⟨gv,rv,cv⟩ := mem_tiles.mp hv
  obtain ⟨ga,ra,ca⟩ := mem_perf.mp ha
  obtain ⟨gb,rb,cb⟩ := mem_perf.mp hb
  have ura : Disjoint (rows u) (rows a) := by
    rw [ra]
    exact disjoint_left.mpr fun _ he hf => (mem_sdiff.mp hf).2 he
  have vrb : Disjoint (rows v) (rows b) := by
    rw [rb]
    exact disjoint_left.mpr fun _ he hf => (mem_sdiff.mp hf).2 he
  have uca : Disjoint (cols u) (cols a) := by
    rw [ca]
    exact disjoint_left.mpr fun _ he hf => mem_compl.mp (cu he) (mem_sdiff.mp hf).1
  have vcb : Disjoint (cols v) (cols b) := by
    rw [cb]
    exact disjoint_left.mpr fun _ he hf => mem_compl.mp (mem_sdiff.mp hf).1 (cv he)
  have ra' : rows (u ∪ a) = I := by rw [row_union, ra, union_sdiff_of_subset ru]
  have rb' : rows (v ∪ b) = Iᶜ := by rw [row_union, rb, union_sdiff_of_subset rv]
  have dr : Disjoint (rows (u ∪ a)) (rows (v ∪ b)) := by rw [ra', rb']; exact disjoint_compl_right
  have dc : Disjoint (cols (u ∪ a)) (cols (v ∪ b)) := by
    rw [col_union, col_union, ca, cb, disjoint_left]
    intro j hj hk
    simp only [mem_union, mem_sdiff, mem_compl] at hj hk
    have h1 : j ∈ cols u → j ∉ J := fun h => mem_compl.mp (cu h)
    have h2 : j ∈ cols v → j ∈ J := fun h => cv h
    grind
  unfold assemble
  constructor
  · rw [mem_perf]
    refine ⟨(gu.union ga ura uca).union (gv.union gb vrb vcb) dr dc, ?_, ?_⟩
    · rw [row_union, ra', rb', union_compl]
    · rw [col_union, col_union, col_union, ca, cb]
      ext j
      simp only [mem_union, mem_sdiff, mem_compl, mem_univ, iff_true]
      grind
  · rw [weight_union A dr, weight_union A ura, weight_union A vrb]
    ring

def clip (I J : Sub n) (s : Edges n) := s.filter fun e => e.1 ∈ I ∧ e.2 ∈ J

lemma clips (hu : u ∈ tiles I Jᶜ) (hv : v ∈ tiles Iᶜ J)
    (ha : a ∈ perf (I \ rows u) (J \ cols v)) (hb : b ∈ perf (Iᶜ \ rows v) (Jᶜ \ cols u)) :
    let g := assemble u v a b
    clip I Jᶜ g = u ∧ clip Iᶜ J g = v ∧ clip I J g = a ∧ clip Iᶜ Jᶜ g = b := by
  obtain ⟨_,ru,cu⟩ := mem_tiles.mp hu
  obtain ⟨_,rv,cv⟩ := mem_tiles.mp hv
  obtain ⟨_,ra,ca⟩ := mem_perf.mp ha
  obtain ⟨_,rb,cb⟩ := mem_perf.mp hb
  have hu (e) (h : e ∈ u) : e.1 ∈ I ∧ e.2 ∉ J := ⟨ru (row_mem h),mem_compl.mp (cu (col_mem h))⟩
  have hv (e) (h : e ∈ v) : e.1 ∉ I ∧ e.2 ∈ J := ⟨mem_compl.mp (rv (row_mem h)),cv (col_mem h)⟩
  have ha (e) (h : e ∈ a) : e.1 ∈ I ∧ e.2 ∈ J :=
    ⟨(mem_sdiff.mp (ra ▸ row_mem h : e.1 ∈ I \ rows u)).1,
     (mem_sdiff.mp (ca ▸ col_mem h : e.2 ∈ J \ cols v)).1⟩
  have hb (e) (h : e ∈ b) : e.1 ∉ I ∧ e.2 ∉ J :=
    ⟨mem_compl.mp (mem_sdiff.mp (rb ▸ row_mem h : e.1 ∈ Iᶜ \ rows v)).1,
     mem_compl.mp (mem_sdiff.mp (cb ▸ col_mem h : e.2 ∈ Jᶜ \ cols u)).1⟩
  refine ⟨?_,?_,?_,?_⟩ <;> ext e <;>
    simp only [clip, assemble, mem_filter, mem_union, mem_compl] <;> grind

abbrev Pieces (n : ℕ) := Σ _ : Edges n, Σ _ : Edges n, Edges n × Edges n

noncomputable def pieces (I J : Sub n) : Finset (Pieces n) :=
  (tiles I Jᶜ).sigma fun u => (tiles Iᶜ J).sigma fun v =>
    (perf (I \ rows u) (J \ cols v)) ×ˢ (perf (Iᶜ \ rows v) (Jᶜ \ cols u))

def weld (z : Pieces n) := assemble z.1 z.2.1 z.2.2.1 z.2.2.2

lemma mem_pieces : (⟨u,v,a,b⟩ : Pieces n) ∈ pieces I J ↔
    u ∈ tiles I Jᶜ ∧ v ∈ tiles Iᶜ J ∧ a ∈ perf (I \ rows u) (J \ cols v) ∧
    b ∈ perf (Iᶜ \ rows v) (Jᶜ \ cols u) := by
  simp [pieces]

lemma weld_inj (I J : Sub n) : Set.InjOn weld (pieces I J : Set (Pieces n)) := by
  rintro ⟨u,v,a,b⟩ h ⟨u',v',a',b'⟩ h' e
  obtain ⟨hu,hv,ha,hb⟩ := mem_pieces.mp h
  obtain ⟨hu',hv',ha',hb'⟩ := mem_pieces.mp h'
  have hc := clips hu hv ha hb
  have hc' := clips hu' hv' ha' hb'
  change assemble u v a b = assemble u' v' a' b' at e
  dsimp only at hc hc'
  rw [e] at hc
  rw [← hc.1, ← hc.2.1, ← hc.2.2.1, ← hc.2.2.2, hc'.1, hc'.2.1, hc'.2.2.1, hc'.2.2.2]

noncomputable def crossTerm (A : Mat n) (I J : Sub n) (u v : Edges n) :=
  weight A u * weight A v * (pm A (I \ rows u) (J \ cols v) * pm A (Iᶜ \ rows v) (Jᶜ \ cols u))

lemma block_sum (A : Mat n) (I J : Sub n) :
    (∑ u ∈ tiles I Jᶜ, ∑ v ∈ tiles Iᶜ J, crossTerm A I J u v) ≤ A.permanent := by
  rw [← pm_full]
  have h : (pieces I J).image weld ⊆ perf univ univ := by
    intro s hs
    obtain ⟨⟨u,v,a,b⟩,hp,rfl⟩ := mem_image.mp hs
    obtain ⟨hu,hv,ha,hb⟩ := mem_pieces.mp hp
    exact (join hu hv ha hb A).1
  refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg h
    (fun _ _ _ => Nat.zero_le _) (f := weight A))
  rw [sum_image (weld_inj I J), pieces, sum_sigma]
  refine sum_congr rfl fun u hu => ?_
  rw [sum_sigma]
  refine sum_congr rfl fun v hv => ?_
  rw [sum_product, crossTerm, pm, pm, sum_mul, mul_sum]
  refine sum_congr rfl fun a ha => ?_
  rw [mul_sum, mul_sum]
  exact sum_congr rfl fun b hb => (join hu hv ha hb A).2.symm

end MincCert.Block

open Finset
namespace MincCert.Block

variable {n : ℕ}

noncomputable def layer (I J : Sub n) (k : ℕ) :=
  (tiles I J).filter fun s => s.card = k

noncomputable def stage (A : Mat n) (I J : Sub n) (k : ℕ) :=
  ∑ u ∈ layer I Jᶜ k, ∑ v ∈ layer Iᶜ J k, crossTerm A I J u v

lemma three_stages (A : Mat n) (I J : Sub n) :
    stage A I J 0 + stage A I J 1 + stage A I J 2 ≤ A.permanent := by
  have hh (s : Finset (Edges n)) (f : Edges n → ℕ) :
      (∑ k ∈ range 3, ∑ u ∈ s.filter (fun u => u.card = k), f u) ≤ ∑ u ∈ s, f u := by
    simp only [sum_filter]
    rw [sum_comm]
    apply sum_le_sum
    intro u _
    simp only [sum_ite_eq]
    split <;> omega
  apply le_trans _ (block_sum A I J)
  have h (k : ℕ) : stage A I J k ≤
      ∑ u ∈ layer I Jᶜ k, ∑ v ∈ tiles Iᶜ J, crossTerm A I J u v :=
    sum_le_sum fun _ _ => sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun _ _ _ => Nat.zero_le _)
  refine le_trans (add_le_add (add_le_add (h 0) (h 1)) (h 2)) ?_
  simpa [sum_range_succ,layer] using hh (tiles I Jᶜ)
    (fun u => ∑ v ∈ tiles Iᶜ J, crossTerm A I J u v)

lemma layer_zero (I J : Sub n) : layer I J 0 = {∅} := by
  ext s
  have h : Sparse (∅ : Edges n) := by constructor <;> intro x hx <;> simp at hx
  simp [layer, mem_tiles, and_comm]
  rintro rfl
  simp [rows, cols,h]

lemma stage_zero (A : Mat n) (I J : Sub n) :
    stage A I J 0 = pm A I J * pm A Iᶜ Jᶜ := by
  simp [stage, layer_zero, crossTerm, rows, cols, weight]

lemma layer_one (I J : Sub n) :
    layer I J 1 = (I ×ˢ J).image (fun e => ({e} : Edges n)) := by
  ext s
  rw [layer, mem_filter, mem_image]
  constructor
  · rintro ⟨h, hc⟩
    obtain ⟨e,rfl⟩ := card_eq_one.mp hc
    exact ⟨e, mem_product.mpr ⟨(mem_tiles.mp h).2.1 (row_mem (mem_singleton_self _)),
      (mem_tiles.mp h).2.2 (col_mem (mem_singleton_self _))⟩,rfl⟩
  · rintro ⟨e,he,rfl⟩
    obtain ⟨hi,hj⟩ := mem_product.mp he
    simp [mem_tiles, sparse_single, rows, cols, hi, hj]

lemma one_sum (I J : Sub n) (f : Edges n → ℕ) :
    (∑ u ∈ layer I J 1, f u) = ∑ i ∈ I, ∑ j ∈ J, f {(i,j)} := by
  rw [layer_one, sum_image, sum_product]
  exact fun _ _ _ _ h => singleton_injective h

noncomputable def minor (A : Mat n) (I J : Sub n) (i j : Fin n) :=
  pm A (I.erase i) (J.erase j)

def outR (A : Mat n) (J : Sub n) (i : Fin n) := ∑ j ∈ Jᶜ, A i j
def outC (A : Mat n) (I : Sub n) (j : Fin n) := ∑ i ∈ Iᶜ, A i j
noncomputable def aggregate (A : Mat n) (I J : Sub n) (f : Fin n → Fin n → ℕ) :=
  ∑ i ∈ I, ∑ j ∈ J, outR A J i * outC A I j * f i j

lemma first_collect (A : Mat n) (I J : Sub n) (f : Fin n → Fin n → ℕ) :
    (∑ i ∈ I, ∑ t ∈ Jᶜ, ∑ s ∈ Iᶜ, ∑ j ∈ J, A i t * A s j * f i j) =
      aggregate A I J f := by
  refine sum_congr rfl fun i _ => ?_
  simp_rw [sum_comm (s := Iᶜ) (t := J)]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp only [outR, outC, sum_mul, mul_sum]
  exact sum_comm

lemma second_collect (A : Mat n) (I J : Sub n) (f : Fin n → Fin n → ℕ) :
    (∑ i ∈ I, ∑ t ∈ Jᶜ, ∑ s ∈ Iᶜ, ∑ j ∈ J, A i t * A s j * f s t) =
      aggregate A Iᶜ Jᶜ f := by
  rw [sum_comm]
  simp_rw [sum_comm (s := I) (t := Iᶜ)]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
  simp only [outR, outC, compl_compl]
  rw [mul_comm (∑ j ∈ J, A s j)]
  simp only [sum_mul, mul_sum]
  exact sum_comm

lemma stage_one (A : Mat n) (I J : Sub n) :
    stage A I J 1 =
      ∑ i ∈ I, ∑ t ∈ Jᶜ, ∑ s ∈ Iᶜ, ∑ j ∈ J,
        A i t * A s j * (minor A I J i j * minor A Iᶜ Jᶜ s t) := by
  simp only [stage, one_sum]
  simp [crossTerm, weight, rows, cols, minor, sdiff_singleton_eq_erase]

def Live (A : Mat n) (I J : Sub n) (s t : Fin n) :=
  0 < outR A J s ∧ 0 < outC A I t

noncomputable def Q (A : Mat n) (I J : Sub n) :=
  aggregate A I J (minor A I J)

noncomputable def loss (A : Mat n) (I J : Sub n) (T : ℕ) :=
  aggregate A I J (fun i j => T - minor A I J i j)

lemma stage_one_bound (A : Mat n) (I J : Sub n) (T Y : ℕ)
    (hY : ∀ s ∈ Iᶜ, ∀ t ∈ Jᶜ, Live A Iᶜ Jᶜ s t → minor A Iᶜ Jᶜ s t ≤ Y) :
    T * Q A Iᶜ Jᶜ ≤ stage A I J 1 + Y * loss A I J T := by
  rw [Q, loss, ← second_collect, ← first_collect, stage_one]
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i hi => sum_le_sum fun t ht =>
    sum_le_sum fun s hs => sum_le_sum fun j hj => ?_
  by_cases h1 : A i t = 0
  · simp [h1]
  by_cases h2 : A s j = 0
  · simp [h2]
  have hy := hY s hs t ht (by
    simp only [Live,outR,outC,compl_compl]
    exact ⟨lt_of_lt_of_le (Nat.pos_of_ne_zero h2)
      (single_le_sum (f := A s) (fun _ _ => Nat.zero_le _) hj),
      lt_of_lt_of_le (Nat.pos_of_ne_zero h1)
      (single_le_sum (f := fun k => A k t) (fun _ _ => Nat.zero_le _) hi)⟩)
  let x := minor A I J i j
  let y := minor A Iᶜ Jᶜ s t
  have he : T*y ≤ x*y + Y*(T-x) := by
    calc
      _ ≤ (x+(T-x))*y := Nat.mul_le_mul_right y (by omega)
      _ ≤ _ := by
        rw [add_mul, mul_comm (T-x)]
        exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hy) _
  rw [mul_left_comm T, mul_left_comm Y, ← mul_add]
  exact Nat.mul_le_mul_left _ he

end MincCert.Block

-- Losses from pairs of crossing edges sharing an endpoint.

section
open Finset
open scoped Classical
namespace MincCert.Block
variable {n : ℕ}
abbrev Edge (n : ℕ) := Fin n × Fin n
def val (A : Mat n) (e : Edge n) := A e.1 e.2

noncomputable def ticket (A : Mat n) (I J : Sub n) (e f : Edge n) : ℕ :=
  if ({e,f} : Edges n) ∈ layer I J 2 then val A e * val A f else 0

noncomputable def doubles (A : Mat n) (I J : Sub n) := ∑ s ∈ layer I J 2, weight A s

lemma ordered_two (A : Mat n) (I J : Sub n) :
    (∑ e ∈ I ×ˢ J, ∑ f ∈ I ×ˢ J, ticket A I J e f) = 2*doubles A I J := by
  let E := I ×ˢ J
  have tt (e f : Edge n) : ticket A I J e f =
      ∑ S ∈ layer I J 2, if ({e,f} : Edges n) = S then val A e * val A f else 0 := by
    rw [sum_ite_eq]
    rfl
  simp_rw [tt, sum_comm (s := I ×ˢ J) (t := layer I J 2)]
  rw [doubles, mul_sum]
  apply sum_congr rfl
  intro S hS
  obtain ⟨ht,hc⟩ := mem_filter.mp hS
  obtain ⟨x,y,hn,rfl⟩ := card_eq_two.mp hc
  have hm (a) (h : a ∈ ({x,y} : Edges n)) : a ∈ E :=
    mem_product.mpr ⟨(mem_tiles.mp ht).2.1 (row_mem h), (mem_tiles.mp ht).2.2 (col_mem h)⟩
  have hx := hm x (by simp)
  have hy := hm y (by simp)
  have he (e f : Edge n) : (if ({e,f} : Edges n) = {x,y} then val A e * val A f else 0) =
      (if e = x then if f = y then val A x * val A y else 0 else 0) +
      (if e = y then if f = x then val A y * val A x else 0 else 0) := by
    by_cases h : ({e,f} : Edges n) = {x,y}
    · have hx' : x ∈ ({e,f} : Edges n) := by rw [h]; simp
      have hy' : y ∈ ({e,f} : Edges n) := by rw [h]; simp
      simp only [mem_insert, mem_singleton] at hx' hy'
      have hor : (e = x ∧ f = y) ∨ (e = y ∧ f = x) := by grind
      rw [if_pos h]
      rcases hor with ⟨he,hf⟩ | ⟨he,hf⟩ <;> simp [he,hf, hn, Ne.symm hn]
    · have h1 : e = x → f ≠ y := by rintro rfl rfl; exact h rfl
      have h2 : e = y → f ≠ x := by rintro rfl rfl; exact h (pair_comm _ _)
      rw [if_neg h]
      split_ifs <;> grind
  simp_rw [he, sum_add_distrib]
  rw [sum_comm (s := I ×ˢ J), sum_comm (s := I ×ˢ J) (f := fun e f =>
    if e = y then if f = x then val A y * val A x else 0 else 0)]
  simp [E] at hx hy
  simp [hx, hy, weight, val, hn]
  ring

lemma collision (A : Mat n) (I J : Sub n) (e : Edge n) (he : e ∈ I ×ˢ J)
    (f : Edge n) (hf : f ∈ I ×ˢ J) :
    val A e * val A f + (if e = f then val A e else 0) ≤
      ticket A I J e f + (if e.1 = f.1 then val A e * val A f else 0) +
        (if e.2 = f.2 then val A e * val A f else 0) := by
  by_cases h : e = f
  · subst f
    simp only [if_true]
    have hsq : val A e ≤ val A e * val A e := Nat.le_mul_self _
    omega
  rw [if_neg h, add_zero]
  by_cases h1 : e.1 = f.1
  · rw [if_pos h1]; omega
  by_cases h2 : e.2 = f.2
  · rw [if_pos h2]; omega
  have ht : ({e,f} : Edges n) ∈ layer I J 2 := by
    rw [layer, mem_filter, mem_tiles]
    obtain ⟨hei,hej⟩ := mem_product.mp he
    obtain ⟨hfi,hfj⟩ := mem_product.mp hf
    refine ⟨⟨?_,by simp [rows,insert_subset_iff,hei,hfi],by simp [cols,insert_subset_iff,hej,hfj]⟩, by simp [h]⟩
    have hsu : Sparse (({e} : Edges n) ∪ {f}) := (sparse_single _).union (sparse_single _)
      (by simp [rows,h1]) (by simp [cols,h2])
    simpa using hsu
  simp [ticket,ht,h1,h2]

lemma sq_choose (x : ℕ) : x*x = 2*x.choose 2 + x := by
  induction x with
  | zero => decide
  | succ x ih =>
    rw [Nat.choose, Nat.choose_one_right, show (1:ℕ) + 1 = 2 from rfl, add_mul, mul_add, ih, one_mul, mul_one]
    omega

lemma collision_total (A : Mat n) (I J : Sub n) :
    (∑ i ∈ I, ∑ j ∈ J, A i j).choose 2 ≤ doubles A I J +
       (∑ i ∈ I, (∑ j ∈ J, A i j).choose 2) +
       (∑ j ∈ J, (∑ i ∈ I, A i j).choose 2) := by
  let E := I ×ˢ J
  let K := ∑ i ∈ I, ∑ j ∈ J, A i j
  have h : (∑ e ∈ E, ∑ f ∈ E, (val A e * val A f + if e = f then val A e else 0)) ≤
      ∑ e ∈ E, ∑ f ∈ E, (ticket A I J e f +
       (if e.1 = f.1 then val A e * val A f else 0) +
       (if e.2 = f.2 then val A e * val A f else 0)) :=
    sum_le_sum fun e he => sum_le_sum fun f hf => collision A I J e he f hf
  have hk : (∑ e ∈ E, val A e) = K := sum_product I J (val A)
  have h0 : (∑ e ∈ E, ∑ f ∈ E, if e = f then val A e else 0) = K := by
    rw [← hk]
    exact sum_congr rfl fun e he => by simp [he]
  have hr : (∑ e ∈ E, ∑ f ∈ E, if e.1 = f.1 then val A e * val A f else 0) =
      ∑ i ∈ I, (∑ j ∈ J, A i j)*(∑ j ∈ J, A i j) := by
    simp only [E,sum_product,val]
    apply sum_congr rfl
    intro i hi
    rw [sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_comm, mul_sum]
    simp [hi]
  have hc : (∑ e ∈ E, ∑ f ∈ E, if e.2 = f.2 then val A e * val A f else 0) =
      ∑ j ∈ J, (∑ i ∈ I, A i j)*(∑ i ∈ I, A i j) := by
    simp only [E,sum_product,val]
    rw [sum_comm]
    apply sum_congr rfl
    intro j hj
    rw [sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    simp [hj]
  have h1 : (∑ e ∈ E, ∑ f ∈ E, val A e * val A f) = K*K := by
    rw [← hk, sum_mul]
    simp_rw [mul_sum]
  have hk' : (∑ j ∈ J, ∑ i ∈ I, A i j) = K := sum_comm
  simp only [sum_add_distrib] at h
  rw [h1, h0, hr, hc, ordered_two] at h
  simp only [sq_choose, sum_add_distrib, ← mul_sum, hk'] at h
  unfold K at h
  omega

end MincCert.Block
end

open Finset
namespace MincCert.Block

variable {n : ℕ} {I J : Sub n} {A : Mat n} {u v : Edges n}

def ActiveR (A : Mat n) (J X : Sub n) := ∀ i ∈ X, 0 < outR A J i
def ActiveC (A : Mat n) (I Y : Sub n) := ∀ j ∈ Y, 0 < outC A I j

def Low2 (A : Mat n) (I J : Sub n) (a : ℕ) : Prop :=
  ∀ X ⊆ I, ∀ Y ⊆ J, X.card = 2 → Y.card = 2 → ActiveR A J X → ActiveC A I Y →
    a ≤ pm A (I \ X) (J \ Y)

def High1 (A : Mat n) (I J : Sub n) (Y : ℕ) : Prop :=
  ∀ s ∈ I, ∀ t ∈ J, Live A I J s t → minor A I J s t ≤ Y

lemma weight_active (hu : u ∈ tiles I J) (hw : weight A u ≠ 0) :
    ActiveR A Jᶜ (rows u) ∧ ActiveC A Iᶜ (cols u) := by
  obtain ⟨_,hr,hc⟩ := mem_tiles.mp hu
  have h (e : Edge n) (he : e ∈ u) : 0 < A e.1 e.2 := by
    by_contra! hn
    exact hw (prod_eq_zero he (Nat.eq_zero_of_le_zero hn))
  constructor
  · intro i hi
    obtain ⟨e,he,rfl⟩ := mem_image.mp hi
    rw [outR, compl_compl]
    exact lt_of_lt_of_le (h e he) (single_le_sum (f := A e.1) (fun _ _ => Nat.zero_le _)
      (hc (col_mem he)))
  · intro j hj
    obtain ⟨e,he,rfl⟩ := mem_image.mp hj
    rw [outC, compl_compl]
    exact lt_of_lt_of_le (h e he) (single_le_sum (f := fun i => A i e.2) (fun _ _ => Nat.zero_le _)
      (hr (row_mem he)))

lemma stage_two_raw (A : Mat n) (I J : Sub n) {a b : ℕ}
    (ha : Low2 A I J a) (hb : Low2 A Iᶜ Jᶜ b) :
    a * b * doubles A I Jᶜ * doubles A Iᶜ J ≤ stage A I J 2 := by
  rw [doubles, doubles]
  conv_lhs => lhs; rw [mul_sum]
  rw [sum_mul]
  refine sum_le_sum fun u hu => ?_
  rw [mul_sum]
  refine sum_le_sum fun v hv => ?_
  by_cases h1 : weight A u = 0
  · simp [h1]
  by_cases h2 : weight A v = 0
  · simp [h2]
  obtain ⟨hu,hu'⟩ := mem_filter.mp hu
  obtain ⟨hv,hv'⟩ := mem_filter.mp hv
  obtain ⟨ur,uc⟩ := weight_active hu h1
  obtain ⟨vr,vc⟩ := weight_active hv h2
  rw [compl_compl] at ur vc
  obtain ⟨gu,ru,cu⟩ := mem_tiles.mp hu
  obtain ⟨gv,rv,cv⟩ := mem_tiles.mp hv
  have hx := ha _ ru _ cv ((card_image_of_injOn gu.left).trans hu')
    ((card_image_of_injOn gv.right).trans hv') ur vc
  have hy := hb _ rv _ cu ((card_image_of_injOn gv.left).trans hv')
    ((card_image_of_injOn gu.right).trans hu') vr uc
  rw [mul_assoc (a*b), mul_comm (a*b)]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hx hy)

def rowPenalty (A : Mat n) (I J : Sub n) := ∑ i ∈ I, (outR A J i).choose 2
def colPenalty (A : Mat n) (I J : Sub n) := ∑ j ∈ J, (outC A I j).choose 2
def ways (K x y : ℕ) := K.choose 2 - x - y

lemma ways_bound (A : Mat n) (I J : Sub n) {K : ℕ}
    (hk : (∑ i ∈ I, ∑ j ∈ Jᶜ, A i j) = K) :
    ways K (rowPenalty A I J) (colPenalty A Iᶜ Jᶜ) ≤ doubles A I Jᶜ := by
  have h := collision_total A I Jᶜ
  rw [hk] at h
  unfold ways rowPenalty colPenalty outR outC
  rw [compl_compl]
  omega

lemma stage_two (A : Mat n) (I J : Sub n) {a b K : ℕ}
    (hU : (∑ i ∈ I, ∑ j ∈ Jᶜ, A i j) = K) (hL : (∑ i ∈ Iᶜ, ∑ j ∈ J, A i j) = K)
    (ha : Low2 A I J a) (hb : Low2 A Iᶜ Jᶜ b) :
    a*b*ways K (rowPenalty A I J) (colPenalty A Iᶜ Jᶜ) *
      ways K (rowPenalty A Iᶜ Jᶜ) (colPenalty A I J) ≤ stage A I J 2 := by
  have h1 := ways_bound A I J hU
  have h2 := ways_bound A Iᶜ Jᶜ (K := K) (by rwa [compl_compl])
  rw [compl_compl, compl_compl] at h2
  exact le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2) (stage_two_raw A I J ha hb)

lemma stage_one_free (A : Mat n) (I J : Sub n) {T Y : ℕ}
    (h : High1 A Iᶜ Jᶜ Y ∨ loss A I J T = 0) :
    T * Q A Iᶜ Jᶜ ≤ stage A I J 1 + Y * loss A I J T := by
  rcases h with h | h
  · exact stage_one_bound A I J T Y h
  let y := ∑ i ∈ Iᶜ, ∑ j ∈ Jᶜ, minor A Iᶜ Jᶜ i j
  have hy : High1 A Iᶜ Jᶜ y := by
    intro i hi j hj _
    exact le_trans (single_le_sum (f := fun k => minor A Iᶜ Jᶜ i k)
      (fun _ _ => Nat.zero_le _) hj) (single_le_sum
        (f := fun k => ∑ t ∈ Jᶜ, minor A Iᶜ Jᶜ k t) (fun _ _ => Nat.zero_le _) hi)
  simpa only [h, mul_zero] using stage_one_bound A I J T y hy

lemma direct (A : Mat n) (I J : Sub n) {a b K T Y : ℕ}
    (hU : (∑ i ∈ I, ∑ j ∈ Jᶜ, A i j) = K) (hL : (∑ i ∈ Iᶜ, ∑ j ∈ J, A i j) = K)
    (ha : Low2 A I J a) (hb : Low2 A Iᶜ Jᶜ b)
    (hy : High1 A Iᶜ Jᶜ Y ∨ loss A I J T = 0) :
    pm A I J * pm A Iᶜ Jᶜ + T * Q A Iᶜ Jᶜ +
      a*b*ways K (rowPenalty A I J) (colPenalty A Iᶜ Jᶜ) *
        ways K (rowPenalty A Iᶜ Jᶜ) (colPenalty A I J) ≤
      A.permanent + Y * loss A I J T := by
  have h0 := three_stages A I J
  rw [stage_zero] at h0
  have h1 := stage_one_free A I J hy
  have h2 := stage_two A I J hU hL ha hb
  omega

end MincCert.Block

-- Products of linear forms encode all block permanents and minors.

open Finset
namespace MincCert.Block

lemma lo {x i : ℕ} (h : digit x i < 2^31) :
    x % radix^(i+1) ≤ 2^31 * radix^i := by
  have he := Nat.mod_lt x (Nat.pow_pos (n := i) (show 0 < radix by decide))
  have h1 : digit x i + 1 ≤ 2^31 := h
  rw [Nat.mod_pow_succ]
  change _ + radix^i * digit x i ≤ _
  calc
    _ ≤ radix^i + radix^i * digit x i := Nat.add_le_add_right he.le _
    _ = (digit x i + 1) * radix^i := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ h1

lemma digsum {α : Type} (s : Finset α) (hs : s.card ≤ 3125)
    (f : α → ℕ) (i : ℕ) (h : ∀ a ∈ s, ∀ j ≤ i, digit (f a) j < 2^31) :
    digit (∑ a ∈ s, f a) i = ∑ a ∈ s, digit (f a) i := by
  have hb : 0 < radix := by decide
  have hl : (∑ a ∈ s, f a % radix^i) < radix^i := by
    cases i with
    | zero => simp [Nat.mod_one]
    | succ i =>
      have hu := sum_le_card_nsmul s (fun a => f a % radix^(i+1)) (2^31 * radix^i)
        (fun a ha => lo (h a ha i (Nat.le_succ i)))
      rw [smul_eq_mul] at hu
      apply lt_of_le_of_lt hu
      rw [pow_succ radix i, ← mul_assoc, mul_comm (radix^i)]
      exact Nat.mul_lt_mul_of_pos_right
        (lt_of_le_of_lt (Nat.mul_le_mul_right _ hs) (by decide)) (Nat.pow_pos hb)
  have hu : (∑ a ∈ s, digit (f a) i) < radix := by
    have q := sum_le_card_nsmul s (fun a => digit (f a) i) (2^31)
      (fun a ha => (h a ha i le_rfl).le)
    rw [smul_eq_mul] at q
    exact lt_of_le_of_lt (q.trans (Nat.mul_le_mul_right _ hs)) (by decide)
  have eq (g : α → ℕ) (m : ℕ) :
      (∑ a ∈ s, g a) = (∑ a ∈ s, g a % m) + m * ∑ a ∈ s, g a / m := by
    rw [mul_sum, ← sum_add_distrib]
    simp only [Nat.mod_add_div]
  unfold digit at hu ⊢
  rw [eq f (radix^i), Nat.add_mul_div_left _ _ (Nat.pow_pos hb), Nat.div_eq_of_lt hl, zero_add,
    eq (fun a => f a / radix^i) radix, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu]

def letters : Vec := [1,2,4,8,16]
def spells : ℕ → List Vec
  | 0 => [[]]
  | k+1 => letters.flatMap fun a => (spells k).map (a :: ·)

lemma in_spells {l : Vec} (h : ∀ x ∈ l, x ∈ letters) : l ∈ spells l.length := by
  induction l with
  | nil => simp [spells]
  | cons a l ih =>
    rw [List.length_cons, spells]
    exact List.mem_flatMap.mpr ⟨a,h a (by simp),
      List.mem_map.mpr ⟨l,ih (fun x hx => h x (by simp [hx])),rfl⟩⟩

set_option maxHeartbeats 2000000 in
lemma spell_check :
    (spells 4).all (fun l => l.sum != 15 || decide l.Nodup) = true ∧
    (spells 5).all (fun l => l.sum != 31 || decide l.Nodup) = true := by decide +kernel

lemma no_repeat (l : Vec) (h : ∀ x ∈ l, x ∈ letters)
    (e : (l.length = 4 ∧ l.sum = 15) ∨ (l.length = 5 ∧ l.sum = 31)) : l.Nodup := by
  have hs := in_spells h
  rcases e with ⟨he,ht⟩ | ⟨he,ht⟩
  · rw [he] at hs
    simpa [ht] using List.all_eq_true.mp spell_check.1 l hs
  · rw [he] at hs
    simpa [ht] using List.all_eq_true.mp spell_check.2 l hs

lemma digit_monomial (x : ℕ) (hx : x < 2^31) (a b : ℕ) :
    digit (x * radix^a) b = if a = b then x else 0 := by
  have hb : x < radix := lt_of_lt_of_le hx (by decide)
  rw [← show shift x a = x * radix^a from rfl, digit_shift, cell]
  split
  next he =>
    rw [digit]
    by_cases hh : a = b
    · simp [hh,Nat.mod_eq_of_lt hb]
    have h1 : x < radix^(b-a) :=
      lt_of_lt_of_le hb (by simpa only [pow_one] using
        Nat.pow_le_pow_of_le (a := radix) (by decide) (show 1 ≤ b-a by omega))
    simp [hh,Nat.div_eq_of_lt h1]
  next he => rw [if_neg (by omega)]

variable {n : ℕ} {I J T : Sub n} {w : Fin n → ℕ}

structure Label (J : Sub n) (w : Fin n → ℕ) : Prop where
  good : ∀ j ∈ J, w j ∈ letters
  total : (J.card = 4 ∧ ∑ j ∈ J, w j = 15) ∨ (J.card = 5 ∧ ∑ j ∈ J, w j = 31)

lemma Label.bds (h : Label J w) : J.card ≤ 5 := by rcases h.total with h|h <;> omega

lemma picks (hw : Label J w) (hT : T ⊆ J) (hi : I.card = T.card)
    (x : ↥I → ↥J) (he : (∑ i, w (x i)) = ∑ j ∈ T, w j) :
    Function.Injective x ∧ ∀ i, (x i).val ∈ T := by
  let R := (univ : Finset ↥I).toList
  let C := (J \ T).toList
  let L := R.map (fun i => w (x i)) ++ C.map w
  have hl : L.length = J.card := by
    simp [L,R,C,card_sdiff_of_subset hT,hi]
    have := card_le_card hT
    omega
  have hs : L.sum = ∑ j ∈ J, w j := by
    rw [List.sum_append, key_sum R (nodup_toList _), key_sum C (nodup_toList _)]
    simp only [R,C,toList_toFinset,he,add_comm (∑ j ∈ T, w j), sum_sdiff hT]
  have hd : L.Nodup := by
    refine no_repeat _ ?_ (by rw [hl,hs]; exact hw.total)
    intro a ha
    rcases List.mem_append.mp ha with ha|ha
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
      exact hw.good _ (x i).property
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ha
      exact hw.good _ (mem_sdiff.mp (mem_toList.mp hj)).1
  obtain ⟨hd,_,hc⟩ := List.nodup_append.mp hd
  constructor
  · intro i j hij
    exact (List.nodup_map_iff_inj_on (nodup_toList _)).mp hd i (by simp)
      j (by simp) (by rw [hij])
  · intro i
    by_contra hn
    exact hc _ (List.mem_map.mpr ⟨i,by simp [R],rfl⟩) _
      (List.mem_map.mpr ⟨(x i).val,mem_toList.mpr (mem_sdiff.mpr ⟨(x i).property,hn⟩),rfl⟩) rfl

end MincCert.Block

open Finset
namespace MincCert.Block

variable {n : ℕ} {I J T : Sub n} {w : Fin n → ℕ}

def assignment (x : ↥I → ↥J) := (univ : Finset ↥I).image fun i => (i.val,(x i).val)

lemma in_assignment {x : ↥I → ↥J} {i : ↥I} {j : Fin n} :
    (i.val,j) ∈ assignment x ↔ (x i).val = j := by
  rw [assignment,mem_image]
  refine ⟨?_,fun h => ⟨i,mem_univ _,Prod.ext rfl h⟩⟩
  rintro ⟨a,_,h⟩
  obtain rfl : a = i := Subtype.ext (congrArg Prod.fst h)
  exact congrArg Prod.snd h

lemma assign_inj : Function.Injective (assignment (I := I) (J := J)) := by
  intro x y he
  funext i
  apply Subtype.ext
  symm
  rw [← in_assignment, ← he, in_assignment]

lemma assign_mem (hw : Label J w) (hT : T ⊆ J) (hi : I.card = T.card)
    (x : ↥I → ↥J) (he : (∑ i, w (x i)) = ∑ j ∈ T, w j) :
    assignment x ∈ perf I T := by
  obtain ⟨hx,hx'⟩ := picks hw hT hi x he
  rw [mem_perf]
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro a ha b hb e
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    obtain ⟨j,_,rfl⟩ := mem_image.mp hb
    rw [show i = j from Subtype.ext e]
  · intro a ha b hb e
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    obtain ⟨j,_,rfl⟩ := mem_image.mp hb
    rw [show i = j from hx (Subtype.ext e)]
  · ext i
    simp only [rows,assignment,image_image,Function.comp_def,mem_image,mem_univ,true_and]
    exact ⟨fun ⟨a,ha⟩ => ha ▸ a.property,fun hi => ⟨⟨_,hi⟩,rfl⟩⟩
  · rw [cols,assignment,image_image]
    change (univ.image (fun i : ↥I => (x i).val)) = T
    apply eq_of_subset_of_card_le
    · intro j hj
      obtain ⟨i,_,rfl⟩ := mem_image.mp hj
      exact hx' _
    · rw [card_image_of_injective _ (fun _ _ h => hx (Subtype.ext h)),card_univ,
        Fintype.card_coe,hi]

lemma assign_onto (hT : T ⊆ J) (w : Fin n → ℕ) {s : Edges n} (h : s ∈ perf I T) :
    ∃ x : ↥I → ↥J, (∑ i, w (x i)) = ∑ j ∈ T, w j ∧ assignment x = s := by
  obtain ⟨hs,hr,hc⟩ := mem_perf.mp h
  have h1 (i : ↥I) : ∃ j : ↥J, (i.val,j.val) ∈ s := by
    obtain ⟨⟨a,b⟩,he,ha⟩ := mem_image.mp (show i.val ∈ rows s by rw [hr]; exact i.property)
    change a = i.val at ha
    exact ⟨⟨b,hT (by rw [← hc];exact col_mem he)⟩,ha ▸ he⟩
  choose x hx using h1
  have ha : assignment x = s := by
    ext e
    rw [assignment,mem_image]
    constructor
    · rintro ⟨i,_,rfl⟩
      exact hx i
    · intro he
      let i : ↥I := ⟨e.1,hr ▸ row_mem he⟩
      exact ⟨i,mem_univ _,hs.left (hx i) he rfl⟩
  refine ⟨x,?_,ha⟩
  rw [← hc,← ha,cols,assignment,image_image,sum_image]
  · rfl
  · intro a _ b _ he
    exact Subtype.ext (congrArg Prod.fst (hs.right (hx a) (hx b) he))

def linear (A : Mat n) (J : Sub n) (w : Fin n → ℕ) (i : Fin n) :=
  ∑ j ∈ J, A i j * radix^(w j)

def cf (x i : ℕ) := (x >>> (44*i)) &&& ((1 <<< 44)-1)

set_option maxHeartbeats 600000 in
lemma coeff (hw : Label J w) (hT : T ⊆ J) (hi : I.card = T.card)
    (A : Mat n) (hb : ∀ i j, A i j ≤ 2) :
    cf (∏ i ∈ I, linear A J w i) (∑ j ∈ T, w j) = pm A I T := by
  let f (i : ↥I) (j : ↥J) := A i j * radix^(w j)
  have ee : (∏ i ∈ I, linear A J w i) = ∏ i, ∑ j, f i j := by
    rw [← prod_coe_sort I]
    exact prod_congr rfl fun i _ => (sum_coe_sort J _).symm
  have hJ := hw.bds
  have hI : I.card ≤ 5 := hi ▸ (card_le_card hT).trans hJ
  have size : (univ : Finset (↥I → ↥J)).card ≤ 3125 := by
    rw [card_univ,Fintype.card_fun,Fintype.card_coe,Fintype.card_coe]
    exact le_trans (Nat.pow_le_pow_left hJ _) (Nat.pow_le_pow_of_le (by decide) hI)
  let v (x : ↥I → ↥J) := ∏ i : ↥I, A i (x i)
  have small (x : ↥I → ↥J) : v x < 2^31 := by
    have hm : v x ≤ ∏ _i : ↥I, (2 : ℕ) :=
      prod_le_prod (fun _ _ => Nat.zero_le _) (fun (i : ↥I) _ => hb i (x i))
    rw [prod_const,card_univ,Fintype.card_coe] at hm
    exact lt_of_le_of_lt (hm.trans (Nat.pow_le_pow_of_le (by decide) hI)) (by decide)
  have mono (x : ↥I → ↥J) (a : ℕ) :
      digit (∏ i, f i (x i)) a = if (∑ i, w (x i)) = a then v x else 0 := by
    simp only [f,prod_mul_distrib,prod_pow_eq_pow_sum]
    exact digit_monomial _ (small x) _ _
  change bits 44 _ _ = _
  rw [bits_eq,ee,Fintype.prod_sum,digsum _ size _ _ (by
    intro x _ a _
    rw [mono]
    split
    · exact small _
    · decide)]
  simp_rw [mono]
  rw [← sum_filter,pm]
  refine sum_bij (fun x _ => assignment x)
    (fun x hx => assign_mem hw hT hi x (mem_filter.mp hx).2)
    (fun _ _ _ _ he => assign_inj he) ?_ ?_
  · intro s hs
    obtain ⟨x,hx,ha⟩ := assign_onto hT w hs
    exact ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩,ha⟩
  · intro x _
    rw [weight,assignment,prod_image]
    intro i _ j _ he
    exact Subtype.ext (congrArg Prod.fst he)

end MincCert.Block

open Finset
namespace MincCert.Block

abbrev Piece := ℕ × ℕ
abbrev Strips := List Piece

def choices {α : Type} : List α → List (α × List α)
  | [] => []
  | x :: xs => (x,xs) :: (choices xs).map (fun z => (z.1,x::z.2))

lemma choices_eq {α β : Type} [DecidableEq α] (R : List α) (hr : R.Nodup)
    (f : α → β) :
    choices (R.map f) = R.map (fun i => (f i,(R.erase i).map f)) := by
  induction R with
  | nil => rfl
  | cons a R ih =>
    obtain ⟨ha,hr⟩ := List.nodup_cons.mp hr
    rw [List.map_cons,choices,ih hr,List.map_map,List.map_cons,List.erase_cons_head]
    congr 1
    apply List.map_congr_left
    intro x hx
    have h : a ≠ x := by rintro rfl; exact ha hx
    simp [h]

lemma key_prod {α : Type} [DecidableEq α] (R : List α) (h : R.Nodup) (f : α → ℕ) :
    (R.map f).prod = ∏ i ∈ R.toFinset, f i := by
  induction R with
  | nil => simp
  | cons i R ih =>
    obtain ⟨hi,hr⟩ := List.nodup_cons.mp h
    rw [List.map_cons,List.prod_cons,ih hr,List.toFinset_cons,prod_insert (by simpa)]

def point (R C : Strips) := cf (R.map Prod.snd).prod (C.map Prod.snd).sum
def active (R : Strips) := (choices R).filter fun v => 0 < v.1.1
def dels (R : Strips) := (active R).flatMap fun u => (active u.2).map Prod.snd
def least (d : ℕ) (R C : Strips) : ℕ :=
  (dels R).foldr (fun r v => (dels C).foldr (fun c x => min (point r c) x) v) d
def values (R C : Strips) : Strips :=
  (active R).flatMap fun u => (active C).map fun v =>
    (u.1.1 * v.1.1,point u.2 v.2)
def charge (l : Strips) (f : ℕ → ℕ) :=
  (l.map fun v => v.1 * f v.2).sum
def largest (l : Strips) := l.foldr (fun z y => max z.2 y) 0

lemma least_le {R C r c : Strips} (d : ℕ) (hr : r ∈ dels R) (hc : c ∈ dels C) :
    least d R C ≤ point r c := by
  have h (l : List Strips) (a : ℕ) (v : Strips → ℕ) :
      l.foldr (fun c x => min (v c) x) a ≤ a ∧
        ∀ x ∈ l, l.foldr (fun c x => min (v c) x) a ≤ v x := by
    induction l with
    | nil => simp
    | cons b l ih =>
      rw [List.foldr_cons]
      refine ⟨le_trans (min_le_right _ _) ih.1,?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact min_le_left _ _
      · exact le_trans (min_le_right _ _) (ih.2 x hx)
  unfold least
  generalize dels R = L at *
  induction L with
  | nil => simp at hr
  | cons u L ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp hr with rfl|hr
    · exact (h (dels C) _ _).2 c hc
    · exact le_trans (h (dels C) _ _).1 (ih hr)

lemma le_largest {x : Piece} {l : Strips} (h : x ∈ l) : x.2 ≤ largest l := by
  induction l with
  | nil => simp at h
  | cons y l ih =>
    change x.2 ≤ max y.2 (largest l)
    rcases List.mem_cons.mp h with rfl|h
    · exact le_max_left _ _
    · exact le_trans (ih h) (le_max_right _ _)

variable {n : ℕ} {R C : List (Fin n)} {I J : Sub n} {A : Mat n} {w : Fin n → ℕ}

structure Seq (R : List (Fin n)) (I : Sub n) : Prop where
  nd : R.Nodup
  eq : R.toFinset = I

lemma Seq.len (h : Seq R I) : R.length = I.card := by
  rw [← h.eq,List.toFinset_card_of_nodup h.nd]

lemma Seq.mem (h : Seq R I) (i : Fin n) : i ∈ R ↔ i ∈ I := by
  rw [← h.eq,List.mem_toFinset]

lemma Seq.del (h : Seq R I) (i : Fin n) : Seq (R.erase i) (I.erase i) := by
  refine ⟨h.nd.erase _,?_⟩
  ext j
  rw [List.mem_toFinset,List.Nodup.mem_erase_iff h.nd,mem_erase,h.mem]

lemma del_active {i : Fin n} (f : Fin n → Piece) (h : Seq R I)
    (hi : i ∈ I) (ha : 0 < (f i).1) :
    (f i,(R.erase i).map f) ∈ active (R.map f) := by
  rw [active,choices_eq R h.nd]
  exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨i,(h.mem _).mpr hi,rfl⟩,decide_eq_true ha⟩

lemma del_two (f : Fin n → Piece) (h : Seq R I)
    {X : Sub n} (hX : X ⊆ I) (hx : X.card = 2) (ha : ∀ i ∈ X, 0 < (f i).1) :
    ∃ S, Seq S (I \ X) ∧ S.map f ∈ dels (R.map f) := by
  obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp hx
  have hm := mem_insert_self a ({b} : Sub n)
  have hn : b ∈ ({a,b} : Sub n) := by simp
  have he : I \ {a,b} = (I.erase a).erase b := by ext i; simp; tauto
  rw [he]
  refine ⟨_,(h.del a).del b,List.mem_flatMap.mpr ⟨_,del_active f h (hX hm) (ha _ hm),?_⟩⟩
  exact List.mem_map.mpr ⟨_,del_active f (h.del a)
    (mem_erase.mpr ⟨Ne.symm hab,hX hn⟩) (ha _ hn),rfl⟩

def rline (A : Mat n) (J : Sub n) (w : Fin n → ℕ) (i : Fin n) : Piece :=
  (outR A J i,linear A J w i)
def cline (A : Mat n) (I : Sub n) (w : Fin n → ℕ) (j : Fin n) : Piece :=
  (outC A I j,w j)

lemma point_eq {S T : Sub n} (hw : Label J w) (hb : ∀ i j, A i j ≤ 2)
    (hr : Seq R S) (hc : Seq C T) (ht : T ⊆ J) (hs : S.card = T.card) :
    point (R.map (rline A J w)) (C.map (cline A I w)) = pm A S T := by
  rw [point,List.map_map,List.map_map,key_prod _ hr.nd,key_sum _ hc.nd,hr.eq,hc.eq]
  exact coeff hw ht hs A hb

lemma least_ok (d : ℕ) (hw : Label J w) (hb : ∀ i j, A i j ≤ 2)
    (hr : Seq R I) (hc : Seq C J) (hs : I.card = J.card) :
    Low2 A I J (least d (R.map (rline A J w)) (C.map (cline A I w))) := by
  intro X hX Y hY hx hy h1 h2
  obtain ⟨R',hr',hrm⟩ := del_two (rline A J w) hr hX hx h1
  obtain ⟨C',hc',hcm⟩ := del_two (cline A I w) hc hY hy h2
  rw [← point_eq (I := I) hw hb hr' hc' sdiff_subset
    (by rw [card_sdiff_of_subset hX,card_sdiff_of_subset hY,hx,hy,hs])]
  exact least_le d hrm hcm

end MincCert.Block

open Finset
namespace MincCert.Block

variable {n : ℕ} {R C : List (Fin n)} {I J : Sub n} {A : Mat n} {w : Fin n → ℕ}

lemma value_high (hw : Label J w) (hb : ∀ i j, A i j ≤ 2)
    (hr : Seq R I) (hc : Seq C J) (hs : I.card = J.card) :
    High1 A I J (largest (values (R.map (rline A J w)) (C.map (cline A I w)))) := by
  intro i hi j hj hv
  have he := point_eq (I := I) hw hb (hr.del i) (hc.del j) (erase_subset _ _)
    (by rw [card_erase_of_mem hi,card_erase_of_mem hj,hs])
  rw [minor,← he]
  apply le_largest (x := (outR A J i * outC A I j,_))
  exact List.mem_flatMap.mpr ⟨_,del_active (rline A J w) hr hi hv.1,
    List.mem_map.mpr ⟨_,del_active (cline A I w) hc hj hv.2,rfl⟩⟩

lemma sum_active (hr : Seq R I) (f : Fin n → Piece) (g : Piece × Strips → ℕ)
    (hz : ∀ v, v.1.1 = 0 → g v = 0) :
    ((active (R.map f)).map g).sum = ∑ i ∈ I, g (f i,(R.erase i).map f) := by
  have he (l : List (Piece × Strips)) :
      ((l.filter (fun v => 0 < v.1.1)).map g).sum = (l.map g).sum := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      by_cases h : 0 < a.1.1
      · simp only [List.filter_cons,h,decide_true,if_true,List.map_cons,List.sum_cons,ih]
      · rw [List.filter_cons_of_neg (by simpa using h),ih,List.map_cons,List.sum_cons,hz a (by omega),zero_add]
  rw [active,he,choices_eq R hr.nd,List.map_map,key_sum _ hr.nd,hr.eq]
  rfl

lemma charge_rec (r : List (Piece × Strips)) (C : Strips) (f : ℕ → ℕ) :
    charge (r.flatMap fun u => (active C).map fun v =>
      (u.1.1 * v.1.1,point u.2 v.2)) f =
    (r.map fun u => ((active C).map (fun v =>
      u.1.1 * v.1.1 * f (point u.2 v.2))).sum).sum := by
  induction r with
  | nil => rfl
  | cons a l ih =>
    unfold charge at *
    simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,ih,
      List.map_map,Function.comp_def]

lemma charge_ok (hw : Label J w) (hb : ∀ i j, A i j ≤ 2)
    (hr : Seq R I) (hc : Seq C J) (hs : I.card = J.card) (f : ℕ → ℕ) :
    charge (values (R.map (rline A J w)) (C.map (cline A I w))) f =
      aggregate A I J (fun i j => f (minor A I J i j)) := by
  rw [values,charge_rec,sum_active hr _ _ (by
    intro v hv
    simp [hv]),aggregate]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_active hc _ _ (by intro v hv; simp [hv])]
  refine sum_congr rfl fun j hj => ?_
  rw [point_eq hw hb (hr.del i) (hc.del j) (erase_subset _ _)
    (by rw [card_erase_of_mem hi,card_erase_of_mem hj,hs])]
  rfl

def penalty (l : Strips) := (l.map fun v => v.1.choose 2).sum
lemma pen_row (hr : Seq R I) (A : Mat n) (J : Sub n) (w : Fin n → ℕ) :
    penalty (R.map (rline A J w)) = rowPenalty A I J := by
  rw [penalty,List.map_map,key_sum _ hr.nd,hr.eq]
  rfl

lemma pen_col (hc : Seq C J) (A : Mat n) (I : Sub n) (w : Fin n → ℕ) :
    penalty (C.map (cline A I w)) = colPenalty A I J := by
  rw [penalty,List.map_map,key_sum _ hc.nd,hc.eq]
  rfl

end MincCert.Block

-- Thresholds for the small-cut bound. Each offer is checked on both sides.

open Finset
namespace MincCert.Block

structure Bound where
  p : ℕ
  T : ℕ
  d : ℕ
  a : ℕ
  u : ℕ
  v : ℕ

def offers : ℕ → ℕ → List Bound
  | 2, 0 => [⟨33,6,0,0,6,6⟩]
  | 2, 1 => [⟨33,6,0,0,6,6⟩]
  | 2, 2 => [⟨38,6,0,0,6,6⟩]
  | 3, 0 => [⟨27,10,21,0,6,6⟩,
    ⟨19,12,14,0,6,6⟩]
  | 3, 1 => [⟨27,8,8,0,6,6⟩,
    ⟨22,8,0,0,6,6⟩]
  | 3, 2 => [⟨27,6,0,0,6,6⟩]
  | 3, 3 => [⟨30,6,0,0,6,6⟩]
  | 4, 0 => [⟨22,10,34,1,3,3⟩,
    ⟨28,8,24,0,6,6⟩,
    ⟨16,12,42,0,6,6⟩,
    ⟨32,8,32,0,6,6⟩,
    ⟨24,10,40,2,1,3⟩,
    ⟨26,8,20,0,6,6⟩,
    ⟨19,10,27,0,6,6⟩,
    ⟨9,14,46,0,6,6⟩,
    ⟨29,12,68,0,6,6⟩,
    ⟨22,12,54,0,6,6⟩,
    ⟨25,8,21,1,1,1⟩,
    ⟨35,10,62,1,1,1⟩,
    ⟨22,8,12,1,1,1⟩,
    ⟨23,8,13,1,3,3⟩,
    ⟨27,8,24,1,1,2⟩,
    ⟨21,10,32,1,2,2⟩,
    ⟨24,8,20,2,0,1⟩]
  | 4, 1 => [⟨21,8,14,1,2,3⟩,
    ⟨25,8,24,0,6,6⟩,
    ⟨16,12,40,0,6,6⟩,
    ⟨24,8,21,0,6,6⟩,
    ⟨19,10,28,0,6,6⟩,
    ⟨10,10,0,0,6,6⟩,
    ⟨14,12,31,0,6,6⟩,
    ⟨21,10,32,0,6,6⟩,
    ⟨16,14,56,0,6,6⟩,
    ⟨24,6,0,1,0,0⟩]
  | 4, 2 => [⟨22,8,20,0,6,6⟩,
    ⟨16,10,22,0,6,6⟩,
    ⟨24,6,0,0,6,6⟩,
    ⟨26,6,4,0,6,6⟩,
    ⟨21,8,16,0,6,6⟩]
  | 4, 3 => [⟨24,6,0,0,6,6⟩,
    ⟨22,8,12,0,6,6⟩]
  | 4, 4 => [⟨24,6,0,0,6,6⟩]
  | _, _ => [⟨49,0,0,0,6,6⟩]

def fitsN (R C : Strips) (z : Bound) : Bool :=
  Nat.ble z.p (point R C) && Nat.ble (charge (values R C) (fun x => z.T-x)) z.d &&
    (z.a == 0 || (Nat.ble z.a (least 3 R C) &&
      ((Nat.ble (penalty R) z.u && Nat.ble (penalty C) z.v) ||
       (Nat.ble (penalty R) z.v && Nat.ble (penalty C) z.u))))

def checkN (k s : ℕ) (R C : Strips) := allUp (fun t =>
  if s+t == 0 && penalty R + penalty C == 0 then true
  else (offers k t).any (fitsN R C)) (min k (4-s))

def gain (k a b u v r c : ℕ) := a*b*ways k u c*ways k r v
def bonus (k a b u v r c : ℕ) :=
  min (gain k a b u v r c) (gain k a b v u r c)

def fitsM (k P q y b r c : ℕ) (z : Bound) : Bool :=
  let g := if z.a == 0 then 0 else bonus k z.a b z.u z.v r c
  Nat.ble (2736 + y*z.d) (z.p*P + z.T*q + g)

def checkM (k t : ℕ) (R C : Strips) :=
  let v := values R C
  let y := if t ≤ 3 then largest v else 0
  (offers k t).all (fun z => (t ≤ 3 || z.d == 0) &&
    fitsM k (point R C) (charge v id) y (least 6 R C) (penalty R) (penalty C) z)

def test (n k t : ℕ) (R C : Strips) :=
  if n == 4 then checkN k t R C else checkM k t R C

lemma gain_le {a b k r c u v x y : ℕ} (hu : r ≤ u) (hv : c ≤ v) :
    gain k a b u v x y ≤ gain k a b r c x y := by
  unfold gain ways
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)

lemma bonus_le {a b k r c u v x y : ℕ}
    (h : a = 0 ∨ (r ≤ u ∧ c ≤ v) ∨ (r ≤ v ∧ c ≤ u)) :
    bonus k a b u v x y ≤ gain k a b r c x y := by
  rcases h with rfl|⟨hr,hc⟩|⟨hr,hc⟩
  · simp [bonus,gain]
  · exact le_trans (min_le_left _ _) (gain_le hr hc)
  · exact le_trans (min_le_right _ _) (gain_le hr hc)

lemma fitsM_iff (k P q y b r c : ℕ) (z : Bound) :
    fitsM k P q y b r c z = true ↔
      2736 + y*z.d ≤ z.p*P + z.T*q + bonus k z.a b z.u z.v r c := by
  by_cases h : z.a = 0
  · simp [fitsM,h,bonus,gain]
  · simp [fitsM,h]

variable {n : ℕ} {A : Mat n} {I J : Sub n}

structure Left (A : Mat n) (I J : Sub n) (z : Bound) : Prop where
  p : z.p ≤ pm A I J
  d : loss A I J z.T ≤ z.d
  a : Low2 A I J z.a
  pen : z.a = 0 ∨
    (rowPenalty A I J ≤ z.u ∧ colPenalty A I J ≤ z.v) ∨
    (rowPenalty A I J ≤ z.v ∧ colPenalty A I J ≤ z.u)

def Right (A : Mat n) (I J : Sub n) (k : ℕ) (z : Bound) :=
  ∃ y b, (High1 A I J y ∨ z.d = 0) ∧ Low2 A I J b ∧
    2736 + y*z.d ≤ z.p*pm A I J + z.T*Q A I J +
      bonus k z.a b z.u z.v (rowPenalty A I J) (colPenalty A I J)

lemma combine {z : Bound} {k : ℕ} (hl : Left A I J z) (hr : Right A Iᶜ Jᶜ k z)
    (hU : (∑ i ∈ I, ∑ j ∈ Jᶜ, A i j) = k) (hL : (∑ i ∈ Iᶜ, ∑ j ∈ J, A i j) = k) :
    2736 ≤ A.permanent := by
  obtain ⟨y,b,hy,hb,he⟩ := hr
  have hd := direct A I J (T := z.T) (Y := y) hU hL hl.a hb
    (hy.imp_right (fun h => Nat.eq_zero_of_le_zero (hl.d.trans h.le)))
  have hu := he.trans (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_right _ hl.p) _)
    (bonus_le hl.pen))
  unfold gain at hu
  have := Nat.mul_le_mul_left y hl.d
  omega

end MincCert.Block

open Finset
namespace MincCert.Block

variable {n : ℕ} {A : Mat n} {I J : Sub n} {R C : Strips} {k s t : ℕ}

def Model (A : Mat n) (I J : Sub n) (R C : Strips) :=
  ∃ r c w, Label J w ∧ Seq r I ∧ Seq c J ∧
    R = r.map (rline A J w) ∧ C = c.map (cline A I w)

lemma fromN (hm : Model A I J R C) (hb : ∀ i j, A i j ≤ 2)
    (hs : I.card = J.card) (ht : checkN k s R C = true) (hk : t ≤ k) (hu : s+t ≤ 4)
    (hn : 0 < s+t ∨ 0 < rowPenalty A I J + colPenalty A I J) :
    ∃ z ∈ offers k t, Left A I J z := by
  obtain ⟨r,c,w,hw,hr,hc,rfl,rfl⟩ := hm
  have hh := of_allUp ht t (by omega)
  simp only [Bool.and_eq_true,beq_iff_eq,pen_row hr,pen_col hc] at hh
  rw [if_neg (by omega),List.any_eq_true] at hh
  obtain ⟨z,hz,hfit⟩ := hh
  have hp := point_eq (I := I) hw hb hr hc (Subset.refl _) hs
  have hd := charge_ok hw hb hr hc hs (fun x => z.T-x)
  simp only [fitsN,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,Nat.ble_eq,hp,hd,
    pen_row hr,pen_col hc] at hfit
  refine ⟨z,hz,hfit.1.1,hfit.1.2,?_,hfit.2.imp_right And.right⟩
  intro X hX Y hY h1 h2 hx hy
  rcases hfit.2 with h|h
  · rw [h]; exact Nat.zero_le _
  · exact le_trans h.1 (least_ok 3 hw hb hr hc hs X hX Y hY h1 h2 hx hy)

lemma fromM (hm : Model A I J R C) (hb : ∀ i j, A i j ≤ 2)
    (hs : I.card = J.card) (ht : checkM k t R C = true) :
    ∀ z ∈ offers k t, Right A I J k z := by
  obtain ⟨r,c,w,hw,hr,hc,rfl,rfl⟩ := hm
  intro z hz
  have hf := List.all_eq_true.mp ht z hz
  rw [Bool.and_eq_true] at hf
  obtain ⟨hy,he⟩ := hf
  rw [fitsM_iff,point_eq hw hb hr hc (Subset.refl _) hs,charge_ok hw hb hr hc hs id,
    pen_row hr,pen_col hc] at he
  refine ⟨_,_,?_,least_ok 6 hw hb hr hc hs,he⟩
  simp only [Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at hy
  split
  · exact Or.inl (value_high hw hb hr hc hs)
  · exact Or.inr (hy.resolve_left (by assumption))

end MincCert.Block

-- Bit masks enumerate ternary rows. All lookup conditions are proved below.

namespace MincCert.Block
def sel0 (i : ℕ) := ((0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d9249249249249249249249249249249249249249249249249249249249249000000000000000000000000000000000000000000000000000000000000124924924924924924924924924924924924924924924924924924924924936db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db649249249249249249249249249249249249249249249249249249249249240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000124924924924924924924924924924924924924924924924924924924924912492492492492492492492492492492492492492492492492492492492491249249249249249249249249249249249249249249249249249249249249 + (0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d9249249249249249249249249249249249249249249249249249249249249fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db649249249249249249249249249249249249249249249249249249249249276db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff <<< 3696)) >>> (243*i)) &&& ((1 <<< 243)-1)
def sel1 (i : ℕ) := ((0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f81c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070000000000000000000000000000000000000000000000000000000000001c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e0703f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c01c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e07 + (0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f81c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e07fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381ff1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff <<< 3696)) >>> (243*i)) &&& ((1 <<< 243)-1)
def sel2 (i : ℕ) := ((0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc01ffff803ffff007fffe00ffffc01ffff803ffff007fffe00ffffc01ffff80001ff00003fe00007fc0000ff80001ff00003fe00007fc0000ff80001ff0000000000000000000000000000000000000000000000000000000000001ff00003fe00007fc0000ff80001ff00003fe00007fc0000ff80001ff00003ffff007fffe00ffffc01ffff803ffff007fffe00ffffc01ffff803ffff007ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff007fffe00ffffc01ffff803ffff007fffe00ffffc01ffff803ffff007fffe00007fc0000ff80001ff00003fe00007fc0000ff80001ff00003fe00007fc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ff00003fe00007fc0000ff80001ff00003fe00007fc0000ff80001ff0000001ff00003fe00007fc0000ff80001ff00003fe00007fc0000ff80001ff0000001ff00003fe00007fc0000ff80001ff00003fe00007fc0000ff80001ff + (0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc01ffff803ffff007fffe00ffffc01ffff803ffff007fffe00ffffc01ffff80001ff00003fe00007fc0000ff80001ff00003fe00007fc0000ff80001fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff007fffe00ffffc01ffff803ffff007fffe00ffffc01ffff803ffff007fffe00007fc0000ff80001ff00003fe00007fc0000ff80001ff00003fe00007ffffff007fffe00ffffc01ffff803ffff007fffe00ffffc01ffff803ffff007ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff <<< 3696)) >>> (243*i)) &&& ((1 <<< 243)-1)
def sel3 (i : ℕ) := ((0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0000007ffffffffffffe0000003fffffffffffff0000001fffffffffffff80000000000001ffffffc0000000000000ffffffe00000000000007ffffff0000000000000000000000000000000000000000000000000000000000001ffffffc0000000000000ffffffe00000000000007ffffff00000000000003fffffffffffff0000001fffffffffffff8000000fffffffffffffc0000007ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000001fffffffffffff8000000fffffffffffffc0000007ffffffffffffe00000000000007ffffff00000000000003ffffff80000000000001ffffffc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffffffc0000000000000ffffffe00000000000007ffffff000000000000000000007ffffff00000000000003ffffff80000000000001ffffffc00000000000000000001ffffffc0000000000000ffffffe00000000000007ffffff + (0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0000007ffffffffffffe0000003fffffffffffff0000001fffffffffffff80000000000001ffffffc0000000000000ffffffe00000000000007fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000001fffffffffffff8000000fffffffffffffc0000007ffffffffffffe00000000000007ffffff00000000000003ffffff80000000000001ffffffffffffffffffff0000001fffffffffffff8000000fffffffffffffc0000007ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff <<< 3696)) >>> (243*i)) &&& ((1 <<< 243)-1)
def sel4 (i : ℕ) := ((0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc00000000000000000001ffffffffffffffffffffffffffffffffffffffff80000000000000000000000000000000000000001ffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000001ffffffffffffffffffff00000000000000000000000000000000000000003ffffffffffffffffffffffffffffffffffffffff000000000000000000007ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000007fffffffffffffffffffffffffffffffffffffffe00000000000000000000000000000000000000007fffffffffffffffffffc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000001ffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000001ffffffffffffffffffff + (0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc00000000000000000001ffffffffffffffffffffffffffffffffffffffff80000000000000000000000000000000000000001fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000007fffffffffffffffffffffffffffffffffffffffe00000000000000000000000000000000000000007ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000007ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff <<< 3696)) >>> (243*i)) &&& ((1 <<< 243)-1)
def tid (i : ℕ) := ((0x3ff1f81c003f0380000070000000001f81c00000380000000000000000001fb3d9ec803b3d900003b2000000001d9ec80001d9000000000000000000ecfffffff007fffe00007fc000000003ffff00003fe000000000000000001ffec86403d90c807b219008000000ec86403d90c8040000000000000ec86403ff1f81ffe3f03ffc7e070000001ff1f81ffe3f0380000000000001ff1f81fb3d9ecf67b3d9ecf67b20000003b3d9ecf67b3d900000000000003b3d9ecffffffffffffffffffffc0000007ffffffffffffe00000000000007ffffffec86402000c804000000f64320100064020000007b2190080032010000003ff1f81c003f038000007ff8fc0e001f81c000003ffc7e07000fc0e000001fb3d9ec803b3d900003b3d9ecf6401d9ec80001d9ecf67b200ecf640000ecfffffff007fffe00007ffffffff803ffff00003ffffffffc01ffff80001ffec86403d90c807b21900f643201ec86403d90c807b21900f643201ec86403ff1f81ffe3f03ffc7e07ff8fc0fff1f81ffe3f03ffc7e07ff8fc0fff1f81fb3d9ecf67b3d9ecf67b3d9ecf67b3d9ecf67b3d9ecf67b3d9ecf67b3d9ecfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff + (0xec86402000c8040000008000000000640200000040000000 <<< 3696)) >>> (243*i)) &&& ((1 <<< 243)-1)
def bud (i : ℕ) := ((0x51410050400000000000000000000000000000000000000000000800000000000020000828000000000000000000020000000000000800020a00000020000828020a2a000000000000020000828000000800020a00828a80000828020a2a028a8a000000020000828020a2a000020a00828a80a2a280020a2a028a8a02a282000000828020a2a028a8a000828a80a2a280a8a080028a8a02a28200a080000000000000000000000000000000000000000000100000000000004000105000000000000000000004000000000000100004140000004000105004145400000000000004000105000000100004140105150000105004145405151400000000000105000141000004140105150145450000141005151401050000000000000141000040000005040145450041400000040001050000000000000000000000000000000000000000000000000020000000000000800020a00000000000000000000000000000000020000828000000000020a00028200000000000000000000000000000000828000a08000000000028200008000000000000000000000000000000000a080002000000000000080000000000000000000000000000000000000002000000000000000000000000000000 + (0x20000000000000800020a00000000000000000000800000000000020000828000000800020a00828a80000000000000800020a00000020000828020a2a000020a00828a80a2a280000000800020a00828a80000828020a2a028a8a000828a80a2a280a8a080000020a00828a80a2a280020a2a028a8a02a282000a2a280a8a0802820000000000000000000000000000000000000000000040000000000001000041400000000000000000001000000000000040001050000001000041401051500000000000001000041400000040001050041454000041401051501454500000001000041401051500001050041454051514001051501454501514100000041401051501454500041454051514054504001454501 <<< 3696)) >>> (243*i)) &&& ((1 <<< 243)-1)
def blockRow (i : ℕ) := ((((((0x12000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000100000000000d000011000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000c000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000e100002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000e000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f000000 + ((0x80001010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000009000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000200000000000d200022000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000100000000000c100021000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000c100020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000200000000000c10 + (0x8100120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000010000000000200000000000a100112000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000010000000000100000000000b000111000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000010000000000000000000000a000110000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000200000000000810010200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000010000000000 <<< 3696)) <<< 3696)) + ((0x820020200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000010000000000081002010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000009100200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000020000000000200000000000920012200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000002000000000010000000000081001210000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000200000000000000000 + ((0x100000000000a200221000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000020000000000000000000000a200220000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000010000000000200000000000820021200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000001000000000010000000000091002110000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000100000000000000000000008100210000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000200 + (0x1010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000200000000000210100200000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000010000000000020010010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000003001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000020000000000200000000000b30022200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000002000000000 <<< 3696)) <<< 3696)) <<< 11088)) + (((0x200000000000120102200000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000002000000000010000000000001010210000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000200000000000000000000000101020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000010000000000200000000000010101200000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000001000000000010000000000010010110000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000100000 + ((0x1000000000010000000000070011110000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000001000000000000000000000100000000000000000000006001110000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000100000000000000000000000000000000200000000000410110200000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000010000000000000000000000000000000010000000000040011010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000001000000000000000000000000000000000000000000005001100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000020 + (0x1101200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000100000000000000000000020000000000200000000000520112200000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000010000000000000000000002000000000010000000000041011210000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000001000000000000000000000200000000000000000000004101120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000100000000000000000000010000000000200000000000610111200000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000010000000000000000000 <<< 3696)) <<< 3696)) + ((0x10000000000200000000000020121200000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000020000000000000000000001000000000010000000000011012110000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000002000000000000000000000100000000000000000000000101210000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000200000000000000000000000000000000200000000000020120200000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000020000000000000000000000000000000010000000000001012010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000002000000000000000 + ((0x10000000000021020010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000003102000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000200000000000000000000020000000000200000000000330122200000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000020000000000000000000002000000000010000000000022012210000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000002000000000000000000000200000000000000000000002201220000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000200000000000 + (0x200000000000000000000000202020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000010000000000200000000000020201200000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000001000000000010000000000011020110000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000100000000000000000000000102010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000200000000000220200200000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000 <<< 3696)) <<< 3696)) <<< 11088)) <<< 22176)) + ((((0x100000000000000000000000000000000200000000000020210200000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000010000000000000000000000000000000010000000000001021010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000001000000000000000000000000000000000000000000001102100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000020000000000200000000000130202200000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000002000000000010000000000002020210000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000 + ((0x10000000000000000000002000000000010000000000002021210000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000001000000000000000000000200000000000000000000000202120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000100000000000000000000010000000000200000000000220211200000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000010000000000000000000001000000000010000000000031021110000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000001000000000000000000000100000000000000000000002102110000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000 + (0x2000000000000000000000100000000000000000000004202210000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000200000000000000000000000000000000200000000000430220200000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000020000000000000000000000000000000010000000000042022010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000002000000000000000000000000000000000000000000005202200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000100000000000000000000020000000000200000000000130212200000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000 <<< 3696)) <<< 3696)) + ((0x200000000000000000000020000000000200000000000740222200000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000020000000000000000000002000000000010000000000063022210000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000002000000000000000000000200000000000000000000006302220000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000200000000000000000000010000000000200000000000430221200000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000020000000000000000000001000000000010000000000052022110000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000 + ((0x1000000000010000000000050100111000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000004010010100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000611000210000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000060100011000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000 + (0x1000000000000000000000000000000000000000000001010100100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000200000000000521002210000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000010000000000041100211000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000004110020100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000200000000000411001210000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 <<< 3696)) <<< 3696)) <<< 11088)) + (((0x100000000000000000000010000000000200000000000211011210000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000001000000000010000000000030101111000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000100000000000000000000002010110100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000200000000000011010210000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000010000000000000101011000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 + ((0x20000000000000000000000000000000010000000000001102011000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000001110200100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000020000000000200000000000121012210000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000002000000000010000000000001101211000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000200000000000000000000000110120100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 + (0x2000000000000000000000200000000000000000000002210220100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000010000000000200000000000021021210000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000001000000000010000000000011102111000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000100000000000000000000000110210100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000200000000000021020210000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 <<< 3696)) <<< 3696)) + ((0x200000000000a111002100000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000100000000000a011001100000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b011000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000020000000000200000000000331022210000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000002000000000010000000000022102211000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 + ((0x2000000000010000000000081110211000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000200000000000000000000008111020100000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000010000000000200000000000811101210000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000001000000000010000000000090110111000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000100000000000000000000008011010100000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000 + (0x10000000000000000000000000000000000000000000100000000000000000000010000000000000000000000e011110100000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000100000000000000000000000000000000200000000000c111102100000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000100000000000000000000000000000000100000000000c011101100000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000100000000000000000000000000000000000000000000d011100100000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000020000000000200000000000921102210000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000 <<< 3696)) <<< 3696)) <<< 11088)) <<< 22176)) <<< 44352)) + (((((0x10000000000000000000000000000000000000000000100000000000000000000020000000000200000000000d211122100000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000100000000000000000000020000000000100000000000c111121100000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000100000000000000000000020000000000000000000000c111120100000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000100000000000000000000010000000000200000000000e111112100000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000100000000000000000000010000000000100000000000f0111111000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 + ((0x1000000000000000000000000000000000000000000020000000000000000000001000000000010000000000091112111000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000002000000000000000000000100000000000000000000008111210100000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000200000000000000000000000000000000200000000000821120210000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000020000000000000000000000000000000010000000000081112011000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000002000000000000000000000000000000000000000000009111200100000000000000000000000000000000000000000000000000000000000000000000000000000000000 + (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000003112000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000200000000000000000000020000000000200000000000b311222100000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000200000000000000000000020000000000100000000000a211221100000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000200000000000000000000020000000000000000000000a211220100000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000200000000000000000000010000000000200000000000821121210000000000000000000000000000000000000000000000000000000000000000000000000000000 <<< 3696)) <<< 3696)) + ((0x20000000000000000000000000000000000000000000000000000000000000000010000000000200000000000021201210000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000001000000000010000000000011120111000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000100000000000000000000000112010100000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000200000000000221200210000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000010000000000021120011000000000000000000000000000000000000000000000000000000000000000000000000000 + ((0x2000000000000000000000000000000000000000000010000000000000000000000000000000010000000000001121011000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000001000000000000000000000000000000000000000000001112100100000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000020000000000200000000000131202210000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000002000000000010000000000002120211000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000200000000000000000000000212020100000000000000000000000000000000000000000000000000000000000000000000000 + (0x200000000000000000000000000000000000000000001000000000000000000000200000000000000000000000212120100000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000100000000000000000000010000000000200000000000221211210000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000010000000000000000000001000000000010000000000031121111000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000001000000000000000000000100000000000000000000002112110100000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000100000000000000000000000000000000200000000000021210210000000000000000000000000000000000000000000000000000000000000000000 <<< 3696)) <<< 3696)) <<< 11088)) + (((0x20000000000000000000000000000000000000000000200000000000000000000000000000000200000000000431220210000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000020000000000000000000000000000000010000000000042122011000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000002000000000000000000000000000000000000000000005212200100000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000100000000000000000000020000000000200000000000131212210000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000010000000000000000000002000000000010000000000002121211000000000000000000000000000000000000000000000000000000000000000 + ((0x2000000000000000000000000000000000000000000020000000000000000000002000000000010000000000063122211000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000002000000000000000000000200000000000000000000006312220100000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000200000000000000000000010000000000200000000000431221210000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000020000000000000000000001000000000010000000000052122111000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000002000000000000000000000100000000000000000000004212210100000000000000000000000000000000000000000000000000000000000 + (0x100000000000000000000004120010200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000622000220000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000061200012000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007120000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000200000000000000000000020000000000200000000000741222210000000000000000000000000000000000000000000000000000000 <<< 3696)) <<< 3696)) + ((0x20000000000200000000000532002220000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000010000000000042200212000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000004220020200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000200000000000422001220000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000010000000000051200112000000000000000000000000000000000000000000000000000 + ((0x10000000000000000000001000000000010000000000031201112000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000100000000000000000000002120110200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000200000000000022010220000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000010000000000001201012000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000001120100200000000000000000000000000000000000000000000000 + (0x2000000000000000000000000000000000000000000001220200200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000020000000000200000000000132012220000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000002000000000010000000000002201212000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000200000000000000000000000220120200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000010000000000200000000000222011220000000000000000000000000000000000000000000 <<< 3696)) <<< 3696)) <<< 11088)) <<< 22176)) + ((((0x200000000000000000000010000000000200000000000032021220000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000001000000000010000000000012202112000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000100000000000000000000000220210200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000200000000000032020220000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000010000000000002202012000000000000000000000000000000000000000 + ((0x1000000000000000000000000000000000000000000000000000000000000000000000000000010000000000021210012000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000003121000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000020000000000200000000000342022220000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000002000000000010000000000023202212000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000200000000000000000000002320220200000000000000000000000000000000000 + (0x100000000000000000000000000000000000000000000000000000000000000000200000000000000000000000221020200000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000010000000000200000000000022101220000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000001000000000010000000000011210112000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000100000000000000000000000121010200000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000200000000000222100220000000000000000000000000000000 <<< 3696)) <<< 3696)) + ((0x10000000000000000000000000000000000000000000100000000000000000000000000000000200000000000422110220000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000010000000000000000000000000000000010000000000041211012000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000001000000000000000000000000000000000000000000005121100200000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000020000000000200000000000132102220000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000002000000000010000000000002210212000000000000000000000000000 + ((0x1000000000000000000000000000000000000000000010000000000000000000002000000000010000000000042211212000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000001000000000000000000000200000000000000000000004221120200000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000100000000000000000000010000000000200000000000622111220000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000010000000000000000000001000000000010000000000071211112000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000001000000000000000000000100000000000000000000006121110200000000000000000000000 + (0x100000000000000000000000000000000000000000002000000000000000000000100000000000000000000000221210200000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000200000000000000000000000000000000200000000000032120220000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000020000000000000000000000000000000010000000000002212012000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000002000000000000000000000000000000000000000000001221200200000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000100000000000000000000020000000000200000000000532112220000000000000000000 <<< 3696)) <<< 3696)) <<< 11088)) + (((0x10000000000000000000000000000000000000000000200000000000000000000020000000000200000000000342122220000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000020000000000000000000002000000000010000000000023212212000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000002000000000000000000000200000000000000000000002321220200000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000200000000000000000000010000000000200000000000032121220000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000020000000000000000000001000000000010000000000012212112000000000000000 + ((0x2000000000000000000000000000000000000000000000000000000000000000001000000000010000000000092220112000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000100000000000000000000008222010200000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000200000000000a322002200000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000100000000000a222001200000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b222000200000000000 + (0x200000000000000000000000000000000000000000001000000000000000000000000000000000000000000009222100200000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000020000000000200000000000942202220000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000002000000000010000000000083220212000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000200000000000000000000008322020200000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000010000000000200000000000832201220000000 <<< 3696)) <<< 3696)) + (((0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000100000000000000000000010000000000200000000000a322112200000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000100000000000000000000010000000000100000000000b222111200000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000100000000000000000000010000000000000000000000a222110200000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000100000000000000000000000000000000200000000000832210220000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000010000000000000000000000000000000010000000000082221012000 + (0x2202200000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000200000000000000000000000000000000100000000000c322201200000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000200000000000000000000000000000000000000000000d322200200000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000100000000000000000000020000000000200000000000942212220000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000010000000000000000000002000000000010000000000083221212000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000001000000000000000000000200000000000000000000008322120 <<< 3696)) + ((0xe422221200000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000200000000000000000000020000000000000000000000e422220200000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000200000000000000000000010000000000200000000000c422212200000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000200000000000000000000010000000000100000000000d322211200000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000200000000000000000000010000000000000000000000c322210200000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000200000000000000000000000000000000200000000000c42 + (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000200000000000000000000020000000000200000000000f52222220000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000020000000000000000000002000000000010000000000 <<< 3696)) <<< 7392)) <<< 11088)) <<< 22176)) <<< 44352)) <<< 88704)) >>> (736*i)) &&& ((1 <<< 736)-1)
def ind (i : ℕ) := (0x868700884a009989544b6000089ab78aef55594c00612a000e09c19b35b87d8bcdf05d56be5a754d42007862182ba600ac0f500a3ec2249cc63645b9927e678cd8ce00f1975eb55728bf7b5b7376a44e22436500b379a263a0191b2ceaa71d0000ad2e108351ec0bca3fa9c3d5251f9d00c70037e24600ba3a93af7fde68308de5d912cf6c0085f24998535f07b6ee5800290dc0347ccc5cbd74417717a5ab4f3d23c5449166d70096b4277a72a32164b2a19f1ae91c002d82ebc9a8d41e0000e10039aedd2fe4116b84485206ed000c33cbbc4016aa3cc490d695267120b19ee80081c8d300e038dce36a47050032bb153b8f9470b0e780d2dfdb690431148e6fe6d1da03136ed0026d010000 >>> (8*i)) &&& ((1 <<< 8)-1)
end MincCert.Block

namespace MincCert.Block

def nib (x i : ℕ) := x >>> (4*i) &&& 15
def excess (x n : ℕ) := nib x 0 - n + (nib x 1-n) + (nib x 2-n) +
  (nib x 3-n) + (nib x 4-n)
def mask (n x t q d prev : ℕ) :=
  bud (q*5+d) &&& ((1 <<< (prev+1))-1) &&& tid t &&&
    sel0 (6*n+nib x 0) &&& sel1 (6*n+nib x 1) &&& sel2 (6*n+nib x 2) &&&
    sel3 (6*n+nib x 3) &&& sel4 (6*n+nib x 4)

def visit (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => false
  | n+1, x =>
    if x == 0 then true else
      let i := x.log2
      f i && visit f n (x &&& ((1 <<< i)-1))

def explore (f : Strips → ℕ → Bool) : Vec → ℕ → ℕ → ℕ → ℕ → Strips → Bool
  | [], _, _, q, _, t => f t q
  | d::ds, rem, tie, q, prev, t =>
    let n := ds.length
    visit (fun i =>
      let v := blockRow i
      let w := rem - (v &&& 0xfffff)
      let b := q - ((v >>> 20) &&& 15)
      if Nat.ble (excess w n) b then
        explore f ds w (tie &&& ((v >>> 24) &&& 15)) b (if d == ds.headD 6 then i else 242)
          ((d,v >>> 28)::t)
      else true) 244 (mask n rem tie q d prev)

def adjacent {α : Type} (p : α → α → Bool) : List α → ℕ
  | [] => 0
  | [_] => 0
  | x::y::l => (if p x y then 1 else 0) + 2 * adjacent p (y::l)

def tags : Vec → Strips
  | [] => []
  | x::xs => (x,1)::(tags xs).map (fun z => (z.1,2*z.2))

def trial (n k : ℕ) (r c : Vec) :=
  let budget := if n == 4 then 4 else k
  explore (fun t b => test n k (budget-b) t (tags c))
    r (code 16 (c.map fun x => 5-x)) (adjacent (· == ·) c) budget 242 []

end MincCert.Block

open Finset
namespace MincCert.Block

def rx (x : Vec) := (x.map mark2).sum
def entryAt (x : Vec) (i : ℕ) := x[i]?.getD 0
def eqAdj (x : Vec) := adjacent (· == ·) x
def leAdj (x : Vec) := adjacent (fun x y => decide (x ≤ y)) x
def poly (x : Vec) := ((tags x).map (fun z => z.1 * radix^z.2)).sum
def conforms (x : Vec) : Bool :=
  let i := code 3 x
  let v := blockRow i
  Nat.ble i 242 && ((v &&& 0xfffff) == code 16 x) &&
  (((v >>> 20) &&& 15) == rx x) &&
  (((v >>> 24) &&& 15) &&& ((1 <<< (x.length-1))-1) == eqAdj x) &&
  (v >>> 28 == poly x) &&
  allUp (fun q => if 1 ≤ x.sum ∧ x.sum ≤ 5 ∧ rx x ≤ q then
    (bud (5*q + (5-x.sum))).testBit i else true) 4 &&
  allUp (fun t => if t &&& leAdj x == t then (tid t).testBit i else true) 15

def acceptAt (sel : ℕ → ℕ) (j : ℕ) (x : Vec) : Bool :=
  let i := code 3 x
  let a := entryAt x j
  allUp (fun n => allUp (fun r =>
    if a ≤ r ∧ r ≤ a+2*n then (sel (6*n+r)).testBit i else true) 5) 4

def ternary := words 2 4 ++ words 2 5

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private def masks_valuesResult : PLift (ternary.all conforms = true) := ⟨by decide +kernel⟩
lemma masks_values : ternary.all conforms = true := masks_valuesResult.down

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private def masks0Result : PLift (ternary.all (acceptAt sel0 0) = true) := ⟨by decide +kernel⟩
lemma masks0 : ternary.all (acceptAt sel0 0) = true := masks0Result.down
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private def masks1Result : PLift (ternary.all (acceptAt sel1 1) = true) := ⟨by decide +kernel⟩
lemma masks1 : ternary.all (acceptAt sel1 1) = true := masks1Result.down
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private def masks2Result : PLift (ternary.all (acceptAt sel2 2) = true) := ⟨by decide +kernel⟩
lemma masks2 : ternary.all (acceptAt sel2 2) = true := masks2Result.down
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private def masks3Result : PLift (ternary.all (acceptAt sel3 3) = true) := ⟨by decide +kernel⟩
lemma masks3 : ternary.all (acceptAt sel3 3) = true := masks3Result.down
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private def masks4Result : PLift (ternary.all (acceptAt sel4 4) = true) := ⟨by decide +kernel⟩
lemma masks4 : ternary.all (acceptAt sel4 4) = true := masks4Result.down

end MincCert.Block

open Finset
namespace MincCert.Block

lemma visit_true {f : ℕ → Bool} {i n x : ℕ} (h : visit f n x = true)
    (hi : x.testBit i = true) : f i = true := by
  induction n generalizing x with
  | zero => simp [visit] at h
  | succ k ih =>
    have hx : x ≠ 0 := by rintro rfl; simp at hi
    rw [visit,if_neg (by simpa),Bool.and_eq_true] at h
    rcases lt_trichotomy i x.log2 with h'|rfl|h'
    · apply ih h.2
      rw [Nat.shiftLeft_eq,one_mul,Nat.and_two_pow_sub_one_eq_mod,
        Nat.testBit_mod_two_pow,hi,decide_eq_true h']
      rfl
    · exact h.1
    · rw [Nat.testBit_lt_two_pow ((Nat.log2_lt hx).mp h')] at hi
      contradiction

lemma bits_nib (x i : ℕ) : nib x i = x / 16^i % 16 := by
  rw [nib,Nat.shiftRight_eq_div_pow,pow_mul]
  exact Nat.and_two_pow_sub_one_eq_mod _ 4

lemma nib_code (l : Vec) (h : ∀ x ∈ l, x < 16) (i : ℕ) :
    nib (code 16 l) i = entryAt l i := by
  rw [bits_nib]
  induction l generalizing i with
  | nil => simp [code,entryAt]
  | cons a l ih =>
    have ha := h a (by simp)
    have he : code 16 (a::l)/16 = code 16 l := by
      rw [code,Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt ha,zero_add]
    cases i with
    | zero => simp [code,entryAt,Nat.mod_eq_of_lt ha]
    | succ i =>
      rw [pow_succ',← Nat.div_div_eq_div_mul,he,ih (fun x hx => h _ (by simp [hx]))]
      rfl

lemma excess_eq (l : Vec) (h : ∀ x ∈ l, x < 16) (hl : l.length ≤ 5) (n : ℕ) :
    excess (code 16 l) n = (l.map fun x => x-n).sum := by
  simp only [excess,nib_code _ h]
  match l with
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | [_,_,_,_,_] =>
    simp [entryAt,add_assoc]
  | _::_::_::_::_::_::_ => simp at hl; omega

lemma accept_bit {s : ℕ → ℕ} {j n r : ℕ} {x : Vec}
    (ht : ternary.all (acceptAt s j) = true) (hx : x ∈ ternary)
    (hn : n ≤ 4) (hr : r ≤ 5) (ha : entryAt x j ≤ r) (hb : r ≤ entryAt x j + 2*n) :
    (s (6*n+r)).testBit (code 3 x) = true := by
  have h := of_allUp (of_allUp (List.all_eq_true.mp ht x hx) n hn) r hr
  simpa [ha,hb] using h

structure RowValid (x : Vec) : Prop where
  ix : code 3 x ≤ 242
  word : blockRow (code 3 x) &&& 0xfffff = code 16 x
  cost : (blockRow (code 3 x) >>> 20) &&& 15 = rx x
  ties : ((blockRow (code 3 x) >>> 24) &&& 15) &&& ((1 <<< (x.length-1))-1) = eqAdj x
  polynomial : blockRow (code 3 x) >>> 28 = poly x
  qb : ∀ q ≤ 4, 1 ≤ x.sum → x.sum ≤ 5 → rx x ≤ q →
    (bud (5*q + (5-x.sum))).testBit (code 3 x) = true
  tb : ∀ t ≤ 15, t &&& leAdj x = t → (tid t).testBit (code 3 x) = true

lemma valid_row {x : Vec} (h : x ∈ ternary) : RowValid x := by
  have hh := List.all_eq_true.mp masks_values x h
  simp only [conforms,Bool.and_eq_true,beq_iff_eq,Nat.ble_eq] at hh
  obtain ⟨⟨⟨⟨⟨⟨hi,hw⟩,hc⟩,ht⟩,hp⟩,hq⟩,hb⟩ := hh
  refine ⟨hi,hw,hc,ht,hp,?_,?_⟩
  · intro q hq' h1 h2 h3
    simpa [h1,h2,h3] using of_allUp hq q hq'
  · intro t ht' he
    simpa [he] using of_allUp hb t ht'

lemma select_bit {x r : Vec} {d t n q prev : ℕ} (hx : x ∈ ternary)
    (hn : n ≤ 4) (hq : q ≤ 4) (hc : rx x ≤ q) (h1 : 1 ≤ x.sum) (hd : x.sum + d = 5)
    (hp : code 3 x ≤ prev) (ht : t ≤ 15) (htie : t &&& leAdj x = t)
    (hr : ∀ a ∈ r, a ≤ 5)
    (ha : ∀ j, entryAt x j ≤ entryAt r j) (hb : ∀ j, entryAt r j ≤ entryAt x j + 2*n) :
    (mask n (code 16 r) t q d prev).testBit (code 3 x) = true := by
  have hu (j : ℕ) : entryAt r j ≤ 5 := by
    unfold entryAt
    cases he : r[j]? with
    | none => simp
    | some a => exact hr _ (List.mem_of_getElem? he)
  have hs := valid_row hx
  have he := hs.qb q hq h1 (by omega) hc
  rw [mul_comm 5 q,show 5-x.sum = d by omega] at he
  have hp' : (((1 : ℕ) <<< (prev+1))-1).testBit (code 3 x) = true := by
    rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one]
    exact decide_eq_true (by omega)
  simp only [mask,Nat.testBit_and,Bool.and_eq_true,
    nib_code r (fun a h => lt_of_le_of_lt (hr a h) (by decide))]
  exact ⟨⟨⟨⟨⟨⟨⟨he,hp'⟩,hs.tb t ht htie⟩,accept_bit masks0 hx hn (hu _) (ha _) (hb _)⟩,
    accept_bit masks1 hx hn (hu _) (ha _) (hb _)⟩,
    accept_bit masks2 hx hn (hu _) (ha _) (hb _)⟩,
    accept_bit masks3 hx hn (hu _) (ha _) (hb _)⟩,accept_bit masks4 hx hn (hu _) (ha _) (hb _)⟩

end MincCert.Block

namespace MincCert.Block

lemma visit_pair {f g h : ℕ → Bool} {k x : ℕ} (hf : visit f k x = true)
    (hg : visit g k x = true) (he : ∀ i, f i = true → g i = true → h i = true) :
    visit h k x = true := by
  induction k generalizing x with
  | zero => simp [visit] at hf
  | succ k ih =>
    by_cases hx : x = 0
    · simp [visit,hx]
    simp only [visit,beq_iff_eq,hx,if_false,Bool.and_eq_true] at hf hg ⊢
    exact ⟨he _ hf.1 hg.1,ih hf.2 hg.2⟩

def subtest (n k : ℕ) (r c : Vec) (lo hi : ℕ) :=
  match r with
  | [] => false
  | d :: ds =>
    let q := if n == 4 then 4 else k
    let rem := code 16 (c.map fun x => 5-x)
    let tie := adjacent (· == ·) c
    visit (fun i =>
      if lo ≤ i ∧ (i < hi ∨ hi = 0) then
        let v := blockRow i
        let w := rem - (v &&& 0xfffff)
        let b := q - ((v >>> 20) &&& 15)
        if Nat.ble (excess w ds.length) b then
          explore (fun t l => test n k (q-l) t (tags c)) ds w (tie &&& ((v >>> 24) &&& 15)) b
            (if d == ds.headD 6 then i else 242) [(d,v >>> 28)]
        else true
      else true) 244 (mask ds.length rem tie q d 242)

lemma sub_join {n k a b m d : ℕ} {ds c : Vec}
    (left : subtest n k (d::ds) c a m = true)
    (right : subtest n k (d::ds) c m b = true) : subtest n k (d::ds) c a b = true := by
  unfold subtest at *
  apply visit_pair left right
  intro i hl hr
  split
  next ha =>
    rcases lt_or_ge i m with hm|hm
    · rw [if_pos ⟨ha.1,Or.inl hm⟩] at hl
      exact hl
    · rw [if_pos ⟨hm,ha.2⟩] at hr
      exact hr
  · rfl

lemma sub_done {n k d : ℕ} {ds c : Vec} (left : subtest n k (d::ds) c 0 0 = true) :
    trial n k (d::ds) c = true := by
  simpa only [subtest,Nat.zero_le,or_true,and_true,if_true,trial,explore] using left

end MincCert.Block

namespace MincCert.Block

def rp : Strips → ℕ
  | [] => 1
  | x::xs => Nat.mul x.2 (rp xs)

def cs : Strips → ℕ
  | [] => 0
  | x::xs => Nat.add x.2 (cs xs)

def atDigit (R C : Strips) := Nat.land (Nat.shiftRight (rp R) (Nat.mul 44 (cs C))) 17592186044415

lemma atDigit_eq (R C : Strips) : atDigit R C = point R C := by
  have hr : rp R = (R.map Prod.snd).prod := by
    induction R with
    | nil => rfl
    | cons x xs ih => rw [rp,ih,List.map_cons,List.prod_cons];rfl
  have hc : cs C = (C.map Prod.snd).sum := by
    induction C with
    | nil => rfl
    | cons x xs ih => rw [cs,ih,List.map_cons,List.sum_cons];rfl
  rw [atDigit,hr,hc]
  rfl

def sumQ : Strips → ℕ
  | [] => 0
  | x::xs => Nat.add (Nat.mul x.1 x.2) (sumQ xs)

lemma sumQ_eq (v : Strips) : sumQ v = charge v id := by
  induction v with
  | nil => rfl
  | cons x xs ih => rw [sumQ,ih];simp only [charge,List.map_cons,List.sum_cons];rfl

def cheapM (k t : ℕ) (R C : Strips) :=
  let v := (active R).flatMap fun u => (active C).map fun w =>
    (Nat.mul u.1.1 w.1.1,atDigit u.2 w.2)
  let y := if t ≤ 3 then largest v else 0
  (offers k t).all (fun z => (t ≤ 3 || z.d == 0) &&
    fitsM k (atDigit R C) (sumQ v) y (least 6 R C) (penalty R) (penalty C) z)

lemma cheapM_eq (k t : ℕ) (R C : Strips) : cheapM k t R C = checkM k t R C := by
  simp only [cheapM,checkM,values,atDigit_eq,sumQ_eq]
  rfl

def shortTest (n k t : ℕ) (R C : Strips) :=
  if n == 4 then checkN k t R C else cheapM k t R C

lemma shortTest_eq : shortTest = test := by
  funext n k t R C
  rw [shortTest,test,cheapM_eq]

def quickPart (n k : ℕ) (r c : Vec) (lo hi : ℕ) :=
  match r with
  | [] => false
  | d :: ds =>
    let q := if n == 4 then 4 else k
    let rem := code 16 (c.map fun x => 5-x)
    let tie := adjacent (· == ·) c
    visit (fun i =>
      if lo ≤ i ∧ (i < hi ∨ hi = 0) then
        let v := blockRow i
        let w := rem - (v &&& 0xfffff)
        let b := q - ((v >>> 20) &&& 15)
        if Nat.ble (excess w ds.length) b then
          explore (fun t l => shortTest n k (q-l) t (tags c)) ds w (tie &&& ((v >>> 24) &&& 15)) b
            (if d == ds.headD 6 then i else 242) [(d,v >>> 28)]
        else true
      else true) 244 (mask ds.length rem tie q d 242)

lemma quick_ok {n k : ℕ} {r c : Vec} {a b : ℕ} (h : quickPart n k r c a b = true) :
    subtest n k r c a b = true := by
  cases r <;> simp only [quickPart,shortTest_eq,subtest] at h ⊢ <;> exact h

end MincCert.Block

namespace MincCert.Block

-- Partition the bit-mask traversal by pairs of first rows. Testing whole
-- consecutive ranges avoids depending on a list of representatives supplied
-- from outside the proof. The final range has upper sentinel zero.
def band (k : ℕ) (r c : Vec) (lo hi : ℕ) :=
  match r with
  | d::e::ds =>
    let rem := code 16 (c.map fun x => 5-x)
    let tie := adjacent (· == ·) c
    visit (fun i =>
      let v := blockRow i
      let w := rem - (v &&& 0xfffff)
      let b := k - ((v >>> 20) &&& 15)
      if Nat.ble (excess w (e::ds).length) b then
        visit (fun j =>
          if lo ≤ 243*i+j ∧ (243*i+j < hi ∨ hi = 0) then
            let u := blockRow j
            let y := w - (u &&& 0xfffff)
            let a := b - ((u >>> 20) &&& 15)
            if Nat.ble (excess y ds.length) a then
              explore (fun t l => cheapM k (k-l) t (tags c)) ds y
                ((tie &&& ((v >>> 24) &&& 15)) &&& ((u >>> 24) &&& 15)) a
                (if e == ds.headD 6 then j else 242) [(e,u >>> 28),(d,v >>> 28)]
            else true
          else true) 244 (mask ds.length w (tie &&& ((v >>> 24) &&& 15)) b e
            (if d == (e::ds).headD 6 then i else 242))
      else true) 244 (mask (e::ds).length rem tie k d 242)
  | _ => false

lemma both_visit {p : Prop} [Decidable p] {x y z : Bool}
    (hx : (if p then x else true) = true) (hy : (if p then y else true) = true)
    (h : x = true → y = true → z = true) : (if p then z else true) = true := by
  split
  next he => exact h (by rwa [if_pos he] at hx) (by rwa [if_pos he] at hy)
  · rfl

lemma band_join {k a b m d e : ℕ} {ds c : Vec}
    (left : band k (d::e::ds) c a m = true)
    (right : band k (d::e::ds) c m b = true) :
    band k (d::e::ds) c a b = true := by
  unfold band at *
  apply visit_pair left right
  intro i hl hr
  apply both_visit hl hr
  · intro h₁ h₂
    apply visit_pair h₁ h₂
    intro j h1 h2
    split
    next ha =>
      rcases lt_or_ge (243*i+j) m with hm|hm
      · rw [if_pos ⟨ha.1,Or.inl hm⟩] at h1
        exact h1
      · rw [if_pos ⟨hm,ha.2⟩] at h2
        exact h2
    · rfl

lemma band_done {k d e : ℕ} {ds c : Vec}
    (h : band k (d::e::ds) c 0 0 = true) :
    trial 5 k (d::e::ds) c = true := by
  simp only [band,Nat.zero_le,or_true,and_true,if_true,cheapM_eq] at h
  rw [trial,explore]
  simp only [explore]
  exact h
end MincCert.Block

-- Simultaneous ordering by maximizing one potential on both axes.

open Finset
namespace MincCert.Block

def lineCode {α : Type} (l : List α) (f : α → ℕ) := code 3 (l.map f)

lemma l_cons {α : Type} (a : α) (l : List α) (f : α → ℕ) :
    lineCode (a::l) f = f a + 3 * lineCode l f := rfl

lemma l_lin {α : Type} (l : List α) (f g : α → ℕ) (m : ℕ) :
    lineCode l (fun i => f i + m*g i) = lineCode l f + m * lineCode l g := by
  induction l with
  | nil => simp [lineCode,code]
  | cons a l ih => rw [l_cons,l_cons,l_cons,ih]; ring

lemma l_zero {α : Type} (l : List α) : lineCode l (fun _ => 0) = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [l_cons,ih]

lemma l_bdd {α : Type} (l : List α) (f : α → ℕ) (hb : ∀ a, f a ≤ 2) :
    lineCode l f < 3^l.length := by
  induction l with
  | nil => exact Nat.zero_lt_one
  | cons a l ih =>
    rw [l_cons,List.length_cons,pow_succ]
    have := hb a
    omega

lemma l_top {α : Type} (l : List α) (f : α → ℕ) (a : α) :
    lineCode (l ++ [a]) f = lineCode l f + 3^l.length * f a := by
  induction l with
  | nil => simp [lineCode,code]
  | cons b l ih =>
    rw [List.cons_append,l_cons,ih,l_cons,List.length_cons,pow_succ]
    ring

lemma ordered_max {α : Type} (l : List α) (f : α → ℕ)
    (hp : ∀ l', l'.Perm l → lineCode l' f ≤ lineCode l f) :
    l.Pairwise (fun a b => f a ≤ f b) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h := ih (by
      intro l' hh
      have := hp _ (hh.cons a)
      rw [l_cons,l_cons] at this
      omega)
    refine List.pairwise_cons.mpr ⟨?_,h⟩
    intro b hb
    cases l with
    | nil => simp at hb
    | cons c l =>
      have h' := hp _ (List.Perm.swap a c l)
      simp only [l_cons] at h'
      have hac : f a ≤ f c := by omega
      rcases List.mem_cons.mp hb with rfl|hb
      · exact hac
      · exact hac.trans ((List.pairwise_cons.mp h).1 b hb)

variable {n : ℕ}

def rating (A : Mat n) (r : Fin n → ℕ) (C : List (Fin n)) (i : Fin n) :=
  lineCode C (A i) + 3^C.length * r i

def totalRate (A : Mat n) (r c : Fin n → ℕ) (R C : List (Fin n)) :=
  lineCode R (rating A r C) + 3^R.length * lineCode C c

lemma l_flip (A : Mat n) (R C : List (Fin n)) :
    lineCode R (fun i => lineCode C (A i)) =
      lineCode C (fun j => lineCode R (A.transpose j)) := by
  induction R with
  | nil =>
    change 0 = lineCode C (fun _ => 0)
    rw [l_zero]
  | cons i R ih =>
    rw [l_cons,ih]
    exact (l_lin C (A i) (fun j => lineCode R (A.transpose j)) 3).symm

lemma rate_flip (A : Mat n) (r c : Fin n → ℕ) (R C : List (Fin n)) :
    totalRate A r c R C = totalRate A.transpose c r C R := by
  unfold totalRate rating
  rw [l_lin,l_lin,l_flip]
  omega

lemma maximize (A : Mat n) (r c : Fin n → ℕ) (I J : Sub n) :
    ∃ R C, Seq R I ∧ Seq C J ∧
      R.Pairwise (fun i j => rating A r C j ≤ rating A r C i) ∧
      C.Pairwise (fun i j => rating A.transpose c R.reverse i ≤ rating A.transpose c R.reverse j) := by
  let L := I.toList.permutations.toFinset ×ˢ J.toList.permutations.toFinset
  have mem (R C : List (Fin n)) :
      (R,C) ∈ L ↔ R.Perm I.toList ∧ C.Perm J.toList := by
    simp [L,List.mem_permutations]
  have hn : L.Nonempty := ⟨_,(mem _ _).mpr ⟨.refl _,.refl _⟩⟩
  obtain ⟨⟨R,C⟩,hm,hh⟩ := exists_max_image L (fun p => totalRate A r c p.1 p.2) hn
  obtain ⟨hr,hc⟩ := (mem _ _).mp hm
  have hseq (V : List (Fin n)) (T : Sub n) (hv : V.Perm T.toList) : Seq V T :=
    ⟨hv.nodup_iff.mpr T.nodup_toList,by ext; rw [List.mem_toFinset,hv.mem_iff,mem_toList]⟩
  refine ⟨R.reverse,C,hseq _ _ ((List.reverse_perm R).trans hr),hseq _ _ hc,?_,?_⟩
  · rw [List.pairwise_reverse]
    apply ordered_max
    intro V hv
    have h : totalRate A r c V C ≤ totalRate A r c R C := hh _ ((mem _ _).mpr ⟨hv.trans hr,hc⟩)
    rw [totalRate,totalRate,hv.length_eq] at h
    exact Nat.le_of_add_le_add_right h
  · rw [List.reverse_reverse]
    apply ordered_max
    intro V hv
    have h : totalRate A r c R V ≤ totalRate A r c R C := hh _ ((mem _ _).mpr ⟨hr,hv.trans hc⟩)
    rw [rate_flip,rate_flip A r c R C,totalRate,totalRate,hv.length_eq] at h
    exact Nat.le_of_add_le_add_right h

end MincCert.Block

open Finset
namespace MincCert.Block

lemma bit_and (a b : Bool) (x y : ℕ) :
    ((if a then 1 else 0) + 2*x) &&& ((if b then 1 else 0) + 2*y) =
    (if a && b then 1 else 0) + 2*(x &&& y) := by
  have he (c : Bool) (r : ℕ) : (if c then 1 else 0) + 2*r = Nat.bit c r := by
    cases c <;> simp [Nat.bit,add_comm]
  rw [he,he,he]
  apply Nat.eq_of_testBit_eq
  intro i
  cases i <;> simp only [Nat.testBit_and,Nat.testBit_bit_zero,Nat.testBit_bit_succ]

lemma adj_map {α : Type} (C : List α) (f : α → ℕ) (g : ℕ → ℕ → Bool) :
    adjacent g (C.map f) = adjacent (fun i j => g (f i) (f j)) C := by
  induction C with
  | nil => simp [adjacent]
  | cons a C ih =>
    cases C with
    | nil => simp [adjacent]
    | cons b C =>
      rw [List.map_cons,List.map_cons,adjacent,adjacent,← List.map_cons,ih]

lemma adj_and {α : Type} (C : List α) (f g h : α → α → Bool)
    (hp : C.Pairwise (fun i j => (f i j && g i j) = h i j)) :
    adjacent f C &&& adjacent g C = adjacent h C := by
  induction C with
  | nil => simp [adjacent]
  | cons a C ih =>
    cases C with
    | nil => simp [adjacent]
    | cons b C =>
      obtain ⟨hu,hv⟩ := List.pairwise_cons.mp hp
      rw [adjacent,adjacent,adjacent,bit_and,ih hv,hu b (by simp)]

lemma adj_lt {α : Type} (C : List α) (f : α → α → Bool) :
    adjacent f C < 2^(C.length-1) := by
  induction C with
  | nil => exact Nat.zero_lt_one
  | cons a C ih =>
    cases C with
    | nil => exact Nat.zero_lt_one
    | cons b C =>
      simp only [List.length_cons,Nat.add_sub_cancel] at ih ⊢
      rw [adjacent,pow_succ]
      split <;> omega

variable {n : ℕ} {A : Mat n} {R C : List (Fin n)} {b : Fin n → ℕ} {i : Fin n}

def update (A : Mat n) (b : Fin n → ℕ) (i j : Fin n) := A i j + 3*b j

lemma rate_mono (hb : ∀ i j, A i j ≤ 2) {j k : Fin n}
    (he : rating A b C j ≤ rating A b C k) : b j ≤ b k := by
  by_contra! hn
  have ht := Nat.mul_le_mul_left (3^C.length) (show b k + 1 ≤ b j from hn)
  rw [mul_add,mul_one] at ht
  unfold rating at he
  have := l_bdd C (A k) (hb k)
  omega

lemma rate_step (A : Mat n) (i : Fin n) (R : List (Fin n)) (b : Fin n → ℕ) (j : Fin n) :
    rating A.transpose b (i :: R).reverse j = rating A.transpose (update A b i) R.reverse j := by
  rw [rating,rating,List.reverse_cons,l_top,List.length_append,List.length_singleton,pow_succ]
  change _ + _ * A i j + _ = _ + _ * (A i j + 3*b j)
  ring

lemma rate_ties (hb : ∀ i j, A i j ≤ 2)
    (hc : C.Pairwise (fun j k => rating A.transpose b (i::R).reverse j ≤
      rating A.transpose b (i::R).reverse k)) :
    eqAdj (C.map b) &&& leAdj (C.map (A i)) = eqAdj (C.map b) := by
  rw [eqAdj,leAdj,adj_map,adj_map]
  apply adj_and
  apply hc.imp
  intro j k he
  rw [rate_step,rate_step] at he
  have h := rate_mono (A := A.transpose) (fun i j => hb j i) he
  unfold update at h
  by_cases e : b j = b k
  · simp [e,show A i j ≤ A i k by omega]
  · simp [e]

lemma shift_ties (hb : ∀ i j, A i j ≤ 2) (b : Fin n → ℕ) (C : List (Fin n)) (i : Fin n) :
    eqAdj (C.map b) &&& eqAdj (C.map (A i)) = eqAdj (C.map (update A b i)) := by
  simp only [eqAdj,adj_map]
  apply adj_and
  have h (j k : Fin n) : ((b j == b k) && (A i j == A i k)) = (update A b i j == update A b i k) := by
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true,beq_iff_eq,update]
    have := hb i j
    have := hb i k
    omega
  exact List.pairwise_of_forall h

lemma ties_step (hb : ∀ i j, A i j ≤ 2) (b : Fin n → ℕ)
    (hx : RowValid (C.map (A i))) :
    eqAdj (C.map b) &&& ((blockRow (code 3 (C.map (A i))) >>> 24) &&& 15) =
      eqAdj (C.map (update A b i)) := by
  rw [← shift_ties hb b C i,← hx.ties,List.length_map]
  have ht := adj_lt (C.map b) (· == ·)
  rw [List.length_map] at ht
  have h : eqAdj (C.map b) &&& ((1 <<< (C.length-1))-1) = eqAdj (C.map b) := by
    rw [Nat.shiftLeft_eq,one_mul,Nat.and_two_pow_sub_one_eq_mod,eqAdj,Nat.mod_eq_of_lt ht]
  rw [Nat.and_comm ((blockRow _ >>> 24) &&& 15),← Nat.and_assoc _ ((1 <<< (C.length-1))-1),h]

end MincCert.Block

open Finset
namespace MincCert.Block
variable {n : ℕ} {I J : Sub n} {A : Mat n} {C R : List (Fin n)}

def columnTag (C : List (Fin n)) (j : Fin n) := 2^C.idxOf j

lemma tags_eq (f : Fin n → ℕ) (hc : C.Nodup) :
    tags (C.map f) = C.map (fun i => (f i,columnTag C i)) := by
  induction C with
  | nil => rfl
  | cons a C ih =>
    obtain ⟨ha,hc⟩ := List.nodup_cons.mp hc
    rw [List.map_cons,tags,ih hc,List.map_map,List.map_cons]
    congr 1
    · simp [columnTag]
    · apply List.map_congr_left
      intro i hi
      have he : a ≠ i := by rintro rfl; exact ha hi
      simp [columnTag,he,pow_succ,mul_comm]

lemma label_of (hc : Seq C J) (hn : J.card = 4 ∨ J.card = 5) :
    Label J (columnTag C) := by
  have ht : C.map (columnTag C) = (tags (List.replicate C.length 0)).map Prod.snd := by
    have he := tags_eq (fun _ => 0) hc.nd
    rw [List.map_const'] at he
    rw [he,List.map_map]
    rfl
  have hu := hc.len
  have hh : (C.map (columnTag C) = [1,2,4,8] ∧ J.card = 4) ∨
      (C.map (columnTag C) = letters ∧ J.card = 5) := by
    rw [ht,hu]
    rcases hn with h|h
    · exact Or.inl ⟨by rw [h]; rfl,h⟩
    · exact Or.inr ⟨by rw [h]; rfl,h⟩
  constructor
  · intro j hj
    have hm := List.mem_map_of_mem (f := columnTag C) ((hc.mem j).mpr hj)
    rcases hh with ⟨he,_⟩|⟨he,_⟩ <;> rw [he] at hm
    · simp [letters] at hm ⊢; tauto
    · exact hm
  · have h := key_sum C hc.nd (columnTag C)
    rw [hc.eq] at h
    rw [← h]
    rcases hh with ⟨he,hj⟩|⟨he,hj⟩
    · exact Or.inl ⟨hj,by rw [he];rfl⟩
    · exact Or.inr ⟨hj,by rw [he];rfl⟩

lemma poly_eq (hc : Seq C J) (A : Mat n) (i : Fin n) :
    poly (C.map (A i)) = linear A J (columnTag C) i := by
  rw [poly,tags_eq _ hc.nd,List.map_map,key_sum _ hc.nd,hc.eq]
  rfl

def costCell (A : Mat n) (i j : Fin n) := mark2 (A i j)
def twos (A : Mat n) (I J : Sub n) := ∑ i ∈ I, ∑ j ∈ J, costCell A i j
def balance (A : Mat n) (I : Sub n) (j : Fin n) := ∑ i ∈ I, A i j

lemma xcost (A : Mat n) (i : Fin n) (hc : Seq C J) :
    rx (C.map (A i)) = ∑ j ∈ J, costCell A i j := by
  rw [rx,List.map_map,key_sum _ hc.nd,hc.eq]
  rfl

lemma cost_bound (hb : ∀ i j, A i j ≤ 2) (I J : Sub n) :
    (∑ j ∈ J, (balance A I j - I.card)) ≤ twos A I J := by
  rw [twos,sum_comm]
  apply sum_le_sum
  intro j _
  have h : (∑ i ∈ I, A i j) ≤ ∑ i ∈ I, (1 + costCell A i j) := by
    apply sum_le_sum
    intro i _
    unfold costCell mark2
    have := hb i j
    split <;> omega
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one] at h
  unfold balance
  omega

lemma below (hb : ∀ i j, A i j ≤ 2) (I : Sub n) (j : Fin n) :
    balance A I j ≤ 2*I.card := by
  simpa [balance,mul_comm] using sum_le_card_nsmul I (fun i => A i j) 2 (fun _ _ => hb _ _)

lemma below5 (hc : ∀ j, ∑ i, A i j = 5) (I : Sub n) (j : Fin n) :
    balance A I j ≤ 5 := by
  rw [← hc j]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)

lemma word_insert {i : Fin n} (hi : i ∉ I) (A : Mat n) (C : List (Fin n)) :
    code 16 (C.map (balance A (insert i I))) - code 16 (C.map (A i)) =
      code 16 (C.map (balance A I)) := by
  have he : code 16 (C.map (balance A (insert i I))) =
      code 16 (C.map (A i)) + code 16 (C.map (balance A I)) := by
    induction C with
    | nil => rfl
    | cons j C ih =>
      simp only [List.map_cons,code,ih]
      rw [show balance A (insert i I) j = A i j + balance A I j from sum_insert hi]
      omega
  omega

lemma entryAt_mono {α : Type} (C : List α) (f g : α → ℕ) (m : ℕ) (h : ∀ i, f i ≤ g i + m)
    (j : ℕ) : entryAt (C.map f) j ≤ entryAt (C.map g) j + m := by
  simp only [entryAt,List.getElem?_map]
  cases C[j]? with
  | none => simp
  | some a => exact h a

end MincCert.Block

open Finset
namespace MincCert.Block
variable {n : ℕ} {I J : Sub n} {A : Mat n} {C R : List (Fin n)}

lemma bound_head (hb : ∀ i j, A i j ≤ 2) (R : List (Fin n)) (hl : C.length ≤ 5) :
    (R.map fun j => lineCode C (A j)).headD 0 ≤ 242 := by
  cases R with
  | nil => exact Nat.zero_le _
  | cons i _ =>
    have h := lt_of_lt_of_le (l_bdd C _ (hb i)) (Nat.pow_le_pow_of_le (by decide) hl)
    change lineCode C (A i) ≤ 242
    omega

lemma prev_bound (hb : ∀ i j, A i j ≤ 2) (i : Fin n) (hl : C.length ≤ 5)
    (hr : ∀ j ∈ R, rating A (outR A J) C j ≤ rating A (outR A J) C i) :
    (R.map fun j => lineCode C (A j)).headD 0 ≤
      if outR A J i == (R.map (outR A J)).headD 6 then code 3 (C.map (A i)) else 242 := by
  split
  next h =>
    cases R with
    | nil => exact Nat.zero_le _
    | cons j R =>
      have hh := hr j (by simp)
      have he : outR A J i = outR A J j := beq_iff_eq.mp h
      rw [rating,rating,he] at hh
      exact Nat.le_of_add_le_add_right hh
  · exact bound_head hb R hl

lemma residual_ok (hb : ∀ i j, A i j ≤ 2) (hc : ∀ j, ∑ i, A i j = 5)
    (hC : Seq C J) (hl : C.length ≤ 5) (hR : R.Nodup) :
    excess (code 16 (C.map (balance A R.toFinset))) R.length ≤ twos A R.toFinset J := by
  rw [excess_eq _ (by
    intro a ha
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp ha
    exact lt_of_le_of_lt (below5 hc _ _) (by decide)) (by simpa),
    List.map_map,key_sum _ hC.nd,hC.eq,← List.toFinset_card_of_nodup hR]
  exact cost_bound hb _ _

lemma line_mass (hr : ∀ i, ∑ j, A i j = 5) (hC : Seq C J) (i : Fin n) :
    (C.map (A i)).sum + outR A J i = 5 := by
  rw [key_sum _ hC.nd,hC.eq,outR,sum_add_sum_compl,hr]

lemma append_cost (hC : Seq C J) (A : Mat n) {i : Fin n} (hi : i ∉ I) :
    twos A (insert i I) J = rx (C.map (A i)) + twos A I J := by
  rw [xcost A i hC,twos,twos,sum_insert hi]

lemma permit (hb : ∀ i j, A i j ≤ 2) (hr : ∀ i, ∑ j, A i j = 5)
    (hc : ∀ j, ∑ i, A i j = 5) (hC : Seq C J) (hl : C.length ≤ 5)
    {q p : ℕ} {i : Fin n} {b : Fin n → ℕ} (hR : R.Nodup) (hn : R.length ≤ 4)
    (hi : i ∉ R) (hx : C.map (A i) ∈ ternary) (hq : q ≤ 4)
    (ht : twos A (insert i R.toFinset) J ≤ q) (hd : outR A J i ≤ 4)
    (hp : lineCode C (A i) ≤ p)
    (ho : C.Pairwise (fun j k => rating A.transpose b (i::R).reverse j ≤
      rating A.transpose b (i::R).reverse k)) :
    (mask R.length (code 16 (C.map (balance A (insert i R.toFinset))))
      (eqAdj (C.map b)) q (outR A J i) p).testBit (code 3 (C.map (A i))) = true := by
  have h1 := line_mass hr hC i
  have he (j : Fin n) : balance A (insert i R.toFinset) j = A i j + balance A R.toFinset j :=
    sum_insert (by simpa)
  rw [append_cost hC _ (by simpa)] at ht
  refine select_bit hx hn hq (by omega) (by omega) h1 hp ?_ (rate_ties hb ho) ?_ ?_ ?_
  · have h := adj_lt (C.map b) (· == ·)
    rw [List.length_map] at h
    have h2 := lt_of_lt_of_le h (Nat.pow_le_pow_of_le (by decide) (show C.length-1 ≤ 4 by omega))
    unfold eqAdj
    omega
  · intro a ha
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp ha
    exact below5 hc _ _
  · intro j
    simpa using entryAt_mono C (A i) (balance A (insert i R.toFinset)) 0
      (fun k => by rw [he]; omega) j
  · intro j
    exact entryAt_mono _ _ _ _ (fun k => by
      have h := below hb R.toFinset k
      rw [List.toFinset_card_of_nodup hR] at h
      rw [he]
      omega) j

end MincCert.Block

-- Every admissible block follows an explored path.

open Finset
namespace MincCert.Block
variable {n : ℕ} {I J : Sub n} {A : Mat n} {C R : List (Fin n)}

set_option maxHeartbeats 800000 in
lemma explore_ok (hb : ∀ i j, A i j ≤ 2) (hr : ∀ i, ∑ j, A i j = 5)
    (hc : ∀ j, ∑ i, A i j = 5) (hC : Seq C J) (hc' : C.length = 4 ∨ C.length = 5)
    (f : Strips → ℕ → Bool) (l : ℕ) (R : List (Fin n)) (hR : R.Nodup)
    (hl : R.length ≤ 5) (hd : ∀ i ∈ R, outR A J i ≤ 4) (b : Fin n → ℕ)
    (hor : R.Pairwise (fun i j => rating A (outR A J) C j ≤ rating A (outR A J) C i))
    (hoc : C.Pairwise (fun i j => rating A.transpose b R.reverse i ≤ rating A.transpose b R.reverse j))
    (q p : ℕ) (hq : q ≤ 4) (he : q = twos A R.toFinset J + l)
    (hp : (R.map fun j => lineCode C (A j)).headD 0 ≤ p)
    (s : Strips) (ht : explore f (R.map (outR A J)) (code 16 (C.map (balance A R.toFinset)))
      (eqAdj (C.map b)) q p s = true) :
    f (R.reverse.map (rline A J (columnTag C)) ++ s) l = true := by
  induction R generalizing b q p s with
  | nil =>
    simp [twos] at he
    simpa [explore,he] using ht
  | cons i R ih =>
    obtain ⟨hi,hR⟩ := List.nodup_cons.mp hR
    obtain ⟨hor,hor'⟩ := List.pairwise_cons.mp hor
    have hlen : C.length ≤ 5 := by omega
    have hlen' : R.length ≤ 4 := by rw [List.length_cons] at hl;omega
    have hx : C.map (A i) ∈ ternary := by
      have hx' : ∀ a ∈ C.map (A i), a ≤ 2 := by
        intro a ha
        obtain ⟨j,_,rfl⟩ := List.mem_map.mp ha
        exact hb i j
      rw [ternary,List.mem_append]
      rcases hc' with h|h
      · exact Or.inl (mem_words (by simpa) hx')
      · exact Or.inr (mem_words (by simpa) hx')
    have hv := valid_row hx
    have hne : i ∉ R.toFinset := by simpa
    rw [List.toFinset_cons] at he ht
    have hu := permit hb hr hc hC hlen hR hlen' hi hx hq (by omega) (hd i (by simp)) hp hoc
    rw [List.map_cons,explore,List.length_map] at ht
    have h := visit_true ht hu
    simp only at h
    rw [hv.word,hv.cost,word_insert hne,hv.polynomial,poly_eq hC,
      ties_step hb b hv] at h
    rw [append_cost hC _ hne] at he
    have hh := residual_ok hb hc hC hlen hR
    rw [if_pos (Nat.ble_eq.mpr (by omega))] at h
    have ho : C.Pairwise (fun j k => rating A.transpose (update A b i) R.reverse j ≤
        rating A.transpose (update A b i) R.reverse k) := by
      simpa only [rate_step] using hoc
    rw [List.reverse_cons,List.map_append,List.map_singleton,List.append_assoc,
      List.singleton_append]
    exact ih hR (by omega) (fun j hj => hd j (by simp [hj])) (update A b i)
      hor' ho _ _ (by omega) (by omega) (prev_bound hb i hlen hor) _ h

lemma col_eq (hc : ∀ j, ∑ i, A i j = 5) (I : Sub n) (j : Fin n) :
    5 - outC A I j = balance A I j := by
  have h := sum_add_sum_compl I (fun i => A i j)
  rw [hc] at h
  unfold outC balance
  omega

lemma trial_ok (hb : ∀ i j, A i j ≤ 2) (hr : ∀ i, ∑ j, A i j = 5)
    (hc : ∀ j, ∑ i, A i j = 5) (hR : Seq R I) (hC : Seq C J)
    (hij : I.card = J.card) (hn : I.card = 4 ∨ I.card = 5) {k : ℕ} (hk : k ≤ 4)
    (hd : ∀ i ∈ R, outR A J i ≤ 4)
    (hor : R.Pairwise (fun i j => rating A (outR A J) C j ≤ rating A (outR A J) C i))
    (hoc : C.Pairwise (fun i j => rating A.transpose (outC A I) R.reverse i ≤
      rating A.transpose (outC A I) R.reverse j))
    (hq : twos A I J ≤ if I.card == 4 then 4 else k)
    (ht : trial I.card k (R.map (outR A J)) (C.map (outC A I)) = true) :
    ∃ V W, Model A I J V W ∧ test I.card k (twos A I J) V W = true := by
  let q := if I.card == 4 then 4 else k
  have hl : C.length = 4 ∨ C.length = 5 := by rw [hC.len,← hij];exact hn
  have hlen : R.length ≤ 5 := by rw [hR.len];omega
  have hq' : q ≤ 4 := by unfold q;split <;> omega
  have hu : q - (q - twos A I J) = twos A I J := by change _ ≤ q at hq;omega
  have hm : (C.map (outC A I)).map (fun x => 5-x) = C.map (balance A R.toFinset) := by
    rw [List.map_map,hR.eq]
    exact List.map_congr_left fun j _ => col_eq hc I j
  rw [trial] at ht
  rw [hm,tags_eq _ hC.nd] at ht
  have h := explore_ok hb hr hc hC hl
    (fun t b => test I.card k (q-b) t (C.map (cline A I (columnTag C)))) (q-twos A I J)
    R hR.nd hlen hd (outC A I) hor hoc q 242 hq'
    (by rw [hR.eq];change _ ≤ q at hq; omega) (bound_head hb _ (by omega)) [] ht
  simp only [List.append_nil,hu] at h
  have hs : Seq R.reverse I := ⟨by simpa using hR.nd,by simpa using hR.eq⟩
  exact ⟨_,_,⟨R.reverse,C,columnTag C,label_of hC (by rwa [← hij]),hs,hC,rfl,rfl⟩,h⟩

end MincCert.Block

namespace MincCert.Block

abbrev Pairing := Vec × Vec
def margins (n k : ℕ) :=
  (words 4 n).filter (fun v => v.sum == k && desc v == v)

def rectangle (n k : ℕ) : List Pairing :=
  (margins n k).flatMap (fun r => (margins n k).filterMap fun c =>
    if n = 4 ∨ code 5 r.reverse ≤ code 5 c.reverse then some (r,c.reverse) else none)

def run (n k : ℕ) : List Pairing → Bool
  | [] => true
  | (r,c) :: l => trial n k r c && run n k l

lemma run_cons {n k : ℕ} {r c : Vec} {l : List Pairing} (h : trial n k r c = true)
    (hl : run n k l = true) : run n k ((r,c)::l) = true := by rw [run,h,hl];rfl

lemma run_mem {n k : ℕ} {r c : Vec} {l : List Pairing} (h : run n k l = true)
    (hm : (r,c) ∈ l) : trial n k r c = true := by
  induction l with
  | nil => simp at hm
  | cons a l ih =>
    obtain ⟨x,y⟩ := a
    rw [run,Bool.and_eq_true] at h
    rcases List.mem_cons.mp hm with he|he
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      exact h.1
    · exact ih h.2 he

lemma in_margins {n k : ℕ} {l : Vec} (h : Desc l) (hl : l.length = n) (he : l.sum = k)
    (hk : k ≤ 4) : l ∈ margins n k := by
  have hb (x : ℕ) (hx : x ∈ l) : x ≤ 4 :=
    le_trans (List.single_le_sum (fun _ _ => Nat.zero_le _) x hx) (he.le.trans hk)
  exact List.mem_filter.mpr ⟨mem_words hl hb,by simp [he,desc_eq h (List.Perm.refl _)]⟩

def Complete : Prop :=
  ∀ n, n = 4 ∨ n = 5 → ∀ k ≤ 4, run n k (rectangle n k) = true

lemma grid_trial (comp : Complete) {n k : ℕ} {r c : Vec} (hn : n = 4 ∨ n = 5) (hk : k ≤ 4)
    (hr : Desc r) (hc : Desc c.reverse) (hl : r.length = n) (hl' : c.length = n)
    (hr' : r.sum = k) (hc' : c.sum = k) (he : n = 4 ∨ code 5 r.reverse ≤ code 5 c) :
    trial n k r c = true := by
  apply run_mem (comp n hn k hk)
  refine List.mem_flatMap.mpr ⟨r,in_margins hr hl hr' hk,List.mem_filterMap.mpr
    ⟨c.reverse,in_margins hc (by simpa) (by simpa) hk,?_⟩⟩
  simp only [List.reverse_reverse,if_pos he]

end MincCert.Block

open Finset
namespace MincCert.Block

variable {n : ℕ} {I J : Sub n} {A : Mat n} {k : ℕ}

noncomputable def marginCode (I : Sub n) (f : Fin n → ℕ) :=
  code 5 (desc (I.toList.map f)).reverse
def Oriented (A : Mat n) (I J : Sub n) :=
  marginCode I (outR A J) ≤ marginCode J (outC A I)

lemma orient {R : List (Fin n)} (hr : Seq R I) (f : Fin n → ℕ) (hd : Desc (R.map f)) :
    marginCode I f = code 5 (R.map f).reverse := by
  have hp : I.toList.Perm R :=
    (List.perm_ext_iff_of_nodup I.nodup_toList hr.nd).mpr
      (fun i => by rw [mem_toList,hr.mem])
  rw [marginCode,desc_eq hd (hp.map f)]

set_option maxHeartbeats 500000 in
lemma certified (comp : Complete) (hb : ∀ i j, A i j ≤ 2)
    (hr : ∀ i, ∑ j, A i j = 5) (hc : ∀ j, ∑ i, A i j = 5)
    (hi : I.card = J.card) (hn : I.card = 4 ∨ I.card = 5)
    (hk : k ≤ 4) (hR : (∑ i ∈ I, outR A J i) = k) (hC : (∑ j ∈ J, outC A I j) = k)
    (ho : I.card = 4 ∨ Oriented A I J)
    (hq : twos A I J ≤ if I.card == 4 then 4 else k) :
    ∃ V W, Model A I J V W ∧ test I.card k (twos A I J) V W = true := by
  obtain ⟨R,C,hr',hc',hor,hoc⟩ := maximize A (outR A J) (outC A I) I J
  have hrr : Desc (R.map (outR A J)) :=
    List.pairwise_map.mpr (hor.imp (fun h => rate_mono hb h))
  have hcc : Desc (C.map (outC A I)).reverse := by
    rw [← List.map_reverse]
    refine List.pairwise_map.mpr (List.pairwise_reverse.mpr ?_)
    exact hoc.imp fun h => rate_mono (A := A.transpose) (fun i j => hb j i) h
  have he : I.card = 4 ∨ code 5 (R.map (outR A J)).reverse ≤ code 5 (C.map (outC A I)) := by
    refine ho.imp_right fun h => ?_
    have ht : Seq C.reverse J := ⟨by simpa using hc'.nd,by simpa using hc'.eq⟩
    rw [← List.map_reverse] at hcc
    rw [Oriented,orient hr' _ hrr,orient ht _ hcc,List.map_reverse,List.reverse_reverse] at h
    exact h
  have hd (i : Fin n) (h : i ∈ R) : outR A J i ≤ 4 := by
    apply le_trans _ hk
    rw [← hR]
    exact single_le_sum (f := outR A J) (fun _ _ => Nat.zero_le _) ((hr'.mem _).mp h)
  exact trial_ok hb hr hc hr' hc' hi hn hk hd hor hoc hq
    (grid_trial comp hn hk hrr hcc (by rw [List.length_map,hr'.len])
      (by rw [List.length_map,hc'.len,hi]) (by rw [key_sum _ hr'.nd,hr'.eq,hR])
      (by rw [key_sum _ hc'.nd,hc'.eq,hC]) he)

end MincCert.Block

-- Exhaustive block checks for sizes four and five.

namespace MincCert.Block
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
private def trial40_0000_0000Result : PLift (trial 4 0 [0,0,0,0] [0,0,0,0] = true) := ⟨by decide +kernel⟩
lemma trial40_0000_0000 : trial 4 0 [0,0,0,0] [0,0,0,0] = true := trial40_0000_0000Result.down
end MincCert.Block

namespace MincCert.Block
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
private def trial41_1000_1000Result : PLift (trial 4 1 [1,0,0,0] [0,0,0,1] = true) := ⟨by decide +kernel⟩
lemma trial41_1000_1000 : trial 4 1 [1,0,0,0] [0,0,0,1] = true := trial41_1000_1000Result.down
end MincCert.Block

namespace MincCert.Block
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
private def trial42_2000_2000Result : PLift (trial 4 2 [2,0,0,0] [0,0,0,2] = true) := ⟨by decide +kernel⟩
lemma trial42_2000_2000 : trial 4 2 [2,0,0,0] [0,0,0,2] = true := trial42_2000_2000Result.down
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
private def trial42_2000_1100Result : PLift (trial 4 2 [2,0,0,0] [0,0,1,1] = true) := ⟨by decide +kernel⟩
lemma trial42_2000_1100 : trial 4 2 [2,0,0,0] [0,0,1,1] = true := trial42_2000_1100Result.down
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
private def trial42_1100_2000Result : PLift (trial 4 2 [1,1,0,0] [0,0,0,2] = true) := ⟨by decide +kernel⟩
lemma trial42_1100_2000 : trial 4 2 [1,1,0,0] [0,0,0,2] = true := trial42_1100_2000Result.down
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
private def trial42_1100_1100Result : PLift (trial 4 2 [1,1,0,0] [0,0,1,1] = true) := ⟨by decide +kernel⟩
lemma trial42_1100_1100 : trial 4 2 [1,1,0,0] [0,0,1,1] = true := trial42_1100_1100Result.down
end MincCert.Block

namespace MincCert.Block
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
private def trial43_3000_3000Result : PLift (trial 4 3 [3,0,0,0] [0,0,0,3] = true) := ⟨by decide +kernel⟩
lemma trial43_3000_3000 : trial 4 3 [3,0,0,0] [0,0,0,3] = true := trial43_3000_3000Result.down
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
private def trial43_3000_2100Result : PLift (trial 4 3 [3,0,0,0] [0,0,1,2] = true) := ⟨by decide +kernel⟩
lemma trial43_3000_2100 : trial 4 3 [3,0,0,0] [0,0,1,2] = true := trial43_3000_2100Result.down
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
private def trial43_3000_1110Result : PLift (trial 4 3 [3,0,0,0] [0,1,1,1] = true) := ⟨by decide +kernel⟩
lemma trial43_3000_1110 : trial 4 3 [3,0,0,0] [0,1,1,1] = true := trial43_3000_1110Result.down
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
private def trial43_2100_3000Result : PLift (trial 4 3 [2,1,0,0] [0,0,0,3] = true) := ⟨by decide +kernel⟩
lemma trial43_2100_3000 : trial 4 3 [2,1,0,0] [0,0,0,3] = true := trial43_2100_3000Result.down
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
private def trial43_2100_2100Result : PLift (trial 4 3 [2,1,0,0] [0,0,1,2] = true) := ⟨by decide +kernel⟩
lemma trial43_2100_2100 : trial 4 3 [2,1,0,0] [0,0,1,2] = true := trial43_2100_2100Result.down
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
private def trial43_2100_1110Result : PLift (trial 4 3 [2,1,0,0] [0,1,1,1] = true) := ⟨by decide +kernel⟩
lemma trial43_2100_1110 : trial 4 3 [2,1,0,0] [0,1,1,1] = true := trial43_2100_1110Result.down
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
private def trial43_1110_3000Result : PLift (trial 4 3 [1,1,1,0] [0,0,0,3] = true) := ⟨by decide +kernel⟩
lemma trial43_1110_3000 : trial 4 3 [1,1,1,0] [0,0,0,3] = true := trial43_1110_3000Result.down
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
private def trial43_1110_2100Result : PLift (trial 4 3 [1,1,1,0] [0,0,1,2] = true) := ⟨by decide +kernel⟩
lemma trial43_1110_2100 : trial 4 3 [1,1,1,0] [0,0,1,2] = true := trial43_1110_2100Result.down
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
private def trial43_1110_1110Result : PLift (trial 4 3 [1,1,1,0] [0,1,1,1] = true) := ⟨by decide +kernel⟩
lemma trial43_1110_1110 : trial 4 3 [1,1,1,0] [0,1,1,1] = true := trial43_1110_1110Result.down
end MincCert.Block

namespace MincCert.Block
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
private def trial44_4000_4000Result : PLift (trial 4 4 [4,0,0,0] [0,0,0,4] = true) := ⟨by decide +kernel⟩
lemma trial44_4000_4000 : trial 4 4 [4,0,0,0] [0,0,0,4] = true := trial44_4000_4000Result.down
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
private def trial44_4000_3100Result : PLift (trial 4 4 [4,0,0,0] [0,0,1,3] = true) := ⟨by decide +kernel⟩
lemma trial44_4000_3100 : trial 4 4 [4,0,0,0] [0,0,1,3] = true := trial44_4000_3100Result.down
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
private def trial44_4000_2200Result : PLift (trial 4 4 [4,0,0,0] [0,0,2,2] = true) := ⟨by decide +kernel⟩
lemma trial44_4000_2200 : trial 4 4 [4,0,0,0] [0,0,2,2] = true := trial44_4000_2200Result.down
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
private def trial44_4000_2110Result : PLift (trial 4 4 [4,0,0,0] [0,1,1,2] = true) := ⟨by decide +kernel⟩
lemma trial44_4000_2110 : trial 4 4 [4,0,0,0] [0,1,1,2] = true := trial44_4000_2110Result.down
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
private def trial44_4000_1111Result : PLift (trial 4 4 [4,0,0,0] [1,1,1,1] = true) := ⟨by decide +kernel⟩
lemma trial44_4000_1111 : trial 4 4 [4,0,0,0] [1,1,1,1] = true := trial44_4000_1111Result.down
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
private def trial44_3100_4000Result : PLift (trial 4 4 [3,1,0,0] [0,0,0,4] = true) := ⟨by decide +kernel⟩
lemma trial44_3100_4000 : trial 4 4 [3,1,0,0] [0,0,0,4] = true := trial44_3100_4000Result.down
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
private def trial44_3100_3100Result : PLift (trial 4 4 [3,1,0,0] [0,0,1,3] = true) := ⟨by decide +kernel⟩
lemma trial44_3100_3100 : trial 4 4 [3,1,0,0] [0,0,1,3] = true := trial44_3100_3100Result.down
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
private def trial44_3100_2200Result : PLift (trial 4 4 [3,1,0,0] [0,0,2,2] = true) := ⟨by decide +kernel⟩
lemma trial44_3100_2200 : trial 4 4 [3,1,0,0] [0,0,2,2] = true := trial44_3100_2200Result.down
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
private def trial44_3100_2110Result : PLift (trial 4 4 [3,1,0,0] [0,1,1,2] = true) := ⟨by decide +kernel⟩
lemma trial44_3100_2110 : trial 4 4 [3,1,0,0] [0,1,1,2] = true := trial44_3100_2110Result.down
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
private def trial44_3100_1111Result : PLift (trial 4 4 [3,1,0,0] [1,1,1,1] = true) := ⟨by decide +kernel⟩
lemma trial44_3100_1111 : trial 4 4 [3,1,0,0] [1,1,1,1] = true := trial44_3100_1111Result.down
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
private def trial44_2200_4000Result : PLift (trial 4 4 [2,2,0,0] [0,0,0,4] = true) := ⟨by decide +kernel⟩
lemma trial44_2200_4000 : trial 4 4 [2,2,0,0] [0,0,0,4] = true := trial44_2200_4000Result.down
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
private def trial44_2200_3100Result : PLift (trial 4 4 [2,2,0,0] [0,0,1,3] = true) := ⟨by decide +kernel⟩
lemma trial44_2200_3100 : trial 4 4 [2,2,0,0] [0,0,1,3] = true := trial44_2200_3100Result.down
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
private def trial44_2200_2200Result : PLift (trial 4 4 [2,2,0,0] [0,0,2,2] = true) := ⟨by decide +kernel⟩
lemma trial44_2200_2200 : trial 4 4 [2,2,0,0] [0,0,2,2] = true := trial44_2200_2200Result.down
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
private def trial44_2200_2110Result : PLift (trial 4 4 [2,2,0,0] [0,1,1,2] = true) := ⟨by decide +kernel⟩
lemma trial44_2200_2110 : trial 4 4 [2,2,0,0] [0,1,1,2] = true := trial44_2200_2110Result.down
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
private def trial44_2200_1111Result : PLift (trial 4 4 [2,2,0,0] [1,1,1,1] = true) := ⟨by decide +kernel⟩
lemma trial44_2200_1111 : trial 4 4 [2,2,0,0] [1,1,1,1] = true := trial44_2200_1111Result.down
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
private def trial44_2110_4000Result : PLift (trial 4 4 [2,1,1,0] [0,0,0,4] = true) := ⟨by decide +kernel⟩
lemma trial44_2110_4000 : trial 4 4 [2,1,1,0] [0,0,0,4] = true := trial44_2110_4000Result.down
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
private def trial44_2110_3100Result : PLift (trial 4 4 [2,1,1,0] [0,0,1,3] = true) := ⟨by decide +kernel⟩
lemma trial44_2110_3100 : trial 4 4 [2,1,1,0] [0,0,1,3] = true := trial44_2110_3100Result.down
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
private def trial44_2110_2200Result : PLift (trial 4 4 [2,1,1,0] [0,0,2,2] = true) := ⟨by decide +kernel⟩
lemma trial44_2110_2200 : trial 4 4 [2,1,1,0] [0,0,2,2] = true := trial44_2110_2200Result.down
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
private def trial44_2110_2110Result : PLift (trial 4 4 [2,1,1,0] [0,1,1,2] = true) := ⟨by decide +kernel⟩
lemma trial44_2110_2110 : trial 4 4 [2,1,1,0] [0,1,1,2] = true := trial44_2110_2110Result.down
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
private def trial44_2110_1111Result : PLift (trial 4 4 [2,1,1,0] [1,1,1,1] = true) := ⟨by decide +kernel⟩
lemma trial44_2110_1111 : trial 4 4 [2,1,1,0] [1,1,1,1] = true := trial44_2110_1111Result.down
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
private def trial44_1111_4000Result : PLift (trial 4 4 [1,1,1,1] [0,0,0,4] = true) := ⟨by decide +kernel⟩
lemma trial44_1111_4000 : trial 4 4 [1,1,1,1] [0,0,0,4] = true := trial44_1111_4000Result.down
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
private def trial44_1111_3100Result : PLift (trial 4 4 [1,1,1,1] [0,0,1,3] = true) := ⟨by decide +kernel⟩
lemma trial44_1111_3100 : trial 4 4 [1,1,1,1] [0,0,1,3] = true := trial44_1111_3100Result.down
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
private def trial44_1111_2200Result : PLift (trial 4 4 [1,1,1,1] [0,0,2,2] = true) := ⟨by decide +kernel⟩
lemma trial44_1111_2200 : trial 4 4 [1,1,1,1] [0,0,2,2] = true := trial44_1111_2200Result.down
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
private def trial44_1111_2110Result : PLift (trial 4 4 [1,1,1,1] [0,1,1,2] = true) := ⟨by decide +kernel⟩
lemma trial44_1111_2110 : trial 4 4 [1,1,1,1] [0,1,1,2] = true := trial44_1111_2110Result.down
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
private def trial44_1111_1111Result : PLift (trial 4 4 [1,1,1,1] [1,1,1,1] = true) := ⟨by decide +kernel⟩
lemma trial44_1111_1111 : trial 4 4 [1,1,1,1] [1,1,1,1] = true := trial44_1111_1111Result.down
end MincCert.Block

namespace MincCert.Block
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
private def trial50_00000_00000Result : PLift (trial 5 0 [0,0,0,0,0] [0,0,0,0,0] = true) := ⟨by decide +kernel⟩
lemma trial50_00000_00000 : trial 5 0 [0,0,0,0,0] [0,0,0,0,0] = true := trial50_00000_00000Result.down
end MincCert.Block

namespace MincCert.Block
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
private def trial51_10000_10000Result : PLift (trial 5 1 [1,0,0,0,0] [0,0,0,0,1] = true) := ⟨by decide +kernel⟩
lemma trial51_10000_10000 : trial 5 1 [1,0,0,0,0] [0,0,0,0,1] = true := trial51_10000_10000Result.down
end MincCert.Block

namespace MincCert.Block
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
private def trial52_20000_20000Result : PLift (trial 5 2 [2,0,0,0,0] [0,0,0,0,2] = true) := ⟨by decide +kernel⟩
lemma trial52_20000_20000 : trial 5 2 [2,0,0,0,0] [0,0,0,0,2] = true := trial52_20000_20000Result.down
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
private def trial52_11000_20000Result : PLift (trial 5 2 [1,1,0,0,0] [0,0,0,0,2] = true) := ⟨by decide +kernel⟩
lemma trial52_11000_20000 : trial 5 2 [1,1,0,0,0] [0,0,0,0,2] = true := trial52_11000_20000Result.down
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
private def trial52_11000_11000Result : PLift (trial 5 2 [1,1,0,0,0] [0,0,0,1,1] = true) := ⟨by decide +kernel⟩
lemma trial52_11000_11000 : trial 5 2 [1,1,0,0,0] [0,0,0,1,1] = true := trial52_11000_11000Result.down
end MincCert.Block

namespace MincCert.Block
-- Store each checked interval separately so kernel evaluation finishes before the next interval.
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
def trial53_30000_30000p0 : PLift (band 3 [3,0,0,0,0] [0,0,0,0,3] 0 0 = true) := ⟨by decide +kernel⟩
lemma trial53_30000_30000 : trial 5 3 [3,0,0,0,0] [0,0,0,0,3] = true := band_done
    trial53_30000_30000p0.down
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
def trial53_21000_30000p0 : PLift (band 3 [2,1,0,0,0] [0,0,0,0,3] 0 0 = true) := ⟨by decide +kernel⟩
lemma trial53_21000_30000 : trial 5 3 [2,1,0,0,0] [0,0,0,0,3] = true := band_done
    trial53_21000_30000p0.down
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
def trial53_21000_21000p0 : PLift (band 3 [2,1,0,0,0] [0,0,0,1,2] 0 9571 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
def trial53_21000_21000p1 : PLift (band 3 [2,1,0,0,0] [0,0,0,1,2] 9571 28471 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
def trial53_21000_21000p2 : PLift (band 3 [2,1,0,0,0] [0,0,0,1,2] 28471 0 = true) := ⟨by decide +kernel⟩
lemma trial53_21000_21000 : trial 5 3 [2,1,0,0,0] [0,0,0,1,2] = true := band_done
    (band_join trial53_21000_21000p0.down
    (band_join trial53_21000_21000p1.down
    trial53_21000_21000p2.down))
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
def trial53_11100_30000p0 : PLift (band 3 [1,1,1,0,0] [0,0,0,0,3] 0 0 = true) := ⟨by decide +kernel⟩
lemma trial53_11100_30000 : trial 5 3 [1,1,1,0,0] [0,0,0,0,3] = true := band_done
    trial53_11100_30000p0.down
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
def trial53_11100_21000p0 : PLift (band 3 [1,1,1,0,0] [0,0,0,1,2] 0 29254 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
def trial53_11100_21000p1 : PLift (band 3 [1,1,1,0,0] [0,0,0,1,2] 29254 0 = true) := ⟨by decide +kernel⟩
lemma trial53_11100_21000 : trial 5 3 [1,1,1,0,0] [0,0,0,1,2] = true := band_done
    (band_join trial53_11100_21000p0.down
    trial53_11100_21000p1.down)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
def trial53_11100_11100p0 : PLift (band 3 [1,1,1,0,0] [0,0,1,1,1] 0 27814 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
def trial53_11100_11100p1 : PLift (band 3 [1,1,1,0,0] [0,0,1,1,1] 27814 40378 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
def trial53_11100_11100p2 : PLift (band 3 [1,1,1,0,0] [0,0,1,1,1] 40378 0 = true) := ⟨by decide +kernel⟩
lemma trial53_11100_11100 : trial 5 3 [1,1,1,0,0] [0,0,1,1,1] = true := band_done
    (band_join trial53_11100_11100p0.down
    (band_join trial53_11100_11100p1.down
    trial53_11100_11100p2.down))
end MincCert.Block

namespace MincCert.Block
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
private def trial54_40000_40000Result : PLift (trial 5 4 [4,0,0,0,0] [0,0,0,0,4] = true) := ⟨by decide +kernel⟩
lemma trial54_40000_40000 : trial 5 4 [4,0,0,0,0] [0,0,0,0,4] = true := trial54_40000_40000Result.down
end MincCert.Block

namespace MincCert.Block
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
private def trial54_31000_40000Result : PLift (trial 5 4 [3,1,0,0,0] [0,0,0,0,4] = true) := ⟨by decide +kernel⟩
lemma trial54_31000_40000 : trial 5 4 [3,1,0,0,0] [0,0,0,0,4] = true := trial54_31000_40000Result.down
end MincCert.Block

namespace MincCert.Block
-- Store each checked interval separately so kernel evaluation finishes before the next interval.
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
def trial54_31000_31000p0 : PLift (band 4 [3,1,0,0,0] [0,0,0,1,3] 0 3010 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
def trial54_31000_31000p1 : PLift (band 4 [3,1,0,0,0] [0,0,0,1,3] 3010 8782 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
def trial54_31000_31000p2 : PLift (band 4 [3,1,0,0,0] [0,0,0,1,3] 8782 21910 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
def trial54_31000_31000p3 : PLift (band 4 [3,1,0,0,0] [0,0,0,1,3] 21910 0 = true) := ⟨by decide +kernel⟩
lemma trial54_31000_31000 : trial 5 4 [3,1,0,0,0] [0,0,0,1,3] = true := band_done
    (band_join trial54_31000_31000p0.down
    (band_join trial54_31000_31000p1.down
    (band_join trial54_31000_31000p2.down
    trial54_31000_31000p3.down)))
end MincCert.Block

namespace MincCert.Block
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
private def trial54_22000_40000Result : PLift (trial 5 4 [2,2,0,0,0] [0,0,0,0,4] = true) := ⟨by decide +kernel⟩
lemma trial54_22000_40000 : trial 5 4 [2,2,0,0,0] [0,0,0,0,4] = true := trial54_22000_40000Result.down
end MincCert.Block

namespace MincCert.Block
-- Store each checked interval separately so kernel evaluation finishes before the next interval.
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
def trial54_22000_31000p0 : PLift (band 4 [2,2,0,0,0] [0,0,0,1,3] 0 9514 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
def trial54_22000_31000p1 : PLift (band 4 [2,2,0,0,0] [0,0,0,1,3] 9514 22636 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
def trial54_22000_31000p2 : PLift (band 4 [2,2,0,0,0] [0,0,0,1,3] 22636 0 = true) := ⟨by decide +kernel⟩
lemma trial54_22000_31000 : trial 5 4 [2,2,0,0,0] [0,0,0,1,3] = true := band_done
    (band_join trial54_22000_31000p0.down
    (band_join trial54_22000_31000p1.down
    trial54_22000_31000p2.down))
end MincCert.Block

namespace MincCert.Block
-- Store each checked interval separately so kernel evaluation finishes before the next interval.
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
def trial54_22000_22000p0 : PLift (band 4 [2,2,0,0,0] [0,0,0,2,2] 0 22636 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
def trial54_22000_22000p1 : PLift (band 4 [2,2,0,0,0] [0,0,0,2,2] 22636 28438 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
def trial54_22000_22000p2 : PLift (band 4 [2,2,0,0,0] [0,0,0,2,2] 28438 0 = true) := ⟨by decide +kernel⟩
lemma trial54_22000_22000 : trial 5 4 [2,2,0,0,0] [0,0,0,2,2] = true := band_done
    (band_join trial54_22000_22000p0.down
    (band_join trial54_22000_22000p1.down
    trial54_22000_22000p2.down))
end MincCert.Block

namespace MincCert.Block
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
private def trial54_21100_40000Result : PLift (trial 5 4 [2,1,1,0,0] [0,0,0,0,4] = true) := ⟨by decide +kernel⟩
lemma trial54_21100_40000 : trial 5 4 [2,1,1,0,0] [0,0,0,0,4] = true := trial54_21100_40000Result.down
end MincCert.Block

namespace MincCert.Block
-- Store each checked interval separately so kernel evaluation finishes before the next interval.
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
def trial54_21100_31000p0 : PLift (band 4 [2,1,1,0,0] [0,0,0,1,3] 0 3279 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
def trial54_21100_31000p1 : PLift (band 4 [2,1,1,0,0] [0,0,0,1,3] 3279 5143 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
def trial54_21100_31000p2 : PLift (band 4 [2,1,1,0,0] [0,0,0,1,3] 5143 5215 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
def trial54_21100_31000p3 : PLift (band 4 [2,1,1,0,0] [0,0,0,1,3] 5215 9517 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
def trial54_21100_31000p4 : PLift (band 4 [2,1,1,0,0] [0,0,0,1,3] 9517 9571 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
def trial54_21100_31000p5 : PLift (band 4 [2,1,1,0,0] [0,0,0,1,3] 9571 9595 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
def trial54_21100_31000p6 : PLift (band 4 [2,1,1,0,0] [0,0,0,1,3] 9595 9649 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
def trial54_21100_31000p7 : PLift (band 4 [2,1,1,0,0] [0,0,0,1,3] 9649 15421 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
def trial54_21100_31000p8 : PLift (band 4 [2,1,1,0,0] [0,0,0,1,3] 15421 22693 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
def trial54_21100_31000p9 : PLift (band 4 [2,1,1,0,0] [0,0,0,1,3] 22693 28471 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
def trial54_21100_31000p10 : PLift (band 4 [2,1,1,0,0] [0,0,0,1,3] 28471 0 = true) := ⟨by decide +kernel⟩
lemma trial54_21100_31000 : trial 5 4 [2,1,1,0,0] [0,0,0,1,3] = true := band_done
    (band_join trial54_21100_31000p0.down
    (band_join trial54_21100_31000p1.down
    (band_join trial54_21100_31000p2.down
    (band_join trial54_21100_31000p3.down
    (band_join trial54_21100_31000p4.down
    (band_join trial54_21100_31000p5.down
    (band_join trial54_21100_31000p6.down
    (band_join trial54_21100_31000p7.down
    (band_join trial54_21100_31000p8.down
    (band_join trial54_21100_31000p9.down
    trial54_21100_31000p10.down))))))))))
end MincCert.Block

namespace MincCert.Block
-- Store each checked interval separately so kernel evaluation finishes before the next interval.
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
def trial54_21100_22000p0 : PLift (band 4 [2,1,1,0,0] [0,0,0,2,2] 0 3285 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
def trial54_21100_22000p1 : PLift (band 4 [2,1,1,0,0] [0,0,0,2,2] 3285 5197 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
def trial54_21100_22000p2 : PLift (band 4 [2,1,1,0,0] [0,0,0,2,2] 5197 5221 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
def trial54_21100_22000p3 : PLift (band 4 [2,1,1,0,0] [0,0,0,2,2] 5221 22639 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
def trial54_21100_22000p4 : PLift (band 4 [2,1,1,0,0] [0,0,0,2,2] 22639 22693 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
def trial54_21100_22000p5 : PLift (band 4 [2,1,1,0,0] [0,0,0,2,2] 22693 22717 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
def trial54_21100_22000p6 : PLift (band 4 [2,1,1,0,0] [0,0,0,2,2] 22717 22771 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
def trial54_21100_22000p7 : PLift (band 4 [2,1,1,0,0] [0,0,0,2,2] 22771 28525 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
def trial54_21100_22000p8 : PLift (band 4 [2,1,1,0,0] [0,0,0,2,2] 28525 41673 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
def trial54_21100_22000p9 : PLift (band 4 [2,1,1,0,0] [0,0,0,2,2] 41673 0 = true) := ⟨by decide +kernel⟩
lemma trial54_21100_22000 : trial 5 4 [2,1,1,0,0] [0,0,0,2,2] = true := band_done
    (band_join trial54_21100_22000p0.down
    (band_join trial54_21100_22000p1.down
    (band_join trial54_21100_22000p2.down
    (band_join trial54_21100_22000p3.down
    (band_join trial54_21100_22000p4.down
    (band_join trial54_21100_22000p5.down
    (band_join trial54_21100_22000p6.down
    (band_join trial54_21100_22000p7.down
    (band_join trial54_21100_22000p8.down
    trial54_21100_22000p9.down)))))))))
end MincCert.Block

namespace MincCert.Block
-- Store each checked interval separately so kernel evaluation finishes before the next interval.
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
def trial54_21100_21100p0 : PLift (band 4 [2,1,1,0,0] [0,0,1,1,2] 0 1837 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
def trial54_21100_21100p1 : PLift (band 4 [2,1,1,0,0] [0,0,1,1,2] 1837 7621 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
def trial54_21100_21100p2 : PLift (band 4 [2,1,1,0,0] [0,0,1,1,2] 7621 7635 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
def trial54_21100_21100p3 : PLift (band 4 [2,1,1,0,0] [0,0,1,1,2] 7635 7653 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
def trial54_21100_21100p4 : PLift (band 4 [2,1,1,0,0] [0,0,1,1,2] 7653 7671 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
def trial54_21100_21100p5 : PLift (band 4 [2,1,1,0,0] [0,0,1,1,2] 7671 8059 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
def trial54_21100_21100p6 : PLift (band 4 [2,1,1,0,0] [0,0,1,1,2] 8059 8137 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
def trial54_21100_21100p7 : PLift (band 4 [2,1,1,0,0] [0,0,1,1,2] 8137 9517 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
def trial54_21100_21100p8 : PLift (band 4 [2,1,1,0,0] [0,0,1,1,2] 9517 9589 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
def trial54_21100_21100p9 : PLift (band 4 [2,1,1,0,0] [0,0,1,1,2] 9589 9595 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
def trial54_21100_21100p10 : PLift (band 4 [2,1,1,0,0] [0,0,1,1,2] 9595 9645 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
def trial54_21100_21100p11 : PLift (band 4 [2,1,1,0,0] [0,0,1,1,2] 9645 13963 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
def trial54_21100_21100p12 : PLift (band 4 [2,1,1,0,0] [0,0,1,1,2] 13963 20697 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
def trial54_21100_21100p13 : PLift (band 4 [2,1,1,0,0] [0,0,1,1,2] 20697 20775 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
def trial54_21100_21100p14 : PLift (band 4 [2,1,1,0,0] [0,0,1,1,2] 20775 21253 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
def trial54_21100_21100p15 : PLift (band 4 [2,1,1,0,0] [0,0,1,1,2] 21253 27013 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
def trial54_21100_21100p16 : PLift (band 4 [2,1,1,0,0] [0,0,1,1,2] 27013 27061 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
def trial54_21100_21100p17 : PLift (band 4 [2,1,1,0,0] [0,0,1,1,2] 27061 27075 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
def trial54_21100_21100p18 : PLift (band 4 [2,1,1,0,0] [0,0,1,1,2] 27075 27091 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
def trial54_21100_21100p19 : PLift (band 4 [2,1,1,0,0] [0,0,1,1,2] 27091 28465 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
def trial54_21100_21100p20 : PLift (band 4 [2,1,1,0,0] [0,0,1,1,2] 28465 32899 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
def trial54_21100_21100p21 : PLift (band 4 [2,1,1,0,0] [0,0,1,1,2] 32899 0 = true) := ⟨by decide +kernel⟩
lemma trial54_21100_21100 : trial 5 4 [2,1,1,0,0] [0,0,1,1,2] = true := band_done
    (band_join trial54_21100_21100p0.down
    (band_join trial54_21100_21100p1.down
    (band_join trial54_21100_21100p2.down
    (band_join trial54_21100_21100p3.down
    (band_join trial54_21100_21100p4.down
    (band_join trial54_21100_21100p5.down
    (band_join trial54_21100_21100p6.down
    (band_join trial54_21100_21100p7.down
    (band_join trial54_21100_21100p8.down
    (band_join trial54_21100_21100p9.down
    (band_join trial54_21100_21100p10.down
    (band_join trial54_21100_21100p11.down
    (band_join trial54_21100_21100p12.down
    (band_join trial54_21100_21100p13.down
    (band_join trial54_21100_21100p14.down
    (band_join trial54_21100_21100p15.down
    (band_join trial54_21100_21100p16.down
    (band_join trial54_21100_21100p17.down
    (band_join trial54_21100_21100p18.down
    (band_join trial54_21100_21100p19.down
    (band_join trial54_21100_21100p20.down
    trial54_21100_21100p21.down)))))))))))))))))))))
end MincCert.Block

namespace MincCert.Block
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
private def trial54_11110_40000Result : PLift (trial 5 4 [1,1,1,1,0] [0,0,0,0,4] = true) := ⟨by decide +kernel⟩
lemma trial54_11110_40000 : trial 5 4 [1,1,1,1,0] [0,0,0,0,4] = true := trial54_11110_40000Result.down
end MincCert.Block

namespace MincCert.Block
-- Store each checked interval separately so kernel evaluation finishes before the next interval.
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
def trial54_11110_31000p0 : PLift (band 4 [1,1,1,1,0] [0,0,0,1,3] 0 29200 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
def trial54_11110_31000p1 : PLift (band 4 [1,1,1,1,0] [0,0,0,1,3] 29200 29278 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
def trial54_11110_31000p2 : PLift (band 4 [1,1,1,1,0] [0,0,0,1,3] 29278 0 = true) := ⟨by decide +kernel⟩
lemma trial54_11110_31000 : trial 5 4 [1,1,1,1,0] [0,0,0,1,3] = true := band_done
    (band_join trial54_11110_31000p0.down
    (band_join trial54_11110_31000p1.down
    trial54_11110_31000p2.down))
end MincCert.Block

namespace MincCert.Block
-- Store each checked interval separately so kernel evaluation finishes before the next interval.
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
def trial54_11110_22000p0 : PLift (band 4 [1,1,1,1,0] [0,0,0,2,2] 0 29252 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
def trial54_11110_22000p1 : PLift (band 4 [1,1,1,1,0] [0,0,0,2,2] 29252 29270 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
def trial54_11110_22000p2 : PLift (band 4 [1,1,1,1,0] [0,0,0,2,2] 29270 42330 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
def trial54_11110_22000p3 : PLift (band 4 [1,1,1,1,0] [0,0,0,2,2] 42330 0 = true) := ⟨by decide +kernel⟩
lemma trial54_11110_22000 : trial 5 4 [1,1,1,1,0] [0,0,0,2,2] = true := band_done
    (band_join trial54_11110_22000p0.down
    (band_join trial54_11110_22000p1.down
    (band_join trial54_11110_22000p2.down
    trial54_11110_22000p3.down)))
end MincCert.Block

namespace MincCert.Block
-- Store each checked interval separately so kernel evaluation finishes before the next interval.
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
def trial54_11110_21100p0 : PLift (band 4 [1,1,1,1,0] [0,0,1,1,2] 0 27312 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
def trial54_11110_21100p1 : PLift (band 4 [1,1,1,1,0] [0,0,1,1,2] 27312 27742 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
def trial54_11110_21100p2 : PLift (band 4 [1,1,1,1,0] [0,0,1,1,2] 27742 29198 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
def trial54_11110_21100p3 : PLift (band 4 [1,1,1,1,0] [0,0,1,1,2] 29198 29272 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
def trial54_11110_21100p4 : PLift (band 4 [1,1,1,1,0] [0,0,1,1,2] 29272 29278 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
def trial54_11110_21100p5 : PLift (band 4 [1,1,1,1,0] [0,0,1,1,2] 29278 33628 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
def trial54_11110_21100p6 : PLift (band 4 [1,1,1,1,0] [0,0,1,1,2] 33628 33654 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
def trial54_11110_21100p7 : PLift (band 4 [1,1,1,1,0] [0,0,1,1,2] 33654 46696 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
def trial54_11110_21100p8 : PLift (band 4 [1,1,1,1,0] [0,0,1,1,2] 46696 0 = true) := ⟨by decide +kernel⟩
lemma trial54_11110_21100 : trial 5 4 [1,1,1,1,0] [0,0,1,1,2] = true := band_done
    (band_join trial54_11110_21100p0.down
    (band_join trial54_11110_21100p1.down
    (band_join trial54_11110_21100p2.down
    (band_join trial54_11110_21100p3.down
    (band_join trial54_11110_21100p4.down
    (band_join trial54_11110_21100p5.down
    (band_join trial54_11110_21100p6.down
    (band_join trial54_11110_21100p7.down
    trial54_11110_21100p8.down))))))))
end MincCert.Block

namespace MincCert.Block
-- Store each checked interval separately so kernel evaluation finishes before the next interval.
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
def trial54_11110_11110p0 : PLift (band 4 [1,1,1,1,0] [0,1,1,1,1] 0 28786 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
def trial54_11110_11110p1 : PLift (band 4 [1,1,1,1,0] [0,1,1,1,1] 28786 28788 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
def trial54_11110_11110p2 : PLift (band 4 [1,1,1,1,0] [0,1,1,1,1] 28788 29278 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
def trial54_11110_11110p3 : PLift (band 4 [1,1,1,1,0] [0,1,1,1,1] 29278 46280 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
def trial54_11110_11110p4 : PLift (band 4 [1,1,1,1,0] [0,1,1,1,1] 46280 48154 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
def trial54_11110_11110p5 : PLift (band 4 [1,1,1,1,0] [0,1,1,1,1] 48154 48234 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
def trial54_11110_11110p6 : PLift (band 4 [1,1,1,1,0] [0,1,1,1,1] 48234 0 = true) := ⟨by decide +kernel⟩
lemma trial54_11110_11110 : trial 5 4 [1,1,1,1,0] [0,1,1,1,1] = true := band_done
    (band_join trial54_11110_11110p0.down
    (band_join trial54_11110_11110p1.down
    (band_join trial54_11110_11110p2.down
    (band_join trial54_11110_11110p3.down
    (band_join trial54_11110_11110p4.down
    (band_join trial54_11110_11110p5.down
    trial54_11110_11110p6.down))))))
end MincCert.Block

namespace MincCert.Block
def group40 : List Pairing := [([0,0,0,0],[0,0,0,0])]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
private def group40_eqResult : PLift (rectangle 4 0 = group40) := ⟨by decide +kernel⟩
lemma group40_eq : rectangle 4 0 = group40 := group40_eqResult.down
lemma run40 : run 4 0 (rectangle 4 0) = true := by
  rw [group40_eq]
  exact (run_cons trial40_0000_0000
    rfl)
def group41 : List Pairing := [([1,0,0,0],[0,0,0,1])]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
private def group41_eqResult : PLift (rectangle 4 1 = group41) := ⟨by decide +kernel⟩
lemma group41_eq : rectangle 4 1 = group41 := group41_eqResult.down
lemma run41 : run 4 1 (rectangle 4 1) = true := by
  rw [group41_eq]
  exact (run_cons trial41_1000_1000
    rfl)
def group42 : List Pairing := [([1,1,0,0],[0,0,1,1]),
    ([1,1,0,0],[0,0,0,2]),
    ([2,0,0,0],[0,0,1,1]),
    ([2,0,0,0],[0,0,0,2])]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
private def group42_eqResult : PLift (rectangle 4 2 = group42) := ⟨by decide +kernel⟩
lemma group42_eq : rectangle 4 2 = group42 := group42_eqResult.down
lemma run42 : run 4 2 (rectangle 4 2) = true := by
  rw [group42_eq]
  exact (run_cons trial42_1100_1100
    (run_cons trial42_1100_2000
    (run_cons trial42_2000_1100
    (run_cons trial42_2000_2000
    rfl))))
def group43 : List Pairing := [([1,1,1,0],[0,1,1,1]),
    ([1,1,1,0],[0,0,1,2]),
    ([1,1,1,0],[0,0,0,3]),
    ([2,1,0,0],[0,1,1,1]),
    ([2,1,0,0],[0,0,1,2]),
    ([2,1,0,0],[0,0,0,3]),
    ([3,0,0,0],[0,1,1,1]),
    ([3,0,0,0],[0,0,1,2]),
    ([3,0,0,0],[0,0,0,3])]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
private def group43_eqResult : PLift (rectangle 4 3 = group43) := ⟨by decide +kernel⟩
lemma group43_eq : rectangle 4 3 = group43 := group43_eqResult.down
lemma run43 : run 4 3 (rectangle 4 3) = true := by
  rw [group43_eq]
  exact (run_cons trial43_1110_1110
    (run_cons trial43_1110_2100
    (run_cons trial43_1110_3000
    (run_cons trial43_2100_1110
    (run_cons trial43_2100_2100
    (run_cons trial43_2100_3000
    (run_cons trial43_3000_1110
    (run_cons trial43_3000_2100
    (run_cons trial43_3000_3000
    rfl)))))))))
def group44 : List Pairing := [([1,1,1,1],[1,1,1,1]),
    ([1,1,1,1],[0,1,1,2]),
    ([1,1,1,1],[0,0,2,2]),
    ([1,1,1,1],[0,0,1,3]),
    ([1,1,1,1],[0,0,0,4]),
    ([2,1,1,0],[1,1,1,1]),
    ([2,1,1,0],[0,1,1,2]),
    ([2,1,1,0],[0,0,2,2]),
    ([2,1,1,0],[0,0,1,3]),
    ([2,1,1,0],[0,0,0,4]),
    ([2,2,0,0],[1,1,1,1]),
    ([2,2,0,0],[0,1,1,2]),
    ([2,2,0,0],[0,0,2,2]),
    ([2,2,0,0],[0,0,1,3]),
    ([2,2,0,0],[0,0,0,4]),
    ([3,1,0,0],[1,1,1,1]),
    ([3,1,0,0],[0,1,1,2]),
    ([3,1,0,0],[0,0,2,2]),
    ([3,1,0,0],[0,0,1,3]),
    ([3,1,0,0],[0,0,0,4]),
    ([4,0,0,0],[1,1,1,1]),
    ([4,0,0,0],[0,1,1,2]),
    ([4,0,0,0],[0,0,2,2]),
    ([4,0,0,0],[0,0,1,3]),
    ([4,0,0,0],[0,0,0,4])]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
private def group44_eqResult : PLift (rectangle 4 4 = group44) := ⟨by decide +kernel⟩
lemma group44_eq : rectangle 4 4 = group44 := group44_eqResult.down
lemma run44 : run 4 4 (rectangle 4 4) = true := by
  rw [group44_eq]
  exact (run_cons trial44_1111_1111
    (run_cons trial44_1111_2110
    (run_cons trial44_1111_2200
    (run_cons trial44_1111_3100
    (run_cons trial44_1111_4000
    (run_cons trial44_2110_1111
    (run_cons trial44_2110_2110
    (run_cons trial44_2110_2200
    (run_cons trial44_2110_3100
    (run_cons trial44_2110_4000
    (run_cons trial44_2200_1111
    (run_cons trial44_2200_2110
    (run_cons trial44_2200_2200
    (run_cons trial44_2200_3100
    (run_cons trial44_2200_4000
    (run_cons trial44_3100_1111
    (run_cons trial44_3100_2110
    (run_cons trial44_3100_2200
    (run_cons trial44_3100_3100
    (run_cons trial44_3100_4000
    (run_cons trial44_4000_1111
    (run_cons trial44_4000_2110
    (run_cons trial44_4000_2200
    (run_cons trial44_4000_3100
    (run_cons trial44_4000_4000
    rfl)))))))))))))))))))))))))
def group50 : List Pairing := [([0,0,0,0,0],[0,0,0,0,0])]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
private def group50_eqResult : PLift (rectangle 5 0 = group50) := ⟨by decide +kernel⟩
lemma group50_eq : rectangle 5 0 = group50 := group50_eqResult.down
lemma run50 : run 5 0 (rectangle 5 0) = true := by
  rw [group50_eq]
  exact (run_cons trial50_00000_00000
    rfl)
def group51 : List Pairing := [([1,0,0,0,0],[0,0,0,0,1])]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
private def group51_eqResult : PLift (rectangle 5 1 = group51) := ⟨by decide +kernel⟩
lemma group51_eq : rectangle 5 1 = group51 := group51_eqResult.down
lemma run51 : run 5 1 (rectangle 5 1) = true := by
  rw [group51_eq]
  exact (run_cons trial51_10000_10000
    rfl)
def group52 : List Pairing := [([1,1,0,0,0],[0,0,0,1,1]),
    ([1,1,0,0,0],[0,0,0,0,2]),
    ([2,0,0,0,0],[0,0,0,0,2])]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
private def group52_eqResult : PLift (rectangle 5 2 = group52) := ⟨by decide +kernel⟩
lemma group52_eq : rectangle 5 2 = group52 := group52_eqResult.down
lemma run52 : run 5 2 (rectangle 5 2) = true := by
  rw [group52_eq]
  exact (run_cons trial52_11000_11000
    (run_cons trial52_11000_20000
    (run_cons trial52_20000_20000
    rfl)))
def group53 : List Pairing := [([1,1,1,0,0],[0,0,1,1,1]),
    ([1,1,1,0,0],[0,0,0,1,2]),
    ([1,1,1,0,0],[0,0,0,0,3]),
    ([2,1,0,0,0],[0,0,0,1,2]),
    ([2,1,0,0,0],[0,0,0,0,3]),
    ([3,0,0,0,0],[0,0,0,0,3])]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
private def group53_eqResult : PLift (rectangle 5 3 = group53) := ⟨by decide +kernel⟩
lemma group53_eq : rectangle 5 3 = group53 := group53_eqResult.down
lemma run53 : run 5 3 (rectangle 5 3) = true := by
  rw [group53_eq]
  exact (run_cons trial53_11100_11100
    (run_cons trial53_11100_21000
    (run_cons trial53_11100_30000
    (run_cons trial53_21000_21000
    (run_cons trial53_21000_30000
    (run_cons trial53_30000_30000
    rfl))))))
def group54 : List Pairing := [([1,1,1,1,0],[0,1,1,1,1]),
    ([1,1,1,1,0],[0,0,1,1,2]),
    ([1,1,1,1,0],[0,0,0,2,2]),
    ([1,1,1,1,0],[0,0,0,1,3]),
    ([1,1,1,1,0],[0,0,0,0,4]),
    ([2,1,1,0,0],[0,0,1,1,2]),
    ([2,1,1,0,0],[0,0,0,2,2]),
    ([2,1,1,0,0],[0,0,0,1,3]),
    ([2,1,1,0,0],[0,0,0,0,4]),
    ([2,2,0,0,0],[0,0,0,2,2]),
    ([2,2,0,0,0],[0,0,0,1,3]),
    ([2,2,0,0,0],[0,0,0,0,4]),
    ([3,1,0,0,0],[0,0,0,1,3]),
    ([3,1,0,0,0],[0,0,0,0,4]),
    ([4,0,0,0,0],[0,0,0,0,4])]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
private def group54_eqResult : PLift (rectangle 5 4 = group54) := ⟨by decide +kernel⟩
lemma group54_eq : rectangle 5 4 = group54 := group54_eqResult.down
lemma run54 : run 5 4 (rectangle 5 4) = true := by
  rw [group54_eq]
  exact (run_cons trial54_11110_11110
    (run_cons trial54_11110_21100
    (run_cons trial54_11110_22000
    (run_cons trial54_11110_31000
    (run_cons trial54_11110_40000
    (run_cons trial54_21100_21100
    (run_cons trial54_21100_22000
    (run_cons trial54_21100_31000
    (run_cons trial54_21100_40000
    (run_cons trial54_22000_22000
    (run_cons trial54_22000_31000
    (run_cons trial54_22000_40000
    (run_cons trial54_31000_31000
    (run_cons trial54_31000_40000
    (run_cons trial54_40000_40000
    rfl)))))))))))))))
theorem complete : Complete := by
  rintro n (rfl|rfl) k hk
  · interval_cases k
    · exact run40
    · exact run41
    · exact run42
    · exact run43
    · exact run44
  · interval_cases k
    · exact run50
    · exact run51
    · exact run52
    · exact run53
    · exact run54
end MincCert.Block

-- Reassembly of the two blocks gives the lower bound 2736.

open Finset
namespace MincCert.Block

variable {n : ℕ} {I J : Sub n} {A : Mat n}

lemma cross_right (hr : ∀ i, ∑ j, A i j = 5) (I J : Sub n) :
    (∑ i ∈ I, slice A J i) + (∑ i ∈ I, outR A J i) = I.card * 5 := by
  rw [← sum_add_distrib]
  simp only [slice,outR,sum_add_sum_compl,hr,sum_const,smul_eq_mul]

lemma cross_left (hc : ∀ j, ∑ i, A i j = 5) (I J : Sub n) :
    (∑ i ∈ I, slice A J i) + (∑ j ∈ J, outC A I j) = J.card * 5 := by
  unfold slice outC
  rw [sum_comm (s := I) (t := J) (f := fun i j => A i j),← sum_add_distrib]
  simp only [sum_add_sum_compl,hc,sum_const,smul_eq_mul]

lemma sum_twos (A : Mat n) (I J : Sub n) :
    twos A I J + twos A I Jᶜ + (twos A Iᶜ J + twos A Iᶜ Jᶜ) = volume mark2 A := by
  unfold twos
  rw [← sum_add_distrib,← sum_add_distrib]
  simp only [sum_add_sum_compl]
  rfl

lemma internal (hb : ∀ i j, A i j ≤ 2) (I J : Sub n) :
    (∑ i ∈ I, slice A J i) ≤ I.card * J.card + twos A I J := by
  have h (i : Fin n) : slice A J i ≤ J.card + ∑ j ∈ J, costCell A i j := by
    have he : slice A J i ≤ ∑ j ∈ J, (1 + costCell A i j) := by
      refine sum_le_sum fun j _ => ?_
      have hh := hb i j
      unfold costCell mark2
      split <;> omega
    simpa only [sum_add_distrib,sum_const,smul_eq_mul,mul_one] using he
  have he := sum_le_sum (s := I) (fun i _ => h i)
  simpa only [sum_add_distrib,sum_const,smul_eq_mul,twos] using he

lemma zero_mark {m : ℕ} (h : m.choose 2 = 0) {x : ℕ} (hx : x ≤ m) : mark2 x = 0 := by
  unfold mark2
  rw [if_neg]
  intro hh
  exact (Nat.choose_pos (hh.trans hx)).ne' h

lemma nonempty_case (I J : Sub n) (h : 0 < volume mark2 A) :
    0 < twos A I J + twos A Iᶜ Jᶜ ∨ 0 < rowPenalty A I J + colPenalty A I J := by
  by_contra! hz
  have hr : rowPenalty A I J = 0 := by omega
  have hc : colPenalty A I J = 0 := by omega
  have hu : twos A I Jᶜ = 0 := by
    refine sum_eq_zero fun i hi => sum_eq_zero fun j hj => ?_
    have hx : (outR A J i).choose 2 ≤ rowPenalty A I J :=
      single_le_sum (f := fun k => (outR A J k).choose 2) (fun _ _ => Nat.zero_le _) hi
    exact zero_mark (Nat.eq_zero_of_le_zero (hx.trans hr.le))
      (single_le_sum (f := A i) (fun _ _ => Nat.zero_le _) hj)
  have hl : twos A Iᶜ J = 0 := by
    refine sum_eq_zero fun i hi => sum_eq_zero fun j hj => ?_
    have hx : (outC A I j).choose 2 ≤ colPenalty A I J :=
      single_le_sum (f := fun k => (outC A I k).choose 2) (fun _ _ => Nat.zero_le _) hj
    exact zero_mark (Nat.eq_zero_of_le_zero (hx.trans hc.le))
      (single_le_sum (f := fun k => A k j) (fun _ _ => Nat.zero_le _) hi)
  have := sum_twos A I J
  omega

set_option maxHeartbeats 600000 in
lemma ordered_cut (comp : Complete) (A : Mat 9)
    (hr : ∀ i, ∑ j, A i j = 5) (hc : ∀ j, ∑ i, A i j = 5) (hb : ∀ i j, A i j ≤ 2)
    (hn : 0 < volume mark2 A) (hv : volume mark2 A ≤ 4)
    (I J : Sub 9) (hi : I.card = 4) (hj : J.card = 4) (hm : 16 ≤ ∑ i ∈ I, slice A J i)
    (ho : Oriented A Iᶜ Jᶜ) : 2736 ≤ A.permanent := by
  have hi' : Iᶜ.card = 5 := by rw [card_compl,Fintype.card_fin,hi]
  have hj' : Jᶜ.card = 5 := by rw [card_compl,Fintype.card_fin,hj]
  let k := ∑ i ∈ I, outR A J i
  have hu : (∑ i ∈ I, outR A J i) = k := rfl
  have h0 := cross_right hr I J
  have h1 := cross_left hc I J
  have h2 := sum_twos A I J
  have h3 := internal hb I J
  rw [hi] at h0
  rw [hj] at h1
  rw [hi,hj] at h3
  have hl : (∑ j ∈ J, outC A I j) = k := by omega
  have hk : k ≤ 4 := by omega
  have ht : twos A I J + twos A Iᶜ Jᶜ ≤ 4 := by omega
  have hk' : twos A Iᶜ Jᶜ ≤ k := by omega
  have hL : (∑ i ∈ Iᶜ, ∑ j ∈ J, A i j) = k := by rw [sum_comm (f := fun i j => A i j)]; exact hl
  have hU : (∑ i ∈ I, ∑ j ∈ Jᶜ, A i j) = k := hu
  have hR : (∑ i ∈ Iᶜ, outR A Jᶜ i) = k := by simp only [outR,compl_compl];exact hL
  have hC : (∑ j ∈ Jᶜ, outC A Iᶜ j) = k := by
    simp only [outC,compl_compl]
    rw [sum_comm]
    exact hu
  obtain ⟨V,W,hN,hvN⟩ := certified comp hb hr hc (hi.trans hj.symm) (.inl hi) hk hu hl
    (.inl hi) (by rw [hi];simp;omega)
  obtain ⟨V',W',hM,hvM⟩ := certified comp hb hr hc (hi'.trans hj'.symm) (.inr hi') hk hR hC
    (.inr ho) (by rw [hi'];exact hk')
  rw [hi] at hvN
  rw [hi'] at hvM
  obtain ⟨z,hz,he⟩ := fromN hN hb (hi.trans hj.symm) hvN hk' ht (nonempty_case I J hn)
  exact combine he (fromM hM hb (hi'.trans hj'.symm) hvM z hz) hU hL

set_option maxHeartbeats 600000 in
lemma small_of (comp : Complete) : SmallCase := by
  intro A hr hc hb hn hv I J hi hj hm
  by_cases ho : Oriented A Iᶜ Jᶜ
  · exact ordered_cut comp A hr hc hb hn hv I J hi hj hm ho
  · have ht : volume mark2 A.transpose = volume mark2 A := by
      unfold volume mass
      exact sum_comm
    have hq : 16 ≤ ∑ j ∈ J, slice A.transpose I j := by
      unfold slice at *
      rw [sum_comm (f := fun i j => A.transpose i j)]
      exact hm
    have ho' : Oriented A.transpose Jᶜ Iᶜ := le_of_not_ge ho
    rw [← Matrix.permanent_transpose]
    exact ordered_cut comp A.transpose hc hr (fun i j => hb j i) (by rw [ht];exact hn) (by rw [ht];exact hv) J I hj hi hq ho'

end MincCert.Block

theorem OMA.solution : OMA.R_minc_integer_regular_minimum_permanent_R1_H2_R2.H2 :=
  MincCert.reduce (MincCert.Block.small_of MincCert.Block.complete)
