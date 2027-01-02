import OMAReductions.R_oeis_a081169_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

-- Step oeis-a081169.R2.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1
-- Adapted from the merged proof of oeis-a081169.R2.H2.R1.H1.R1.H2.R1.H2.R1.H1: the descent
-- verification is extended to n < 168001 and the drop cutoff is raised from 212 to 216.
-- Credit: @charlesbreeze
-- Credit: @bear20252026 (statement and cycle list)
-- Source: https://oeis.org/A081169
-- Credit: @walterreade (parent reduction)
-- Source: https://lefttosolve.com/r/174910
-- Credit: GPT-6 (descent argument and interval verification)

open OMA.S_oeis_a081169
namespace OrbitCheck81169

-- A successful check witnesses a strict drop. The cutoff of 216
-- applies only to the first drop, and only in the finite range below.
private def drops (bound : ℕ) : ℕ → ℕ → Bool
  | 0, x => Nat.ble (x+1) bound
  | t+1, x => Nat.ble (x+1) bound || drops bound t (tmap x)

private theorem drops_ok (n t x : ℕ) (h : drops n t x = true) :
    ∃ k : ℕ, (tmap^[k]) x < n := by
  induction t generalizing x with
  | zero => exact ⟨0, Nat.le_of_ble_eq_true h⟩
  | succ t ih =>
    rw [drops, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨0, Nat.le_of_ble_eq_true h⟩
    obtain ⟨k, hk⟩ := ih (tmap x) h
    exact ⟨k+1, by rw [Function.iterate_succ_apply]; exact hk⟩

private def Span (a b : ℕ) : Prop :=
  ∀ n : ℕ, a ≤ n → n < b → ∃ k : ℕ, (tmap^[k]) n < n

private def check : ℕ → ℕ → Bool
  | 0, _ => true
  | k+1, a => drops a 216 a && check k (a+1)

private theorem checked (a b : ℕ)
    (h : check (b-a) a = true) : Span a b := by
  intro n lo hi
  suffices ∀ t a, a ≤ n → n < a+t → check t a = true → drops n 216 n = true by
    exact drops_ok n 216 n (this (b-a) a lo (by omega) h)
  intro t
  induction t with
  | zero => intro a ha hn; omega
  | succ t ih =>
    intro i hl hn ht
    rw [check, Bool.and_eq_true] at ht
    rcases hl.eq_or_lt with rfl | hlt
    · exact ht.1
    exact ih _ hlt (by omega) ht.2

private theorem combine {a b c : ℕ} (h : Span a b) (g : Span b c) : Span a c := by
  intro n hn hn'
  rcases lt_or_ge n b with hnb | hnb
  · exact h n hn hnb
  · exact g n hnb hn'

private def BoundedOrbit (x : ℕ) := ∃ B : ℕ, ∀ k : ℕ, (tmap^[k]) x ≤ B

private theorem back (t x : ℕ) (h : BoundedOrbit ((tmap^[t]) x)) : BoundedOrbit x := by
  induction t generalizing x with
  | zero => exact h
  | succ t ih =>
    rw [Function.iterate_succ_apply] at h
    obtain ⟨B, hb⟩ := ih _ h
    refine ⟨max x B, ?_⟩
    rintro (_|k)
    · exact le_max_left _ _
    rw [Function.iterate_succ_apply]
    exact (hb k).trans (le_max_right _ _)

-- Include the fixed point 0 so that descent needs no extra positivity argument.
private theorem base (n : ℕ) (hn : n < 18) : BoundedOrbit n := by
  let closed := 0 :: loopEntries
  have small : (List.range 18).all (fun i => decide ((tmap^[8]) i ∈ closed)) = true := by
    decide +kernel
  have stable : closed.all (fun i => decide (i ≤ 272 ∧ tmap i ∈ closed)) = true := by
    decide +kernel
  have step (i : ℕ) (hi : i ∈ closed) : i ≤ 272 ∧ tmap i ∈ closed :=
    of_decide_eq_true (List.all_eq_true.mp stable i hi)
  apply back 8
  have all (k : ℕ) : (tmap^[k]) ((tmap^[8]) n) ∈ closed := by
    induction k with
    | zero => exact of_decide_eq_true (List.all_eq_true.mp small n (List.mem_range.mpr hn))
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact (step _ ih).2
  exact ⟨272, fun k => (step _ (all k)).1⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem descent : Span 18 168001 := by
  have h18 : Span 18 1018 := checked 18 1018 (by decide +kernel)
  have h1018 : Span 1018 2018 := checked 1018 2018 (by decide +kernel)
  have h2018 : Span 2018 3018 := checked 2018 3018 (by decide +kernel)
  have h3018 : Span 3018 4018 := checked 3018 4018 (by decide +kernel)
  have h4018 : Span 4018 5018 := checked 4018 5018 (by decide +kernel)
  have h5018 : Span 5018 6018 := checked 5018 6018 (by decide +kernel)
  have h6018 : Span 6018 7018 := checked 6018 7018 (by decide +kernel)
  have h7018 : Span 7018 8018 := checked 7018 8018 (by decide +kernel)
  have h8018 : Span 8018 9018 := checked 8018 9018 (by decide +kernel)
  have h9018 : Span 9018 10018 := checked 9018 10018 (by decide +kernel)
  have h10018 : Span 10018 11018 := checked 10018 11018 (by decide +kernel)
  have h11018 : Span 11018 12018 := checked 11018 12018 (by decide +kernel)
  have h12018 : Span 12018 13018 := checked 12018 13018 (by decide +kernel)
  have h13018 : Span 13018 14018 := checked 13018 14018 (by decide +kernel)
  have h14018 : Span 14018 15018 := checked 14018 15018 (by decide +kernel)
  have h15018 : Span 15018 16018 := checked 15018 16018 (by decide +kernel)
  have h16018 : Span 16018 17018 := checked 16018 17018 (by decide +kernel)
  have h17018 : Span 17018 18018 := checked 17018 18018 (by decide +kernel)
  have h18018 : Span 18018 19018 := checked 18018 19018 (by decide +kernel)
  have h19018 : Span 19018 20018 := checked 19018 20018 (by decide +kernel)
  have h20018 : Span 20018 21018 := checked 20018 21018 (by decide +kernel)
  have h21018 : Span 21018 22018 := checked 21018 22018 (by decide +kernel)
  have h22018 : Span 22018 23018 := checked 22018 23018 (by decide +kernel)
  have h23018 : Span 23018 24018 := checked 23018 24018 (by decide +kernel)
  have h24018 : Span 24018 25018 := checked 24018 25018 (by decide +kernel)
  have h25018 : Span 25018 26018 := checked 25018 26018 (by decide +kernel)
  have h26018 : Span 26018 27018 := checked 26018 27018 (by decide +kernel)
  have h27018 : Span 27018 28018 := checked 27018 28018 (by decide +kernel)
  have h28018 : Span 28018 29018 := checked 28018 29018 (by decide +kernel)
  have h29018 : Span 29018 30018 := checked 29018 30018 (by decide +kernel)
  have h30018 : Span 30018 31018 := checked 30018 31018 (by decide +kernel)
  have h31018 : Span 31018 32018 := checked 31018 32018 (by decide +kernel)
  have h32018 : Span 32018 33018 := checked 32018 33018 (by decide +kernel)
  have h33018 : Span 33018 34018 := checked 33018 34018 (by decide +kernel)
  have h34018 : Span 34018 35018 := checked 34018 35018 (by decide +kernel)
  have h35018 : Span 35018 36018 := checked 35018 36018 (by decide +kernel)
  have h36018 : Span 36018 37018 := checked 36018 37018 (by decide +kernel)
  have h37018 : Span 37018 38018 := checked 37018 38018 (by decide +kernel)
  have h38018 : Span 38018 39018 := checked 38018 39018 (by decide +kernel)
  have h39018 : Span 39018 40018 := checked 39018 40018 (by decide +kernel)
  have h40018 : Span 40018 41018 := checked 40018 41018 (by decide +kernel)
  have h41018 : Span 41018 42018 := checked 41018 42018 (by decide +kernel)
  have h42018 : Span 42018 43018 := checked 42018 43018 (by decide +kernel)
  have h43018 : Span 43018 44018 := checked 43018 44018 (by decide +kernel)
  have h44018 : Span 44018 45018 := checked 44018 45018 (by decide +kernel)
  have h45018 : Span 45018 46018 := checked 45018 46018 (by decide +kernel)
  have h46018 : Span 46018 47018 := checked 46018 47018 (by decide +kernel)
  have h47018 : Span 47018 48018 := checked 47018 48018 (by decide +kernel)
  have h48018 : Span 48018 49018 := checked 48018 49018 (by decide +kernel)
  have h49018 : Span 49018 50018 := checked 49018 50018 (by decide +kernel)
  have h50018 : Span 50018 51018 := checked 50018 51018 (by decide +kernel)
  have h51018 : Span 51018 52018 := checked 51018 52018 (by decide +kernel)
  have h52018 : Span 52018 53018 := checked 52018 53018 (by decide +kernel)
  have h53018 : Span 53018 54018 := checked 53018 54018 (by decide +kernel)
  have h54018 : Span 54018 55018 := checked 54018 55018 (by decide +kernel)
  have h55018 : Span 55018 56018 := checked 55018 56018 (by decide +kernel)
  have h56018 : Span 56018 57018 := checked 56018 57018 (by decide +kernel)
  have h57018 : Span 57018 58018 := checked 57018 58018 (by decide +kernel)
  have h58018 : Span 58018 59018 := checked 58018 59018 (by decide +kernel)
  have h59018 : Span 59018 60018 := checked 59018 60018 (by decide +kernel)
  have h60018 : Span 60018 61018 := checked 60018 61018 (by decide +kernel)
  have h61018 : Span 61018 62018 := checked 61018 62018 (by decide +kernel)
  have h62018 : Span 62018 63018 := checked 62018 63018 (by decide +kernel)
  have h63018 : Span 63018 64018 := checked 63018 64018 (by decide +kernel)
  have h64018 : Span 64018 65018 := checked 64018 65018 (by decide +kernel)
  have h65018 : Span 65018 66018 := checked 65018 66018 (by decide +kernel)
  have h66018 : Span 66018 67018 := checked 66018 67018 (by decide +kernel)
  have h67018 : Span 67018 68018 := checked 67018 68018 (by decide +kernel)
  have h68018 : Span 68018 69018 := checked 68018 69018 (by decide +kernel)
  have h69018 : Span 69018 70018 := checked 69018 70018 (by decide +kernel)
  have h70018 : Span 70018 71018 := checked 70018 71018 (by decide +kernel)
  have h71018 : Span 71018 72018 := checked 71018 72018 (by decide +kernel)
  have h72018 : Span 72018 73018 := checked 72018 73018 (by decide +kernel)
  have h73018 : Span 73018 74018 := checked 73018 74018 (by decide +kernel)
  have h74018 : Span 74018 75018 := checked 74018 75018 (by decide +kernel)
  have h75018 : Span 75018 76018 := checked 75018 76018 (by decide +kernel)
  have h76018 : Span 76018 77018 := checked 76018 77018 (by decide +kernel)
  have h77018 : Span 77018 78018 := checked 77018 78018 (by decide +kernel)
  have h78018 : Span 78018 79018 := checked 78018 79018 (by decide +kernel)
  have h79018 : Span 79018 80018 := checked 79018 80018 (by decide +kernel)
  have h80018 : Span 80018 81018 := checked 80018 81018 (by decide +kernel)
  have h81018 : Span 81018 82018 := checked 81018 82018 (by decide +kernel)
  have h82018 : Span 82018 83018 := checked 82018 83018 (by decide +kernel)
  have h83018 : Span 83018 84018 := checked 83018 84018 (by decide +kernel)
  have h84018 : Span 84018 85018 := checked 84018 85018 (by decide +kernel)
  have h85018 : Span 85018 86018 := checked 85018 86018 (by decide +kernel)
  have h86018 : Span 86018 87018 := checked 86018 87018 (by decide +kernel)
  have h87018 : Span 87018 88018 := checked 87018 88018 (by decide +kernel)
  have h88018 : Span 88018 89018 := checked 88018 89018 (by decide +kernel)
  have h89018 : Span 89018 90018 := checked 89018 90018 (by decide +kernel)
  have h90018 : Span 90018 91018 := checked 90018 91018 (by decide +kernel)
  have h91018 : Span 91018 92018 := checked 91018 92018 (by decide +kernel)
  have h92018 : Span 92018 93018 := checked 92018 93018 (by decide +kernel)
  have h93018 : Span 93018 94018 := checked 93018 94018 (by decide +kernel)
  have h94018 : Span 94018 95018 := checked 94018 95018 (by decide +kernel)
  have h95018 : Span 95018 96018 := checked 95018 96018 (by decide +kernel)
  have h96018 : Span 96018 97018 := checked 96018 97018 (by decide +kernel)
  have h97018 : Span 97018 98018 := checked 97018 98018 (by decide +kernel)
  have h98018 : Span 98018 99018 := checked 98018 99018 (by decide +kernel)
  have h99018 : Span 99018 100018 := checked 99018 100018 (by decide +kernel)
  have h100018 : Span 100018 101018 := checked 100018 101018 (by decide +kernel)
  have h101018 : Span 101018 102018 := checked 101018 102018 (by decide +kernel)
  have h102018 : Span 102018 103018 := checked 102018 103018 (by decide +kernel)
  have h103018 : Span 103018 104018 := checked 103018 104018 (by decide +kernel)
  have h104018 : Span 104018 105018 := checked 104018 105018 (by decide +kernel)
  have h105018 : Span 105018 106018 := checked 105018 106018 (by decide +kernel)
  have h106018 : Span 106018 107018 := checked 106018 107018 (by decide +kernel)
  have h107018 : Span 107018 108018 := checked 107018 108018 (by decide +kernel)
  have h108018 : Span 108018 109018 := checked 108018 109018 (by decide +kernel)
  have h109018 : Span 109018 110018 := checked 109018 110018 (by decide +kernel)
  have h110018 : Span 110018 111018 := checked 110018 111018 (by decide +kernel)
  have h111018 : Span 111018 112018 := checked 111018 112018 (by decide +kernel)
  have h112018 : Span 112018 113018 := checked 112018 113018 (by decide +kernel)
  have h113018 : Span 113018 114018 := checked 113018 114018 (by decide +kernel)
  have h114018 : Span 114018 115018 := checked 114018 115018 (by decide +kernel)
  have h115018 : Span 115018 116018 := checked 115018 116018 (by decide +kernel)
  have h116018 : Span 116018 117018 := checked 116018 117018 (by decide +kernel)
  have h117018 : Span 117018 118018 := checked 117018 118018 (by decide +kernel)
  have h118018 : Span 118018 119018 := checked 118018 119018 (by decide +kernel)
  have h119018 : Span 119018 120018 := checked 119018 120018 (by decide +kernel)
  have h120018 : Span 120018 121018 := checked 120018 121018 (by decide +kernel)
  have h121018 : Span 121018 122018 := checked 121018 122018 (by decide +kernel)
  have h122018 : Span 122018 123018 := checked 122018 123018 (by decide +kernel)
  have h123018 : Span 123018 124018 := checked 123018 124018 (by decide +kernel)
  have h124018 : Span 124018 125018 := checked 124018 125018 (by decide +kernel)
  have h125018 : Span 125018 126018 := checked 125018 126018 (by decide +kernel)
  have h126018 : Span 126018 127018 := checked 126018 127018 (by decide +kernel)
  have h127018 : Span 127018 128018 := checked 127018 128018 (by decide +kernel)
  have h128018 : Span 128018 129018 := checked 128018 129018 (by decide +kernel)
  have h129018 : Span 129018 130018 := checked 129018 130018 (by decide +kernel)
  have h130018 : Span 130018 131018 := checked 130018 131018 (by decide +kernel)
  have h131018 : Span 131018 132018 := checked 131018 132018 (by decide +kernel)
  have h132018 : Span 132018 133018 := checked 132018 133018 (by decide +kernel)
  have h133018 : Span 133018 134018 := checked 133018 134018 (by decide +kernel)
  have h134018 : Span 134018 135018 := checked 134018 135018 (by decide +kernel)
  have h135018 : Span 135018 136018 := checked 135018 136018 (by decide +kernel)
  have h136018 : Span 136018 137018 := checked 136018 137018 (by decide +kernel)
  have h137018 : Span 137018 138018 := checked 137018 138018 (by decide +kernel)
  have h138018 : Span 138018 139018 := checked 138018 139018 (by decide +kernel)
  have h139018 : Span 139018 140018 := checked 139018 140018 (by decide +kernel)
  have h140018 : Span 140018 141018 := checked 140018 141018 (by decide +kernel)
  have h141018 : Span 141018 142018 := checked 141018 142018 (by decide +kernel)
  have h142018 : Span 142018 143018 := checked 142018 143018 (by decide +kernel)
  have h143018 : Span 143018 144018 := checked 143018 144018 (by decide +kernel)
  have h144018 : Span 144018 145018 := checked 144018 145018 (by decide +kernel)
  have h145018 : Span 145018 146018 := checked 145018 146018 (by decide +kernel)
  have h146018 : Span 146018 147018 := checked 146018 147018 (by decide +kernel)
  have h147018 : Span 147018 148018 := checked 147018 148018 (by decide +kernel)
  have h148018 : Span 148018 149018 := checked 148018 149018 (by decide +kernel)
  have h149018 : Span 149018 150018 := checked 149018 150018 (by decide +kernel)
  have h150018 : Span 150018 151018 := checked 150018 151018 (by decide +kernel)
  have h151018 : Span 151018 152018 := checked 151018 152018 (by decide +kernel)
  have h152018 : Span 152018 153018 := checked 152018 153018 (by decide +kernel)
  have h153018 : Span 153018 154018 := checked 153018 154018 (by decide +kernel)
  have h154018 : Span 154018 155018 := checked 154018 155018 (by decide +kernel)
  have h155018 : Span 155018 156018 := checked 155018 156018 (by decide +kernel)
  have h156018 : Span 156018 157018 := checked 156018 157018 (by decide +kernel)
  have h157018 : Span 157018 158018 := checked 157018 158018 (by decide +kernel)
  have h158018 : Span 158018 159018 := checked 158018 159018 (by decide +kernel)
  have h159018 : Span 159018 160018 := checked 159018 160018 (by decide +kernel)
  have h160018 : Span 160018 161018 := checked 160018 161018 (by decide +kernel)
  have h161018 : Span 161018 162018 := checked 161018 162018 (by decide +kernel)
  have h162018 : Span 162018 163018 := checked 162018 163018 (by decide +kernel)
  have h163018 : Span 163018 164018 := checked 163018 164018 (by decide +kernel)
  have h164018 : Span 164018 165018 := checked 164018 165018 (by decide +kernel)
  have h165018 : Span 165018 166018 := checked 165018 166018 (by decide +kernel)
  have h166018 : Span 166018 167018 := checked 166018 167018 (by decide +kernel)
  have h167018 : Span 167018 168001 := checked 167018 168001 (by decide +kernel)
  exact (combine (combine (combine (combine (combine (combine (combine h18 h1018) (combine h2018 (combine h3018 h4018))) (combine (combine h5018 h6018) (combine h7018 (combine h8018 h9018)))) (combine (combine (combine h10018 h11018) (combine h12018 (combine h13018 h14018))) (combine (combine h15018 (combine h16018 h17018)) (combine h18018 (combine h19018 h20018))))) (combine (combine (combine (combine h21018 h22018) (combine h23018 (combine h24018 h25018))) (combine (combine h26018 h27018) (combine h28018 (combine h29018 h30018)))) (combine (combine (combine h31018 h32018) (combine h33018 (combine h34018 h35018))) (combine (combine h36018 (combine h37018 h38018)) (combine h39018 (combine h40018 h41018)))))) (combine (combine (combine (combine (combine h42018 h43018) (combine h44018 (combine h45018 h46018))) (combine (combine h47018 h48018) (combine h49018 (combine h50018 h51018)))) (combine (combine (combine h52018 h53018) (combine h54018 (combine h55018 h56018))) (combine (combine h57018 (combine h58018 h59018)) (combine h60018 (combine h61018 h62018))))) (combine (combine (combine (combine h63018 h64018) (combine h65018 (combine h66018 h67018))) (combine (combine h68018 h69018) (combine h70018 (combine h71018 h72018)))) (combine (combine (combine h73018 h74018) (combine h75018 (combine h76018 h77018))) (combine (combine h78018 (combine h79018 h80018)) (combine h81018 (combine h82018 h83018))))))) (combine (combine (combine (combine (combine (combine h84018 h85018) (combine h86018 (combine h87018 h88018))) (combine (combine h89018 h90018) (combine h91018 (combine h92018 h93018)))) (combine (combine (combine h94018 h95018) (combine h96018 (combine h97018 h98018))) (combine (combine h99018 (combine h100018 h101018)) (combine h102018 (combine h103018 h104018))))) (combine (combine (combine (combine h105018 h106018) (combine h107018 (combine h108018 h109018))) (combine (combine h110018 h111018) (combine h112018 (combine h113018 h114018)))) (combine (combine (combine h115018 h116018) (combine h117018 (combine h118018 h119018))) (combine (combine h120018 (combine h121018 h122018)) (combine h123018 (combine h124018 h125018)))))) (combine (combine (combine (combine (combine h126018 h127018) (combine h128018 (combine h129018 h130018))) (combine (combine h131018 h132018) (combine h133018 (combine h134018 h135018)))) (combine (combine (combine h136018 h137018) (combine h138018 (combine h139018 h140018))) (combine (combine h141018 (combine h142018 h143018)) (combine h144018 (combine h145018 h146018))))) (combine (combine (combine (combine h147018 h148018) (combine h149018 (combine h150018 h151018))) (combine (combine h152018 h153018) (combine h154018 (combine h155018 h156018)))) (combine (combine (combine h157018 h158018) (combine h159018 (combine h160018 h161018))) (combine (combine h162018 (combine h163018 h164018)) (combine h165018 (combine h166018 h167018))))))))

private theorem proof (n : ℕ) (hn : n < 168001) : BoundedOrbit n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases lt_or_ge n 18 with h | h
    · exact base n h
    obtain ⟨k, hk⟩ := descent n h hn
    exact back k n (ih _ hk (hk.trans hn))

end OrbitCheck81169

theorem OMA.solution : OMA.R_oeis_a081169_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n _ hn _
  exact OrbitCheck81169.proof n (by omega)
