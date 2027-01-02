-- corrects: mo-252465
import Mathlib

/-!
Complexity of dth root mod n, https://mathoverflow.net/questions/252465
Credit: @pankajarm
For a prime p and d : ℕ, in the unit group (ZMod p)ˣ, with G = gcd(p − 1, d): (1) h is a d-th power iff
h ^ ((p − 1)/G) = 1; (2) a d-th power h has exactly G d-th roots (Max Alekseyev's comment, e = 1 case);
(3) every unit is a d-th power iff G = 1, so the asker's ad + bφ = 1 trick cannot cover other d.
This is a partial answer: the complexity question (and prime powers, composite n) is not covered.
-/

namespace OMA.S_mo_252465_c2

theorem main : ∀ (p : ℕ), p.Prime → ∀ (d : ℕ),
    (∀ h : (ZMod p)ˣ, (∃ g : (ZMod p)ˣ, g ^ d = h) ↔ h ^ ((p - 1) / Nat.gcd (p - 1) d) = 1) ∧
    (∀ h : (ZMod p)ˣ, (∃ g : (ZMod p)ˣ, g ^ d = h) →
      Nat.card {x : (ZMod p)ˣ // x ^ d = h} = Nat.gcd (p - 1) d) ∧
    ((∀ h : (ZMod p)ˣ, ∃ g : (ZMod p)ˣ, g ^ d = h) ↔ Nat.gcd (p - 1) d = 1) := by sorry

end OMA.S_mo_252465_c2
