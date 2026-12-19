import Mathlib

set_option autoImplicit false
set_option warningAsError true

namespace MathLab.A001157.MixedLiftBounds

/-!
Draft formalization of arithmetic implications in the mixed three-split
research. The valuation identities and geometric bounds are explicit
hypotheses, not theorems established by this file. No claim of a complete
formalization of the mixed-block exclusion or of Sun's conjecture.
-/

/-- A positive integer below a prime-power root cannot contain a power
of the same base with exponent at least that of the root.
Primality is not needed for this arithmetic implication. -/
theorem exponent_lt_of_dvd_of_lt_pow
    {s d a N : ℕ}
    (hs : 1 < s) (hN : 0 < N)
    (hdvd : s ^ a ∣ N) (hsize : N < s ^ d) :
    a < d := by
  have hle : s ^ a ≤ N := Nat.le_of_dvd hN hdvd
  by_contra! had
  have hs1 : 1 ≤ s := by omega
  have hpow : s ^ d ≤ s ^ a :=
    pow_le_pow_right₀ hs1 had
  omega

/-- Minority valuation budget implies the first exceptional lift,
conditional on the short-endpoint inequality and exact budget. -/
theorem minority_lift_lower_bound
    {s d F h a cost : ℕ}
    (hs : 1 < s) (hd : 0 < d) (hF : 0 < F)
    (hsize : F < s ^ d)
    (hdiv : s ^ a ∣ F)
    (hbudget : h + a = 2 * d + cost) :
    d + 1 + cost ≤ h ∧ 2 ≤ h := by
  have ha : a < d :=
    exponent_lt_of_dvd_of_lt_pow hs hF hdiv hsize
  constructor <;> omega

/-- Larger majority valuation budget implies the second exceptional
lift. The primary-part splitting is explicitly assumed here. -/
theorem larger_majority_lift_lower_bound
    {z c E Y h a b cost : ℕ}
    (hz : 1 < z) (_hc : 0 < c) (hE : 0 < E)
    (hY : 1 < Y) (hEsize : E < z ^ c)
    (hYsize : Y + 1 < z ^ c)
    (hEa : z ^ a ∣ E)
    (hYb : z ^ b ∣ Y - 1 ∨ z ^ b ∣ Y + 1)
    (hbudget : h + a + b = 2 * c + cost) :
    c + 1 + cost ≤ h + a ∧ 2 + cost ≤ h := by
  have ha : a < c :=
    exponent_lt_of_dvd_of_lt_pow hz hE hEa hEsize
  have hb : b < c := by
    rcases hYb with hminus | hplus
    · exact exponent_lt_of_dvd_of_lt_pow hz
        (by omega : 0 < Y - 1) hminus (by omega)
    · exact exponent_lt_of_dvd_of_lt_pow hz
        (by omega : 0 < Y + 1) hplus hYsize
  constructor <;> omega

/-- Ordinary smaller-majority budget forces full root divisibility
into the larger majority denominator, conditional on the exact budget. -/
theorem ordinary_lift_exponent_bound
    {p b E a u cost : ℕ}
    (hp : 1 < p) (hE : 0 < E)
    (hsize : E < p ^ b)
    (hdiv : p ^ a ∣ E)
    (hbudget : 1 + a + u = 2 * b + cost) :
    b + cost ≤ u := by
  have ha : a < b :=
    exponent_lt_of_dvd_of_lt_pow hp hE hdiv hsize
  omega

/-- The combined arithmetic implication. This is intentionally conditional
on the valuation equations, not on an assumed collision-free statement. -/
theorem two_exceptional_lifts
    {s z d c F E Y hsVal hzVal a f b costS costZ : ℕ}
    (hs : 1 < s) (hz : 1 < z)
    (hd : 0 < d) (hc : 0 < c)
    (hF : 0 < F) (hE : 0 < E) (hY : 1 < Y)
    (hFsize : F < s ^ d) (hEsize : E < z ^ c)
    (hYsize : Y + 1 < z ^ c)
    (hFa : s ^ a ∣ F) (hEf : z ^ f ∣ E)
    (hYb : z ^ b ∣ Y - 1 ∨ z ^ b ∣ Y + 1)
    (hSbudget : hsVal + a = 2 * d + costS)
    (hZbudget : hzVal + f + b = 2 * c + costZ) :
    2 ≤ hsVal ∧ 2 ≤ hzVal := by
  have hS := minority_lift_lower_bound hs hd hF hFsize hFa hSbudget
  have hZ := larger_majority_lift_lower_bound hz hc hE hY
    hEsize hYsize hEf hYb hZbudget
  exact ⟨hS.2, by omega⟩

#print axioms exponent_lt_of_dvd_of_lt_pow
#print axioms minority_lift_lower_bound
#print axioms larger_majority_lift_lower_bound
#print axioms ordinary_lift_exponent_bound
#print axioms two_exceptional_lifts

end MathLab.A001157.MixedLiftBounds
