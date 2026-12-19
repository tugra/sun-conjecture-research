import Mathlib

set_option autoImplicit false
set_option warningAsError true

namespace MathLab.A001157.MixedValuationBridge

/-!
Candidate upstream bridge for the mixed three-split proof.
The rational equality is normalized so the minority receiving endpoint
is F in both sign orientations. Denominators DE, DF, DS, DY, DU stand for
q^(2*E)-1, q^(2*F)-1, s^(2*d)-1, p^(2*b)-1, z^(2*c)-1.
Positive denominators are explicit hypotheses. LTE and exclusive order
are not proved here.
-/

/-- Clear the denominators in the normalized mixed equality. -/
theorem mixed_cross_identity
    {q s p z E F d b c DE DF DS DY DU : ℕ}
    (hDE : 0 < DE) (hDF : 0 < DF) (hDS : 0 < DS)
    (hDY : 0 < DY) (hDU : 0 < DU)
    (heq : ((q^(2*E) : ℕ) : ℚ) / (DE : ℚ) *
        (((p^(2*b) : ℕ) : ℚ) / (DY : ℚ)) *
        (((z^(2*c) : ℕ) : ℚ) / (DU : ℚ)) =
        ((q^(2*F) : ℕ) : ℚ) / (DF : ℚ) *
        (((s^(2*d) : ℕ) : ℚ) / (DS : ℚ))) :
    q^(2*E) * p^(2*b) * z^(2*c) * (DF * DS) =
      q^(2*F) * s^(2*d) * (DE * DY * DU) := by
  simp only [div_mul_div_comm] at heq
  have hL : (DE : ℚ) * (DY : ℚ) * (DU : ℚ) ≠ 0 := by positivity
  have hR : (DF : ℚ) * (DS : ℚ) ≠ 0 := by positivity
  have h := (div_eq_div_iff hL hR).mp heq
  exact_mod_cast h

/-- Factorization of the cross identity at any base t.
The nonzero inputs prevent the exceptional factorization of zero. -/
theorem mixed_cross_valuation
    {q s p z E F d b c DE DF DS DY DU : ℕ}
    (t : ℕ)
    (hq : 0 < q) (hs : 0 < s) (hp : 0 < p) (hz : 0 < z)
    (hDE : 0 < DE) (hDF : 0 < DF) (hDS : 0 < DS)
    (hDY : 0 < DY) (hDU : 0 < DU)
    (heq : q^(2*E) * p^(2*b) * z^(2*c) * (DF * DS) =
      q^(2*F) * s^(2*d) * (DE * DY * DU)) :
    (q^(2*E)).factorization t + (p^(2*b)).factorization t +
      (z^(2*c)).factorization t + (DF.factorization t + DS.factorization t) =
    (q^(2*F)).factorization t + (s^(2*d)).factorization t +
      (DE.factorization t + DY.factorization t + DU.factorization t) := by
  have h := congrArg (fun n : ℕ => n.factorization t) heq
  change (q^(2*E) * p^(2*b) * z^(2*c) * (DF * DS)).factorization t =
    (q^(2*F) * s^(2*d) * (DE * DY * DU)).factorization t at h
  simp (disch := positivity) only [Nat.factorization_mul, Finsupp.add_apply] at h
  exact h

/-- Exact minority valuation equation, before using exclusive orders.
Only the vanishing valuation of the minority's own denominator is
assumed; later this follows from DS = s^(2*d)-1. -/
theorem minority_cross_budget
    {q s p z E F d b c DE DF DS DY DU : ℕ}
    (hq : Nat.Prime q) (hs : Nat.Prime s)
    (hp : Nat.Prime p) (hz : Nat.Prime z)
    (hqs : q ≠ s) (hps : p ≠ s) (hzs : z ≠ s)
    (hDE : 0 < DE) (hDF : 0 < DF) (hDS : 0 < DS)
    (hDY : 0 < DY) (hDU : 0 < DU)
    (hDSzero : DS.factorization s = 0)
    (heq : q^(2*E) * p^(2*b) * z^(2*c) * (DF * DS) =
      q^(2*F) * s^(2*d) * (DE * DY * DU)) :
    DF.factorization s =
      DE.factorization s + 2*d + DY.factorization s + DU.factorization s := by
  have h := mixed_cross_valuation s hq.pos hs.pos hp.pos hz.pos
    hDE hDF hDS hDY hDU heq
  simp only [hq.factorization_pow, hs.factorization_pow,
    hp.factorization_pow, hz.factorization_pow, Finsupp.single_apply,
    hDSzero] at h
  simp_all; omega

/-- Exact smaller-majority budget, in additive form so no natural-number
subtraction can silently truncate a valuation. -/
theorem smaller_majority_cross_budget
    {q s p z E F d b c DE DF DS DY DU : ℕ}
    (hq : Nat.Prime q) (hs : Nat.Prime s)
    (hp : Nat.Prime p) (hz : Nat.Prime z)
    (hqp : q ≠ p) (hsp : s ≠ p) (hzp : z ≠ p)
    (hDE : 0 < DE) (hDF : 0 < DF) (hDS : 0 < DS)
    (hDY : 0 < DY) (hDU : 0 < DU)
    (hDYzero : DY.factorization p = 0)
    (heq : q^(2*E) * p^(2*b) * z^(2*c) * (DF * DS) =
      q^(2*F) * s^(2*d) * (DE * DY * DU)) :
    DE.factorization p + DU.factorization p =
      DF.factorization p + 2*b + DS.factorization p := by
  have h := mixed_cross_valuation p hq.pos hs.pos hp.pos hz.pos
    hDE hDF hDS hDY hDU heq
  simp only [hq.factorization_pow, hs.factorization_pow,
    hp.factorization_pow, hz.factorization_pow, Finsupp.single_apply,
    hDYzero] at h
  simp_all; omega

/-- Exact larger-majority budget, with cross-denominator costs retained. -/
theorem larger_majority_cross_budget
    {q s p z E F d b c DE DF DS DY DU : ℕ}
    (hq : Nat.Prime q) (hs : Nat.Prime s)
    (hp : Nat.Prime p) (hz : Nat.Prime z)
    (hqz : q ≠ z) (hsz : s ≠ z) (hpz : p ≠ z)
    (hDE : 0 < DE) (hDF : 0 < DF) (hDS : 0 < DS)
    (hDY : 0 < DY) (hDU : 0 < DU)
    (hDUzero : DU.factorization z = 0)
    (heq : q^(2*E) * p^(2*b) * z^(2*c) * (DF * DS) =
      q^(2*F) * s^(2*d) * (DE * DY * DU)) :
    DE.factorization z + DY.factorization z =
      DF.factorization z + 2*c + DS.factorization z := by
  have h := mixed_cross_valuation z hq.pos hs.pos hp.pos hz.pos
    hDE hDF hDS hDY hDU heq
  simp only [hq.factorization_pow, hs.factorization_pow,
    hp.factorization_pow, hz.factorization_pow, Finsupp.single_apply,
    hDUzero] at h
  simp_all; omega

#print axioms mixed_cross_identity
#print axioms mixed_cross_valuation
#print axioms minority_cross_budget
#print axioms smaller_majority_cross_budget
#print axioms larger_majority_cross_budget

end MathLab.A001157.MixedValuationBridge
