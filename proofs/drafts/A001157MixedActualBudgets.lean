import A001157MixedValuationBridge

set_option autoImplicit false
set_option warningAsError true

namespace MathLab.A001157.MixedValuationBridge

/-!
Specialize the previously checked abstract denominator bridge to
the actual even-power factors. No LTE or order assumption is used.
The normalized local rational equality is still a hypothesis.
-/

def powerDen (p a : ℕ) : ℕ := p^(2*a) - 1

def mixedFactor (p a : ℕ) : ℚ :=
  ((p^(2*a) : ℕ) : ℚ) / (powerDen p a : ℚ)

/-- Actual denominators are positive for positive lengths. -/
theorem powerDen_pos {p a : ℕ} (hp : Nat.Prime p) (ha : 0 < a) :
    0 < powerDen p a := by
  have h : p^1 ≤ p^(2*a) :=
    pow_le_pow_right₀ hp.one_lt.le (by omega)
  rw [pow_one] at h
  unfold powerDen
  have hp1 := hp.one_lt
  omega

/-- The valuation at the denominator's own prime is zero. -/
theorem powerDen_factorization_zero {p a : ℕ}
    (hp : Nat.Prime p) (ha : 0 < a) :
    (powerDen p a).factorization p = 0 := by
  unfold powerDen
  apply Nat.factorization_eq_zero_of_not_dvd
  intro hdiv
  have hpow : p ∣ p^(2*a) := dvd_pow_self p (by omega)
  have hbase : 1 ≤ p^(2*a) := by
    have hpos : 0 < p^(2*a) := pow_pos hp.pos _
    omega
  have hsum : p ∣ (p^(2*a) - 1) + 1 := by
    rw [Nat.sub_add_cancel hbase]
    exact hpow
  exact hp.ne_one (Nat.eq_one_of_dvd_one
    ((Nat.dvd_add_iff_right (n := 1) hdiv).mpr hsum))

/-- Exact budget at the shared prime, in additive form. -/
theorem paired_cross_budget
    {q s p z E F d b c DE DF DS DY DU : ℕ}
    (hq : Nat.Prime q) (hs : Nat.Prime s)
    (hp : Nat.Prime p) (hz : Nat.Prime z)
    (hsq : s ≠ q) (hpq : p ≠ q) (hzq : z ≠ q)
    (hDE : 0 < DE) (hDF : 0 < DF) (hDS : 0 < DS)
    (hDY : 0 < DY) (hDU : 0 < DU)
    (hDEzero : DE.factorization q = 0)
    (hDFzero : DF.factorization q = 0)
    (heq : q^(2*E) * p^(2*b) * z^(2*c) * (DF * DS) =
      q^(2*F) * s^(2*d) * (DE * DY * DU)) :
    2*E + DS.factorization q =
      2*F + DY.factorization q + DU.factorization q := by
  have h := mixed_cross_valuation q hq.pos hs.pos hp.pos hz.pos
    hDE hDF hDS hDY hDU heq
  simp only [hq.factorization_pow, hs.factorization_pow,
    hp.factorization_pow, hz.factorization_pow, Finsupp.single_apply,
    hDEzero, hDFzero] at h
  simp_all; omega

/-- All four valuation identities follow from the normalized mixed
rational equality for the actual denominators. Pairwise distinct
primes and positive lengths are the only other hypotheses. -/
theorem mixed_actual_budgets
    {q s p z E F d b c : ℕ}
    (hq : Nat.Prime q) (hs : Nat.Prime s)
    (hp : Nat.Prime p) (hz : Nat.Prime z)
    (hqs : q ≠ s) (hqp : q ≠ p) (hqz : q ≠ z)
    (hsp : s ≠ p) (hsz : s ≠ z) (hpz : p ≠ z)
    (hE : 0 < E) (hF : 0 < F)
    (hd : 0 < d) (hb : 0 < b) (hc : 0 < c)
    (heq : mixedFactor q E * mixedFactor p b * mixedFactor z c =
      mixedFactor q F * mixedFactor s d) :
    (powerDen q F).factorization s =
      (powerDen q E).factorization s + 2*d +
      (powerDen p b).factorization s + (powerDen z c).factorization s ∧
    (powerDen q E).factorization p + (powerDen z c).factorization p =
      (powerDen q F).factorization p + 2*b + (powerDen s d).factorization p ∧
    (powerDen q E).factorization z + (powerDen p b).factorization z =
      (powerDen q F).factorization z + 2*c + (powerDen s d).factorization z ∧
    2*E + (powerDen s d).factorization q =
      2*F + (powerDen p b).factorization q + (powerDen z c).factorization q := by
  have hDE := powerDen_pos hq hE
  have hDF := powerDen_pos hq hF
  have hDS := powerDen_pos hs hd
  have hDY := powerDen_pos hp hb
  have hDU := powerDen_pos hz hc
  have hcross := mixed_cross_identity
    (q := q) (s := s) (p := p) (z := z)
    (E := E) (F := F) (d := d) (b := b) (c := c)
    hDE hDF hDS hDY hDU heq
  exact ⟨minority_cross_budget hq hs hp hz hqs hsp.symm hsz.symm
      hDE hDF hDS hDY hDU (powerDen_factorization_zero hs hd) hcross,
    smaller_majority_cross_budget hq hs hp hz hqp hsp hpz.symm
      hDE hDF hDS hDY hDU (powerDen_factorization_zero hp hb) hcross,
    larger_majority_cross_budget hq hs hp hz hqz hsz hpz
      hDE hDF hDS hDY hDU (powerDen_factorization_zero hz hc) hcross,
    paired_cross_budget hq hs hp hz hqs.symm hqp.symm hqz.symm
      hDE hDF hDS hDY hDU (powerDen_factorization_zero hq hE)
      (powerDen_factorization_zero hq hF) hcross⟩

/-- First unconditional-in-order divisibility obstruction at the minority
prime: the full squared minority root divides its receiving denominator.
Here the normalized mixed equality remains the hypothesis. -/
theorem minority_actual_dvd
    {q s p z E F d b c : ℕ}
    (hq : Nat.Prime q) (hs : Nat.Prime s)
    (hp : Nat.Prime p) (hz : Nat.Prime z)
    (hqs : q ≠ s) (hqp : q ≠ p) (hqz : q ≠ z)
    (hsp : s ≠ p) (hsz : s ≠ z) (hpz : p ≠ z)
    (hE : 0 < E) (hF : 0 < F)
    (hd : 0 < d) (hb : 0 < b) (hc : 0 < c)
    (heq : mixedFactor q E * mixedFactor p b * mixedFactor z c =
      mixedFactor q F * mixedFactor s d) :
    s^(2*d) ∣ powerDen q F := by
  have h := (mixed_actual_budgets hq hs hp hz hqs hqp hqz hsp hsz hpz
    hE hF hd hb hc heq).1
  apply (hs.pow_dvd_iff_le_factorization (powerDen_pos hq hF).ne').2
  omega

#print axioms powerDen_pos
#print axioms powerDen_factorization_zero
#print axioms paired_cross_budget
#print axioms mixed_actual_budgets
#print axioms minority_actual_dvd

end MathLab.A001157.MixedValuationBridge
