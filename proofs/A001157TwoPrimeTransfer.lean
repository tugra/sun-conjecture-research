import Mathlib

set_option autoImplicit false
set_option warningAsError true

namespace MathLab.A001157

def sigma (k n : ℕ) : ℕ :=
  n.divisors.sum fun d => d ^ k

def F (k n : ℕ) : ℚ :=
  (sigma k n : ℚ) / (n : ℚ) ^ k

def SunConjecture : Prop :=
  ∀ k : ℕ, 2 ≤ k →
    ∀ n m : ℕ, 0 < n → 0 < m → n ≠ m →
      Int.fract (F k n) ≠ Int.fract (F k m)

-- Lemma 1

theorem sigma_mul {k a b : ℕ}
    (h : Nat.Coprime a b) :
    sigma k (a * b) = sigma k a * sigma k b := by
  simpa only [sigma, ArithmeticFunction.sigma_apply] using
    (ArithmeticFunction.isMultiplicative_sigma (k := k)).map_mul_of_coprime h

-- Lemma 2

theorem F_mul {k a b : ℕ}
    (h : Nat.Coprime a b) :
    F k (a * b) = F k a * F k b := by
  simp only [F, sigma_mul h, Nat.cast_mul,
    mul_pow, div_mul_div_comm]

-- Lemma 3

theorem sigma_gt_pow {k n : ℕ}
    (hn : 1 < n) :
    n ^ k < sigma k n := by
  have hn0 : n ≠ 0 := by omega
  have hsub : ({1, n} : Finset ℕ) ⊆ n.divisors := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl
    · exact Nat.mem_divisors.mpr ⟨one_dvd _, hn0⟩
    · exact Nat.mem_divisors.mpr ⟨dvd_rfl, hn0⟩
  have hsum :
      ({1, n} : Finset ℕ).sum (fun d => d ^ k) ≤
        n.divisors.sum (fun d => d ^ k) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro d hd hd'
    exact Nat.zero_le _
  have hne : (1 : ℕ) ≠ n := by omega
  simp [hne] at hsum
  unfold sigma
  omega

-- Lemma 4

theorem coprime_sigma_dvd {k a b : ℕ}
    (hcop : Nat.Coprime a b)
    (heq : sigma k a * b ^ k =
      sigma k b * a ^ k) :
    a ^ k ∣ sigma k a := by
  have hpow : Nat.Coprime (a ^ k) (b ^ k) :=
    Nat.Coprime.pow k k hcop
  apply hpow.dvd_of_dvd_mul_right
  refine ⟨sigma k b, ?_⟩
  simpa [Nat.mul_comm] using heq

-- Lemma 5: Strict lower bound for F.

theorem F_gt_one {k n : ℕ}
    (hn : 1 < n) :
    1 < F k n := by
  have hnq : (0 : ℚ) < (n : ℚ) := by
    exact_mod_cast (show 0 < n by omega)
  have hp : (0 : ℚ) < (n : ℚ) ^ k :=
    pow_pos hnq k
  have hs : (n : ℚ) ^ k < (sigma k n : ℚ) := by
    exact_mod_cast (sigma_gt_pow (k := k) hn)
  unfold F
  apply (lt_div_iff₀ hp).2
  simpa only [one_mul] using hs

-- Lemma 6: F equals one at n = 1.

theorem F_one (k : ℕ) :
    F k 1 = 1 := by
  simp [F, sigma]

#print axioms sigma_mul
#print axioms F_mul
#print axioms sigma_gt_pow
#print axioms coprime_sigma_dvd
#print axioms F_gt_one
#print axioms F_one

end MathLab.A001157

namespace MathLab.A001157

-- Lemma 7: Reciprocal divisor sum representation.

theorem F_reciprocal_sum {k n : ℕ}
    (hn : 0 < n) :
    F k n =
      n.divisors.sum (fun d => (1 : ℚ) / (d : ℚ)^k) := by
  calc
    F k n =
        n.divisors.sum
          (fun d => (d : ℚ)^k / (n : ℚ)^k) := by
      simp only [F, sigma, Nat.cast_sum,
        Nat.cast_pow, Finset.sum_div]
    _ = n.divisors.sum
          (fun d => (1 : ℚ) / ((n / d : ℕ) : ℚ)^k) := by
      apply Finset.sum_congr rfl
      intro d hd
      have hdvd : d ∣ n := (Nat.mem_divisors.mp hd).1
      have hdpos : 0 < d :=
        Nat.pos_of_dvd_of_pos hdvd hn
      have hqpos : 0 < n / d := by
        exact Nat.div_pos (Nat.le_of_dvd hn hdvd) hdpos
      have hdq : (0 : ℚ) < (d : ℚ) := by
        exact_mod_cast hdpos
      have hqq : (0 : ℚ) < ((n / d : ℕ) : ℚ) := by
        exact_mod_cast hqpos
      have hc :
          ((n / d : ℕ) : ℚ) * (d : ℚ) = (n : ℚ) := by
        exact_mod_cast Nat.div_mul_cancel hdvd
      rw [← hc, mul_pow,
        mul_comm (((n / d : ℕ) : ℚ)^k) ((d : ℚ)^k),
        ← div_div, div_self (pow_ne_zero k hdq.ne')]
    _ = n.divisors.sum
          (fun d => (1 : ℚ) / (d : ℚ)^k) := by
      exact Nat.sum_div_divisors n
        (fun d => (1 : ℚ) / (d : ℚ)^k)

-- Lemma 8: Finite telescoping upper bound.

theorem reciprocal_range_bound
    (k N : ℕ) (hk : 2 ≤ k) :
    (Finset.range (N + 2)).sum
        (fun d => (1 : ℚ) / (d : ℚ)^k)
      ≤ 2 - 1 / ((N : ℚ) + 1) := by
  have hk0 : k ≠ 0 := by omega
  induction N with
  | zero =>
      norm_num [Finset.sum_range_succ, zero_pow hk0]
  | succ t ih =>
      rw [show t.succ + 2 = (t + 2) + 1 by omega,
        Finset.sum_range_succ]
      have hx : (0 : ℚ) < (t : ℚ) + 1 := by positivity
      have hy : (0 : ℚ) < (t : ℚ) + 2 := by positivity
      have hp :
          ((t : ℚ) + 2)^2 ≤ ((t : ℚ) + 2)^k := by
        have ht : (0 : ℚ) ≤ (t : ℚ) := by positivity
        have hbase : (1 : ℚ) ≤ (t : ℚ) + 2 := by
          linarith
        exact pow_le_pow_right₀ hbase hk
      have hle :
          (1 : ℚ) / ((t : ℚ) + 2)^k ≤
          1 / ((t : ℚ) + 2)^2 :=
        one_div_le_one_div_of_le (by positivity) hp
      have htel :
          (1 : ℚ) / ((t : ℚ) + 2)^2 ≤
          1 / ((t : ℚ) + 1) -
          1 / ((t : ℚ) + 2) := by
        field_simp [hx.ne', hy.ne']
        nlinarith
      push_cast
      have hnorm : (t : ℚ) + 1 + 1 = (t : ℚ) + 2 := by ring
      simp only [hnorm]
      linarith only [ih, hle, htel]

-- Lemma 9: The critical global upper bound.

theorem F_lt_two {k n : ℕ}
    (hk : 2 ≤ k) (hn : 0 < n) :
    F k n < 2 := by
  rw [F_reciprocal_sum hn]
  have hsub : n.divisors ⊆ Finset.range (n + 2) := by
    intro d hd
    apply Finset.mem_range.mpr
    have hle : d ≤ n :=
      Nat.le_of_dvd hn (Nat.mem_divisors.mp hd).1
    omega
  have hsum :
      n.divisors.sum
          (fun d => (1 : ℚ) / (d : ℚ)^k)
      ≤ (Finset.range (n + 2)).sum
          (fun d => (1 : ℚ) / (d : ℚ)^k) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro d _ _
    positivity
  have hbound := reciprocal_range_bound k n hk
  have hpos : (0 : ℚ) < 1 / ((n : ℚ) + 1) := by
    positivity
  linarith

-- Lemma 10: Positivity of F.

theorem F_pos {k n : ℕ} (hn : 0 < n) :
    0 < F k n := by
  by_cases h : n = 1
  · rw [h, F_one]
    norm_num
  · have hgt : 1 < n := by omega
    linarith [F_gt_one (k := k) hgt]

-- Lemma 11: An integral value forces n = 1.

theorem sigma_dvd_forces_one {k n : ℕ}
    (hk : 2 ≤ k) (hn : 0 < n)
    (hdvd : n^k ∣ sigma k n) :
    n = 1 := by
  by_contra hne
  have hgt : 1 < n := by omega
  obtain ⟨c, hc⟩ := hdvd
  have hp : (0 : ℚ) < (n : ℚ)^k := by
    positivity
  have hf : F k n = (c : ℚ) := by
    rw [F, hc, Nat.cast_mul, Nat.cast_pow]
    apply (div_eq_iff hp.ne').2
    ring
  have hlo : 1 < F k n := F_gt_one hgt
  have hhi : F k n < 2 := F_lt_two hk hn
  rw [hf] at hlo hhi
  have hloN : 1 < c := by exact_mod_cast hlo
  have hhiN : c < 2 := by exact_mod_cast hhi
  omega

-- Lemma 12: Coprime collision exclusion.

theorem coprime_F_eq_imp_one {k a b : ℕ}
    (hk : 2 ≤ k)
    (ha : 0 < a) (hb : 0 < b)
    (hcop : Nat.Coprime a b)
    (h : F k a = F k b) :
    a = 1 ∧ b = 1 := by
  have hpa : (a : ℚ)^k ≠ 0 := by positivity
  have hpb : (b : ℚ)^k ≠ 0 := by positivity
  have hq :
      (sigma k a : ℚ) * (b : ℚ)^k =
      (sigma k b : ℚ) * (a : ℚ)^k := by
    unfold F at h
    exact (div_eq_div_iff hpa hpb).mp h
  have heq :
      sigma k a * b^k = sigma k b * a^k := by
    exact_mod_cast hq
  have ha1 : a = 1 :=
    sigma_dvd_forces_one hk ha
      (coprime_sigma_dvd hcop heq)
  have hb1 : b = 1 :=
    sigma_dvd_forces_one hk hb
      (coprime_sigma_dvd hcop.symm heq.symm)
  exact ⟨ha1, hb1⟩

-- Main partial theorem.

theorem squarefree_injective
    (k n m : ℕ)
    (hk : 2 ≤ k)
    (hn : 0 < n)
    (hm : 0 < m)
    (hsn : Squarefree n)
    (hsm : Squarefree m)
    (h : F k n = F k m) :
    n = m := by
  let g := Nat.gcd n m
  let a := n / g
  let b := m / g

  have hgd_n : g ∣ n := Nat.gcd_dvd_left n m
  have hgd_m : g ∣ m := Nat.gcd_dvd_right n m
  have hg : 0 < g := Nat.pos_of_dvd_of_pos hgd_n hn

  have hna : g * a = n := Nat.mul_div_cancel' hgd_n
  have hmb : g * b = m := Nat.mul_div_cancel' hgd_m

  have ha : 0 < a :=
    Nat.div_pos (Nat.le_of_dvd hn hgd_n) hg
  have hb : 0 < b :=
    Nat.div_pos (Nat.le_of_dvd hm hgd_m) hg

  have hga : Nat.Coprime g a :=
    Nat.coprime_of_squarefree_mul (hna ▸ hsn)
  have hgb : Nat.Coprime g b :=
    Nat.coprime_of_squarefree_mul (hmb ▸ hsm)

  have hab : Nat.Coprime a b :=
    Nat.coprime_div_gcd_div_gcd hg

  have heq : F k g * F k a = F k g * F k b := by
    rw [← F_mul hga, ← F_mul hgb, hna, hmb]
    exact h

  have hfg : F k g ≠ 0 := (F_pos hg).ne'
  have hfab : F k a = F k b :=
    mul_left_cancel₀ hfg heq

  obtain ⟨ha1, hb1⟩ :=
    coprime_F_eq_imp_one hk ha hb hab hfab

  calc
    n = g * a := hna.symm
    _ = g * b := by rw [ha1, hb1]
    _ = m := hmb

#print axioms F_reciprocal_sum
#print axioms reciprocal_range_bound
#print axioms F_lt_two
#print axioms F_pos
#print axioms sigma_dvd_forces_one
#print axioms coprime_F_eq_imp_one
#print axioms squarefree_injective

end MathLab.A001157


namespace MathLab.A001157

-- Generalization beyond squarefree integers.

theorem unitary_gcd_injective
    (k n m : ℕ)
    (hk : 2 ≤ k)
    (hn : 0 < n)
    (hm : 0 < m)
    (hgn : Nat.Coprime (Nat.gcd n m)
      (n / Nat.gcd n m))
    (hgm : Nat.Coprime (Nat.gcd n m)
      (m / Nat.gcd n m))
    (h : F k n = F k m) :
    n = m := by
  let g := Nat.gcd n m
  let a := n / g
  let b := m / g

  have hgd_n : g ∣ n := Nat.gcd_dvd_left n m
  have hgd_m : g ∣ m := Nat.gcd_dvd_right n m
  have hg : 0 < g := Nat.pos_of_dvd_of_pos hgd_n hn

  have hna : g * a = n := Nat.mul_div_cancel' hgd_n
  have hmb : g * b = m := Nat.mul_div_cancel' hgd_m

  have ha : 0 < a :=
    Nat.div_pos (Nat.le_of_dvd hn hgd_n) hg
  have hb : 0 < b :=
    Nat.div_pos (Nat.le_of_dvd hm hgd_m) hg

  have hga : Nat.Coprime g a := hgn
  have hgb : Nat.Coprime g b := hgm

  have hab : Nat.Coprime a b :=
    Nat.coprime_div_gcd_div_gcd hg

  have heq : F k g * F k a = F k g * F k b := by
    rw [← F_mul hga, ← F_mul hgb, hna, hmb]
    exact h

  have hfg : F k g ≠ 0 := (F_pos hg).ne'

  have hfab : F k a = F k b :=
    mul_left_cancel₀ hfg heq

  obtain ⟨ha1, hb1⟩ :=
    coprime_F_eq_imp_one hk ha hb hab hfab

  calc
    n = g * a := hna.symm
    _ = g * b := by rw [ha1, hb1]
    _ = m := hmb

-- Necessary condition for any hypothetical collision.

theorem collision_requires_nonunitary_gcd
    (k n m : ℕ)
    (hk : 2 ≤ k)
    (hn : 0 < n)
    (hm : 0 < m)
    (hne : n ≠ m)
    (h : F k n = F k m) :
    ¬ (Nat.Coprime (Nat.gcd n m)
          (n / Nat.gcd n m) ∧
       Nat.Coprime (Nat.gcd n m)
          (m / Nat.gcd n m)) := by
  rintro ⟨hgn, hgm⟩
  exact hne (unitary_gcd_injective k n m
    hk hn hm hgn hgm h)

#print axioms unitary_gcd_injective
#print axioms collision_requires_nonunitary_gcd

end MathLab.A001157


namespace MathLab.A001157

-- Lemma 16: Weak lower bound.

theorem F_ge_one {k n : ℕ}
    (hn : 0 < n) :
    1 ≤ F k n := by
  by_cases h : n = 1
  · rw [h, F_one]
  · exact le_of_lt (F_gt_one (k := k) (by omega))

-- Lemma 17: Exact fractional part.

theorem F_fract {k n : ℕ}
    (hk : 2 ≤ k)
    (hn : 0 < n) :
    Int.fract (F k n) = F k n - 1 := by
  have hf : Int.floor (F k n) = 1 := by
    apply Int.floor_eq_iff.mpr
    norm_num
    exact ⟨F_ge_one hn, F_lt_two hk hn⟩
  simp [Int.fract, hf]

-- Lemma 18: Exact equivalence of collisions.

theorem fract_eq_iff_F_eq {k n m : ℕ}
    (hk : 2 ≤ k)
    (hn : 0 < n)
    (hm : 0 < m) :
    Int.fract (F k n) = Int.fract (F k m) ↔
      F k n = F k m := by
  rw [F_fract hk hn, F_fract hk hm]
  constructor
  · intro h
    linarith only [h]
  · intro h
    rw [h]

-- Lemma 19: Strict monotonicity under divisibility.

theorem F_lt_of_dvd {k n m : ℕ}
    (hn : 0 < n)
    (hm : 0 < m)
    (hdiv : n ∣ m)
    (hne : n ≠ m) :
    F k n < F k m := by
  rw [F_reciprocal_sum hn, F_reciprocal_sum hm]

  have hnot : m ∉ n.divisors := by
    intro hmem
    exact hne (Nat.dvd_antisymm hdiv
      (Nat.mem_divisors.mp hmem).1)

  have hsub : insert m n.divisors ⊆ m.divisors := by
    intro d hd
    rcases Finset.mem_insert.mp hd with rfl | hd
    · exact Nat.mem_divisors.mpr ⟨dvd_rfl, hm.ne'⟩
    · exact Nat.mem_divisors.mpr
        ⟨dvd_trans (Nat.mem_divisors.mp hd).1 hdiv,
          hm.ne'⟩

  have hsum :
      (insert m n.divisors).sum
          (fun d => (1 : ℚ) / (d : ℚ)^k)
      ≤ m.divisors.sum
          (fun d => (1 : ℚ) / (d : ℚ)^k) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro d _ _
    positivity

  rw [Finset.sum_insert hnot] at hsum

  have hmq : (0 : ℚ) < (m : ℚ) := by
    exact_mod_cast hm

  have hpositive :
      (0 : ℚ) < 1 / (m : ℚ)^k := by
    positivity

  linarith only [hsum, hpositive]

-- Lemma 20: Collisions require incomparable integers.

theorem collision_incomparable
    {k n m : ℕ}
    (hn : 0 < n)
    (hm : 0 < m)
    (hne : n ≠ m)
    (h : F k n = F k m) :
    ¬ (n ∣ m) ∧ ¬ (m ∣ n) := by
  constructor
  · intro hd
    exact (ne_of_lt (F_lt_of_dvd hn hm hd hne)) h
  · intro hd
    exact (ne_of_lt
      (F_lt_of_dvd hm hn hd hne.symm)) h.symm

-- Lemma 21: Arithmetic restriction on collisions.

theorem collision_gcd_grid
    (k n m : ℕ)
    (hk : 2 ≤ k)
    (hn : 0 < n)
    (hm : 0 < m)
    (hne : n ≠ m)
    (h : F k n = F k m) :
    ∃ c : ℕ,
      (Nat.gcd n m)^k < c ∧
      c < 2 * (Nat.gcd n m)^k ∧
      F k n =
        (c : ℚ) / (Nat.gcd n m : ℚ)^k := by

  let g := Nat.gcd n m
  let a := n / g
  let b := m / g

  have hgdn : g ∣ n := Nat.gcd_dvd_left n m
  have hgdm : g ∣ m := Nat.gcd_dvd_right n m
  have hg : 0 < g := Nat.pos_of_dvd_of_pos hgdn hn

  have hna : g * a = n := Nat.mul_div_cancel' hgdn
  have hmb : g * b = m := Nat.mul_div_cancel' hgdm

  have hab : Nat.Coprime a b :=
    Nat.coprime_div_gcd_div_gcd hg

  have hpn : (n : ℚ)^k ≠ 0 := by positivity
  have hpm : (m : ℚ)^k ≠ 0 := by positivity

  have hq :
      (sigma k n : ℚ) * (m : ℚ)^k =
      (sigma k m : ℚ) * (n : ℚ)^k := by
    unfold F at h
    exact (div_eq_div_iff hpn hpm).mp h

  have heq :
      sigma k n * m^k = sigma k m * n^k := by
    exact_mod_cast hq

  have hpna : n^k = g^k * a^k := by
    rw [← hna, mul_pow]

  have hpmb : m^k = g^k * b^k := by
    rw [← hmb, mul_pow]

  have hscaled :
      g^k * (sigma k n * b^k) =
      g^k * (sigma k m * a^k) := by
    rw [hpna, hpmb] at heq
    simpa only [mul_assoc, mul_left_comm, mul_comm]
      using heq

  have hcancel :
      sigma k n * b^k = sigma k m * a^k :=
    mul_left_cancel₀ (pow_ne_zero k hg.ne') hscaled

  have hpow : Nat.Coprime (a^k) (b^k) :=
    Nat.Coprime.pow k k hab

  have hdiv : a^k ∣ sigma k n := by
    apply hpow.dvd_of_dvd_mul_right
    refine ⟨sigma k m, ?_⟩
    simpa [Nat.mul_comm] using hcancel

  obtain ⟨c, hc⟩ := hdiv

  have hgq : (0 : ℚ) < (g : ℚ) := by
    exact_mod_cast hg

  have hgp : (0 : ℚ) < (g : ℚ)^k :=
    pow_pos hgq k

  have hr :
      sigma k n * g^k = c * n^k := by
    rw [hc, hpna]
    ring

  have hrepr :
      F k n = (c : ℚ) / (g : ℚ)^k := by
    unfold F
    apply (div_eq_div_iff hpn hgp.ne').2
    exact_mod_cast hr

  have hn1 : 1 < n := by
    by_contra hh
    have h1 : n = 1 := by omega
    have hm1 : 1 < m := by omega
    have hgt := F_gt_one (k := k) hm1
    rw [← h, h1, F_one] at hgt
    exact (lt_irrefl _ hgt)

  have hlo := F_gt_one (k := k) hn1
  have hhi := F_lt_two hk hn

  rw [hrepr] at hlo hhi

  have hlq : (g : ℚ)^k < (c : ℚ) := by
    simpa only [one_mul] using
      (lt_div_iff₀ hgp).mp hlo

  have hhq : (c : ℚ) < 2 * (g : ℚ)^k :=
    (div_lt_iff₀ hgp).mp hhi

  have hl : g^k < c := by exact_mod_cast hlq
  have hu : c < 2 * g^k := by exact_mod_cast hhq

  exact ⟨c, hl, hu, hrepr⟩

-- Lemma 22: Original conjecture equivalence.

theorem SunConjecture_iff_injective :
    SunConjecture ↔
      ∀ k n m : ℕ, 2 ≤ k →
        0 < n → 0 < m →
        F k n = F k m → n = m := by
  constructor
  · intro hs k n m hk hn hm heq
    by_contra hne
    exact (hs k hk n m hn hm hne)
      ((fract_eq_iff_F_eq hk hn hm).2 heq)
  · intro hs k hk n m hn hm hne heq
    exact hne
      (hs k n m hk hn hm
        ((fract_eq_iff_F_eq hk hn hm).1 heq))

-- Lemma 23: Squarefree case of the original conjecture.

theorem squarefree_fract_ne
    (k n m : ℕ)
    (hk : 2 ≤ k)
    (hn : 0 < n)
    (hm : 0 < m)
    (hsn : Squarefree n)
    (hsm : Squarefree m)
    (hne : n ≠ m) :
    Int.fract (F k n) ≠ Int.fract (F k m) := by
  intro h
  exact hne
    (squarefree_injective k n m hk hn hm hsn hsm
      ((fract_eq_iff_F_eq hk hn hm).1 h))

#print axioms F_ge_one
#print axioms F_fract
#print axioms fract_eq_iff_F_eq
#print axioms F_lt_of_dvd
#print axioms collision_incomparable
#print axioms collision_gcd_grid
#print axioms SunConjecture_iff_injective
#print axioms squarefree_fract_ne

end MathLab.A001157


namespace MathLab.A001157

-- Lemma 24: Divisibility of equal positive powers
-- implies divisibility of the bases.

theorem base_dvd_of_power_dvd
    {k n m : ℕ}
    (hk : k ≠ 0)
    (hn : 0 < n)
    (hd : n^k ∣ m^k) :
    n ∣ m := by
  let g := Nat.gcd n m
  let a := n / g
  let b := m / g

  have hgdn : g ∣ n := Nat.gcd_dvd_left n m
  have hgdm : g ∣ m := Nat.gcd_dvd_right n m
  have hg : 0 < g :=
    Nat.pos_of_dvd_of_pos hgdn hn

  have hna : g * a = n :=
    Nat.mul_div_cancel' hgdn
  have hmb : g * b = m :=
    Nat.mul_div_cancel' hgdm

  have hab : Nat.Coprime a b :=
    Nat.coprime_div_gcd_div_gcd hg

  have hscaled : g^k * a^k ∣ g^k * b^k := by
    rw [← mul_pow, ← mul_pow, hna, hmb]
    exact hd

  have habdvd : a^k ∣ b^k :=
    Nat.dvd_of_mul_dvd_mul_left
      (pow_pos hg k) hscaled

  have hcop : Nat.Coprime (a^k) (b^k) :=
    Nat.Coprime.pow k k hab

  have hap : a^k = 1 :=
    Nat.eq_one_of_dvd_coprimes hcop
      dvd_rfl habdvd

  have ha : a ∣ 1 := by
    rw [← hap]
    exact dvd_pow_self a hk

  have ha1 : a = 1 :=
    Nat.eq_one_of_dvd_one ha

  have hng : n = g := by
    simpa only [ha1, mul_one] using hna.symm

  rw [hng]
  exact hgdm

-- Lemma 25: A fully reduced numerator and
-- denominator exclude every distinct collision.

theorem reduced_fraction_injective
    {k n m : ℕ}
    (hk : k ≠ 0)
    (hn : 0 < n)
    (hm : 0 < m)
    (hcop : Nat.Coprime (n^k) (sigma k n))
    (h : F k n = F k m) :
    n = m := by
  have hpn : (n : ℚ)^k ≠ 0 := by positivity
  have hpm : (m : ℚ)^k ≠ 0 := by positivity

  have hq :
      (sigma k n : ℚ) * (m : ℚ)^k =
      (sigma k m : ℚ) * (n : ℚ)^k := by
    unfold F at h
    exact (div_eq_div_iff hpn hpm).mp h

  have heq :
      sigma k n * m^k = sigma k m * n^k := by
    exact_mod_cast hq

  have hd : n^k ∣ sigma k n * m^k := by
    rw [heq]
    exact Nat.dvd_mul_left _ _

  have hpd : n^k ∣ m^k :=
    hcop.dvd_of_dvd_mul_left hd

  have hnm : n ∣ m :=
    base_dvd_of_power_dvd hk hn hpd

  by_contra hne

  exact (ne_of_lt
    (F_lt_of_dvd hn hm hnm hne)) h

-- Lemma 26: A prime never divides its own
-- prime-power divisor sum for positive k.

theorem prime_not_dvd_sigma_prime_power
    {k p e : ℕ}
    (hk : k ≠ 0)
    (hp : Nat.Prime p) :
    ¬ p ∣ sigma k (p^e) := by

  have hsum : ∀ i : ℕ,
      ¬ p ∣ (Finset.range (i + 1)).sum
        (fun j => p^(j * k)) := by
    intro i
    induction i with
    | zero =>
        have hnot : ¬ p ∣ 1 := by
          intro hd
          exact hp.ne_one
            (Nat.eq_one_of_dvd_one hd)
        simpa using hnot
    | succ i ih =>
        rw [show i.succ + 1 = (i + 1) + 1 by omega,
          Finset.sum_range_succ]

        have hexp : (i + 1) * k ≠ 0 :=
          Nat.mul_ne_zero (by omega) hk

        have hd : p ∣ p^((i + 1) * k) :=
          dvd_pow_self p hexp

        intro h
        exact ih ((Nat.dvd_add_iff_left hd).mpr h)

  have hs :
      sigma k (p^e) =
        (Finset.range (e + 1)).sum
          (fun j => p^(j * k)) := by
    simpa only [sigma, ArithmeticFunction.sigma_apply] using
      (ArithmeticFunction.sigma_apply_prime_pow
        (k := k) (i := e) hp)

  rw [hs]
  exact hsum e

-- Lemma 27: Prime-power fractions are fully reduced.

theorem prime_power_fraction_coprime
    {k p e : ℕ}
    (hk : k ≠ 0)
    (hp : Nat.Prime p) :
    Nat.Coprime ((p^e)^k) (sigma k (p^e)) := by
  rw [← pow_mul]
  exact (hp.coprime_pow_of_not_dvd
    (prime_not_dvd_sigma_prime_power hk hp)).symm

-- Theorem 28: Prime powers cannot collide
-- with ANY distinct positive integer.

theorem prime_power_injective
    (k p e m : ℕ)
    (hk : k ≠ 0)
    (hp : Nat.Prime p)
    (hm : 0 < m)
    (h : F k (p^e) = F k m) :
    p^e = m := by
  exact reduced_fraction_injective
    hk
    (pow_pos hp.pos e)
    hm
    (prime_power_fraction_coprime hk hp)
    h

-- Theorem 29: Prime-power case of Sun's
-- original fractional-part conjecture.

theorem prime_power_fract_ne
    (k p e m : ℕ)
    (hk : 2 ≤ k)
    (hp : Nat.Prime p)
    (hm : 0 < m)
    (hne : p^e ≠ m) :
    Int.fract (F k (p^e)) ≠
      Int.fract (F k m) := by
  intro h

  have hpos : 0 < p^e :=
    pow_pos hp.pos e

  have heq : F k (p^e) = F k m :=
    (fract_eq_iff_F_eq hk hpos hm).mp h

  exact hne
    (prime_power_injective k p e m
      (by omega) hp hm heq)

-- Theorem 30: Both fractions in any hypothetical
-- collision must admit cancellation.

theorem collision_requires_reducible_fractions
    {k n m : ℕ}
    (hk : k ≠ 0)
    (hn : 0 < n)
    (hm : 0 < m)
    (hne : n ≠ m)
    (h : F k n = F k m) :
    ¬ Nat.Coprime (n^k) (sigma k n) ∧
    ¬ Nat.Coprime (m^k) (sigma k m) := by
  constructor
  · intro hc
    exact hne
      (reduced_fraction_injective hk hn hm hc h)
  · intro hc
    exact hne.symm
      (reduced_fraction_injective hk hm hn hc h.symm)

#print axioms base_dvd_of_power_dvd
#print axioms reduced_fraction_injective
#print axioms prime_not_dvd_sigma_prime_power
#print axioms prime_power_fraction_coprime
#print axioms prime_power_injective
#print axioms prime_power_fract_ne
#print axioms collision_requires_reducible_fractions

end MathLab.A001157


namespace MathLab.A001157

-- Lemma 31: Discrete reciprocal inequality.

theorem reciprocal_step
    (x : ℚ) (hx : 0 < x) (r : ℕ) :
    (r : ℚ) * (1 / (x + 1)^(r + 1)) ≤
      1 / x^r - 1 / (x + 1)^r := by

  have hy : 0 < x + 1 := by linarith

  have hb :=
    pow_add_mul_le_add_pow
      (a := x) (b := (1 : ℚ))
      hx.le (by positivity) (r + 1)

  have hbern :
      x^r * (x + 1 + (r : ℚ)) ≤
        (x + 1)^(r + 1) := by
    simp only [Nat.add_sub_cancel, Nat.cast_add,
      Nat.cast_one, mul_one, pow_succ x r] at hb
    nlinarith only [hb]

  apply (le_sub_iff_add_le).2

  calc
    (r : ℚ) * (1 / (x + 1)^(r + 1)) +
        1 / (x + 1)^r =
        ((r : ℚ) + (x + 1)) /
          (x + 1)^(r + 1) := by
      rw [pow_succ (x + 1) r]
      field_simp [hy.ne']
    _ ≤ 1 / x^r := by
      apply (div_le_div_iff₀
        (pow_pos hy _) (pow_pos hx _)).2
      nlinarith only [hbern]

-- Lemma 32: Finite telescoping tail bound.

theorem reciprocal_tail_range
    (a r N : ℕ) (ha : 0 < a) :
    (r : ℚ) *
      (Finset.range (a + N + 1)).sum
        (fun d =>
          if a < d then
            (1 : ℚ) / (d : ℚ)^(r + 1)
          else 0)
    ≤ 1 / (a : ℚ)^r -
        1 / ((a : ℚ) + (N : ℚ))^r := by

  induction N with
  | zero =>
      have hz :
          (Finset.range (a + 0 + 1)).sum
            (fun d =>
              if a < d then
                (1 : ℚ) / (d : ℚ)^(r + 1)
              else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro d hd
        have h := Finset.mem_range.mp hd
        simp [show ¬ a < d by omega]
      rw [hz]
      simp

  | succ N ih =>
      rw [show a + N.succ + 1 =
          (a + N + 1) + 1 by omega,
        Finset.sum_range_succ,
        ite_eq_left (show a < a + N + 1 by omega),
        mul_add]

      have haq : (0 : ℚ) < (a : ℚ) := by
        exact_mod_cast ha

      have hx :
          (0 : ℚ) < (a : ℚ) + (N : ℚ) := by
        positivity

      have hstep :=
        reciprocal_step
          ((a : ℚ) + (N : ℚ)) hx r

      push_cast

      have hnorm :
          (a : ℚ) + ((N : ℚ) + 1) =
          (a : ℚ) + (N : ℚ) + 1 := by
        ring

      simp only [hnorm]
      linarith only [ih, hstep]

-- Lemma 33: Any finite tail is dominated
-- by its preceding reciprocal term.

theorem reciprocal_tail_lt
    (a r N : ℕ)
    (T : Finset ℕ)
    (ha : 0 < a)
    (har : a ≤ r)
    (hlarge : ∀ d ∈ T, a < d)
    (hupper : ∀ d ∈ T, d ≤ a + N) :
    T.sum (fun d =>
      (1 : ℚ) / (d : ℚ)^(r + 1)) <
      1 / (a : ℚ)^(r + 1) := by

  have hsub : T ⊆ Finset.range (a + N + 1) := by
    intro d hd
    apply Finset.mem_range.mpr
    have h := hupper d hd
    omega

  have hs :
      T.sum (fun d =>
        (1 : ℚ) / (d : ℚ)^(r + 1)) =
      T.sum (fun d =>
        if a < d then
          (1 : ℚ) / (d : ℚ)^(r + 1)
        else 0) := by
    apply Finset.sum_congr rfl
    intro d hd
    simp only [ite_eq_left (hlarge d hd)]

  have hsum :
      T.sum (fun d =>
        (1 : ℚ) / (d : ℚ)^(r + 1)) ≤
      (Finset.range (a + N + 1)).sum
        (fun d =>
          if a < d then
            (1 : ℚ) / (d : ℚ)^(r + 1)
          else 0) := by
    rw [hs]
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro d _ _
    split <;> positivity

  have hbound := reciprocal_tail_range a r N ha

  have hr0 : (0 : ℚ) ≤ (r : ℚ) := by
    positivity

  have hscaled :=
    mul_le_mul_of_nonneg_left hsum hr0

  have haq : (0 : ℚ) < (a : ℚ) := by
    exact_mod_cast ha

  have harq : (a : ℚ) ≤ (r : ℚ) := by
    exact_mod_cast har

  have hnonneg :
      0 ≤ T.sum (fun d =>
        (1 : ℚ) / (d : ℚ)^(r + 1)) := by
    apply Finset.sum_nonneg
    intro d _
    positivity

  have hsmall :=
    mul_le_mul_of_nonneg_right harq hnonneg

  have hpos :
      (0 : ℚ) <
        1 / ((a : ℚ) + (N : ℚ))^r := by
    positivity

  have hstrict :
      (a : ℚ) *
        T.sum (fun d =>
          (1 : ℚ) / (d : ℚ)^(r + 1)) <
        1 / (a : ℚ)^r := by
    linarith only [hscaled, hsmall, hbound, hpos]

  have hdiv :
      T.sum (fun d =>
        (1 : ℚ) / (d : ℚ)^(r + 1)) <
        (1 / (a : ℚ)^r) / (a : ℚ) := by
    apply (lt_div_iff₀ haq).2
    simpa only [mul_comm] using hstrict

  simpa only [div_div, pow_succ] using hdiv

-- Theorem 34: Leading divisor dominance.

theorem leading_divisor_dominance
    (r n m a : ℕ)
    (hn : 0 < n)
    (hm : 0 < m)
    (har : a ≤ r)
    (han : a ∣ n)
    (ham : ¬ a ∣ m)
    (hlarge : ∀ d : ℕ,
      d ∣ m → ¬ d ∣ n → a < d) :
    F (r + 1) m < F (r + 1) n := by

  let S := n.divisors
  let T := m.divisors
  let f := fun d : ℕ =>
    (1 : ℚ) / (d : ℚ)^(r + 1)

  have ha : 0 < a :=
    Nat.pos_of_dvd_of_pos han hn

  have hmem : a ∈ S \ T := by
    apply Finset.mem_sdiff.mpr
    constructor
    · exact Nat.mem_divisors.mpr ⟨han, hn.ne'⟩
    · intro h
      exact ham (Nat.mem_divisors.mp h).1

  have hfirst :
      f a ≤ (S \ T).sum f := by
    apply Finset.single_le_sum
    · intro d _
      dsimp [f]
      positivity
    · exact hmem

  have htail :=
    reciprocal_tail_lt a r m (T \ S) ha har
      (by
        intro d hd
        obtain ⟨hdm, hdn⟩ :=
          Finset.mem_sdiff.mp hd
        apply hlarge d (Nat.mem_divisors.mp hdm).1
        intro h
        exact hdn
          (Nat.mem_divisors.mpr ⟨h, hn.ne'⟩))
      (by
        intro d hd
        have hdm := (Finset.mem_sdiff.mp hd).1
        have hle :=
          Nat.le_of_dvd hm
            (Nat.mem_divisors.mp hdm).1
        omega)

  change (T \ S).sum f < f a at htail

  have hS :=
    Finset.sum_sdiff
      (f := f)
      (Finset.inter_subset_left :
        S ∩ T ⊆ S)

  have hT :=
    Finset.sum_sdiff
      (f := f)
      (Finset.inter_subset_right :
        S ∩ T ⊆ T)

  have eS : S \ (S ∩ T) = S \ T := by
    ext d
    simp only [Finset.mem_sdiff, Finset.mem_inter]
    tauto

  have eT : T \ (S ∩ T) = T \ S := by
    ext d
    simp only [Finset.mem_sdiff, Finset.mem_inter]
    tauto

  rw [eS] at hS
  rw [eT] at hT

  rw [F_reciprocal_sum hm, F_reciprocal_sum hn]
  change T.sum f < S.sum f

  linarith only [hS, hT, hfirst, htail]

-- Theorem 35: Any collision must agree
-- on every divisor smaller than the exponent.

theorem collision_agree_below_exponent
    (r n m d : ℕ)
    (hn : 0 < n)
    (hm : 0 < m)
    (hdr : d ≤ r)
    (h : F (r + 1) n = F (r + 1) m) :
    d ∣ n ↔ d ∣ m := by

  classical

  let P := fun e : ℕ =>
    (e ∣ n ∧ ¬ e ∣ m) ∨
    (e ∣ m ∧ ¬ e ∣ n)

  by_contra hne

  have hdif : P d := by
    dsimp [P]
    tauto

  have hex : ∃ e : ℕ, P e :=
    ⟨d, hdif⟩

  let a := Nat.find hex

  have haspec : P a := Nat.find_spec hex

  have had : a ≤ d :=
    Nat.find_min' hex hdif

  have har : a ≤ r :=
    le_trans had hdr

  change
    (a ∣ n ∧ ¬ a ∣ m) ∨
    (a ∣ m ∧ ¬ a ∣ n) at haspec

  rcases haspec with ⟨han, ham⟩ | ⟨ham, han⟩

  · have hlarge : ∀ e : ℕ,
        e ∣ m → ¬ e ∣ n → a < e := by
      intro e hem hen
      have he : P e := Or.inr ⟨hem, hen⟩
      have hle : a ≤ e :=
        Nat.find_min' hex he
      have hne' : a ≠ e := by
        intro h'
        rw [← h'] at hen
        exact hen han
      omega

    have hlt :=
      leading_divisor_dominance
        r n m a hn hm har han ham hlarge

    exact (ne_of_lt hlt) h.symm

  · have hlarge : ∀ e : ℕ,
        e ∣ n → ¬ e ∣ m → a < e := by
      intro e hen hem
      have he : P e := Or.inl ⟨hen, hem⟩
      have hle : a ≤ e :=
        Nat.find_min' hex he
      have hne' : a ≠ e := by
        intro h'
        rw [← h'] at hem
        exact hem ham
      omega

    have hlt :=
      leading_divisor_dominance
        r m n a hm hn har ham han hlarge

    exact (ne_of_lt hlt) h

-- Theorem 36: Injectivity on an initial interval
-- determined by the exponent.

theorem large_exponent_injective
    (r n m : ℕ)
    (hn : 0 < n)
    (hm : 0 < m)
    (hnr : n ≤ r)
    (hmr : m ≤ r)
    (h : F (r + 1) n = F (r + 1) m) :
    n = m := by

  have hn' :=
    collision_agree_below_exponent
      r n m n hn hm hnr h

  have hm' :=
    collision_agree_below_exponent
      r n m m hn hm hmr h

  exact Nat.dvd_antisymm
    (hn'.mp dvd_rfl)
    (hm'.mpr dvd_rfl)

#print axioms reciprocal_step
#print axioms reciprocal_tail_range
#print axioms reciprocal_tail_lt
#print axioms leading_divisor_dominance
#print axioms collision_agree_below_exponent
#print axioms large_exponent_injective

end MathLab.A001157


namespace MathLab.A001157

-- A global necessary inequality for every collision.

theorem collision_gcd_power_lower_bound
    (r n m : ℕ)
    (hr : 0 < r)
    (hn : 0 < n)
    (hm : 0 < m)
    (hne : n ≠ m)
    (h : F (r + 1) n = F (r + 1) m) :
    2 * r^(r + 1) <
      (Nat.gcd n m)^(r + 1) := by

  let g := Nat.gcd n m

  let f : ℕ → ℚ := fun d =>
    1 / (d : ℚ)^(r + 1)

  let A := n.divisors \ g.divisors
  let B := m.divisors \ g.divisors

  have hgd_n : g ∣ n :=
    Nat.gcd_dvd_left n m

  have hgd_m : g ∣ m :=
    Nat.gcd_dvd_right n m

  have hg : 0 < g :=
    Nat.pos_of_dvd_of_pos hgd_n hn

  have hsubn : g.divisors ⊆ n.divisors := by
    intro d hd
    exact Nat.mem_divisors.mpr
      ⟨dvd_trans
        (Nat.mem_divisors.mp hd).1 hgd_n,
        hn.ne'⟩

  have hsubm : g.divisors ⊆ m.divisors := by
    intro d hd
    exact Nat.mem_divisors.mpr
      ⟨dvd_trans
        (Nat.mem_divisors.mp hd).1 hgd_m,
        hm.ne'⟩

  have hsumA :=
    Finset.sum_sdiff (f := f) hsubn

  have hsumB :=
    Finset.sum_sdiff (f := f) hsubm

  have hA :
      A.sum f =
        F (r + 1) n - F (r + 1) g := by
    rw [F_reciprocal_sum hn,
        F_reciprocal_sum hg]
    change A.sum f =
      n.divisors.sum f - g.divisors.sum f
    change A.sum f + g.divisors.sum f =
      n.divisors.sum f at hsumA
    linarith only [hsumA]

  have hB :
      B.sum f =
        F (r + 1) m - F (r + 1) g := by
    rw [F_reciprocal_sum hm,
        F_reciprocal_sum hg]
    change B.sum f =
      m.divisors.sum f - g.divisors.sum f
    change B.sum f + g.divisors.sum f =
      m.divisors.sum f at hsumB
    linarith only [hsumB]

  -- Exclusive divisor sets are disjoint.

  have hdis : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro d hdA hdB

    have ha := Finset.mem_sdiff.mp hdA
    have hb := Finset.mem_sdiff.mp hdB

    have hdn :=
      (Nat.mem_divisors.mp ha.1).1

    have hdm :=
      (Nat.mem_divisors.mp hb.1).1

    exact ha.2
      (Nat.mem_divisors.mpr
        ⟨Nat.dvd_gcd hdn hdm, hg.ne'⟩)

  -- Every exclusive divisor exceeds r.

  have hlarge :
      ∀ d ∈ A ∪ B, r < d := by
    intro d hd
    by_contra hh

    have hdr : d ≤ r := by omega

    have hagree :=
      collision_agree_below_exponent
        r n m d hn hm hdr h

    rcases Finset.mem_union.mp hd
      with hd | hd

    · have ha := Finset.mem_sdiff.mp hd

      have hdn :=
        (Nat.mem_divisors.mp ha.1).1

      have hdm := hagree.mp hdn

      exact ha.2
        (Nat.mem_divisors.mpr
          ⟨Nat.dvd_gcd hdn hdm, hg.ne'⟩)

    · have hb := Finset.mem_sdiff.mp hd

      have hdm :=
        (Nat.mem_divisors.mp hb.1).1

      have hdn := hagree.mpr hdm

      exact hb.2
        (Nat.mem_divisors.mpr
          ⟨Nat.dvd_gcd hdn hdm, hg.ne'⟩)

  have hupper :
      ∀ d ∈ A ∪ B, d ≤ r + (n + m) := by
    intro d hd

    rcases Finset.mem_union.mp hd
      with hd | hd

    · have hd' :=
        (Finset.mem_sdiff.mp hd).1

      have hle :=
        Nat.le_of_dvd hn
          (Nat.mem_divisors.mp hd').1

      omega

    · have hd' :=
        (Finset.mem_sdiff.mp hd).1

      have hle :=
        Nat.le_of_dvd hm
          (Nat.mem_divisors.mp hd').1

      omega

  -- Upper bound for the combined divisor tail.

  have htail :=
    reciprocal_tail_lt
      r r (n + m) (A ∪ B)
      hr le_rfl hlarge hupper

  change (A ∪ B).sum f <
    1 / (r : ℚ)^(r + 1) at htail

  rw [Finset.sum_union hdis] at htail

  -- The gcd is a proper divisor.

  have hinc :=
    collision_incomparable hn hm hne h

  have hgn : g ≠ n := by
    intro he
    apply hinc.1
    rw [← he]
    exact hgd_m

  have hgap :
      F (r + 1) g < F (r + 1) n :=
    F_lt_of_dvd hg hn hgd_n hgn

  -- The common value belongs to the gcd grid.

  obtain ⟨c, _, _, hc⟩ :=
    collision_gcd_grid
      (r + 1) n m (by omega)
      hn hm hne h

  change F (r + 1) n =
    (c : ℚ) / (g : ℚ)^(r + 1) at hc

  have hp :
      (0 : ℚ) < (g : ℚ)^(r + 1) := by
    positivity

  rw [hc] at hgap
  unfold F at hgap

  have hscq :
      (sigma (r + 1) g : ℚ) < (c : ℚ) := by
    by_contra hnot

    have hle :
        (c : ℚ) ≤
          (sigma (r + 1) g : ℚ) :=
      le_of_not_gt hnot

    have hh :=
      div_le_div_of_nonneg_right hle hp.le

    linarith only [hgap, hh]

  have hsc :
      sigma (r + 1) g < c := by
    exact_mod_cast hscq

  have hsc1 :
      (sigma (r + 1) g : ℚ) + 1 ≤
        (c : ℚ) := by
    exact_mod_cast
      (show sigma (r + 1) g + 1 ≤ c by omega)

  -- Minimum positive gap.

  have hgap' :
      (1 : ℚ) / (g : ℚ)^(r + 1) ≤
        F (r + 1) n - F (r + 1) g := by
    calc
      (1 : ℚ) / (g : ℚ)^(r + 1) ≤
          ((c : ℚ) -
            (sigma (r + 1) g : ℚ)) /
              (g : ℚ)^(r + 1) := by
        apply div_le_div_of_nonneg_right
          _ hp.le
        linarith only [hsc1]
      _ = F (r + 1) n -
          F (r + 1) g := by
        rw [hc, F, sub_div]

  have htwice :
      (1 : ℚ) / (g : ℚ)^(r + 1) +
      1 / (g : ℚ)^(r + 1) =
      2 / (g : ℚ)^(r + 1) := by
    ring

  have hfinal :
      (2 : ℚ) / (g : ℚ)^(r + 1) <
      1 / (r : ℚ)^(r + 1) := by
    rw [← htwice]
    linarith only [htail, hA, hB, hgap', h]

  have hrp :
      (0 : ℚ) < (r : ℚ)^(r + 1) := by
    positivity

  have hf :=
    (div_lt_div_iff₀ hp hrp).mp hfinal

  have hf' :
      (2 : ℚ) * (r : ℚ)^(r + 1) <
        (g : ℚ)^(r + 1) := by
    simpa only [one_mul] using hf

  exact_mod_cast hf'

#print axioms collision_gcd_power_lower_bound

end MathLab.A001157


namespace MathLab.A001157

open scoped BigOperators

def geo (x : ℚ) (N : ℕ) : ℚ :=
  ∑ j ∈ Finset.range N, x^j

theorem geo_succ (x : ℚ) (N : ℕ) :
    geo x (N+1) = geo x N + x^N := by
  exact Finset.sum_range_succ _ _

theorem geo_add (x : ℚ) (a b : ℕ) :
    geo x (a+b) =
      geo x a + x^a * geo x b := by
  induction b with
  | zero =>
      simp [geo]
  | succ b ih =>
      rw [show a + b.succ = (a+b)+1 by omega,
        geo_succ, ih, geo_succ, pow_add]
      ring

theorem geo_block (x : ℚ) (a b : ℕ) :
    geo x (a*b) =
      geo x a * geo (x^a) b := by
  induction b with
  | zero =>
      simp [geo]
  | succ b ih =>
      rw [Nat.mul_succ, geo_add, ih,
        geo_succ, pow_mul]
      ring

theorem F_prime_geo
    (k p e : ℕ) (hp : Nat.Prime p) :
    F k (p^e) =
      geo ((p : ℚ)^k) (e+1) /
        ((p : ℚ)^k)^e := by

  have hs :
      sigma k (p^e) =
        (Finset.range (e+1)).sum
          (fun j => p^(j*k)) := by
    simpa only [sigma,
      ArithmeticFunction.sigma_apply] using
      (ArithmeticFunction.sigma_apply_prime_pow
        (k := k) (i := e) hp)

  simp only [F, geo, hs, Nat.cast_sum,
    Nat.cast_pow, ← pow_mul, Nat.mul_comm]

-- Local exponent lifting identity.

theorem F_lift_local
    (d t p e : ℕ)
    (hp : Nat.Prime p) :
    F d (p^((t+1)*e+t)) =
      F d (p^t) *
        F (d*(t+1)) (p^e) := by

  rw [F_prime_geo d p ((t+1)*e+t) hp,
      F_prime_geo d p t hp,
      F_prime_geo (d*(t+1)) p e hp]

  have hG :
      geo ((p : ℚ)^d) ((t+1)*e+t+1) =
        geo ((p : ℚ)^d) (t+1) *
        geo ((p : ℚ)^(d*(t+1))) (e+1) := by
    rw [show (t+1)*e+t+1 =
      (t+1)*(e+1) by ring]
    rw [geo_block, pow_mul]

  have hP :
      ((p : ℚ)^d)^((t+1)*e+t) =
        ((p : ℚ)^d)^t *
        ((p : ℚ)^(d*(t+1)))^e := by
    rw [show (t+1)*e+t =
      t+(t+1)*e by ring]
    simp only [pow_add, pow_mul]

  rw [hG, hP, div_mul_div_comm]

-- Products of prime powers.

def pprod (s : Finset ℕ)
    (a : ℕ → ℕ) : ℕ :=
  ∏ p ∈ s, p^(a p)

theorem pprod_pos
    (s : Finset ℕ) (a : ℕ → ℕ)
    (hs : ∀ p ∈ s, Nat.Prime p) :
    0 < pprod s a := by
  unfold pprod
  apply Finset.prod_pos
  intro p hp
  exact pow_pos (hs p hp).pos _

theorem F_pprod
    (k : ℕ) (s : Finset ℕ)
    (a : ℕ → ℕ)
    (hs : ∀ p ∈ s, Nat.Prime p) :
    F k (pprod s a) =
      ∏ p ∈ s, F k (p^(a p)) := by

  classical
  induction s using Finset.induction_on with
  | empty =>
      simp [pprod, F_one]
  | @insert p s hps ih =>

      have hp : Nat.Prime p :=
        hs p (Finset.mem_insert_self _ _)

      have hs' : ∀ q ∈ s, Nat.Prime q := by
        intro q hq
        exact hs q (Finset.mem_insert_of_mem hq)

      have hc :
          Nat.Coprime (p^(a p))
            (pprod s a) := by
        unfold pprod
        apply Nat.coprime_prod_right_iff.mpr
        intro q hq

        have hpq : p ≠ q := by
          intro he
          exact hps (he ▸ hq)

        exact Nat.coprime_pow_primes
          (a p) (a q) hp (hs' q hq) hpq

      simp only [pprod, Finset.prod_insert hps]
      change F k (p^(a p) * pprod s a) =
        F k (p^(a p)) * ∏ q ∈ s, F k (q^(a q))
      rw [F_mul hc, ih hs']

-- Factorization over any covering prime set.

theorem pprod_cover
    (n : ℕ) (s : Finset ℕ)
    (hn : 0 < n)
    (hsub : n.primeFactors ⊆ s) :
    pprod s (fun p => n.factorization p) = n := by

  calc
    pprod s (fun p => n.factorization p) =
        pprod n.primeFactors
          (fun p => n.factorization p) := by

      unfold pprod
      symm
      apply Finset.prod_subset hsub
      intro p _ hnp

      have hz : n.factorization p = 0 := by
        by_contra hne

        have hmem :
            p ∈ n.factorization.support :=
          Finsupp.mem_support_iff.mpr hne

        exact hnp
          (by simpa only
            [Nat.support_factorization] using hmem)

      simp [hz]

    _ = n :=
      (Nat.prod_primeFactors_pow_factorization
        hn.ne').symm

-- Algebraic expression for the lifted number.

theorem pprod_lift
    (s : Finset ℕ) (a : ℕ → ℕ)
    (t : ℕ) :
    pprod s (fun p => (t+1)*a p+t) =
      pprod s (fun _ => t) *
        (pprod s a)^(t+1) := by

  unfold pprod
  rw [← Finset.prod_pow,
      ← Finset.prod_mul_distrib]

  apply Finset.prod_congr rfl
  intro p _

  rw [← pow_mul, ← pow_add]

  congr 1
  ring

-- Positive exponents determine the prime support.

theorem pprod_support
    (s : Finset ℕ) (a : ℕ → ℕ)
    (hs : ∀ p ∈ s, Nat.Prime p)
    (ha : ∀ p ∈ s, 0 < a p) :
    (pprod s a).primeFactors = s := by

  classical
  induction s using Finset.induction_on with
  | empty =>
      simp [pprod]
  | @insert p s hps ih =>

      have hp : Nat.Prime p :=
        hs p (Finset.mem_insert_self _ _)

      have hap : 0 < a p :=
        ha p (Finset.mem_insert_self _ _)

      have hs' : ∀ q ∈ s, Nat.Prime q := by
        intro q hq
        exact hs q (Finset.mem_insert_of_mem hq)

      have ha' : ∀ q ∈ s, 0 < a q := by
        intro q hq
        exact ha q (Finset.mem_insert_of_mem hq)

      simp only [pprod, Finset.prod_insert hps]

      change
        (p^(a p) * pprod s a).primeFactors =
          insert p s

      rw [Nat.primeFactors_mul
            (pow_ne_zero _ hp.ne_zero)
            (pprod_pos s a hs').ne',
          Nat.primeFactors_prime_pow hap.ne' hp,
          ih hs' ha']

      simp

-- Global lifting identity.

theorem F_lift_prod
    (d t : ℕ) (s : Finset ℕ)
    (a : ℕ → ℕ)
    (hs : ∀ p ∈ s, Nat.Prime p) :
    F d (pprod s (fun p => (t+1)*a p+t)) =
      F d (pprod s (fun _ => t)) *
        F (d*(t+1)) (pprod s a) := by

  rw [F_pprod d s
        (fun p => (t+1)*a p+t) hs,
      F_pprod d s (fun _ => t) hs,
      F_pprod (d*(t+1)) s a hs,
      ← Finset.prod_mul_distrib]

  apply Finset.prod_congr rfl
  intro p hp

  exact F_lift_local d t p (a p) (hs p hp)

-- Every collision at a composite exponent
-- lifts to a collision with identical prime support.

theorem collision_lift
    (d t n m : ℕ)
    (ht : 0 < t)
    (hn : 0 < n)
    (hm : 0 < m)
    (hne : n ≠ m)
    (h : F (d*(t+1)) n =
         F (d*(t+1)) m) :
    ∃ N M : ℕ,
      0 < N ∧ 0 < M ∧ N ≠ M ∧
      N.primeFactors = M.primeFactors ∧
      F d N = F d M := by

  let s := n.primeFactors ∪ m.primeFactors

  have hs : ∀ p ∈ s, Nat.Prime p := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · exact (Nat.mem_primeFactors.mp hp).1
    · exact (Nat.mem_primeFactors.mp hp).1

  have hns : n.primeFactors ⊆ s :=
    Finset.subset_union_left

  have hms : m.primeFactors ⊆ s :=
    Finset.subset_union_right

  let N := pprod s
    (fun p => (t+1)*n.factorization p+t)

  let M := pprod s
    (fun p => (t+1)*m.factorization p+t)

  let B := pprod s (fun _ => t)

  have hN : 0 < N :=
    pprod_pos _ _ hs

  have hM : 0 < M :=
    pprod_pos _ _ hs

  have hB : 0 < B :=
    pprod_pos _ _ hs

  have hna :
      pprod s (fun p => n.factorization p) = n :=
    pprod_cover n s hn hns

  have hma :
      pprod s (fun p => m.factorization p) = m :=
    pprod_cover m s hm hms

  have hNr : N = B * n^(t+1) := by
    dsimp [N, B]
    rw [pprod_lift, hna]

  have hMr : M = B * m^(t+1) := by
    dsimp [M, B]
    rw [pprod_lift, hma]

  have hNM : N ≠ M := by
    intro heq

    rw [hNr, hMr] at heq

    have hp :
        n^(t+1) = m^(t+1) :=
      mul_left_cancel₀ hB.ne' heq

    apply hne
    apply Nat.dvd_antisymm

    · apply base_dvd_of_power_dvd
        (k := t+1) (by omega) hn
      rw [hp]

    · apply base_dvd_of_power_dvd
        (k := t+1) (by omega) hm
      rw [hp]

  have hSN : N.primeFactors = s :=
    pprod_support _ _ hs
      (by
        intro p _
        omega)

  have hSM : M.primeFactors = s :=
    pprod_support _ _ hs
      (by
        intro p _
        omega)

  have hFN :
      F d N = F d B * F (d*(t+1)) n := by
    dsimp [N, B]
    rw [F_lift_prod _ _ _ _ hs, hna]

  have hFM :
      F d M = F d B * F (d*(t+1)) m := by
    dsimp [M, B]
    rw [F_lift_prod _ _ _ _ hs, hma]

  refine ⟨N, M, hN, hM, hNM,
    hSN.trans hSM.symm, ?_⟩

  rw [hFN, hFM, h]

-- Main reduction:
-- all prime exponents suffice for Sun's conjecture.

theorem SunConjecture_iff_prime_exponents :
    SunConjecture ↔
      ∀ p n m : ℕ,
        Nat.Prime p →
        0 < n → 0 < m →
        F p n = F p m → n = m := by

  rw [SunConjecture_iff_injective]

  constructor

  · intro h p n m hp hn hm heq
    exact h p n m hp.two_le hn hm heq

  · intro h k n m hk hn hm heq

    obtain ⟨p, hp, hpk⟩ :=
      Nat.exists_prime_and_dvd
        (show k ≠ 1 by omega)

    obtain ⟨u, hu⟩ := hpk

    have hu0 : u ≠ 0 := by
      intro hz
      subst u
      simp at hu
      omega

    obtain ⟨t, rfl⟩ :=
      Nat.exists_eq_succ_of_ne_zero hu0

    rw [hu] at heq

    by_cases ht : t = 0

    · subst t
      have heq' : F p n = F p m := by
        simpa using heq
      exact h p n m hp hn hm heq'

    · by_contra hne

      obtain ⟨N, M, hN, hM, hNM, _, hF⟩ :=
        collision_lift p t n m
          (by omega) hn hm hne heq

      exact hNM (h p N M hp hN hM hF)

#print axioms geo_succ
#print axioms geo_add
#print axioms geo_block
#print axioms F_prime_geo
#print axioms F_lift_local
#print axioms pprod_pos
#print axioms F_pprod
#print axioms pprod_cover
#print axioms pprod_lift
#print axioms pprod_support
#print axioms F_lift_prod
#print axioms collision_lift
#print axioms SunConjecture_iff_prime_exponents

end MathLab.A001157


namespace MathLab.A001157

-- Exact cancellation constraint.

theorem collision_quotient_pow_dvd_sigma
    (k n m : ℕ)
    (hk : 2 ≤ k)
    (hn : 0 < n)
    (hm : 0 < m)
    (hne : n ≠ m)
    (h : F k n = F k m) :
    (n / Nat.gcd n m)^k ∣ sigma k n := by

  let g := Nat.gcd n m
  let a := n / g

  have hgd : g ∣ n :=
    Nat.gcd_dvd_left n m

  have hg : 0 < g :=
    Nat.pos_of_dvd_of_pos hgd hn

  have hna : g * a = n :=
    Nat.mul_div_cancel' hgd

  obtain ⟨c, _, _, hc⟩ :=
    collision_gcd_grid k n m hk hn hm hne h

  change F k n = (c : ℚ) / (g : ℚ)^k at hc

  have hpn : (n : ℚ)^k ≠ 0 := by positivity
  have hpg : (g : ℚ)^k ≠ 0 := by positivity

  have hq :
      (sigma k n : ℚ) * (g : ℚ)^k =
        (c : ℚ) * (n : ℚ)^k := by
    unfold F at hc
    exact (div_eq_div_iff hpn hpg).mp hc

  have heq :
      sigma k n * g^k = c * n^k := by
    exact_mod_cast hq

  have hp : n^k = g^k * a^k := by
    rw [← hna, mul_pow]

  rw [hp] at heq

  have hscaled :
      g^k * sigma k n =
        g^k * (a^k * c) := by
    simpa only [mul_assoc, mul_left_comm, mul_comm]
      using heq

  change a^k ∣ sigma k n

  exact ⟨c,
    mul_left_cancel₀
      (pow_ne_zero k hg.ne') hscaled⟩

-- A collision requires full prime-power cancellation.

theorem collision_requires_prime_power_cancellation
    (k n m : ℕ)
    (hk : 2 ≤ k)
    (hn : 0 < n)
    (hm : 0 < m)
    (hne : n ≠ m)
    (h : F k n = F k m) :
    ∃ p : ℕ,
      Nat.Prime p ∧ p ∣ n ∧
        p^k ∣ sigma k n := by

  let g := Nat.gcd n m
  let a := n / g

  have hgd : g ∣ n :=
    Nat.gcd_dvd_left n m

  have hgm : g ∣ m :=
    Nat.gcd_dvd_right n m

  have hna : g * a = n :=
    Nat.mul_div_cancel' hgd

  have hinc :=
    collision_incomparable hn hm hne h

  have ha : a ≠ 1 := by
    intro he

    have hng : n = g := by
      simpa only [he, mul_one] using hna.symm

    have hd : n ∣ m := by
      rw [hng]
      exact hgm

    exact hinc.1 hd

  obtain ⟨p, hp, hpa⟩ :=
    Nat.exists_prime_and_dvd ha

  have han : a ∣ n := by
    refine ⟨g, ?_⟩
    simpa only [mul_comm] using hna.symm

  have hs : a^k ∣ sigma k n :=
    collision_quotient_pow_dvd_sigma
      k n m hk hn hm hne h

  exact ⟨p, hp,
    dvd_trans hpa han,
    dvd_trans
      (pow_dvd_pow_of_dvd hpa k)
      hs⟩

-- General sufficient condition for uniqueness.

theorem solitary_of_no_prime_power_cancellation
    (k n m : ℕ)
    (hk : 2 ≤ k)
    (hn : 0 < n)
    (hm : 0 < m)
    (hs : ∀ p : ℕ,
      Nat.Prime p → p ∣ n →
      ¬ p^k ∣ sigma k n)
    (h : F k n = F k m) :
    n = m := by

  by_contra hne

  obtain ⟨p, hp, hpn, hps⟩ :=
    collision_requires_prime_power_cancellation
      k n m hk hn hm hne h

  exact hs p hp hpn hps

-- Squarefree cancellation is insufficient
-- to produce a collision.

theorem squarefree_cancellation_solitary
    (k n m : ℕ)
    (hk : 2 ≤ k)
    (hn : 0 < n)
    (hm : 0 < m)
    (hs : Squarefree
      (Nat.gcd (n^k) (sigma k n)))
    (h : F k n = F k m) :
    n = m := by

  apply solitary_of_no_prime_power_cancellation
    k n m hk hn hm _ h

  intro p hp hpn hd

  have hpkn : p^k ∣ n^k :=
    pow_dvd_pow_of_dvd hpn k

  have hg :
      p^k ∣ Nat.gcd (n^k) (sigma k n) :=
    Nat.dvd_gcd hpkn hd

  have hsq : p^2 ∣ p^k := by
    refine ⟨p^(k-2), ?_⟩
    rw [← pow_add]
    congr 1
    omega

  have hbad :
      p*p ∣ Nat.gcd (n^k) (sigma k n) := by
    simpa only [pow_two] using
      dvd_trans hsq hg

  exact
    (Nat.squarefree_iff_prime_squarefree.mp hs)
      p hp hbad

-- Explicit infinite family:
-- twice an odd prime is solitary at k = 2.

theorem twice_odd_prime_solitary
    (p m : ℕ)
    (hp : Nat.Prime p)
    (hpgt : 2 < p)
    (hm : 0 < m)
    (h : F 2 (2*p) = F 2 m) :
    2*p = m := by

  have hpp := hp.pos

  have hc : Nat.Coprime 2 p := by
    simpa only [pow_one] using
      (Nat.coprime_pow_primes
        1 1 Nat.prime_two hp
        (show 2 ≠ p by omega))

  have hsp : sigma 2 p = 1+p^2 := by
    have hh :
        sigma 2 (p^1) =
          (Finset.range (1+1)).sum
            (fun j => p^(j*2)) := by
      simpa only [sigma,
        ArithmeticFunction.sigma_apply] using
        (ArithmeticFunction.sigma_apply_prime_pow
          (k := 2) (i := 1) hp)
    simpa [Finset.sum_range_succ] using hh

  have hs2 : sigma 2 2 = 5 := by decide

  have hs : sigma 2 (2*p) = 5*(1+p^2) := by
    rw [sigma_mul hc, hs2, hsp]

  apply solitary_of_no_prime_power_cancellation
    2 (2*p) m (by decide)
    (by positivity) hm _ h

  intro q hq hqd hbad

  rw [hs] at hbad

  rcases hq.dvd_mul.mp hqd with hq2 | hqp

  · have heq : q = 2 :=
      (Nat.prime_dvd_prime_iff_eq
        hq Nat.prime_two).mp hq2

    subst q

    have hodd : ¬ 2 ∣ p := by
      intro hd
      have hh :=
        (Nat.prime_dvd_prime_iff_eq
          Nat.prime_two hp).mp hd
      omega

    let t := p / 2

    have he : p = 2*t+1 := by
      dsimp [t]
      omega

    have hf :
        5*(1+p^2) =
          4*(5*t^2+5*t+2)+2 := by
      rw [he]
      ring

    change 4 ∣ 5*(1+p^2) at hbad
    rw [hf] at hbad

    omega

  · have heq : q = p :=
      (Nat.prime_dvd_prime_iff_eq
        hq hp).mp hqp

    subst q

    have hcop :
        Nat.Coprime (p^2) (1+p^2) := by
      simpa only [pow_one, hsp] using
        (prime_power_fraction_coprime
          (k := 2) (p := p) (e := 1)
          (by decide) hp)

    have hd : p^2 ∣ 5 :=
      hcop.dvd_of_dvd_mul_right hbad

    have hle : p^2 ≤ 5 :=
      Nat.le_of_dvd (by decide) hd

    have h3 : 3 ≤ p := by omega

    have h9 : 3*3 ≤ p*p :=
      Nat.mul_le_mul h3 h3

    rw [pow_two] at hle

    omega

#print axioms collision_quotient_pow_dvd_sigma
#print axioms collision_requires_prime_power_cancellation
#print axioms solitary_of_no_prime_power_cancellation
#print axioms squarefree_cancellation_solitary
#print axioms twice_odd_prime_solitary

end MathLab.A001157

namespace MathLab.A001157

-- Verified in owner-local Lean run, 2026-11-29; see checkpoint ledger.
-- Primes congruent to 3 mod 4 cannot divide a square plus one.
theorem mod4three_not_dvd_one_add_sq
    (q x : ℕ) (hq : Nat.Prime q)
    (h3 : q % 4 = 3) :
    ¬ q ∣ 1 + x^2 := by
  let : Fact (Nat.Prime q) := ⟨hq⟩
  intro hd
  have hz :=
    (ZMod.natCast_eq_zero_iff (1+x^2) q).2 hd
  push_cast at hz
  have hs : IsSquare (-1 : ZMod q) := by
    refine ⟨(x : ZMod q), ?_⟩
    linear_combination -hz
  exact (ZMod.exists_sq_eq_neg_one_iff.mp hs) h3

def geoNat (x L : ℕ) : ℕ :=
  ∑ j ∈ Finset.range L, x^j

theorem geoNat_add (x a b : ℕ) :
    geoNat x (a+b) =
      geoNat x a + x^a * geoNat x b := by
  induction b with
  | zero => simp [geoNat]
  | succ b ih =>
      have hsucc (L : ℕ) :
          geoNat x (L+1) = geoNat x L + x^L :=
        Finset.sum_range_succ _ _
      rw [show a + b.succ = (a+b)+1 by omega,
        hsucc, ih, hsucc, pow_add]
      ring

theorem mod4three_not_dvd_geo_square
    (q x t : ℕ) (hq : Nat.Prime q)
    (h3 : q % 4 = 3) :
    ¬ q ∣ geoNat (x^2) (2^t) := by
  induction t with
  | zero =>
      intro hd
      have hh : q ∣ 1 := by simpa [geoNat] using hd
      exact hq.ne_one (Nat.eq_one_of_dvd_one hh)
  | succ t ih =>
      rw [pow_succ (2 : ℕ) t, mul_two, geoNat_add]
      have he :
          geoNat (x^2) (2^t) +
            (x^2)^(2^t) * geoNat (x^2) (2^t) =
          geoNat (x^2) (2^t) *
            (1 + (x^(2^t))^2) := by
        have hp : (x^2)^(2^t) = (x^(2^t))^2 := by
          rw [← pow_mul, ← pow_mul, Nat.mul_comm 2]
        rw [hp]
        ring
      rw [he]
      intro hd
      rcases hq.dvd_mul.mp hd with h | h
      · exact ih h
      · exact mod4three_not_dvd_one_add_sq
          q (x^(2^t)) hq h3 h

theorem mod4three_not_dvd_sigma_mersenne
    (q p k e t : ℕ)
    (hq : Nat.Prime q) (hp : Nat.Prime p)
    (h3 : q % 4 = 3)
    (he : e+1 = 2^t) :
    ¬ q ∣ sigma (2*k) (p^e) := by
  have hs :
      sigma (2*k) (p^e) =
        (Finset.range (e+1)).sum
          (fun j => p^(j*(2*k))) := by
    simpa only [sigma, ArithmeticFunction.sigma_apply] using
      (ArithmeticFunction.sigma_apply_prime_pow
        (k := 2*k) (i := e) hp)
  have heq :
      sigma (2*k) (p^e) =
        geoNat ((p^k)^2) (2^t) := by
    rw [hs, he]
    unfold geoNat
    apply Finset.sum_congr rfl
    intro j _
    simp only [← pow_mul]
    congr 1
    ring
  rw [heq]
  exact mod4three_not_dvd_geo_square q (p^k) t hq h3

theorem mod4three_not_dvd_sigma_pprod
    (q k : ℕ) (s : Finset ℕ) (a : ℕ → ℕ)
    (hq : Nat.Prime q) (h3 : q % 4 = 3)
    (hs : ∀ p ∈ s, Nat.Prime p)
    (hex : ∀ p ∈ s, ∃ t : ℕ, a p+1 = 2^t) :
    ¬ q ∣ sigma (2*k) (pprod s a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      intro hd
      have hh : q ∣ 1 := by
        simpa [pprod, sigma] using hd
      exact hq.ne_one (Nat.eq_one_of_dvd_one hh)
  | @insert p s hps ih =>
      have hp : Nat.Prime p :=
        hs p (Finset.mem_insert_self _ _)
      have hs' : ∀ r ∈ s, Nat.Prime r := by
        intro r hr
        exact hs r (Finset.mem_insert_of_mem hr)
      have hex' : ∀ r ∈ s, ∃ t : ℕ, a r+1 = 2^t := by
        intro r hr
        exact hex r (Finset.mem_insert_of_mem hr)
      obtain ⟨t, ht⟩ := hex p (Finset.mem_insert_self _ _)
      have hc :
          Nat.Coprime (p^(a p)) (pprod s a) := by
        unfold pprod
        apply Nat.coprime_prod_right_iff.mpr
        intro r hr
        have hpr : p ≠ r := by
          intro he
          exact hps (he ▸ hr)
        exact Nat.coprime_pow_primes
          (a p) (a r) hp (hs' r hr) hpr
      simp only [pprod, Finset.prod_insert hps]
      change ¬ q ∣ sigma (2*k) (p^(a p) * pprod s a)
      rw [sigma_mul hc]
      intro hd
      rcases hq.dvd_mul.mp hd with hd | hd
      · exact mod4three_not_dvd_sigma_mersenne
          q p k (a p) t hq hp h3 ht hd
      · exact ih hs' hex' hd

-- Main partial theorem, against arbitrary positive m.
theorem mersenne_exponents_mod4three_solitary
    (k n m : ℕ)
    (hk : 0 < k) (hn : 0 < n) (hm : 0 < m)
    (h3 : ∀ p ∈ n.primeFactors, p % 4 = 3)
    (hex : ∀ p ∈ n.primeFactors,
      ∃ t : ℕ, n.factorization p+1 = 2^t)
    (h : F (2*k) n = F (2*k) m) :
    n = m := by
  apply solitary_of_no_prime_power_cancellation
    (2*k) n m (by omega) hn hm _ h
  intro q hq hqn hbad
  have hqmem : q ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hq, hqn, hn.ne'⟩
  have hs : ∀ p ∈ n.primeFactors, Nat.Prime p := by
    intro p hp
    exact (Nat.mem_primeFactors.mp hp).1
  have hnot := mod4three_not_dvd_sigma_pprod
    q k n.primeFactors (fun p => n.factorization p)
    hq (h3 q hqmem) hs hex
  have hcover :
      pprod n.primeFactors (fun p => n.factorization p) = n :=
    pprod_cover n n.primeFactors hn (by intro p hp; exact hp)
  rw [hcover] at hnot
  apply hnot
  exact dvd_trans (dvd_pow_self q (by omega : 2*k ≠ 0)) hbad

#print axioms mod4three_not_dvd_one_add_sq
#print axioms geoNat_add
#print axioms mod4three_not_dvd_geo_square
#print axioms mod4three_not_dvd_sigma_mersenne
#print axioms mod4three_not_dvd_sigma_pprod
#print axioms mersenne_exponents_mod4three_solitary

end MathLab.A001157

namespace MathLab.A001157

-- Owner-local verified checkpoint. The sum of reciprocal odd squares is strictly below 5/4.
theorem odd_square_range_bound (N : ℕ) :
    (Finset.range (N+1)).sum
      (fun j => (1 : ℚ) / (2*(j : ℚ)+1)^2) ≤
      5/4 - 1/(4*((N : ℚ)+1)) := by
  induction N with
  | zero => norm_num [Finset.sum_range_succ]
  | succ N ih =>
      rw [show N.succ+1 = (N+1)+1 by omega,
        Finset.sum_range_succ]
      have hN : (0 : ℚ) ≤ (N : ℚ) := by positivity
      let x : ℚ := (N : ℚ)+1
      have hx : 0 < x := by dsimp [x]; linarith
      have hy : 0 < x+1 := by linarith
      have hz : 0 < 2*x+1 := by linarith
      have hden : 4*x*(x+1) ≤ (2*x+1)^2 := by
        nlinarith only []
      have hstep :
          (1 : ℚ)/(2*x+1)^2 ≤
            1/(4*x) - 1/(4*(x+1)) := by
        calc
          (1 : ℚ)/(2*x+1)^2 ≤
              1/(4*x*(x+1)) := by
            apply (div_le_div_iff₀
              (pow_pos hz 2) (by positivity)).2
            simpa only [one_mul] using hden
          _ = 1/(4*x) - 1/(4*(x+1)) := by
            field_simp [hx.ne', hy.ne']
            ring
      change (Finset.range (N+1)).sum
        (fun j => (1 : ℚ)/(2*(j : ℚ)+1)^2) ≤
          5/4 - 1/(4*x) at ih
      push_cast
      change (Finset.range (N+1)).sum
        (fun j => (1 : ℚ)/(2*(j : ℚ)+1)^2) +
          1/(2*x+1)^2 ≤ 5/4 - 1/(4*(x+1))
      linarith only [ih, hstep]

theorem odd_F_two_lt_five_fourths
    (n : ℕ) (hn : 0 < n) (hodd : ¬ 2 ∣ n) :
    F 2 n < (5 : ℚ)/4 := by
  let S := (Finset.range (n+1)).image (fun j : ℕ => 2*j+1)
  have hsub : n.divisors ⊆ S := by
    intro d hd
    have hdn := (Nat.mem_divisors.mp hd).1
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdn hn
    have hdle : d ≤ n := Nat.le_of_dvd hn hdn
    have hdo : ¬ 2 ∣ d := fun h => hodd (dvd_trans h hdn)
    have hmod : d % 2 = 1 := by omega
    apply Finset.mem_image.mpr
    refine ⟨d/2, Finset.mem_range.mpr (by omega), ?_⟩
    omega
  rw [F_reciprocal_sum hn]
  have hsum :
      n.divisors.sum (fun d => (1 : ℚ)/(d : ℚ)^2) ≤
        S.sum (fun d => (1 : ℚ)/(d : ℚ)^2) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro d _ _
    positivity
  have himage :
      S.sum (fun d => (1 : ℚ)/(d : ℚ)^2) =
        (Finset.range (n+1)).sum
          (fun j => (1 : ℚ)/(2*(j : ℚ)+1)^2) := by
    unfold S
    rw [Finset.sum_image]
    · push_cast
      rfl
    · intro a _ b _ hab
      change 2*a+1 = 2*b+1 at hab
      omega
  rw [himage] at hsum
  have hb := odd_square_range_bound n
  have hpos : (0 : ℚ) < 1/(4*((n : ℚ)+1)) := by positivity
  linarith only [hsum, hb, hpos]

theorem even_F_two_ge_five_fourths
    (n : ℕ) (hn : 0 < n) (heven : 2 ∣ n) :
    (5 : ℚ)/4 ≤ F 2 n := by
  have htwo : F 2 2 = (5 : ℚ)/4 := by
    have hs : sigma 2 2 = 5 := by decide
    norm_num [F, hs]
  rw [← htwo]
  by_cases h : (2 : ℕ) = n
  · rw [h]
  · exact le_of_lt (F_lt_of_dvd (by decide) hn heven h)

theorem collision_parity
    (k n m : ℕ)
    (hk : 2 ≤ k) (hn : 0 < n) (hm : 0 < m)
    (h : F k n = F k m) :
    2 ∣ n ↔ 2 ∣ m := by
  by_cases h2 : k = 2
  · subst k
    constructor
    · intro he
      by_contra ho
      have ha := even_F_two_ge_five_fourths n hn he
      have hb := odd_F_two_lt_five_fourths m hm ho
      linarith only [ha, hb, h]
    · intro he
      by_contra ho
      have ha := even_F_two_ge_five_fourths m hm he
      have hb := odd_F_two_lt_five_fourths n hn ho
      linarith only [ha, hb, h]
  · have he : k-1+1 = k := by omega
    apply collision_agree_below_exponent (k-1) n m 2
      hn hm (by omega)
    rw [he]
    exact h

#print axioms odd_square_range_bound
#print axioms odd_F_two_lt_five_fourths
#print axioms even_F_two_ge_five_fourths
#print axioms collision_parity

end MathLab.A001157

namespace MathLab.A001157

-- DRAFT: one-step transfers between two distinct primes.
theorem geo_shift (x : ℚ) (a : ℕ) :
    geo x (a+1) = 1+x*geo x a := by
  rw [show a+1 = 1+a by omega, geo_add]
  simp [geo]

theorem geo_positive (x : ℚ) (a : ℕ) (hx : 0 < x) :
    0 < geo x (a+1) := by
  have h : 0 ≤ geo x a := by
    unfold geo
    exact Finset.sum_nonneg (fun i _ => pow_nonneg hx.le i)
  rw [geo_shift]
  positivity

theorem prime_step_factor (k p a : ℕ) (hp : Nat.Prime p) :
    F k (p^(a+1)) =
      F k (p^a) *
        (1 + 1 / (((p : ℚ)^k) * geo ((p : ℚ)^k) (a+1))) := by
  let x : ℚ := (p : ℚ)^k
  have hp0 := hp.pos
  have hx : 0 < x := by dsimp [x]; positivity
  have hg := geo_positive x a hx
  rw [F_prime_geo k p (a+1) hp, F_prime_geo k p a hp]
  change geo x (a+1+1) / x^(a+1) =
    geo x (a+1) / x^a * (1 + 1/(x*geo x (a+1)))
  rw [geo_shift x (a+1), pow_succ]
  (field_simp [hx.ne', hg.ne']; ring)

-- Exact equivalence with repunit equality (Goormaghtigh equation).
theorem adjacent_prime_swap_iff_repunit
    (k p q a b : ℕ)
    (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hpq : p ≠ q) :
    F k (p^(a+1)*q^b) = F k (p^a*q^(b+1)) ↔
      geo ((p : ℚ)^k) (a+2) =
        geo ((q : ℚ)^k) (b+2) := by
  have hc1 := Nat.coprime_pow_primes (a+1) b hp hq hpq
  have hc2 := Nat.coprime_pow_primes a (b+1) hp hq hpq
  let x : ℚ := (p : ℚ)^k
  let y : ℚ := (q : ℚ)^k
  let C : ℚ := x * geo x (a+1)
  let D : ℚ := y * geo y (b+1)
  have hp0 := hp.pos
  have hq0 := hq.pos
  have hx : 0 < x := by dsimp [x]; positivity
  have hy : 0 < y := by dsimp [y]; positivity
  have hC : 0 < C := mul_pos hx (geo_positive x a hx)
  have hD : 0 < D := mul_pos hy (geo_positive y b hy)
  have hFp : F k (p^a) ≠ 0 :=
    (F_pos (k := k) (pow_pos hp0 a)).ne'
  have hFq : F k (q^b) ≠ 0 :=
    (F_pos (k := k) (pow_pos hq0 b)).ne'
  rw [F_mul hc1, F_mul hc2, prime_step_factor k p a hp,
    prime_step_factor k q b hq]
  change
    (F k (p^a) * (1+1/C)) * F k (q^b) =
      F k (p^a) * (F k (q^b) * (1+1/D)) ↔
    geo x (a+1+1) = geo y (b+1+1)
  rw [geo_shift x (a+1), geo_shift y (b+1)]
  change
    (F k (p^a) * (1+1/C)) * F k (q^b) =
      F k (p^a) * (F k (q^b) * (1+1/D)) ↔
      1+C = 1+D
  constructor
  · intro h
    have hratio : 1+1/C = 1+1/D := by
      apply mul_left_cancel₀ (mul_ne_zero hFp hFq)
      calc
        (F k (p^a)*F k (q^b))*(1+1/C) =
          (F k (p^a)*(1+1/C))*F k (q^b) := by ring
        _ = F k (p^a)*(F k (q^b)*(1+1/D)) := h
        _ = (F k (p^a)*F k (q^b))*(1+1/D) := by ring
    have hrecip : 1/C = 1/D := by linarith only [hratio]
    have hDC : D = C := by
      simpa only [one_mul] using
        (div_eq_div_iff hC.ne' hD.ne').mp hrecip
    rw [hDC]
  · intro h
    have hCD : C = D := by linarith only [h]
    rw [hCD]
    ring

#print axioms geo_shift
#print axioms geo_positive
#print axioms prime_step_factor
#print axioms adjacent_prime_swap_iff_repunit

end MathLab.A001157

namespace MathLab.A001157

-- DRAFT: exact cross-prime divisibility for arbitrary two-prime transfers.
theorem two_prime_transfer_cross_dvd
    (k p q a b r s : ℕ)
    (hk : k ≠ 0) (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hpq : p ≠ q)
    (h : F k (p^(a+r)*q^b) = F k (p^a*q^(b+s))) :
    (p^r)^k ∣ sigma k (q^b) := by
  have hc1 := Nat.coprime_pow_primes (a+r) b hp hq hpq
  have hc2 := Nat.coprime_pow_primes a (b+s) hp hq hpq
  rw [F_mul hc1, F_mul hc2] at h
  unfold F at h
  simp only [div_mul_div_comm] at h
  have hp0 := hp.pos
  have hq0 := hq.pos
  have hleft :
      ((p^(a+r) : ℕ) : ℚ)^k *
        ((q^b : ℕ) : ℚ)^k ≠ 0 := by positivity
  have hright :
      ((p^a : ℕ) : ℚ)^k *
        ((q^(b+s) : ℕ) : ℚ)^k ≠ 0 := by positivity
  have hQ := (div_eq_div_iff hleft hright).mp h
  have hN :
      sigma k (p^(a+r)) * sigma k (q^b) *
        ((p^a)^k * (q^(b+s))^k) =
      sigma k (p^a) * sigma k (q^(b+s)) *
        ((p^(a+r))^k * (q^b)^k) := by
    exact_mod_cast hQ
  have hpR : (p^(a+r))^k = (p^a)^k * (p^r)^k := by
    rw [pow_add, mul_pow]
  have hqR : (q^(b+s))^k = (q^b)^k * (q^s)^k := by
    rw [pow_add, mul_pow]
  rw [hpR, hqR] at hN
  have hscaled :
      ((p^a)^k * (q^b)^k) *
        ((sigma k (q^b) * sigma k (p^(a+r))) * (q^s)^k) =
      ((p^a)^k * (q^b)^k) *
        ((p^r)^k * (sigma k (p^a) * sigma k (q^(b+s)))) := by
    simpa only [mul_assoc, mul_left_comm, mul_comm] using hN
  have hbase : (p^a)^k * (q^b)^k ≠ 0 := by positivity
  have hcross := mul_left_cancel₀ hbase hscaled
  have hd :
      (p^r)^k ∣
        (sigma k (q^b) * sigma k (p^(a+r))) * (q^s)^k :=
    ⟨_, hcross⟩
  have hcopQ : Nat.Coprime ((p^r)^k) ((q^s)^k) :=
    Nat.Coprime.pow k k
      (Nat.coprime_pow_primes r s hp hq hpq)
  have hmid := hcopQ.dvd_of_dvd_mul_right hd
  have hcopS : Nat.Coprime ((p^r)^k) (sigma k (p^(a+r))) := by
    rw [← pow_mul]
    exact (hp.coprime_pow_of_not_dvd
      (prime_not_dvd_sigma_prime_power hk hp)).symm
  exact hcopS.dvd_of_dvd_mul_right hmid

theorem two_prime_transfer_both_dvd
    (k p q a b r s : ℕ)
    (hk : k ≠ 0) (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hpq : p ≠ q)
    (h : F k (p^(a+r)*q^b) = F k (p^a*q^(b+s))) :
    (p^r)^k ∣ sigma k (q^b) ∧
      (q^s)^k ∣ sigma k (p^a) := by
  refine ⟨two_prime_transfer_cross_dvd k p q a b r s hk hp hq hpq h, ?_⟩
  apply two_prime_transfer_cross_dvd k q p b a s r hk hq hp hpq.symm
  simpa only [mul_comm] using h.symm

theorem two_prime_transfer_product_bound
    (k p q a b r s : ℕ)
    (hk : 2 ≤ k) (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hpq : p ≠ q)
    (h : F k (p^(a+r)*q^b) = F k (p^a*q^(b+s))) :
    (p^r*q^s)^k < 2*(p^a*q^b)^k := by
  obtain ⟨hdp, hdq⟩ :=
    two_prime_transfer_both_dvd k p q a b r s (by omega) hp hq hpq h
  obtain ⟨u, hu⟩ := hdp
  obtain ⟨v, hv⟩ := hdq
  have hp0 := hp.pos
  have hq0 := hq.pos
  have hn : 0 < p^a*q^b := by positivity
  have hc := Nat.coprime_pow_primes a b hp hq hpq
  have hd : (p^r*q^s)^k ∣ sigma k (p^a*q^b) := by
    refine ⟨v*u, ?_⟩
    rw [sigma_mul hc, hu, hv, mul_pow]
    ring
  have hsig : 0 < sigma k (p^a*q^b) := by
    have hf := F_pos (k := k) hn
    unfold F at hf
    by_contra hz
    have hzero : sigma k (p^a*q^b) = 0 := by omega
    simp [hzero] at hf
  have hle := Nat.le_of_dvd hsig hd
  have hb := F_lt_two hk hn
  unfold F at hb
  have hden : (0 : ℚ) < ((p^a*q^b : ℕ) : ℚ)^k := by positivity
  have hbound := (div_lt_iff₀ hden).mp hb
  have hboundN : sigma k (p^a*q^b) < 2*(p^a*q^b)^k := by
    exact_mod_cast hbound
  exact lt_of_le_of_lt hle hboundN

#print axioms two_prime_transfer_cross_dvd
#print axioms two_prime_transfer_both_dvd
#print axioms two_prime_transfer_product_bound

end MathLab.A001157
