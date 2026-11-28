import Conjectures.Goldbach.BeaumontCentralGapDensity
import Mathlib

private theorem bmor_character_sum (q a n : ℕ) [NeZero q] (ha : a.Coprime q) :
    ((∑ k ∈ (Finset.range (n+1)).filter (fun k => k % q = a % q),
      ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) =
    (q.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ q,
      χ (a : ZMod q)⁻¹ * ∑ k ∈ Finset.range (n+1), χ k * ArithmeticFunction.vonMangoldt k := by
  have hunit := (ZMod.isUnit_iff_coprime a q).mpr ha
  rw [Finset.sum_filter]
  push_cast
  calc
    _ = ∑ k ∈ Finset.range (n+1), ((ArithmeticFunction.vonMangoldt.residueClass (a : ZMod q) k : ℝ) : ℂ) := by
      apply Finset.sum_congr rfl
      intro k _
      by_cases h : k % q = a % q <;>
        simp [ArithmeticFunction.vonMangoldt.residueClass, Set.indicator_apply, ZMod.natCast_eq_natCast_iff', h]
    _ = _ := by
      simp_rw [ArithmeticFunction.vonMangoldt.residueClass_apply hunit, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro χ _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring

private theorem bmor_average_bound (q a n : ℕ) [NeZero q] (ha : a.Coprime q) :
    |(∑ k ∈ (Finset.range (n+1)).filter (fun k => k % q = a % q),
      ArithmeticFunction.vonMangoldt k) - (n:ℝ)/q.totient| ≤
    (∑ χ : DirichletCharacter ℂ q,
      ‖(∑ k ∈ Finset.range (n+1), χ k * ArithmeticFunction.vonMangoldt k) -
        (if χ = 1 then (n:ℂ) else 0)‖) / q.totient := by
  classical
  let T := fun χ : DirichletCharacter ℂ q =>
    ∑ k ∈ Finset.range (n+1), χ k * ArithmeticFunction.vonMangoldt k
  let w := fun χ : DirichletCharacter ℂ q => χ (a : ZMod q)⁻¹
  have hu := (ZMod.isUnit_iff_coprime a q).mpr ha
  have hi : IsUnit ((a : ZMod q)⁻¹) := by rw [← hu.unit_spec, ZMod.inv_coe_unit]; exact Units.isUnit _
  have hwi : w 1 = 1 := MulChar.one_apply hi
  have hsum : (∑ χ, w χ * (T χ - if χ = 1 then (n:ℂ) else 0)) =
      (∑ χ, w χ * T χ) - n := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero]
    simp [hwi]
  have h := bmor_character_sum q a n ha
  let v := ∑ k ∈ (Finset.range (n+1)).filter (fun k => k % q = a % q), ArithmeticFunction.vonMangoldt k
  change (v : ℂ) = _ at h
  have eq : ((v - (n:ℝ)/q.totient : ℝ) : ℂ) =
      (∑ χ, w χ * (T χ - if χ = 1 then (n:ℂ) else 0)) / q.totient := by
    rw [hsum]; push_cast; rw [h]; ring
  change |v - (n:ℝ)/q.totient| ≤ _
  rw [← Real.norm_eq_abs, ← Complex.norm_real, eq, norm_div, Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine (norm_sum_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro χ _
  rw [norm_mul, show ‖w χ‖ = 1 from χ.unit_norm_eq_one hi.unit, one_mul]

private noncomputable def apPsi (q a n : ℕ) : ℝ :=
  ∑ k ∈ (Finset.range (n+1)).filter (fun k => k % q = a % q), ArithmeticFunction.vonMangoldt k

private theorem apPsi_mono (q a : ℕ) : Monotone (apPsi q a) := by
  intro l u h
  unfold apPsi
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Finset.filter_subset_filter _ (Finset.range_subset_range.mpr (by omega))
  · intro k _ _
    exact ArithmeticFunction.vonMangoldt_nonneg

private theorem apPsi_between_checkpoints (q a l n u : ℕ) (hl : l ≤ n) (hu : n ≤ u)
    (E : ℝ) (lo : (u:ℝ)/q.totient - E ≤ apPsi q a l)
    (hi : apPsi q a u ≤ (l:ℝ)/q.totient + E) :
    |apPsi q a n - (n:ℝ)/q.totient| ≤ E := by
  have h₁ := apPsi_mono q a hl
  have h₂ := apPsi_mono q a hu
  have h₃ : (l:ℝ)/q.totient ≤ (n:ℝ)/q.totient :=
    div_le_div_of_nonneg_right (by exact_mod_cast hl) (Nat.cast_nonneg _)
  have h₄ : (n:ℝ)/q.totient ≤ (u:ℝ)/q.totient :=
    div_le_div_of_nonneg_right (by exact_mod_cast hu) (Nat.cast_nonneg _)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem single_prime_error (p₀ n : ℕ) (hp₀ : p₀.Prime) (hn : n ≠ 0) (A : Finset ℕ)
    (hA : ∀ k ∈ A, k ≤ n ∧ p₀ ∣ k) :
    ∑ k ∈ A, ArithmeticFunction.vonMangoldt k ≤ Real.log (n:ℝ) := by
  classical
  let d := p₀ ^ Nat.log p₀ n
  have sub : A.filter IsPrimePow ⊆ d.divisors := by
    intro k hk
    obtain ⟨ha,hk⟩ := Finset.mem_filter.mp hk
    obtain ⟨p,j,hp,_,rfl⟩ := (isPrimePow_nat_iff k).mp hk
    have h2 := hp₀.dvd_of_dvd_pow (hA _ ha).2
    have eq := (Nat.prime_dvd_prime_iff_eq hp₀ hp).mp h2
    subst p
    exact Nat.mem_divisors.mpr ⟨pow_dvd_pow _ (Nat.le_log_of_pow_le hp₀.one_lt (hA _ ha).1), by dsimp [d]; exact pow_ne_zero _ hp₀.ne_zero⟩
  calc
    _ = ∑ k ∈ A.filter IsPrimePow, ArithmeticFunction.vonMangoldt k := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro k _
      by_cases h : IsPrimePow k <;> simp [h, ArithmeticFunction.vonMangoldt_apply]
    _ ≤ ∑ k ∈ d.divisors, ArithmeticFunction.vonMangoldt k :=
      Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    _ = Real.log (d:ℝ) := ArithmeticFunction.vonMangoldt_sum
    _ ≤ _ := Real.log_le_log (by exact_mod_cast pow_pos hp₀.pos (Nat.log p₀ n)) (by exact_mod_cast Nat.pow_log_le_self p₀ hn)

private theorem apPsi_double_modulus (r a n : ℕ) (hr : Nat.Coprime 2 r)
    (ha : a % 2 = 1) (hn : n ≠ 0) :
    0 ≤ apPsi r a n - apPsi (2*r) a n ∧
    apPsi r a n - apPsi (2*r) a n ≤ Real.log (n:ℝ) := by
  let A := (Finset.range (n+1)).filter (fun k => k % r = a % r)
  let B := (Finset.range (n+1)).filter (fun k => k % (2*r) = a % (2*r))
  have sub : B ⊆ A := by
    intro k hk
    obtain ⟨hk,h⟩ := Finset.mem_filter.mp hk
    exact Finset.mem_filter.mpr ⟨hk, ((Nat.modEq_and_modEq_iff_modEq_mul hr).mpr h).2⟩
  have eq : apPsi r a n - apPsi (2*r) a n = ∑ k ∈ A \ B, ArithmeticFunction.vonMangoldt k := by
    exact (Finset.sum_sdiff_eq_sub sub).symm
  rw [eq]
  refine ⟨Finset.sum_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg),
    single_prime_error 2 _ Nat.prime_two hn _ ?_⟩
  intro k hk
  obtain ⟨hkA,hkB⟩ := Finset.mem_sdiff.mp hk
  obtain ⟨hkn,hkr⟩ := Finset.mem_filter.mp hkA
  refine ⟨by have := Finset.mem_range.mp hkn; omega, ?_⟩
  by_contra h
  have odd : k % 2 = a % 2 := by omega
  exact hkB (Finset.mem_filter.mpr ⟨hkn, (Nat.modEq_and_modEq_iff_modEq_mul hr).mp ⟨odd,hkr⟩⟩)

private theorem doubled_error_budget (x : ℝ) (hx : 8000000000 ≤ x) :
    x/(852*Real.log x) + Real.log x ≤ x/(840*Real.log x) := by
  let y := Real.sqrt x
  have hy : (10000:ℝ) ≤ y := by
    dsimp [y]
    exact (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have hy0 : 0 < y := by linarith
  have h10 : Real.log (1024:ℝ) ≤ 10 := by
    rw [show (1024:ℝ) = 2^10 by norm_num, Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    nlinarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hlog := Real.log_le_sub_one_of_pos (by positivity : (0:ℝ)<y/1024)
  rw [Real.log_div hy0.ne' (by norm_num)] at hlog
  have hs : y^2 = x := Real.sq_sqrt (by linarith)
  have hl : Real.log x = 2*Real.log y := by rw [←hs,Real.log_pow]; norm_num
  have hpos : 0 < Real.log x := Real.log_pos (by linarith)
  have hbd : 256*Real.log x ≤ y := by linarith
  have hsq := mul_self_le_mul_self (by positivity : 0 ≤ 256*Real.log x) hbd
  field_simp
  nlinarith only [hsq,hs,sq_nonneg (Real.log x)]

private theorem bmor_double_of_odd (r a n : ℕ) (hr : Nat.Coprime 2 r)
    (ha : a % 2 = 1) (hn : 8000000000 ≤ n)
    (h : |apPsi r a n - (n:ℝ)/r.totient| ≤ (n:ℝ)/(852*Real.log n)) :
    |apPsi (2*r) a n - (n:ℝ)/(2*r).totient| ≤ (n:ℝ)/(840*Real.log n) := by
  have hd := apPsi_double_modulus r a n hr ha (by omega)
  have hb := doubled_error_budget n (by exact_mod_cast hn)
  have hlog := Real.log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast (show 1 ≤ n by omega))
  rw [Nat.totient_mul hr, show Nat.totient 2 = 1 by decide, one_mul]
  obtain ⟨hl,hu⟩ := abs_le.mp h
  exact abs_le.mpr ⟨by linarith [hd.2], by linarith [hd.1]⟩

private theorem noncoprime_mass (q n : ℕ) (hq : q ≠ 0) (hn : n ≠ 0) :
    ∑ k ∈ (Finset.range (n+1)).filter (fun k => ¬ k.Coprime q), ArithmeticFunction.vonMangoldt k ≤
      (q.primeFactors.card : ℝ) * Real.log n := by
  classical
  let A := (Finset.range (n+1)).filter (fun k => ¬ k.Coprime q)
  calc
    _ ≤ ∑ k ∈ A, ∑ p ∈ q.primeFactors, if p ∣ k then ArithmeticFunction.vonMangoldt k else 0 := by
      apply Finset.sum_le_sum
      intro k hk
      obtain ⟨p,hp,hpk,hpq⟩ := Nat.Prime.not_coprime_iff_dvd.mp (Finset.mem_filter.mp hk).2
      have h := Finset.single_le_sum (f := fun p => if p ∣ k then ArithmeticFunction.vonMangoldt k else 0)
        (s := q.primeFactors) (fun p _ => by split <;> positivity) (Nat.mem_primeFactors.mpr ⟨hp,hpq,hq⟩)
      simpa [hpk] using h
    _ = ∑ p ∈ q.primeFactors, ∑ k ∈ A.filter (fun k => p ∣ k), ArithmeticFunction.vonMangoldt k := by
      rw [Finset.sum_comm]; simp only [Finset.sum_filter]
    _ ≤ ∑ _p ∈ q.primeFactors, Real.log n := by
      apply Finset.sum_le_sum
      intro p hp
      apply single_prime_error p n (Nat.prime_of_mem_primeFactors hp) hn
      intro k hk
      obtain ⟨hkA,hpk⟩ := Finset.mem_filter.mp hk
      exact ⟨Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hkA).1),hpk⟩
    _ = _ := by simp

private theorem primitive_twist_error (q n : ℕ) [NeZero q] (hn : n ≠ 0)
    (χ : DirichletCharacter ℂ q) :
    ‖(∑ k ∈ Finset.range (n+1), χ k * ArithmeticFunction.vonMangoldt k) -
      (∑ k ∈ Finset.range (n+1), χ.primitiveCharacter k * ArithmeticFunction.vonMangoldt k)‖ ≤
        (q.primeFactors.card : ℝ) * Real.log n := by
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (le_trans ?_ (noncoprime_mass q n (NeZero.ne q) hn))
  rw [Finset.sum_filter]
  apply Finset.sum_le_sum
  intro k _
  by_cases hc : k.Coprime q
  · have h := χ.primitiveCharacter_apply_of_isCoprime (Nat.isCoprime_iff_coprime.mpr hc)
    push_cast at h
    simp [hc, h]
  · have hu : ¬ IsUnit (k : ZMod q) := fun h => hc ((ZMod.isUnit_iff_coprime k q).mp h)
    simp only [hc, not_false_eq_true, if_true, χ.map_nonunit hu, zero_mul, zero_sub,
      norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    exact mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg
      (χ.primitiveCharacter.norm_le_one _)

private theorem primitive_error_budget (x : ℝ) (hx : 8000000000 ≤ x) :
    x/(841*Real.log x) + 3*Real.log x ≤ x/(840*Real.log x) := by
  let y := Real.sqrt x
  have hy : (89000:ℝ) ≤ y := by
    dsimp [y]
    exact (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have hy0 : 0 < y := by linarith
  have h10 : Real.log (65536:ℝ) ≤ 16 := by
    rw [show (65536:ℝ) = 2^16 by norm_num, Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    nlinarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hlog := Real.log_le_sub_one_of_pos (by positivity : (0:ℝ)<y/65536)
  rw [Real.log_div hy0.ne' (by norm_num)] at hlog
  have hs : y^2 = x := Real.sq_sqrt (by linarith)
  have hl : Real.log x = 2*Real.log y := by rw [←hs,Real.log_pow]; norm_num
  have hpos : 0 < Real.log x := Real.log_pos (by linarith)
  have hbd : 2048*Real.log x ≤ y := by linarith
  have hsq := mul_self_le_mul_self (by positivity : 0 ≤ 2048*Real.log x) hbd
  field_simp
  nlinarith only [hsq,hs,sq_nonneg (Real.log x)]

private theorem small_modulus_factors (q : ℕ) (hq : q ≤ 105) : q.primeFactors.card ≤ 3 := by
  have h : ∀ j : Fin 106, j.val.primeFactors.card ≤ 3 := by decide +kernel
  exact h ⟨q, by omega⟩

private theorem bmor_of_primitive_average (q a n : ℕ) [NeZero q] (hq : q ≤ 105)
    (ha : a.Coprime q) (hn : 8000000000 ≤ n)
    (est : (∑ χ : DirichletCharacter ℂ q,
      ‖(∑ k ∈ Finset.range (n+1), χ.primitiveCharacter k * ArithmeticFunction.vonMangoldt k) -
        (if χ = 1 then (n:ℂ) else 0)‖) / q.totient ≤ (n:ℝ)/(841*Real.log n)) :
    |apPsi q a n - (n:ℝ)/q.totient| ≤ (n:ℝ)/(840*Real.log n) := by
  classical
  let T {d : ℕ} (χ : DirichletCharacter ℂ d) : ℂ :=
    ∑ k ∈ Finset.range (n+1), χ k * ArithmeticFunction.vonMangoldt k
  let z (χ : DirichletCharacter ℂ q) : ℂ := if χ = 1 then n else 0
  let E (χ : DirichletCharacter ℂ q) := ‖T χ.primitiveCharacter - z χ‖
  have hlog : 0 ≤ Real.log (n:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have point (χ : DirichletCharacter ℂ q) : ‖T χ - z χ‖ ≤ E χ + 3*Real.log n := by
    have h := dist_triangle (T χ) (T χ.primitiveCharacter) (z χ)
    simp only [dist_eq_norm] at h
    have e := primitive_twist_error q n (by omega) χ
    have u := mul_le_mul_of_nonneg_right (show (q.primeFactors.card:ℝ) ≤ 3 by
      exact_mod_cast small_modulus_factors q hq) hlog
    change ‖T χ - T χ.primitiveCharacter‖ ≤ _ at e
    dsimp only [E]
    linarith
  have hc : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
    rw [← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
  have hp : 0 < (q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have agg := Finset.sum_le_sum (s := Finset.univ) (fun χ _ => point χ)
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,hc,nsmul_eq_mul] at agg
  change (∑ χ, E χ) / q.totient ≤ _ at est
  have he := (div_le_iff₀ hp).mp est
  refine (bmor_average_bound q a n ha).trans (le_trans ?_ (primitive_error_budget n (by exact_mod_cast hn)))
  apply (div_le_iff₀ hp).mpr
  change (∑ χ, ‖T χ - z χ‖) ≤ _
  nlinarith only [he,agg]

private theorem log_bin_bounds (p D : ℕ) (hp : 0 < p) :
    let b := Nat.log 2 (p^D)
    (b:ℝ)*Real.log 2 ≤ (D:ℝ)*Real.log p ∧
      (D:ℝ)*Real.log p < ((b:ℝ)+1)*Real.log 2 := by
  let b := Nat.log 2 (p^D)
  have hl : (2:ℝ)^b ≤ (p:ℝ)^D := by
    exact_mod_cast Nat.pow_log_le_self 2 (pow_pos hp D).ne'
  have hu : (p:ℝ)^D < (2:ℝ)^(b+1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (b:=2) (by decide) (p^D)
  have hab := Real.log_le_log (by positivity) hl
  have hbc := Real.log_lt_log (by positivity) hu
  simp only [Real.log_pow,Nat.cast_add,Nat.cast_one] at hab hbc
  exact ⟨hab,hbc⟩

private theorem prime_power_bin_sum (A : Finset ℕ) (D : ℕ)
    (hA : ∀ k ∈ A, IsPrimePow k) :
    let B := ∑ k ∈ A, Nat.log 2 (k.minFac^D)
    (B:ℝ)*Real.log 2 ≤ (D:ℝ)*(∑ k ∈ A, ArithmeticFunction.vonMangoldt k) ∧
    (D:ℝ)*(∑ k ∈ A, ArithmeticFunction.vonMangoldt k) ≤ ((B:ℝ)+A.card)*Real.log 2 := by
  dsimp only
  have hl := Finset.sum_le_sum (s:=A) (fun k _ => (log_bin_bounds k.minFac D (Nat.minFac_pos k)).1)
  have hu := Finset.sum_le_sum (s:=A) (fun k _ => (log_bin_bounds k.minFac D (Nat.minFac_pos k)).2.le)
  have hv : (∑ k ∈ A, ArithmeticFunction.vonMangoldt k) = ∑ k ∈ A, Real.log k.minFac :=
    Finset.sum_congr rfl fun k hk => by simp [ArithmeticFunction.vonMangoldt_apply,hA k hk]
  rw [hv]
  push_cast
  simp only [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
    nsmul_eq_mul, mul_one] at hl hu
  exact ⟨hl,hu⟩

private theorem apPsi_integer_enclosure (q a n : ℕ) :
    let A := (Finset.range (n+1)).filter (fun k => k%q = a%q ∧ IsPrimePow k)
    let B := ∑ k ∈ A, Nat.log 2 (k.minFac^512)
    (B:ℝ)*0.6931471803 ≤ 512*apPsi q a n ∧
    512*apPsi q a n ≤ ((B:ℝ)+A.card)*0.6931471808 := by
  classical
  let A := (Finset.range (n+1)).filter (fun k => k%q = a%q ∧ IsPrimePow k)
  let B := ∑ k ∈ A, Nat.log 2 (k.minFac^512)
  have mass : apPsi q a n = ∑ k ∈ A, ArithmeticFunction.vonMangoldt k := by
    unfold apPsi A
    rw [Finset.sum_filter, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k _
    by_cases h : IsPrimePow k <;> simp [h,ArithmeticFunction.vonMangoldt_apply]
  have hb := prime_power_bin_sum A 512 (fun k hk => (Finset.mem_filter.mp hk).2.2)
  change (B:ℝ)*Real.log 2 ≤ (512:ℝ)*_ ∧ (512:ℝ)*_ ≤ ((B:ℝ)+A.card)*Real.log 2 at hb
  dsimp only
  rw [mass]
  exact ⟨(mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg B)).trans hb.1,
    hb.2.trans (mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (by positivity))⟩

private theorem bmor_interval_from_integers (q a l n u e h : ℕ)
    (hq : 0 < q) (hstart : 2 ≤ l) (hl : l ≤ n) (hu : n ≤ u) (hexp : u ≤ 2^h)
    (budget : 840 * e * h * 6931471808 ≤ l * 10000000000)
    (rows : let A := fun x => (Finset.range (x+1)).filter (fun k => k%q = a%q ∧ IsPrimePow k)
            let B := fun x => ∑ k ∈ A x, Nat.log 2 (k.minFac^512)
            u*5120000000000 ≤ q.totient * (e*5120000000000 + B l*6931471803) ∧
            q.totient*((B u+(A u).card)*6931471808) ≤ (l+e*q.totient)*5120000000000) :
    |apPsi q a n - (n:ℝ)/q.totient| ≤ (n:ℝ)/(840*Real.log n) := by
  have hp : 0 < (q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have hlog : 0 < Real.log (n:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hpow : (n:ℝ) ≤ (2:ℝ)^h := by exact_mod_cast hu.trans hexp
  have logupper := Real.log_le_log (by exact_mod_cast (show 0 < n by omega) : (0:ℝ)<n) hpow
  rw [Real.log_pow] at logupper
  have lg := logupper.trans (mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (Nat.cast_nonneg h))
  have bd : (840:ℝ)*e*h*6931471808 ≤ (l:ℝ)*10000000000 := by exact_mod_cast budget
  have en : (e:ℝ) ≤ (n:ℝ)/(840*Real.log n) := by
    apply (le_div_iff₀ (by positivity)).mpr
    have t := mul_le_mul_of_nonneg_left lg (by positivity : 0 ≤ (840:ℝ)*e)
    have le : (l:ℝ) ≤ n := by exact_mod_cast hl
    linarith only [t,bd,le]
  apply le_trans (apPsi_between_checkpoints q a l n u hl hu e ?_ ?_) en
  · have hr := rows.1
    have he := (apPsi_integer_enclosure q a l).1
    rw [sub_le_iff_le_add, div_le_iff₀ hp]
    push_cast at *
    have step := mul_le_mul_of_nonneg_right he hp.le
    exact_mod_cast (show (u:ℝ) ≤ (apPsi q a l + e)*q.totient by
      have hr' := (Nat.cast_le (α:=ℝ)).mpr hr
      push_cast at hr'
      nlinarith only [hr',step])
  · have hr' := (Nat.cast_le (α:=ℝ)).mpr rows.2
    push_cast at hr'
    have he := (apPsi_integer_enclosure q a u).2
    rw [← sub_le_iff_le_add, le_div_iff₀ hp]
    have step := mul_le_mul_of_nonneg_right he hp.le
    push_cast at step
    nlinarith only [hr',step]

private theorem prime_power_sieve_cases {k u : ℕ} (hku : k ≤ u) :
    IsPrimePow k ↔ k.Prime ∨ ∃ p ∈ Finset.Icc 2 u.sqrt, p.Prime ∧
      ∃ j ∈ Finset.Icc 2 (Nat.log 2 u), p^j = k := by
  constructor
  · rintro h
    obtain ⟨p,j,hp,hj,rfl⟩ := (isPrimePow_nat_iff k).mp h
    by_cases h1 : j = 1
    · left; simpa [h1] using hp
    · right
      have h2 : 2 ≤ j := by omega
      have hsq := Nat.pow_le_pow_right hp.pos h2
      have hpu : p ≤ u.sqrt := Nat.le_sqrt.mpr (by simpa [pow_two] using hsq.trans hku)
      have hju := Nat.le_log_of_pow_le (b:=2) (by decide)
        ((Nat.pow_le_pow_left hp.two_le j).trans hku)
      exact ⟨p,Finset.mem_Icc.mpr ⟨hp.two_le,hpu⟩,hp,j,Finset.mem_Icc.mpr ⟨h2,hju⟩,rfl⟩
  · rintro (hp | ⟨p,_,hp,j,hj,rfl⟩)
    · exact (isPrimePow_nat_iff k).mpr ⟨k,1,hp,by decide,pow_one _⟩
    · exact (isPrimePow_nat_iff _).mpr ⟨p,j,hp,by have := (Finset.mem_Icc.mp hj).1; omega,rfl⟩

private theorem checkpoint_increment (q a l u : ℕ) (h : l ≤ u) (weight : ℕ → ℕ) :
    let row := fun s : Finset ℕ => ∑ k ∈ s.filter (fun k => k%q = a%q ∧ IsPrimePow k), weight k
    row (Finset.range (l+1)) + row (Finset.Ico (l+1) (u+1)) = row (Finset.range (u+1)) := by
  classical
  dsimp only
  simp only [Finset.sum_filter]
  exact Finset.sum_range_add_sum_Ico _ (by omega)

private theorem exclude_two_factors {k p r : ℕ} (hp : p.Prime) (hr : r.Prime) (hne : p ≠ r)
    (hpk : p ∣ k) (hrk : r ∣ k) : ¬IsPrimePow k := by
  intro h
  exact hne ((isPrimePow_iff_unique_prime_dvd.mp h).unique ⟨hp,hpk⟩ ⟨hr,hrk⟩)

private theorem first_segment :
    (Finset.Ico 8000000001 8000000017).filter IsPrimePow = {8000000011} := by
  classical
  have yes : Nat.Prime 8000000011 := by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 251, 354139] }, .lucas { root := 2, primeFactors := [2, 3, 59023] }, .lucas { root := 5, primeFactors := [2, 3, 1093] }, .lucas { root := 5, primeFactors := [2, 3, 7, 13] }])
  have no1 : ¬IsPrimePow 8000000001 := exclude_two_factors (p:=3) (r:=7) (by primality) (by primality) (by decide) (by decide) (by decide)
  have no2 : ¬IsPrimePow 8000000002 := exclude_two_factors (p:=2) (r:=47) (by primality) (by primality) (by decide) (by decide) (by decide)
  have no3 : ¬IsPrimePow 8000000003 := exclude_two_factors (p:=677) (r:=11816839) (by primality) (by primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 11, 37, 1613] }, .lucas { root := 3, primeFactors := [2, 13, 31] }])) (by decide) (by decide) (by decide)
  have no4 : ¬IsPrimePow 8000000004 := exclude_two_factors (p:=2) (r:=3) (by primality) (by primality) (by decide) (by decide) (by decide)
  have no5 : ¬IsPrimePow 8000000005 := exclude_two_factors (p:=5) (r:=1889) (by primality) (by primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 59] }])) (by decide) (by decide) (by decide)
  have no6 : ¬IsPrimePow 8000000006 := exclude_two_factors (p:=2) (r:=23687) (by primality) (by primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 13, 911] }])) (by decide) (by decide) (by decide)
  have no7 : ¬IsPrimePow 8000000007 := exclude_two_factors (p:=3) (r:=467) (by primality) (by primality) (by decide) (by decide) (by decide)
  have no8 : ¬IsPrimePow 8000000008 := exclude_two_factors (p:=2) (r:=7) (by primality) (by primality) (by decide) (by decide) (by decide)
  have no9 : ¬IsPrimePow 8000000009 := exclude_two_factors (p:=103) (r:=77669903) (by primality) (by primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 38834951] }, .lucas { root := 7, primeFactors := [2, 5, 7, 11, 131] }])) (by decide) (by decide) (by decide)
  have no10 : ¬IsPrimePow 8000000010 := exclude_two_factors (p:=2) (r:=3) (by primality) (by primality) (by decide) (by decide) (by decide)
  have no12 : ¬IsPrimePow 8000000012 := exclude_two_factors (p:=2) (r:=17) (by primality) (by primality) (by decide) (by decide) (by decide)
  have no13 : ¬IsPrimePow 8000000013 := exclude_two_factors (p:=3) (r:=263) (by primality) (by primality) (by decide) (by decide) (by decide)
  have no14 : ¬IsPrimePow 8000000014 := exclude_two_factors (p:=2) (r:=4000000007) (by primality) (by primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 17, 211, 233, 2393] }, .lucas { root := 3, primeFactors := [2, 13, 23] }])) (by decide) (by decide) (by decide)
  have no15 : ¬IsPrimePow 8000000015 := exclude_two_factors (p:=5) (r:=7) (by primality) (by primality) (by decide) (by decide) (by decide)
  have no16 : ¬IsPrimePow 8000000016 := exclude_two_factors (p:=2) (r:=3) (by primality) (by primality) (by decide) (by decide) (by decide)
  ext k
  simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨hl,hu⟩,hp⟩
    have cases : k = 8000000001 ∨ k = 8000000002 ∨ k = 8000000003 ∨ k = 8000000004 ∨ k = 8000000005 ∨ k = 8000000006 ∨ k = 8000000007 ∨ k = 8000000008 ∨ k = 8000000009 ∨ k = 8000000010 ∨ k = 8000000011 ∨ k = 8000000012 ∨ k = 8000000013 ∨ k = 8000000014 ∨ k = 8000000015 ∨ k = 8000000016 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (no1 hp).elim
    · exact (no2 hp).elim
    · exact (no3 hp).elim
    · exact (no4 hp).elim
    · exact (no5 hp).elim
    · exact (no6 hp).elim
    · exact (no7 hp).elim
    · exact (no8 hp).elim
    · exact (no9 hp).elim
    · exact (no10 hp).elim
    · rfl
    · exact (no12 hp).elim
    · exact (no13 hp).elim
    · exact (no14 hp).elim
    · exact (no15 hp).elim
    · exact (no16 hp).elim
  · rintro rfl
    exact ⟨by decide, (isPrimePow_nat_iff _).mpr ⟨_,1,yes,by decide,pow_one _⟩⟩

private theorem first_segment_bin :
    ∑ k ∈ (Finset.Ico 8000000001 8000000017).filter IsPrimePow,
      Nat.log 2 (k.minFac^512) = 16843 := by
  rw [first_segment,Finset.sum_singleton]
  have hprime : Nat.Prime 8000000011 := by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 251, 354139] }, .lucas { root := 2, primeFactors := [2, 3, 59023] }, .lucas { root := 5, primeFactors := [2, 3, 1093] }, .lucas { root := 5, primeFactors := [2, 3, 7, 13] }])
  rw [hprime.minFac_eq]
  apply Nat.le_antisymm
  · exact Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow' (by decide : (16844:ℕ) ≠ 0) (by decide +kernel : (8000000011:ℕ)^512 < 2^16844))
  · exact Nat.le_log_of_pow_le (by decide) (by decide +kernel)

open Conjectures.Goldbach.BeaumontCentralGapDensity_aux.OAI.LargePrimeGaps in
private theorem eventual_primitive_uniform :
    ∃ X : ℝ, ∀ x ≥ X, ∀ d : ℕ, 0 < d → d ≤ 105 →
      ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive →
        ‖primeCharacterError x χ‖ ≤ x / (841 * Real.log x) := by
  obtain ⟨M,hM,x₀,_,h⟩ := siegelWalfisz 2 1 (by norm_num) (by norm_num)
  refine ⟨max x₀ (Real.exp (max 105 (841*M))), ?_⟩
  intro x hx d hd hdmax χ hχ
  have hx₀ := (le_max_left _ _).trans hx
  have hex := (le_max_right _ _).trans hx
  have xpos := (Real.exp_pos _).trans_le hex
  have hlog := Real.log_le_log (Real.exp_pos _) hex
  rw [Real.log_exp] at hlog
  have hdlog : 105 ≤ Real.log x := (le_max_left _ _).trans hlog
  have hMlog : 841*M ≤ Real.log x := (le_max_right _ _).trans hlog
  have hp : 0 < Real.log x := by linarith
  have hχb := h x hx₀ d hd (by rw [Real.rpow_one]; exact (by exact_mod_cast hdmax : (d:ℝ) ≤ 105).trans hdlog) χ hχ
  refine hχb.trans ?_
  rw [Real.rpow_neg hp.le, show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  field_simp
  nlinarith only [hMlog, mul_le_mul_of_nonneg_right hMlog xpos.le,
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hMlog xpos.le) hp.le]

open Conjectures.Goldbach.BeaumontCentralGapDensity_aux.OAI.LargePrimeGaps in
private theorem eventual_bmor_AP :
    ∃ N : ℕ, ∀ n ≥ N, ∀ q a : ℕ, 3 ≤ q → q ≤ 105 → a.Coprime q →
      |apPsi q a n - (n:ℝ)/q.totient| ≤ (n:ℝ)/(840*Real.log n) := by
  classical
  obtain ⟨X,hX⟩ := eventual_primitive_uniform
  obtain ⟨T,hT⟩ := exists_nat_ge X
  refine ⟨max T 8000000000, ?_⟩
  intro n hn q a hq hq' ha
  letI : NeZero q := ⟨by omega⟩
  have hn0 : 8000000000 ≤ n := (le_max_right ..).trans hn
  have hx : X ≤ (n:ℝ) := hT.trans (by exact_mod_cast (show T ≤ n from (le_max_left ..).trans hn))
  apply bmor_of_primitive_average q a n hq' ha hn0
  let C := (n:ℝ)/(841*Real.log n)
  have point (χ : DirichletCharacter ℂ q) :
      ‖(∑ k ∈ Finset.range (n+1), χ.primitiveCharacter k * ArithmeticFunction.vonMangoldt k) -
        (if χ = 1 then (n:ℂ) else 0)‖ ≤ C := by
    have hc := hX n hx χ.conductor (Nat.pos_of_ne_zero χ.conductor_ne_zero)
      ((Nat.le_of_dvd (NeZero.pos q) χ.conductor_dvd_level).trans hq') _ χ.primitiveCharacter_isPrimitive
    have iff1 : χ.primitiveCharacter = 1 ↔ χ = 1 := by
      constructor
      · intro h
        rw [← χ.changeLevel_primitiveCharacter,h, map_one]
      · rintro rfl
        exact DirichletCharacter.primitiveCharacter_one
    have interval : Finset.range (n+1) = insert 0 (Finset.Ioc 0 n) := by ext k; simp
    rw [interval, Finset.sum_insert (by simp)]
    simpa [primeCharacterError, primeCharacterPrefix, iff1, C] using hc
  have hcard : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
    rw [← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
  have hp : 0 < (q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  apply (div_le_iff₀ hp).mpr
  have agg := Finset.sum_le_sum (s := Finset.univ) (fun χ _ => point χ)
  simpa only [Finset.sum_const,Finset.card_univ,hcard,nsmul_eq_mul,mul_comm (q.totient:ℝ) C] using agg

theorem PEqualNP.Outside.L_goldbach_fixed_ap_bmor_psi : (∀ (q a n : ℕ), 3 ≤ q → q ≤ 105 → a < q → Nat.Coprime a q → 8000000000 ≤ n → |(∑ k ∈ (Finset.range (n+1)).filter (fun k => k % q = a % q), ArithmeticFunction.vonMangoldt k) - (n:ℝ)/Nat.totient q| ≤ (n:ℝ)/(840 * Real.log (n:ℝ))) := by
  sorry
