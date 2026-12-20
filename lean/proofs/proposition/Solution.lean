import Mathlib
import Target

private def fibZ (k : ℕ) : ℤ := (Nat.fib k : ℤ)

private lemma fibZ_add_two (k : ℕ) : fibZ (k + 2) = fibZ k + fibZ (k + 1) := by
  simp [fibZ, Nat.fib_add_two]

private lemma fibZ_add (m n : ℕ) :
    fibZ (m + n + 1) = fibZ m * fibZ n + fibZ (m + 1) * fibZ (n + 1) := by
  simp [fibZ, Nat.fib_add]

private lemma fibZ_two_mul (n : ℕ) :
    fibZ (2 * n) = fibZ n * (2 * fibZ (n + 1) - fibZ n) := by
  have h1 : Nat.fib n ≤ 2 * Nat.fib (n + 1) := by
    have := Nat.fib_mono (show n ≤ n + 1 by omega)
    omega
  have h2 := Nat.fib_two_mul n
  simp only [fibZ]
  zify [h1] at h2
  exact h2

private lemma cassini (n : ℕ) :
    fibZ (n + 1) ^ 2 - fibZ (n + 1) * fibZ n - fibZ n ^ 2 = (-1 : ℤ) ^ n := by
  induction n with
  | zero => simp [fibZ]
  | succ n ih =>
    rw [fibZ_add_two n]
    ring_nf at ih ⊢
    linarith

private lemma fibZ_three_mul (m : ℕ) :
    5 * (fibZ m) ^ 3 = fibZ (3 * m) - 3 * (-1 : ℤ) ^ m * fibZ m := by
  cases m with
  | zero => simp [fibZ]
  | succ k =>
    have h2 : fibZ (2 * (k + 1)) = fibZ (k + 1) * (2 * fibZ (k + 2) - fibZ (k + 1)) :=
      fibZ_two_mul (k + 1)
    have h21 : fibZ (2 * (k + 1) + 1) = fibZ (k + 1) ^ 2 + fibZ (k + 2) ^ 2 := by
      have := fibZ_add (k + 1) (k + 1)
      have heq : k + 1 + (k + 1) + 1 = 2 * (k + 1) + 1 := by omega
      rw [heq] at this
      linarith
    have h3 : fibZ (3 * (k + 1)) =
        fibZ (2 * (k + 1)) * fibZ k + fibZ (2 * (k + 1) + 1) * fibZ (k + 1) := by
      have := fibZ_add (2 * (k + 1)) k
      have heq : 2 * (k + 1) + k + 1 = 3 * (k + 1) := by omega
      rw [heq] at this
      exact this
    have hk2 : fibZ (k + 2) = fibZ k + fibZ (k + 1) := fibZ_add_two k
    have hc : fibZ (k + 2) ^ 2 - fibZ (k + 2) * fibZ (k + 1) - fibZ (k + 1) ^ 2 =
        (-1 : ℤ) ^ (k + 1) := cassini (k + 1)
    rw [h3, h2, h21]
    have hsub : fibZ k = fibZ (k + 2) - fibZ (k + 1) := by linarith
    rw [hsub]
    linear_combination -3 * fibZ (k + 1) * hc

private lemma fibZ_step3 (m : ℕ) : fibZ (m + 6) = 4 * fibZ (m + 3) + fibZ m := by
  have h1 := fibZ_add_two m
  have h2 := fibZ_add_two (m + 1)
  have h3 := fibZ_add_two (m + 2)
  have h4 := fibZ_add_two (m + 3)
  have h5 := fibZ_add_two (m + 4)
  linarith

private lemma fibZ_step9 (m : ℕ) : fibZ (m + 18) = 76 * fibZ (m + 9) + fibZ m := by
  have h1 := fibZ_step3 m
  have h2 := fibZ_step3 (m + 3)
  have h3 := fibZ_step3 (m + 6)
  have h4 := fibZ_step3 (m + 9)
  have h5 := fibZ_step3 (m + 12)
  linarith

private lemma sum_fibZ_nine (n : ℕ) :
    76 * (∑ i ∈ Finset.Icc 1 n, fibZ (9 * i)) = fibZ (9 * n + 9) + fibZ (9 * n) - 34 := by
  induction n with
  | zero =>
    simp [fibZ]
    decide
  | succ n ih =>
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext x; simp; omega
    have hnot : n + 1 ∉ Finset.Icc 1 n := by simp
    rw [hIcc, Finset.sum_insert hnot, mul_add, ih]
    have hstep := fibZ_step9 (9 * n)
    have h1 : 9 * n + 18 = 9 * (n + 1) + 9 := by omega
    have h2 : 9 * n + 9 = 9 * (n + 1) := by omega
    rw [h1, h2] at hstep
    rw [h2]
    linarith

private lemma sum_alt_fibZ_three (n : ℕ) :
    4 * (∑ i ∈ Finset.Icc 1 n, (-1 : ℤ) ^ i * fibZ (3 * i)) =
      (-1 : ℤ) ^ n * (fibZ (3 * n + 3) - fibZ (3 * n)) - 2 := by
  induction n with
  | zero =>
    simp [fibZ]
    decide
  | succ n ih =>
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext x; simp; omega
    have hnot : n + 1 ∉ Finset.Icc 1 n := by simp
    rw [hIcc, Finset.sum_insert hnot, mul_add, ih]
    have hstep := fibZ_step3 (3 * n)
    have h1 : 3 * n + 6 = 3 * (n + 1) + 3 := by omega
    have h2 : 3 * n + 3 = 3 * (n + 1) := by omega
    rw [h1, h2] at hstep
    rw [h2, pow_succ]
    linear_combination (-1 : ℤ) ^ n * hstep

private lemma sum_cube_closed_odd (n : ℕ) (hodd : Odd n) :
    380 * (∑ i ∈ Finset.Icc 1 n, fibZ (3 * i) ^ 3) =
      fibZ (9 * n + 9) + fibZ (9 * n) + 57 * (fibZ (3 * n + 3) - fibZ (3 * n)) + 80 := by
  have h5 : 5 * (∑ i ∈ Finset.Icc 1 n, fibZ (3 * i) ^ 3) =
      (∑ i ∈ Finset.Icc 1 n, fibZ (9 * i)) -
        3 * (∑ i ∈ Finset.Icc 1 n, (-1 : ℤ) ^ i * fibZ (3 * i)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h := fibZ_three_mul (3 * i)
    have h3i : 3 * (3 * i) = 9 * i := by omega
    rw [h3i] at h
    have hsign : (-1 : ℤ) ^ (3 * i) = (-1 : ℤ) ^ i := by
      rw [pow_mul]
      norm_num
    rw [hsign] at h
    linarith
  have h9 := sum_fibZ_nine n
  have h3 := sum_alt_fibZ_three n
  have hneg : (-1 : ℤ) ^ n = -1 := Odd.neg_one_pow hodd
  rw [hneg] at h3
  linarith

private lemma fibZ_two_mul_even_succ_mod (k : ℕ) (heven : Even k) :
    (fibZ (2 * k + 1) : ZMod (Nat.fib k)) = 1 := by
  have h21 : fibZ (2 * k + 1) = fibZ k ^ 2 + fibZ (k + 1) ^ 2 := by
    have := fibZ_add k k
    have heq : k + k + 1 = 2 * k + 1 := by omega
    rw [heq] at this
    linarith
  have hc := cassini k
  have hpos : (-1 : ℤ) ^ k = 1 := Even.neg_one_pow heven
  rw [hpos] at hc
  have hcast : (fibZ k : ZMod (Nat.fib k)) = 0 := by
    simp [fibZ]
  have hkey : fibZ (2 * k + 1) = 1 + fibZ k * (2 * fibZ k + fibZ (k + 1)) := by
    linarith
  rw [hkey]
  push_cast
  rw [hcast]
  ring

private lemma fibZ_mul_two_even_mod (k m : ℕ) (heven : Even k) :
    (fibZ (2 * m * k) : ZMod (Nat.fib k)) = 0 ∧
      (fibZ (2 * m * k + 1) : ZMod (Nat.fib k)) = 1 := by
  induction m with
  | zero =>
    simp [fibZ]
  | succ m ih =>
    have h0 : (fibZ (2 * (m + 1) * k) : ZMod (Nat.fib k)) = 0 := by
      have hdvd : Nat.fib k ∣ Nat.fib (2 * (m + 1) * k) :=
        Nat.fib_dvd k (2 * (m + 1) * k) ⟨2 * (m + 1), by ring⟩
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (Int.natCast_dvd_natCast.2 hdvd)
    refine ⟨h0, ?_⟩
    have hadd := fibZ_add (2 * m * k) (2 * k)
    have heq : 2 * m * k + 2 * k + 1 = 2 * (m + 1) * k + 1 := by ring
    rw [heq] at hadd
    have h2k0 : (fibZ (2 * k) : ZMod (Nat.fib k)) = 0 := by
      have hdvd : Nat.fib k ∣ Nat.fib (2 * k) := Nat.fib_dvd k (2 * k) ⟨2, by ring⟩
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (Int.natCast_dvd_natCast.2 hdvd)
    have h2k1 := fibZ_two_mul_even_succ_mod k heven
    rw [hadd]
    push_cast
    rw [ih.1, ih.2, h2k0, h2k1]
    ring

private lemma fibZ_back_3_9 (N a : ℕ) (ha : 9 ≤ a)
    (h0 : (fibZ a : ZMod N) = 0) (h1 : (fibZ (a + 1) : ZMod N) = 1) :
    (fibZ (a - 3) : ZMod N) = 2 ∧ (fibZ (a - 9) : ZMod N) = 34 := by
  have step : ∀ j : ℕ,
      (fibZ j : ZMod N) = (fibZ (j + 2) : ZMod N) - (fibZ (j + 1) : ZMod N) := by
    intro j
    have h := fibZ_add_two j
    have : fibZ j = fibZ (j + 2) - fibZ (j + 1) := by linarith
    rw [this]; push_cast; rfl
  have hm1 : (fibZ (a - 1) : ZMod N) = 1 := by
    have := step (a - 1)
    have e1 : a - 1 + 2 = a + 1 := by omega
    have e2 : a - 1 + 1 = a := by omega
    rw [e1, e2, h1, h0] at this; linear_combination this
  have hm2 : (fibZ (a - 2) : ZMod N) = -1 := by
    have := step (a - 2)
    have e1 : a - 2 + 2 = a := by omega
    have e2 : a - 2 + 1 = a - 1 := by omega
    rw [e1, e2, h0, hm1] at this; linear_combination this
  have hm3 : (fibZ (a - 3) : ZMod N) = 2 := by
    have := step (a - 3)
    have e1 : a - 3 + 2 = a - 1 := by omega
    have e2 : a - 3 + 1 = a - 2 := by omega
    rw [e1, e2, hm1, hm2] at this; linear_combination this
  have hm4 : (fibZ (a - 4) : ZMod N) = -3 := by
    have := step (a - 4)
    have e1 : a - 4 + 2 = a - 2 := by omega
    have e2 : a - 4 + 1 = a - 3 := by omega
    rw [e1, e2, hm2, hm3] at this; linear_combination this
  have hm5 : (fibZ (a - 5) : ZMod N) = 5 := by
    have := step (a - 5)
    have e1 : a - 5 + 2 = a - 3 := by omega
    have e2 : a - 5 + 1 = a - 4 := by omega
    rw [e1, e2, hm3, hm4] at this; linear_combination this
  have hm6 : (fibZ (a - 6) : ZMod N) = -8 := by
    have := step (a - 6)
    have e1 : a - 6 + 2 = a - 4 := by omega
    have e2 : a - 6 + 1 = a - 5 := by omega
    rw [e1, e2, hm4, hm5] at this; linear_combination this
  have hm7 : (fibZ (a - 7) : ZMod N) = 13 := by
    have := step (a - 7)
    have e1 : a - 7 + 2 = a - 5 := by omega
    have e2 : a - 7 + 1 = a - 6 := by omega
    rw [e1, e2, hm5, hm6] at this; linear_combination this
  have hm8 : (fibZ (a - 8) : ZMod N) = -21 := by
    have := step (a - 8)
    have e1 : a - 8 + 2 = a - 6 := by omega
    have e2 : a - 8 + 1 = a - 7 := by omega
    rw [e1, e2, hm6, hm7] at this; linear_combination this
  have hm9 : (fibZ (a - 9) : ZMod N) = 34 := by
    have := step (a - 9)
    have e1 : a - 9 + 2 = a - 7 := by omega
    have e2 : a - 9 + 1 = a - 8 := by omega
    rw [e1, e2, hm7, hm8] at this; linear_combination this
  exact ⟨hm3, hm9⟩

private lemma fib_mod4_step (m : ℕ) : Nat.fib (m + 6) % 4 = Nat.fib m % 4 := by
  have h := Nat.fib_add m 5
  have heq : m + 5 + 1 = m + 6 := by omega
  rw [heq] at h
  have f5 : Nat.fib 5 = 5 := by decide
  have f6 : Nat.fib 6 = 8 := by decide
  rw [f5, f6] at h
  omega

private lemma fib_mod4_of_mod6 (m : ℕ) : Nat.fib m % 4 = Nat.fib (m % 6) % 4 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm : m < 6
    · rw [Nat.mod_eq_of_lt hm]
    · have hm6 : m = (m - 6) + 6 := by omega
      rw [hm6, fib_mod4_step, ih (m - 6) (by omega)]
      have : (m - 6 + 6) % 6 = (m - 6) % 6 := by omega
      rw [this]

private lemma fib_mod5_dvd_iff (m : ℕ) : 5 ∣ Nat.fib m ↔ 5 ∣ m := by
  have step : ∀ k, Nat.fib (k + 5) = 5 * Nat.fib (k + 1) + 3 * Nat.fib k := by
    intro k
    have h := Nat.fib_add k 4
    have heq : k + 4 + 1 = k + 5 := by omega
    rw [heq] at h
    have f4 : Nat.fib 4 = 3 := by decide
    have f5 : Nat.fib 5 = 5 := by decide
    rw [f4, f5] at h
    linarith
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm : m < 5
    · interval_cases m <;> decide
    · have hm5 : m = (m - 5) + 5 := by omega
      rw [hm5, step]
      have h1 : 5 ∣ 5 * Nat.fib (m - 5 + 1) + 3 * Nat.fib (m - 5) ↔ 5 ∣ Nat.fib (m - 5) := by
        omega
      have h2 : 5 ∣ m - 5 + 5 ↔ 5 ∣ m - 5 := by omega
      rw [h1, h2]
      exact ih (m - 5) (by omega)

private lemma fib_mod19_dvd_iff (m : ℕ) : 19 ∣ Nat.fib m ↔ 18 ∣ m := by
  have step : ∀ k, Nat.fib (k + 18) = 2584 * Nat.fib (k + 1) + 1597 * Nat.fib k := by
    intro k
    have h := Nat.fib_add k 17
    have heq : k + 17 + 1 = k + 18 := by omega
    rw [heq] at h
    have f17 : Nat.fib 17 = 1597 := by decide
    have f18 : Nat.fib 18 = 2584 := by decide
    rw [f17, f18] at h
    linarith
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm : m < 18
    · interval_cases m <;> decide
    · have hm18 : m = (m - 18) + 18 := by omega
      rw [hm18, step]
      have h1 : 19 ∣ 2584 * Nat.fib (m - 18 + 1) + 1597 * Nat.fib (m - 18) ↔
          19 ∣ Nat.fib (m - 18) := by
        omega
      have h2 : 18 ∣ m - 18 + 18 ↔ 18 ∣ m - 18 := by omega
      rw [h1, h2]
      exact ih (m - 18) (by omega)

private lemma fib_mat_pow (p : ℕ) [Fact (Nat.Prime p)] (k : ℕ) :
    (!![(1 : ZMod p), 1; 1, 0]) ^ (k + 1) =
      !![(Nat.fib (k + 2) : ZMod p), (Nat.fib (k + 1) : ZMod p);
         (Nat.fib (k + 1) : ZMod p), (Nat.fib k : ZMod p)] := by
  induction k with
  | zero =>
    ext i j; fin_cases i <;> fin_cases j <;> simp [Nat.fib]
  | succ k ih =>
    rw [pow_succ, ih]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Nat.fib_add_two] <;> ring

private lemma fib_two_mul_prime_mod (p : ℕ) (hp : Nat.Prime p) (hpmod : p % 30 = 17) :
    (Nat.fib (2 * p) : ZMod p) = -1 := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hp2 : p ≠ 2 := by omega
  have hp5 : p ≠ 5 := by omega
  have h5_pow : (5 : ZMod p) ^ (p / 2) = -1 := by
    have hqr := legendreSym.quadratic_reciprocity hp2 (by decide : (5 : ℕ) ≠ 2) hp5
    have h52 : (-1 : ℤ) ^ (p / 2 * (5 / 2)) = 1 := by
      have : (5 : ℕ) / 2 = 2 := by decide
      rw [this, mul_comm, pow_mul]
      norm_num
    rw [h52] at hqr
    have hleg5 : legendreSym 5 p = -1 := by
      rw [legendreSym.mod 5 p]
      have hpm : (p : ℤ) % ((5 : ℕ) : ℤ) = 2 := by omega
      rw [hpm]
      norm_num [legendreSym.at_two]
    have hlegp : legendreSym p 5 = -1 := by
      rw [hleg5] at hqr
      norm_cast at hqr
      change (-1 : ℤ) * legendreSym p 5 = 1 at hqr
      linarith
    have heq := legendreSym.eq_pow p 5
    rw [hlegp] at heq
    simpa using heq.symm
  let A : Matrix (Fin 2) (Fin 2) (ZMod p) := !![1, 1; 1, 0]
  let B : Matrix (Fin 2) (Fin 2) (ZMod p) := !![1, 2; 2, -1]
  have h2A : (2 : ZMod p) • A = 1 + B := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, B] <;> ring
  have hB2 : B ^ 2 = (5 : ZMod p) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
    rw [sq]
    ext i j; fin_cases i <;> fin_cases j <;> simp [B, Matrix.mul_apply] <;> ring
  have hBp : B ^ p = -B := by
    have hpodd : p = 2 * (p / 2) + 1 := by omega
    have h1 : B ^ p = B ^ (2 * (p / 2) + 1) := congrArg (fun k => B ^ k) hpodd
    rw [h1, pow_succ, pow_mul, hB2, smul_pow, one_pow, h5_pow]
    simp
  have h1Bp : (1 + B) ^ p = 1 + B ^ p := by
    have hcomm : Commute (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) B := Commute.one_left B
    rw [hcomm.add_pow, Finset.sum_range_succ]
    have hsplit : Finset.range p = Finset.range ((p - 1) + 1) := by congr 1; omega
    rw [hsplit, Finset.sum_range_succ']
    have hmid : ∑ k ∈ Finset.range (p - 1),
        B ^ (p - (k + 1)) * (p.choose (k + 1) : Matrix (Fin 2) (Fin 2) (ZMod p)) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [Finset.mem_range] at hk
      have hdvd : p ∣ p.choose (k + 1) := hp.dvd_choose_self (by omega) (by omega)
      have hz : ((p.choose (k + 1) : ℕ) : ZMod p) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).2 hdvd
      have hzm : (p.choose (k + 1) : Matrix (Fin 2) (Fin 2) (ZMod p)) = 0 := by
        ext i j; simp [Matrix.natCast_apply, hz]
      rw [hzm, mul_zero]
    simp only [Nat.choose_self, Nat.choose_zero_right, Nat.sub_self, Nat.sub_zero,
      pow_zero, one_pow, one_mul, mul_one, Nat.cast_one]
    rw [hmid, zero_add, add_comm]
  have h2Ap : (2 : ZMod p) • A ^ p = 1 - B := by
    have h1 : ((2 : ZMod p) • A) ^ p = (1 + B) ^ p := congrArg (· ^ p) h2A
    rw [smul_pow, ZMod.pow_card, h1Bp, hBp] at h1
    simpa [sub_eq_add_neg] using h1
  have hAp : A ^ p =
      !![(Nat.fib (p + 1) : ZMod p), (Nat.fib p : ZMod p);
         (Nat.fib p : ZMod p), (Nat.fib (p - 1) : ZMod p)] := by
    have hp1 : p = (p - 1) + 1 := by omega
    have h1 : A ^ p = A ^ ((p - 1) + 1) := congrArg (fun k => A ^ k) hp1
    rw [h1, fib_mat_pow p (p - 1)]
    have e1 : p - 1 + 2 = p + 1 := by omega
    have e2 : p - 1 + 1 = p := by omega
    rw [e1, e2]
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).1 (by simpa using h)
    have hle := Nat.le_of_dvd (by decide) hdvd
    omega
  have hFp : (Nat.fib p : ZMod p) = -1 := by
    have h01 := congrFun (congrFun h2Ap 0) 1
    rw [hAp] at h01
    simp [B] at h01
    exact mul_left_cancel₀ h2ne (by linear_combination h01)
  have hFp1 : (Nat.fib (p + 1) : ZMod p) = 0 := by
    have h00 := congrFun (congrFun h2Ap 0) 0
    rw [hAp] at h00
    simp [B] at h00
    exact h00.resolve_left h2ne
  have h2mul := fibZ_two_mul p
  have hcast : (fibZ (2 * p) : ZMod p) = (Nat.fib (2 * p) : ZMod p) := by simp [fibZ]
  rw [← hcast, h2mul]
  push_cast
  simp only [fibZ, Int.cast_natCast]
  rw [hFp, hFp1]
  ring

private lemma prime_gives_solution (p : ℕ) (hp : Nat.Prime p) (hpmod : p % 30 = 17) :
    let n := Nat.fib (2 * p)
    1 < n ∧ Odd n ∧ n ∣ Finset.sum (Finset.Icc 1 n) (fun i => Nat.fib (3 * i) ^ 3) := by
  intro n
  have hmod4 : n % 4 = 3 := by
    dsimp only [n]
    rw [fib_mod4_of_mod6]
    have h6 : (2 * p) % 6 = 4 := by omega
    rw [h6]
    decide
  have hodd : Odd n := by
    rw [Nat.odd_iff]
    omega
  have hgt1 : 1 < n := by omega
  have hcop380 : Nat.Coprime n 380 := by
    have h2 : ¬ 2 ∣ n := by omega
    have h5 : ¬ 5 ∣ n := by
      dsimp only [n]
      rw [fib_mod5_dvd_iff]
      omega
    have h19 : ¬ 19 ∣ n := by
      dsimp only [n]
      rw [fib_mod19_dvd_iff]
      intro h18
      have h9 : 9 ∣ p := by omega
      have h3 : 3 ∣ p := dvd_trans (by decide : 3 ∣ 9) h9
      have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).1 h3
      omega
    have hc2 : Nat.Coprime n 2 := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 h2 |>.symm
    have hc5 : Nat.Coprime n 5 := (Nat.Prime.coprime_iff_not_dvd (by decide)).2 h5 |>.symm
    have hc19 : Nat.Coprime n 19 := (Nat.Prime.coprime_iff_not_dvd (by decide)).2 h19 |>.symm
    have h380 : (380 : ℕ) = 2 * 2 * 5 * 19 := by decide
    rw [h380]
    exact ((hc2.mul_right hc2).mul_right hc5).mul_right hc19
  have hp_dvd : p ∣ n + 1 := by
    have h := fib_two_mul_prime_mod p hp hpmod
    have hz : ((n + 1 : ℕ) : ZMod p) = 0 := by
      push_cast
      dsimp only [n]
      rw [h]
      ring
    exact (ZMod.natCast_eq_zero_iff (n + 1) p).1 hz
  have h4_dvd : 4 ∣ n + 1 := by omega
  have h4p_dvd : 4 * p ∣ n + 1 := by
    have hcop4p : Nat.Coprime 4 p := by
      have : Nat.Coprime 2 p := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 (by omega)
      simpa [show (4 : ℕ) = 2 * 2 by rfl] using this.mul_left this
    exact hcop4p.mul_dvd_of_dvd_of_dvd h4_dvd hp_dvd
  obtain ⟨q, hq⟩ := h4p_dvd
  have h9n9 : 9 * n + 9 = 2 * (9 * q) * (2 * p) := by
    have : 9 * n + 9 = 9 * (n + 1) := by ring
    rw [this, hq]; ring
  have h3n3 : 3 * n + 3 = 2 * (3 * q) * (2 * p) := by
    have : 3 * n + 3 = 3 * (n + 1) := by ring
    rw [this, hq]; ring
  have heven2p : Even (2 * p) := ⟨p, by ring⟩
  have hM9 := fibZ_mul_two_even_mod (2 * p) (9 * q) heven2p
  have hM3 := fibZ_mul_two_even_mod (2 * p) (3 * q) heven2p
  rw [← h9n9] at hM9
  rw [← h3n3] at hM3
  have hb9 := fibZ_back_3_9 n (9 * n + 9) (by omega) hM9.1 hM9.2
  have hb3 := fibZ_back_3_9 n (3 * n + 3) (by omega) hM3.1 hM3.2
  have heq9 : 9 * n + 9 - 9 = 9 * n := by omega
  have heq3 : 3 * n + 3 - 3 = 3 * n := by omega
  rw [heq9] at hb9
  rw [heq3] at hb3
  have hclosed := sum_cube_closed_odd n hodd
  have hmod0 : ((380 * (∑ i ∈ Finset.Icc 1 n, fibZ (3 * i) ^ 3) : ℤ) : ZMod n) = 0 := by
    rw [hclosed]
    push_cast
    rw [hM9.1, hb9.2, hM3.1, hb3.1]
    ring
  have hdvdZ : (n : ℤ) ∣ 380 * (∑ i ∈ Finset.Icc 1 n, fibZ (3 * i) ^ 3) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hmod0
  have hsumCast : (∑ i ∈ Finset.Icc 1 n, fibZ (3 * i) ^ 3) =
      ((∑ i ∈ Finset.Icc 1 n, Nat.fib (3 * i) ^ 3 : ℕ) : ℤ) := by
    simp [fibZ]
  rw [hsumCast] at hdvdZ
  have hdvdN : n ∣ 380 * (∑ i ∈ Finset.Icc 1 n, Nat.fib (3 * i) ^ 3) := by
    have : (n : ℤ) ∣ ((380 * (∑ i ∈ Finset.Icc 1 n, Nat.fib (3 * i) ^ 3) : ℕ) : ℤ) := by
      simpa using hdvdZ
    exact Int.natCast_dvd_natCast.1 this
  exact ⟨hgt1, hodd, hcop380.dvd_of_dvd_mul_left hdvdN⟩

theorem wishpool_solution : wishpool_target_prop := by
  rw [wishpool_target_prop, Set.infinite_iff_exists_gt]
  intro M
  have hunit : IsUnit (17 : ZMod 30) := by
    change IsUnit ((17 : ℕ) : ZMod 30)
    rw [ZMod.isUnit_iff_coprime]
    decide
  obtain ⟨p, hp_gt, hp_prime, hp_mod⟩ :=
    Nat.forall_exists_prime_gt_and_eq_mod hunit (max M 17)
  have hpmod : p % 30 = 17 := by
    have h1 : (p : ZMod 30).val = (17 : ZMod 30).val := congrArg ZMod.val hp_mod
    have h2 : (17 : ZMod 30).val = 17 := by decide
    rw [h2, ZMod.val_natCast] at h1
    exact h1
  have hsol := prime_gives_solution p hp_prime hpmod
  refine ⟨Nat.fib (2 * p), hsol, ?_⟩
  have hfib_ge : p ≤ Nat.fib (2 * p) := by
    have hmono := Nat.fib_mono (show p + 1 ≤ 2 * p by omega)
    have hlin : ∀ k : ℕ, k ≤ Nat.fib (k + 1) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        cases k with
        | zero => simp
        | succ k =>
          have h := @Nat.fib_add_two (k + 1)
          have heq : k + 1 + 2 = k + 1 + 1 + 1 := by omega
          rw [heq] at h
          have hpos : 1 ≤ Nat.fib (k + 1) := Nat.fib_pos.2 (by omega)
          omega
    exact le_trans (hlin p) hmono
  omega
