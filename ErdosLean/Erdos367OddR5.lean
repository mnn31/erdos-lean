import FormalConjectures.ErdosProblems.«367»

/-!
# Erdős Problem 367: lower bounds for products of `r`-full parts

`B r n` (`Erdos367.B`) is the `r`-full part of `n`. Write
`E_{r,k} = limsup_n log (∏_{n ≤ m < n + k} B r m) / log n`. Each main theorem says that for every
`k ≥ 2` and `ε > 0` there are infinitely many `n` with
`∏_{n ≤ m < n + k} B r m ≥ n ^ (θ - ε)`, that is, `E_{r,k} ≥ θ`:

1. `erdos_367.variants.five_full_lower`: `θ = 5/4` for `r = 5`. On the Pell orbit of
   `x² - 77 y² = 1` (fundamental solution `(351, 40)`) the identity
   `(x² + 6xy - 35y²)⁵ (x² - 30xy + 253y²) - (x² - 77y²)⁶ = 1728 y⁵ E₇(x, y)`
   gives `n = 1728 y⁵ E₇` and `n + 1 = (x² + 6xy - 35y²)⁵ (x² - 30xy + 253y²)`.
   Then `y⁵ ∣ n`, `(x² + 6xy - 35y²)⁵ ∣ n + 1` and `n ≍ y¹²`, so the product is `≳ n^{15/12}`.
2. `erdos_367.variants.three_full_lower`: `θ = 3/2` for `r = 3`, from
   `x³ (9x - 8y) - 64 y (x - y)³ = (3x² - 12xy + 8y²)²` on the orbit of `(3, 1)` for
   `3x² - 12xy + 8y² = -1`: `n = 64 y (x - y)³`, `n + 1 = x³ (9x - 8y)`, `n ≍ y⁴`.
3. `erdos_367.variants.odd_full_lower`: `θ = 1 + (r² + 1) / (r (r² - r + 1))` for every odd
   `r ≥ 5`. Let `q(w) = Gc ∑_{i<r} (-1)^{r-1-i} C(r-1, i) w^i / (r i + 1)` (integer coefficients),
   so that `t q(t^r) = Gc ∫_0^t (u^r - 1)^{r-1} du`, and `s = q(1) > 0`. Then
   `q + r w q' = Gc (w - 1)^{r-1}`, hence `(w - 1)^r ∣ w q(w)^r - s^r`; write the quotient `L`.
   For `y ∈ ℕ` put `w = (s y)^r`, `m = y q(w)` and `n = m^r - 1`, so `B r (n + 1) = n + 1` and
   `s^r n = (w - 1)^r L(w)`. An explicit Bezout identity for `L, L'`, a Schur-type choice of a prime
   `p`, and Hensel's lemma (`hensels_lemma`) give `y` with `p^{r j} ∣ L(w)` and `y < 2 p^{r j}`.
   Then `B r n ≥ ((w - 1) p^j)^r ≳ y^{r² + 1}` and `n ≍ y^{r (r² - r + 1)}`.

The step from such a family to the `∃ᶠ` statement is `freq_of_family`.

The statements are not in formal-conjectures at the commit pinned in `lakefile.toml`; they are
copied verbatim from the proposed variants in `FormalConjectures/ErdosProblems/367.lean`. They use
only `Erdos367.B`, whose definition is the same at the pinned commit.
-/

open Filter Finset Polynomial

namespace ErdosLean.Erdos367OddR5

open Erdos367

/- ## The `r`-full part -/

lemma B_eq_prod_filter (r n : ℕ) :
    B r n = (Finsupp.filter (fun p => r ≤ n.factorization p) n.factorization).prod
      (fun p e => p ^ e) := by
  unfold B Finsupp.prod
  rw [Finsupp.support_filter]
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [Finsupp.filter_apply, if_pos (Finset.mem_filter.1 hp).2]

lemma factorization_B (r n : ℕ) :
    (B r n).factorization = Finsupp.filter (fun p => r ≤ n.factorization p) n.factorization := by
  rw [B_eq_prod_filter]
  apply Nat.prod_pow_factorization_eq_self
  intro p hp
  rw [Finsupp.support_filter, Finset.mem_filter] at hp
  exact Nat.prime_of_mem_primeFactors hp.1

lemma B_pos (r n : ℕ) : 0 < B r n := by
  unfold B
  refine Finset.prod_pos fun p hp => pow_pos ?_ _
  exact (Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hp).1).pos

lemma pow_dvd_B {r d n : ℕ} (hn : n ≠ 0) (h : d ^ r ∣ n) : d ^ r ∣ B r n := by
  have hd : d ^ r ≠ 0 := fun h0 => hn (by rw [h0] at h; exact zero_dvd_iff.1 h)
  rw [← Nat.factorization_le_iff_dvd hd (B_pos r n).ne']
  have hle := (Nat.factorization_le_iff_dvd hd hn).2 h
  intro p
  rw [factorization_B]
  by_cases hp : (d ^ r).factorization p = 0
  · rw [hp]; exact Nat.zero_le _
  · have h1 : (d ^ r).factorization p = r * d.factorization p := by
      rw [Nat.factorization_pow]; rfl
    have hrp : r ≤ n.factorization p := by
      have h2 : 1 ≤ d.factorization p := by
        rcases Nat.eq_zero_or_pos (d.factorization p) with h0 | h0
        · exact absurd (by rw [h1, h0, mul_zero]) hp
        · exact h0
      calc r = r * 1 := (mul_one r).symm
        _ ≤ r * d.factorization p := Nat.mul_le_mul_left r h2
        _ = (d ^ r).factorization p := h1.symm
        _ ≤ n.factorization p := hle p
    rw [Finsupp.filter_apply, if_pos hrp]
    exact hle p

lemma pow_le_B {r d n : ℕ} (hn : n ≠ 0) (h : d ^ r ∣ n) : d ^ r ≤ B r n :=
  Nat.le_of_dvd (B_pos r n) (pow_dvd_B hn h)

lemma pow_mul_pow_le_B {r d₁ d₂ n : ℕ} (hn : n ≠ 0) (h₁ : d₁ ^ r ∣ n) (h₂ : d₂ ^ r ∣ n + 1) :
    d₁ ^ r * d₂ ^ r ≤ B r n * B r (n + 1) :=
  Nat.mul_le_mul (pow_le_B hn h₁) (pow_le_B (Nat.succ_ne_zero n) h₂)

lemma B_mul_B_le_prod (r k n : ℕ) (hk : 2 ≤ k) :
    B r n * B r (n + 1) ≤ ∏ m ∈ Finset.Ico n (n + k), B r m := by
  have h2 : ∏ m ∈ Finset.Ico n (n + 2), B r m = B r n * B r (n + 1) := by
    rw [show n + 2 = n + 1 + 1 by ring, Finset.prod_Ico_succ_top (by omega),
      Finset.prod_Ico_succ_top le_rfl, Finset.Ico_self, Finset.prod_empty, one_mul]
  rw [← Finset.prod_Ico_consecutive _ (show n ≤ n + 2 by omega) (show n + 2 ≤ n + k by omega), h2]
  exact Nat.le_mul_of_pos_right _ (Finset.prod_pos fun m _ => B_pos r m)

/- ## From a family of good pairs to a frequently-statement -/

lemma freq_core (A D b : ℕ) (hD : 0 < D) (C c : ℝ) (hC : 1 ≤ C) (hc : 0 < c)
    (F : ℕ → ℕ)
    (H : ∀ Y : ℕ, ∃ n y : ℕ, Y ≤ y ∧ y ≤ n ∧ (n : ℝ) ≤ C * (y : ℝ) ^ D ∧
      (n : ℝ) ^ b * (y : ℝ) ^ A ≤ c * F n)
    (ε : ℝ) (hε : 0 < ε) (hεA : ε < (A : ℝ) / D) :
    ∃ᶠ n : ℕ in atTop, 1 ≤ n ∧ (n : ℝ) ^ ((b : ℝ) + (A : ℝ) / D - ε) ≤ F n := by
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
  have hDε : 0 < (D : ℝ) * ε := mul_pos hDpos hε
  have hθpos : 0 < (A : ℝ) / D - ε := by linarith
  have hev : ∀ᶠ y : ℕ in atTop, c * C ^ ((A : ℝ) / D - ε) ≤ (y : ℝ) ^ ((D : ℝ) * ε) :=
    ((tendsto_rpow_atTop hDε).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  obtain ⟨Y0, hY0⟩ := Filter.eventually_atTop.1 hev
  rw [Filter.frequently_atTop]
  intro N
  obtain ⟨n, y, hy, hyn, hnC, hF⟩ := H (max (max N Y0) 1)
  have hy1 : 1 ≤ y := le_trans (le_max_right _ _) hy
  have hyY0 : Y0 ≤ y := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hy
  have hNy : N ≤ y := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hy
  refine ⟨n, le_trans hNy hyn, le_trans hy1 hyn, ?_⟩
  have hyR : (1 : ℝ) ≤ y := by exact_mod_cast hy1
  have hypos : (0 : ℝ) < y := by linarith
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast le_trans hy1 hyn
  have hnpos : (0 : ℝ) < n := by linarith
  have hkey := hY0 y hyY0
  have e1 : (n : ℝ) ^ ((b : ℝ) + A / D - ε) = (n : ℝ) ^ b * (n : ℝ) ^ ((A : ℝ) / D - ε) := by
    rw [show (b : ℝ) + A / D - ε = (b : ℝ) + ((A : ℝ) / D - ε) by ring,
      Real.rpow_add hnpos, Real.rpow_natCast]
  have hexp : (D : ℝ) * ((A : ℝ) / D - ε) = A - D * ε := by
    field_simp
  have e2 : (n : ℝ) ^ ((A : ℝ) / D - ε) ≤
      C ^ ((A : ℝ) / D - ε) * (y : ℝ) ^ ((A : ℝ) - D * ε) := by
    calc (n : ℝ) ^ ((A : ℝ) / D - ε) ≤ (C * (y : ℝ) ^ D) ^ ((A : ℝ) / D - ε) :=
          Real.rpow_le_rpow hnpos.le hnC hθpos.le
      _ = C ^ ((A : ℝ) / D - ε) * ((y : ℝ) ^ D) ^ ((A : ℝ) / D - ε) :=
          Real.mul_rpow (by linarith) (by positivity)
      _ = C ^ ((A : ℝ) / D - ε) * (y : ℝ) ^ ((A : ℝ) - D * ε) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hypos.le, hexp]
  have e3 : (y : ℝ) ^ A = (y : ℝ) ^ ((A : ℝ) - D * ε) * (y : ℝ) ^ ((D : ℝ) * ε) := by
    rw [← Real.rpow_add hypos, sub_add_cancel, Real.rpow_natCast]
  have hnb : 0 ≤ (n : ℝ) ^ b := by positivity
  have hyAε : 0 ≤ (y : ℝ) ^ ((A : ℝ) - D * ε) := (Real.rpow_pos_of_pos hypos _).le
  rw [e1]
  have h4 : c * ((n : ℝ) ^ b * (C ^ ((A : ℝ) / D - ε) * (y : ℝ) ^ ((A : ℝ) - D * ε))) ≤
      c * F n := by
    calc c * ((n : ℝ) ^ b * (C ^ ((A : ℝ) / D - ε) * (y : ℝ) ^ ((A : ℝ) - D * ε)))
        = (n : ℝ) ^ b * (y : ℝ) ^ ((A : ℝ) - D * ε) * (c * C ^ ((A : ℝ) / D - ε)) := by ring
      _ ≤ (n : ℝ) ^ b * (y : ℝ) ^ ((A : ℝ) - D * ε) * (y : ℝ) ^ ((D : ℝ) * ε) :=
          mul_le_mul_of_nonneg_left hkey (mul_nonneg hnb hyAε)
      _ = (n : ℝ) ^ b * (y : ℝ) ^ A := by rw [e3]; ring
      _ ≤ c * F n := hF
  calc (n : ℝ) ^ b * (n : ℝ) ^ ((A : ℝ) / D - ε)
      ≤ (n : ℝ) ^ b * (C ^ ((A : ℝ) / D - ε) * (y : ℝ) ^ ((A : ℝ) - D * ε)) :=
        mul_le_mul_of_nonneg_left e2 hnb
    _ ≤ F n := le_of_mul_le_mul_left h4 hc

/-- If for every `Y` there is a pair `n ≥ y ≥ Y` with `n ≤ C y ^ D` and
`n ^ b y ^ A ≤ c F(n)`, then `F(n) ≥ n ^ (b + A / D - ε)` for infinitely many `n`. -/
lemma freq_of_family (θ : ℝ) (A D b : ℕ) (hA : 0 < A) (hD : 0 < D)
    (hθ : θ = (b : ℝ) + (A : ℝ) / D) (C c : ℝ) (hC : 1 ≤ C) (hc : 0 < c) (F : ℕ → ℕ)
    (H : ∀ Y : ℕ, ∃ n y : ℕ, Y ≤ y ∧ y ≤ n ∧ (n : ℝ) ≤ C * (y : ℝ) ^ D ∧
      (n : ℝ) ^ b * (y : ℝ) ^ A ≤ c * F n)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ᶠ n : ℕ in atTop, (n : ℝ) ^ (θ - ε) ≤ F n := by
  have hApos : (0 : ℝ) < (A : ℝ) / D :=
    div_pos (by exact_mod_cast hA) (by exact_mod_cast hD)
  have hε'pos : 0 < min ε ((A : ℝ) / D / 2) := lt_min hε (by linarith)
  have hε'lt : min ε ((A : ℝ) / D / 2) < (A : ℝ) / D :=
    lt_of_le_of_lt (min_le_right _ _) (by linarith)
  refine (freq_core A D b hD C c hC hc F H _ hε'pos hε'lt).mono fun n hn => ?_
  refine le_trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn.1) ?_) hn.2
  rw [hθ]
  linarith [min_le_left ε ((A : ℝ) / D / 2)]

/- ## `r = 5`: the Pell family for `x ^ 2 - 77 y ^ 2 = 1` -/

/-- The degree `7` form of the `r = 5` identity. -/
def E7 (x y : ℤ) : ℤ :=
  77 * x ^ 7 + 1540 * x ^ 6 * y - 1749 * x ^ 5 * y ^ 2 - 168630 * x ^ 4 * y ^ 3
    - 202125 * x ^ 3 * y ^ 4 + 7425264 * x ^ 2 * y ^ 5 + 7503125 * x * y ^ 6
    - 128304638 * y ^ 7

lemma identity5 (x y : ℤ) :
    (x ^ 2 + 6 * x * y - 35 * y ^ 2) ^ 5 * (x ^ 2 - 30 * x * y + 253 * y ^ 2)
      - (x ^ 2 - 77 * y ^ 2) ^ 6 = 1728 * y ^ 5 * E7 x y := by
  unfold E7; ring

lemma pell5_key (x y : ℤ) (h : x ^ 2 - 77 * y ^ 2 = 1) :
    (x ^ 2 + 6 * x * y - 35 * y ^ 2) ^ 5 * (x ^ 2 - 30 * x * y + 253 * y ^ 2)
      = 1728 * y ^ 5 * E7 x y + 1 := by
  have hid := identity5 x y
  rw [h, one_pow] at hid
  linarith

lemma core5 (x : ℤ) (Y : ℕ) (hx : 0 < x) (hY : 1 ≤ Y) (h : x ^ 2 - 77 * (Y : ℤ) ^ 2 = 1) :
    ∃ n : ℕ, Y ≤ n ∧ n ≤ 10 ^ 12 * Y ^ 12 ∧ Y ^ 15 ≤ B 5 n * B 5 (n + 1) := by
  have hYz : (1 : ℤ) ≤ Y := by exact_mod_cast hY
  have h8 : 8 * (Y : ℤ) < x := by nlinarith
  have h9 : x ≤ 9 * (Y : ℤ) := by nlinarith
  have hid := pell5_key x Y h
  obtain ⟨a, ha⟩ : ∃ a : ℤ, a = x ^ 2 + 6 * x * Y - 35 * (Y : ℤ) ^ 2 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, b = x ^ 2 - 30 * x * Y + 253 * (Y : ℤ) ^ 2 := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : ℤ, e = E7 x Y := ⟨_, rfl⟩
  rw [← ha, ← hb, ← he] at hid
  have ha1 : 77 * (Y : ℤ) ^ 2 ≤ a := by rw [ha]; nlinarith
  have ha2 : a ≤ 100 * (Y : ℤ) ^ 2 := by rw [ha]; nlinarith
  have hb1 : 1 ≤ b := by rw [hb]; nlinarith [sq_nonneg (x - 15 * Y)]
  have hb2 : b ≤ 94 * (Y : ℤ) ^ 2 := by rw [hb]; nlinarith
  have ha0 : 0 ≤ a := by nlinarith
  have hb0 : 0 ≤ b := by linarith
  have he0 : 0 < e := by
    have h2a : 2 ≤ a := by nlinarith
    have h2 : 2 ≤ a ^ 5 * b := by
      have : a ≤ a ^ 5 := le_self_pow₀ (by linarith) (by norm_num)
      nlinarith
    have h3 : 0 < (1728 * (Y : ℤ) ^ 5) * e := by linarith
    exact pos_of_mul_pos_right h3 (by positivity)
  lift a to ℕ using ha0 with A
  lift b to ℕ using hb0 with Bq
  lift e to ℕ using he0.le with E
  have hidN : A ^ 5 * Bq = 1728 * Y ^ 5 * E + 1 := by exact_mod_cast hid
  have ha1N : 77 * Y ^ 2 ≤ A := by exact_mod_cast ha1
  have ha2N : A ≤ 100 * Y ^ 2 := by exact_mod_cast ha2
  have hb1N : 1 ≤ Bq := by exact_mod_cast hb1
  have hb2N : Bq ≤ 94 * Y ^ 2 := by exact_mod_cast hb2
  have he0N : 0 < E := by exact_mod_cast he0
  have hn0 : 1728 * Y ^ 5 * E ≠ 0 := by positivity
  refine ⟨1728 * Y ^ 5 * E, ?_, ?_, ?_⟩
  · have h1 : A ≤ A ^ 5 := Nat.le_self_pow (by norm_num) A
    have h2 : A ^ 5 ≤ A ^ 5 * Bq := Nat.le_mul_of_pos_right _ hb1N
    nlinarith
  · have h1 : A ^ 5 * Bq ≤ (100 * Y ^ 2) ^ 5 * (94 * Y ^ 2) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left ha2N 5) hb2N
    have h2 : (100 * Y ^ 2) ^ 5 * (94 * Y ^ 2) ≤ 10 ^ 12 * Y ^ 12 := by
      ring_nf; omega
    omega
  · have hdvd1 : Y ^ 5 ∣ 1728 * Y ^ 5 * E := ⟨1728 * E, by ring⟩
    have hdvd2 : A ^ 5 ∣ 1728 * Y ^ 5 * E + 1 := ⟨Bq, hidN.symm⟩
    have hle := pow_mul_pow_le_B hn0 hdvd1 hdvd2
    have hYA : Y ^ 2 ≤ A := le_trans (by nlinarith) ha1N
    calc Y ^ 15 = Y ^ 5 * (Y ^ 2) ^ 5 := by ring
      _ ≤ Y ^ 5 * A ^ 5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hYA 5)
      _ ≤ _ := hle

/-- The orbit of `(351, 40)` under the automorphism of `x ^ 2 - 77 y ^ 2`. -/
def pell5 : ℕ → ℤ × ℤ
  | 0 => (351, 40)
  | j + 1 => (351 * (pell5 j).1 + 3080 * (pell5 j).2, 40 * (pell5 j).1 + 351 * (pell5 j).2)

lemma pell5_spec (j : ℕ) :
    (pell5 j).1 ^ 2 - 77 * (pell5 j).2 ^ 2 = 1 ∧ 0 < (pell5 j).1 ∧ (j : ℤ) + 1 ≤ (pell5 j).2 := by
  induction j with
  | zero => simp [pell5]
  | succ j ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    simp only [pell5]
    refine ⟨by linear_combination h1, by nlinarith, by push_cast; nlinarith⟩

/- ## `r = 3`: the Pell family for `3 x ^ 2 - 12 x y + 8 y ^ 2 = -1` -/

lemma pell3_key (x y : ℤ) (h : 3 * x ^ 2 - 12 * x * y + 8 * y ^ 2 = -1) :
    x ^ 3 * (9 * x - 8 * y) = 64 * y * (x - y) ^ 3 + 1 := by
  linear_combination (3 * x ^ 2 - 12 * x * y + 8 * y ^ 2 - 1) * h

lemma core3 (x : ℤ) (Y : ℕ) (hY : 1 ≤ Y) (hx : 3 * (Y : ℤ) ≤ x)
    (h : 3 * x ^ 2 - 12 * x * Y + 8 * (Y : ℤ) ^ 2 = -1) :
    ∃ n : ℕ, Y ≤ n ∧ n ≤ 2304 * Y ^ 4 ∧ Y ^ 6 ≤ B 3 n * B 3 (n + 1) := by
  have hYz : (1 : ℤ) ≤ Y := by exact_mod_cast hY
  have h4 : x ≤ 4 * (Y : ℤ) := by nlinarith
  have hid := pell3_key x Y h
  obtain ⟨u, hu⟩ : ∃ u : ℤ, u = x - Y := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : ℤ, v = 9 * x - 8 * Y := ⟨_, rfl⟩
  rw [← hu, ← hv] at hid
  have hu1 : 2 * (Y : ℤ) ≤ u := by rw [hu]; linarith
  have hv1 : v ≤ 36 * (Y : ℤ) := by rw [hv]; linarith
  have hx0 : 0 ≤ x := by linarith
  have hu0 : 0 ≤ u := by linarith
  have hv0 : 0 ≤ v := by rw [hv]; linarith
  lift x to ℕ using hx0 with X
  lift u to ℕ using hu0 with U
  lift v to ℕ using hv0 with V
  have hidN : X ^ 3 * V = 64 * Y * U ^ 3 + 1 := by exact_mod_cast hid
  have hu1N : 2 * Y ≤ U := by exact_mod_cast hu1
  have hv1N : V ≤ 36 * Y := by exact_mod_cast hv1
  have hxN : 3 * Y ≤ X := by exact_mod_cast hx
  have h4N : X ≤ 4 * Y := by exact_mod_cast h4
  have hU1 : 1 ≤ U := by omega
  have hn0 : 64 * Y * U ^ 3 ≠ 0 := by positivity
  refine ⟨64 * Y * U ^ 3, ?_, ?_, ?_⟩
  · have : 1 ≤ U ^ 3 := Nat.one_le_pow _ _ hU1
    nlinarith
  · have h1 : X ^ 3 * V ≤ (4 * Y) ^ 3 * (36 * Y) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left h4N 3) hv1N
    have h2 : (4 * Y) ^ 3 * (36 * Y) = 2304 * Y ^ 4 := by ring
    omega
  · have hdvd1 : U ^ 3 ∣ 64 * Y * U ^ 3 := ⟨64 * Y, by ring⟩
    have hdvd2 : X ^ 3 ∣ 64 * Y * U ^ 3 + 1 := ⟨V, hidN.symm⟩
    have hle := pow_mul_pow_le_B hn0 hdvd1 hdvd2
    calc Y ^ 6 = Y ^ 3 * Y ^ 3 := by ring
      _ ≤ U ^ 3 * X ^ 3 :=
          Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 3) (Nat.pow_le_pow_left (by omega) 3)
      _ ≤ _ := hle

/-- The orbit of `(3, 1)` under an automorphism of `3 x ^ 2 - 12 x y + 8 y ^ 2`. -/
def pell3 : ℕ → ℤ × ℤ
  | 0 => (3, 1)
  | j + 1 => (19 * (pell3 j).1 - 16 * (pell3 j).2, 6 * (pell3 j).1 - 5 * (pell3 j).2)

lemma pell3_spec (j : ℕ) :
    3 * (pell3 j).1 ^ 2 - 12 * (pell3 j).1 * (pell3 j).2 + 8 * (pell3 j).2 ^ 2 = -1 ∧
      3 * (pell3 j).2 ≤ (pell3 j).1 ∧ (j : ℤ) + 1 ≤ (pell3 j).2 := by
  induction j with
  | zero => simp [pell3]
  | succ j ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    simp only [pell3]
    refine ⟨by linear_combination h1, by nlinarith, by push_cast; nlinarith⟩

/- ## Main statements for `r = 5` and `r = 3` -/

theorem erdos_367.variants.five_full_lower :
    ∀ k : ℕ, 2 ≤ k → ∀ ε : ℝ, 0 < ε →
      ∃ᶠ n : ℕ in atTop,
        (n : ℝ) ^ ((5 : ℝ) / 4 - ε) ≤ ((∏ m ∈ .Ico n (n + k), B 5 m : ℕ) : ℝ) := by
  intro k hk ε hε
  refine freq_of_family ((5 : ℝ) / 4) 15 12 0 (by norm_num) (by norm_num) (by norm_num)
    (10 ^ 12) 1 (by norm_num) one_pos (fun n => ∏ m ∈ Finset.Ico n (n + k), B 5 m) ?_ ε hε
  intro Y
  obtain ⟨h1, h2, h3⟩ := pell5_spec Y
  have hy0 : 0 ≤ (pell5 Y).2 := by linarith
  have hcast : (((pell5 Y).2.toNat : ℕ) : ℤ) = (pell5 Y).2 := Int.toNat_of_nonneg hy0
  rw [← hcast] at h1 h3
  obtain ⟨n, hyn, hnC, hB⟩ := core5 (pell5 Y).1 (pell5 Y).2.toNat h2 (by omega) h1
  refine ⟨n, (pell5 Y).2.toNat, by omega, hyn, by exact_mod_cast hnC, ?_⟩
  have := le_trans hB (B_mul_B_le_prod 5 k n hk)
  simp only [pow_zero, one_mul]
  exact_mod_cast this

theorem erdos_367.variants.three_full_lower :
    ∀ k : ℕ, 2 ≤ k → ∀ ε : ℝ, 0 < ε →
      ∃ᶠ n : ℕ in atTop,
        (n : ℝ) ^ ((3 : ℝ) / 2 - ε) ≤ ((∏ m ∈ .Ico n (n + k), B 3 m : ℕ) : ℝ) := by
  intro k hk ε hε
  refine freq_of_family ((3 : ℝ) / 2) 6 4 0 (by norm_num) (by norm_num) (by norm_num)
    2304 1 (by norm_num) one_pos (fun n => ∏ m ∈ Finset.Ico n (n + k), B 3 m) ?_ ε hε
  intro Y
  obtain ⟨h1, h2, h3⟩ := pell3_spec Y
  have hy0 : 0 ≤ (pell3 Y).2 := by linarith
  have hcast : (((pell3 Y).2.toNat : ℕ) : ℤ) = (pell3 Y).2 := Int.toNat_of_nonneg hy0
  rw [← hcast] at h1 h2 h3
  obtain ⟨n, hyn, hnC, hB⟩ := core3 (pell3 Y).1 (pell3 Y).2.toNat (by omega) h2 h1
  refine ⟨n, (pell3 Y).2.toNat, by omega, hyn, by exact_mod_cast hnC, ?_⟩
  have := le_trans hB (B_mul_B_le_prod 3 k n hk)
  simp only [pow_zero, one_mul]
  exact_mod_cast this


/- ## Odd `r`: the polynomial construction -/

/-- `Gc r = ∏_{i < r} (r i + 1)`, a common multiple of the denominators `r i + 1`. -/
def Gc (r : ℕ) : ℤ := ∏ i ∈ range r, ((r * i + 1 : ℕ) : ℤ)

lemma Gc_pos (r : ℕ) : 0 < Gc r := Finset.prod_pos fun i _ => by positivity

lemma dvd_Gc {r i : ℕ} (hi : i < r) : ((r * i + 1 : ℕ) : ℤ) ∣ Gc r :=
  Finset.dvd_prod_of_mem _ (Finset.mem_range.2 hi)

/-- The coefficients of `q`: `(-1)^(r-1-i) C(r-1, i) Gc r / (r i + 1)`. -/
def acoef (r i : ℕ) : ℤ :=
  (-1) ^ (r - 1 - i) * ((r - 1).choose i : ℤ) * (Gc r / ((r * i + 1 : ℕ) : ℤ))

/-- `q(w) = Gc r * ∑_{i < r} (-1)^(r-1-i) C(r-1, i) w^i / (r i + 1)`. Then `t q(t^r)` is
`Gc r * ∫_0^t (u^r - 1)^(r-1) du`. -/
noncomputable def qpol (r : ℕ) : ℤ[X] := ∑ i ∈ range r, C (acoef r i) * X ^ i

lemma coeff_qpol (r n : ℕ) : (qpol r).coeff n = if n < r then acoef r n else 0 := by
  simp [qpol]

lemma coeff_X_mul_derivative (p : ℤ[X]) (n : ℕ) :
    (X * derivative p).coeff n = (n : ℤ) * p.coeff n := by
  cases n with
  | zero => simp
  | succ m => rw [coeff_X_mul, coeff_derivative]; push_cast; ring

lemma qpol_ode (r : ℕ) (hr : 1 ≤ r) :
    qpol r + C (r : ℤ) * (X * derivative (qpol r)) = C (Gc r) * (X - C 1) ^ (r - 1) := by
  ext n
  rw [coeff_add, coeff_C_mul, coeff_X_mul_derivative, coeff_C_mul, coeff_qpol,
    show (X - C 1 : ℤ[X]) = X + C (-1) by simp [sub_eq_add_neg], coeff_X_add_C_pow]
  split_ifs with hn
  · unfold acoef
    obtain ⟨c, hc⟩ := dvd_Gc hn
    have hpos : (0 : ℤ) < ((r * n + 1 : ℕ) : ℤ) := by positivity
    rw [hc, Int.mul_ediv_cancel_left _ hpos.ne']
    push_cast
    ring
  · have : (r - 1).choose n = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [this]

lemma acoef_top_pos (r : ℕ) (hr : 1 ≤ r) : 1 ≤ acoef r (r - 1) := by
  unfold acoef
  rw [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, one_mul, one_mul]
  obtain ⟨c, hc⟩ := dvd_Gc (show r - 1 < r by omega)
  have hpos : (0 : ℤ) < ((r * (r - 1) + 1 : ℕ) : ℤ) := by positivity
  rw [hc, Int.mul_ediv_cancel_left _ hpos.ne']
  have h := Gc_pos r
  rw [hc] at h
  exact pos_of_mul_pos_right h hpos.le

lemma natDegree_qpol (r : ℕ) (hr : 1 ≤ r) : (qpol r).natDegree = r - 1 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [coeff_qpol, if_neg (by omega)]
  · rw [coeff_qpol, if_pos (by omega)]
    have := acoef_top_pos r hr
    omega

/-- The value `s = q(1)`. -/
noncomputable def sval (r : ℕ) : ℤ := (qpol r).eval 1

lemma deriv_f (t : ℕ) :
    derivative (X * qpol (t + 1) ^ (t + 1) - C (sval (t + 1) ^ (t + 1))) =
      C (Gc (t + 1)) * qpol (t + 1) ^ t * (X - C 1) ^ t := by
  have h := qpol_ode (t + 1) (by omega)
  simp only [Nat.add_sub_cancel] at h
  push_cast at h
  rw [derivative_sub, derivative_C, sub_zero, derivative_mul, derivative_X, one_mul,
    derivative_pow_succ]
  linear_combination (qpol (t + 1)) ^ t * h

lemma pow_dvd_f (t : ℕ) (hs : sval (t + 1) ≠ 0) :
    (X - C 1) ^ (t + 1) ∣ X * qpol (t + 1) ^ (t + 1) - C (sval (t + 1) ^ (t + 1)) := by
  set f := X * qpol (t + 1) ^ (t + 1) - C (sval (t + 1) ^ (t + 1)) with hf
  have hroot : f.IsRoot 1 := by simp [hf, sval]
  have hq0 : qpol (t + 1) ≠ 0 := fun h => hs (by rw [sval, h, eval_zero])
  have hd : derivative f = C (Gc (t + 1)) * qpol (t + 1) ^ t * (X - C 1) ^ t := deriv_f t
  have hd0 : derivative f ≠ 0 := by
    rw [hd]
    exact mul_ne_zero (mul_ne_zero (C_ne_zero.2 (Gc_pos _).ne') (pow_ne_zero _ hq0))
      (pow_ne_zero _ (X_sub_C_ne_zero 1))
  have hf0 : f ≠ 0 := fun h => hd0 (by rw [h, derivative_zero])
  have hm := derivative_rootMultiplicity_of_root hroot
  have h1 : t ≤ (derivative f).rootMultiplicity 1 := by
    rw [le_rootMultiplicity_iff hd0, hd]
    exact dvd_mul_left _ _
  have h2 : 0 < f.rootMultiplicity 1 := (rootMultiplicity_pos hf0).2 hroot
  rw [← le_rootMultiplicity_iff hf0]
  omega

lemma exists_L (t : ℕ) (hs : sval (t + 1) ≠ 0) :
    ∃ L : ℤ[X], (X - C 1) ^ (t + 1) * L = X * qpol (t + 1) ^ (t + 1) - C (sval (t + 1) ^ (t + 1)) := by
  obtain ⟨L, hL⟩ := pow_dvd_f t hs
  exact ⟨L, hL.symm⟩

lemma bezout (t : ℕ) (L : ℤ[X])
    (hL : (X - C 1) ^ (t + 1) * L = X * qpol (t + 1) ^ (t + 1) - C (sval (t + 1) ^ (t + 1))) :
    (C ((t : ℤ) + 1) * X * qpol (t + 1) - C (Gc (t + 1)) * (X - C 1) ^ (t + 1)) * L
      + (X * qpol (t + 1) * (X - C 1)) * derivative L
      = C (Gc (t + 1)) * C (sval (t + 1) ^ (t + 1)) := by
  have hd := deriv_f t
  rw [← hL, derivative_mul, derivative_pow_succ, derivative_sub, derivative_X, derivative_C,
    sub_zero, mul_one] at hd
  have hE2 : C ((t : ℤ) + 1) * L + (X - C 1) * derivative L =
      C (Gc (t + 1)) * qpol (t + 1) ^ t := by
    have hne : (X - C 1 : ℤ[X]) ^ t ≠ 0 := pow_ne_zero _ (X_sub_C_ne_zero 1)
    apply mul_left_cancel₀ hne
    linear_combination hd
  linear_combination (X * qpol (t + 1)) * hE2 - C (Gc (t + 1)) * hL

lemma L_ne_C (t : ℕ) (ht : 1 ≤ t) (hs : sval (t + 1) ≠ 0) (L : ℤ[X])
    (hL : (X - C 1) ^ (t + 1) * L = X * qpol (t + 1) ^ (t + 1) - C (sval (t + 1) ^ (t + 1)))
    (c : ℤ) : L ≠ C c := by
  intro h
  have hq0 : qpol (t + 1) ≠ 0 := fun h => hs (by rw [sval, h, eval_zero])
  have h1 : ((X - C 1 : ℤ[X]) ^ (t + 1) * L).natDegree ≤ t + 1 := by
    rw [h]
    calc ((X - C 1 : ℤ[X]) ^ (t + 1) * C c).natDegree
        ≤ ((X - C 1 : ℤ[X]) ^ (t + 1)).natDegree + (C c).natDegree := natDegree_mul_le
      _ = t + 1 := by rw [natDegree_pow, natDegree_X_sub_C, natDegree_C]; ring
  have h2 : (X * qpol (t + 1) ^ (t + 1) - C (sval (t + 1) ^ (t + 1))).natDegree
      = 1 + (t + 1) * t := by
    rw [natDegree_sub_C, natDegree_mul X_ne_zero (pow_ne_zero _ hq0), natDegree_X,
      natDegree_pow, natDegree_qpol (t + 1) (by omega), Nat.add_sub_cancel]
  rw [hL, h2] at h1
  have : t + 1 ≤ (t + 1) * t := Nat.le_mul_of_pos_right _ (by omega)
  omega

lemma L_eval_zero (t : ℕ) (ht : Even t) (L : ℤ[X])
    (hL : (X - C 1) ^ (t + 1) * L = X * qpol (t + 1) ^ (t + 1) - C (sval (t + 1) ^ (t + 1))) :
    L.eval 0 = sval (t + 1) ^ (t + 1) := by
  have h := congrArg (eval 0) hL
  simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C, zero_sub, zero_mul] at h
  rw [Odd.neg_one_pow (Even.add_one ht)] at h
  linarith

/- Size bounds for `q`. -/

lemma eval_qpol (r : ℕ) (w : ℤ) : (qpol r).eval w = ∑ i ∈ range r, acoef r i * w ^ i := by
  simp [qpol, eval_finsetSum]

/-- `Kc r = ∑ |a_i|`. -/
def Kc (r : ℕ) : ℤ := ∑ i ∈ range r, |acoef r i|

lemma Kc_nonneg (r : ℕ) : 0 ≤ Kc r := Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma qpol_le (r : ℕ) (w : ℤ) (hw : 1 ≤ w) : (qpol r).eval w ≤ Kc r * w ^ (r - 1) := by
  rw [eval_qpol, Kc, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' : i ≤ r - 1 := by rw [Finset.mem_range] at hi; omega
  calc acoef r i * w ^ i ≤ |acoef r i| * w ^ i :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    _ ≤ |acoef r i| * w ^ (r - 1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hw hi') (abs_nonneg _)

lemma qpol_ge (r : ℕ) (hr : 2 ≤ r) (w : ℤ) (hw : Kc r + 1 ≤ w) : 1 ≤ (qpol r).eval w := by
  obtain ⟨t, rfl⟩ : ∃ t, r = t + 2 := ⟨r - 2, by omega⟩
  have hK0 := Kc_nonneg (t + 2)
  have hw1 : 1 ≤ w := by linarith
  rw [eval_qpol, Finset.sum_range_succ]
  have htop := acoef_top_pos (t + 2) (by omega)
  simp only [show t + 2 - 1 = t + 1 by omega] at htop
  have hK' : ∑ i ∈ range (t + 1), |acoef (t + 2) i| ≤ Kc (t + 2) := by
    rw [Kc, Finset.sum_range_succ _ (t + 1)]
    linarith [abs_nonneg (acoef (t + 2) (t + 1))]
  have hlow : -(Kc (t + 2) * w ^ t) ≤ ∑ i ∈ range (t + 1), acoef (t + 2) i * w ^ i := by
    have : -(∑ i ∈ range (t + 1), |acoef (t + 2) i| * w ^ t) ≤
        ∑ i ∈ range (t + 1), acoef (t + 2) i * w ^ i := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun i hi => ?_
      have hi' : i ≤ t := by rw [Finset.mem_range] at hi; omega
      have h1 : |acoef (t + 2) i| * w ^ i ≤ |acoef (t + 2) i| * w ^ t :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hw1 hi') (abs_nonneg _)
      have h2 : -|acoef (t + 2) i| * w ^ i ≤ acoef (t + 2) i * w ^ i :=
        mul_le_mul_of_nonneg_right (neg_abs_le _) (by positivity)
      linarith
    rw [← Finset.sum_mul] at this
    have hwt : 0 ≤ w ^ t := by positivity
    nlinarith
  have hwt : 1 ≤ w ^ t := one_le_pow₀ hw1
  have htop' : w ^ (t + 1) ≤ acoef (t + 2) (t + 1) * w ^ (t + 1) := by
    have : 0 ≤ w ^ (t + 1) := by positivity
    nlinarith
  have : w ^ (t + 1) = w ^ t * w := pow_succ w t
  nlinarith


/- Positivity of `s = q(1)`: `s = Gc r * ∫_0^1 (u^r - 1)^(r-1) du`. -/

lemma sval_cast (r : ℕ) : (sval r : ℝ) = (Gc r : ℝ) * ∑ i ∈ range r,
    (-1 : ℝ) ^ (r - 1 - i) * ((r - 1).choose i : ℝ) / ((r * i + 1 : ℕ) : ℝ) := by
  rw [sval, eval_qpol, Int.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨c, hc⟩ := dvd_Gc (Finset.mem_range.1 hi)
  have hpos : (0 : ℤ) < ((r * i + 1 : ℕ) : ℤ) := by positivity
  have hposR : (0 : ℝ) < ((r * i + 1 : ℕ) : ℝ) := by positivity
  unfold acoef
  rw [hc, Int.mul_ediv_cancel_left _ hpos.ne']
  push_cast
  field_simp
  ring

lemma integral_eq (r : ℕ) (hr : 1 ≤ r) :
    ∫ u in (0 : ℝ)..1, (u ^ r - 1) ^ (r - 1) = ∑ i ∈ range r,
      (-1 : ℝ) ^ (r - 1 - i) * ((r - 1).choose i : ℝ) / ((r * i + 1 : ℕ) : ℝ) := by
  have hexp : ∀ u : ℝ, (u ^ r - 1) ^ (r - 1) = ∑ i ∈ range r,
      (-1 : ℝ) ^ (r - 1 - i) * ((r - 1).choose i : ℝ) * u ^ (r * i) := by
    intro u
    rw [sub_eq_add_neg, add_pow, show r - 1 + 1 = r by omega]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← pow_mul]
    ring
  simp_rw [hexp]
  rw [intervalIntegral.integral_finsetSum
    (fun i _ => by apply Continuous.intervalIntegrable; fun_prop)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_const_mul, integral_pow]
  have hposR : (0 : ℝ) < ((r * i + 1 : ℕ) : ℝ) := by positivity
  push_cast
  simp only [one_pow, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true,
    zero_pow, sub_zero]
  field_simp

lemma integral_pos (r : ℕ) (hr : 1 ≤ r) (hodd : Odd r) :
    0 < ∫ u in (0 : ℝ)..1, (u ^ r - 1) ^ (r - 1) := by
  apply intervalIntegral.intervalIntegral_pos_of_pos_on
  · apply Continuous.intervalIntegrable; fun_prop
  · intro u hu
    have h1 : u ^ r < 1 := pow_lt_one₀ hu.1.le hu.2 (by omega)
    have heven : Even (r - 1) := by
      obtain ⟨k, hk⟩ := hodd
      exact ⟨k, by omega⟩
    exact heven.pow_pos (by linarith)
  · norm_num

lemma sval_pos (r : ℕ) (hr : 1 ≤ r) (hodd : Odd r) : 0 < sval r := by
  have h := integral_pos r hr hodd
  have : (0 : ℝ) < sval r := by
    rw [sval_cast, ← integral_eq r hr]
    exact mul_pos (by exact_mod_cast Gc_pos r) h
  exact_mod_cast this

/- Hensel lifting of a simple root modulo `p`. -/

lemma hensel_lift (p : ℕ) [hp : Fact p.Prime] (F : ℤ[X]) (a : ℤ) (h0 : (p : ℤ) ∣ F.eval a)
    (h1 : ¬ (p : ℤ) ∣ (derivative F).eval a) (k : ℕ) :
    ∃ y : ℕ, y < p ^ k ∧ ((p ^ k : ℕ) : ℤ) ∣ F.eval (y : ℤ) := by
  have hcast : ∀ G : ℤ[X], G.aeval (a : ℤ_[p]) = ((G.eval a : ℤ) : ℤ_[p]) := by
    intro G
    rw [← eq_intCast (algebraMap ℤ ℤ_[p]) a, aeval_algebraMap_apply_eq_algebraMap_eval,
      eq_intCast]
  have hnorm : ‖F.aeval (a : ℤ_[p])‖ < ‖(derivative F).aeval (a : ℤ_[p])‖ ^ 2 := by
    rw [hcast, hcast]
    have e0 : ‖((F.eval a : ℤ) : ℤ_[p])‖ < 1 := (PadicInt.norm_int_lt_one_iff_dvd _).2 h0
    have e1 : ‖(((derivative F).eval a : ℤ) : ℤ_[p])‖ = 1 := by
      refine le_antisymm (PadicInt.norm_le_one _) ?_
      by_contra hlt
      exact h1 ((PadicInt.norm_int_lt_one_iff_dvd _).1 (lt_of_not_ge hlt))
    rw [e1, one_pow]
    exact e0
  obtain ⟨z, hz, -⟩ := hensels_lemma hnorm
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  set φ := PadicInt.toZModPow (p := p) k
  refine ⟨(φ z).val, ZMod.val_lt _, ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have h2 := (Polynomial.eval₂_hom (p := F) (Int.castRingHom (ZMod (p ^ k)))
    (((φ z).val : ℕ) : ℤ)).symm
  simp only [eq_intCast, Int.cast_natCast, ZMod.natCast_zmod_val] at h2
  rw [h2]
  have h3 : φ (F.aeval z) = F.eval₂ (Int.castRingHom (ZMod (p ^ k))) (φ z) := by
    rw [aeval_def, hom_eval₂]
    congr 1
    exact RingHom.ext_int _ _
  rw [← h3, hz, map_zero]

lemma Kc_ge_one (r : ℕ) (hr : 1 ≤ r) : 1 ≤ Kc r := by
  have h1 := acoef_top_pos r hr
  have h2 : |acoef r (r - 1)| ≤ Kc r :=
    Finset.single_le_sum (f := fun i => |acoef r i|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.2 (by omega))
  have h3 : acoef r (r - 1) ≤ |acoef r (r - 1)| := le_abs_self _
  linarith

/- The polynomial `Λ(y) = L((s y)^r)` and a prime at which it has a simple root. -/

/-- `Lam t L = L ∘ (s^r X^r)` with `r = t + 1`. -/
noncomputable def Lam (t : ℕ) (L : ℤ[X]) : ℤ[X] :=
  L.comp (C (sval (t + 1) ^ (t + 1)) * X ^ (t + 1))

lemma eval_Lam (t : ℕ) (L : ℤ[X]) (y : ℤ) :
    (Lam t L).eval y = L.eval ((sval (t + 1) * y) ^ (t + 1)) := by
  simp only [Lam, eval_comp, eval_mul, eval_C, eval_pow, eval_X, mul_pow]

lemma eval_deriv_Lam (t : ℕ) (L : ℤ[X]) (y : ℤ) :
    (derivative (Lam t L)).eval y = sval (t + 1) ^ (t + 1) * ((t : ℤ) + 1) * y ^ t *
      (derivative L).eval ((sval (t + 1) * y) ^ (t + 1)) := by
  simp only [Lam, derivative_comp, derivative_C_mul_X_pow, eval_mul, eval_comp, eval_C, eval_pow,
    eval_X, Nat.add_sub_cancel]
  rw [mul_pow]
  push_cast
  ring

lemma exists_good (t : ℕ) (ht : 2 ≤ t) (heven : Even t) (L : ℤ[X])
    (hL : (X - C 1) ^ (t + 1) * L = X * qpol (t + 1) ^ (t + 1) - C (sval (t + 1) ^ (t + 1))) :
    ∃ (p : ℕ) (a : ℤ), p.Prime ∧ ¬ (p : ℤ) ∣ sval (t + 1) ∧
      (p : ℤ) ∣ (Lam t L).eval a ∧ ¬ (p : ℤ) ∣ (derivative (Lam t L)).eval a := by
  have hodd : Odd (t + 1) := heven.add_one
  have hs := sval_pos (t + 1) (by omega) hodd
  have hG := Gc_pos (t + 1)
  have hL0 := L_eval_zero t heven L hL
  set s := sval (t + 1) with hs_def
  set m0 : ℤ := Gc (t + 1) * s * ((t : ℤ) + 1) with hm0
  have hm0pos : 2 ≤ m0 := by
    have h1 : 1 ≤ Gc (t + 1) * s := one_le_mul_of_one_le_of_one_le (by omega) (by omega)
    have h2 : (3 : ℤ) ≤ (t : ℤ) + 1 := by have : (2 : ℤ) ≤ t := by exact_mod_cast ht
                                          linarith
    rw [hm0]; nlinarith
  set c0 : ℤ := s ^ (t + 1) with hc0
  have hinj : Function.Injective (fun T : ℤ => (s * (m0 * T)) ^ (t + 1)) := by
    intro T1 T2 h
    have h' : s * (m0 * T1) = s * (m0 * T2) := hodd.pow_injective h
    have hsm : s * m0 ≠ 0 := mul_ne_zero hs.ne' (by omega)
    exact mul_left_cancel₀ hsm (by linear_combination h')
  have hne1 : L - C c0 ≠ 0 := sub_ne_zero.2 (L_ne_C t (by omega) hs.ne' L hL c0)
  have hne2 : L + C c0 ≠ 0 := by
    rw [← sub_neg_eq_add, ← C_neg]
    exact sub_ne_zero.2 (L_ne_C t (by omega) hs.ne' L hL (-c0))
  have hfin := ((finite_setOfPred_isRoot hne1).preimage hinj.injOn).union
    ((finite_setOfPred_isRoot hne2).preimage hinj.injOn)
  obtain ⟨T, hT⟩ := hfin.exists_notMem
  simp only [Set.mem_union, Set.mem_preimage, Set.mem_ofPred_eq, IsRoot, eval_sub, eval_add,
    eval_C, not_or] at hT
  set w : ℤ := (s * (m0 * T)) ^ (t + 1) with hw
  have hdecomp : L.eval w = (divX L).eval w * w + c0 := by
    have := congrArg (eval w) (divX_mul_X_add L)
    rw [eval_add, eval_mul, eval_X, eval_C, coeff_zero_eq_eval_zero, hL0] at this
    exact this.symm
  set N : ℤ := 1 + (divX L).eval w * (m0 ^ (t + 1) * T ^ (t + 1)) with hN
  have hLN : L.eval w = c0 * N := by
    rw [hdecomp, hN, hw, hc0]; clear_value m0 s; ring
  have hN1 : N ≠ 1 := fun h => hT.1 (by rw [hLN, h]; ring)
  have hN2 : N ≠ -1 := fun h => hT.2 (by rw [hLN, h]; ring)
  have hmT : m0 * T ∣ N - 1 :=
    ⟨(divX L).eval w * (m0 ^ t * T ^ t), by rw [hN]; ring⟩
  have hnat : N.natAbs ≠ 1 := by
    intro h
    rcases Int.natAbs_eq_iff.1 h with h | h
    · exact hN1 (by simpa using h)
    · exact hN2 (by simpa using h)
  have hp : (N.natAbs.minFac).Prime := Nat.minFac_prime hnat
  have hpN : ((N.natAbs.minFac : ℕ) : ℤ) ∣ N := Int.natCast_dvd.2 (Nat.minFac_dvd _)
  have hpZ : Prime ((N.natAbs.minFac : ℕ) : ℤ) := Nat.prime_iff_prime_int.1 hp
  have hpa : ¬ ((N.natAbs.minFac : ℕ) : ℤ) ∣ m0 * T := by
    intro h
    have h1 : ((N.natAbs.minFac : ℕ) : ℤ) ∣ N - (N - 1) := dvd_sub hpN (dvd_trans h hmT)
    rw [sub_sub_cancel] at h1
    exact hpZ.not_dvd_one h1
  have hps : ¬ ((N.natAbs.minFac : ℕ) : ℤ) ∣ s := fun h =>
    hpa (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _)
  have hpG : ¬ ((N.natAbs.minFac : ℕ) : ℤ) ∣ Gc (t + 1) := fun h =>
    hpa (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _) _)
  have hpr : ¬ ((N.natAbs.minFac : ℕ) : ℤ) ∣ ((t : ℤ) + 1) := fun h =>
    hpa (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _)
  have hpLw : ((N.natAbs.minFac : ℕ) : ℤ) ∣ L.eval w := by
    rw [hLN]; exact dvd_mul_of_dvd_right hpN _
  refine ⟨N.natAbs.minFac, m0 * T, hp, hps, ?_, ?_⟩
  · rw [eval_Lam]; exact hpLw
  · rw [eval_deriv_Lam]
    intro h
    rcases hpZ.dvd_mul.1 h with h | h
    · rcases hpZ.dvd_mul.1 h with h | h
      · rcases hpZ.dvd_mul.1 h with h | h
        · exact hps (hpZ.dvd_of_dvd_pow h)
        · exact hpr h
      · exact hpa (hpZ.dvd_of_dvd_pow h)
    · have hb := congrArg (eval w) (bezout t L hL)
      simp only [eval_add, eval_mul, eval_sub, eval_C, eval_X, eval_pow] at hb
      have h2 : ((N.natAbs.minFac : ℕ) : ℤ) ∣ Gc (t + 1) * s ^ (t + 1) := by
        rw [← hb]
        exact dvd_add (dvd_mul_of_dvd_right hpLw _) (dvd_mul_of_dvd_right h _)
      rcases hpZ.dvd_mul.1 h2 with h3 | h3
      · exact hpG h3
      · exact hps (hpZ.dvd_of_dvd_pow h3)

/- The integers `n = m^r - 1` with `m = y q((s y)^r)`. -/

lemma core_odd (t : ℕ) (ht : 1 ≤ t) (heven : Even t) (L : ℤ[X])
    (hL : (X - C 1) ^ (t + 1) * L = X * qpol (t + 1) ^ (t + 1) - C (sval (t + 1) ^ (t + 1)))
    (p : ℕ) (hp : p.Prime) (hps : ¬ (p : ℤ) ∣ sval (t + 1)) (j y : ℕ)
    (hy2 : y < 2 * p ^ ((t + 1) * j))
    (hdiv : ((p ^ ((t + 1) * j) : ℕ) : ℤ) ∣ L.eval ((sval (t + 1) * y) ^ (t + 1)))
    (hyK : Kc (t + 1) + 1 ≤ (y : ℤ)) (hy2' : 2 ≤ y) :
    ∃ n : ℕ, y ≤ n ∧
      (n : ℤ) ≤ (Kc (t + 1) * sval (t + 1) ^ ((t + 1) * t)) ^ (t + 1) *
        (y : ℤ) ^ ((t + 1) * ((t + 1) * t + 1)) ∧
      n * y ^ ((t + 1) ^ 2 + 1) ≤ 2 ^ (t + 2) * (B (t + 1) n * B (t + 1) (n + 1)) := by
  have hodd : Odd (t + 1) := heven.add_one
  have hs := sval_pos (t + 1) (by omega) hodd
  set s := sval (t + 1) with hs_def
  have hyZ : (2 : ℤ) ≤ y := by exact_mod_cast hy2'
  have hK1 := Kc_ge_one (t + 1) (by omega)
  set w : ℤ := (s * y) ^ (t + 1) with hw
  have hsy : (y : ℤ) ≤ s * y := by nlinarith
  have hyw : (y : ℤ) ^ (t + 1) ≤ w := pow_le_pow_left₀ (by linarith) hsy _
  have hy_le : (y : ℤ) ≤ (y : ℤ) ^ (t + 1) := le_self_pow₀ (by linarith) (by omega)
  have hwy : (y : ℤ) ≤ w := le_trans hy_le hyw
  have hq1 : 1 ≤ (qpol (t + 1)).eval w := qpol_ge (t + 1) (by omega) w (by linarith)
  have hqle : (qpol (t + 1)).eval w ≤ Kc (t + 1) * w ^ t := by
    simpa using qpol_le (t + 1) w (by linarith)
  set qw := (qpol (t + 1)).eval w with hqw
  set m : ℤ := y * qw with hm
  have hmy : (y : ℤ) ≤ m := by rw [hm]; nlinarith
  have hE1 : (w - 1) ^ (t + 1) * L.eval w = w * qw ^ (t + 1) - s ^ (t + 1) := by
    have := congrArg (eval w) hL
    simpa only [eval_mul, eval_pow, eval_sub, eval_X, eval_C] using this
  have hkey : s ^ (t + 1) * (m ^ (t + 1) - 1) = (w - 1) ^ (t + 1) * L.eval w := by
    rw [hE1, hm, hw]; ring
  have hXs : IsCoprime (w - 1) s := ⟨-1, s ^ t * (y : ℤ) ^ (t + 1), by rw [hw]; ring⟩
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
  have hps' : IsCoprime (p : ℤ) s := (Prime.coprime_iff_not_dvd hpZ).2 hps
  have hcop : IsCoprime (((w - 1) * (p : ℤ) ^ j) ^ (t + 1)) (s ^ (t + 1)) :=
    ((hXs.mul_left hps'.pow_left).pow_left).pow_right
  have hdvd1 : ((w - 1) * (p : ℤ) ^ j) ^ (t + 1) ∣ s ^ (t + 1) * (m ^ (t + 1) - 1) := by
    rw [hkey, mul_pow, ← pow_mul, mul_comm j]
    exact mul_dvd_mul_left _ (by exact_mod_cast hdiv)
  have hdvd : ((w - 1) * (p : ℤ) ^ j) ^ (t + 1) ∣ m ^ (t + 1) - 1 :=
    hcop.dvd_of_dvd_mul_left hdvd1
  have hm2 : m ^ 2 ≤ m ^ (t + 1) := pow_le_pow_right₀ (by linarith) (by omega)
  have hw1 : 1 ≤ w - 1 := by nlinarith
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = m ^ (t + 1) - 1 :=
    ⟨_, Int.toNat_of_nonneg (by nlinarith)⟩
  obtain ⟨Xn, hXn⟩ : ∃ Xn : ℕ, (Xn : ℤ) = w - 1 := ⟨_, Int.toNat_of_nonneg (by linarith)⟩
  obtain ⟨mn, hmn⟩ : ∃ mn : ℕ, (mn : ℤ) = m := ⟨_, Int.toNat_of_nonneg (by linarith)⟩
  have hn1 : n + 1 = mn ^ (t + 1) := by
    have : ((n + 1 : ℕ) : ℤ) = ((mn ^ (t + 1) : ℕ) : ℤ) := by
      push_cast; rw [hn, hmn]; ring
    exact_mod_cast this
  have hdvdN : (Xn * p ^ j) ^ (t + 1) ∣ n := by
    have : (((Xn * p ^ j) ^ (t + 1) : ℕ) : ℤ) ∣ ((n : ℕ) : ℤ) := by
      push_cast; rw [hXn, hn]; exact hdvd
    exact_mod_cast this
  have hnyZ : (y : ℤ) ≤ n := by rw [hn]; nlinarith
  have hn0 : n ≠ 0 := by
    have : (1 : ℤ) ≤ n := by linarith
    omega
  have hBn := pow_le_B hn0 hdvdN
  have hBn1 := pow_le_B (Nat.succ_ne_zero n) (show mn ^ (t + 1) ∣ n + 1 by rw [hn1])
  refine ⟨n, by exact_mod_cast hnyZ, ?_, ?_⟩
  · -- upper bound
    have hmle : m ≤ Kc (t + 1) * s ^ ((t + 1) * t) * (y : ℤ) ^ ((t + 1) * t + 1) := by
      have h1 : m ≤ y * (Kc (t + 1) * w ^ t) := by
        rw [hm]; exact mul_le_mul_of_nonneg_left hqle (by positivity)
      have h2 : (y : ℤ) * (Kc (t + 1) * w ^ t) =
          Kc (t + 1) * s ^ ((t + 1) * t) * (y : ℤ) ^ ((t + 1) * t + 1) := by
        rw [hw, ← pow_mul, mul_pow]; ring
      linarith
    have hmpow := pow_le_pow_left₀ (by linarith) hmle (t + 1)
    have h3 : (Kc (t + 1) * s ^ ((t + 1) * t) * (y : ℤ) ^ ((t + 1) * t + 1)) ^ (t + 1) =
        (Kc (t + 1) * s ^ ((t + 1) * t)) ^ (t + 1) * (y : ℤ) ^ ((t + 1) * ((t + 1) * t + 1)) := by
      rw [mul_pow, ← pow_mul, mul_comm ((t + 1) * t + 1)]
    rw [hn]
    linarith
  · -- lower bound
    have hXy : y ^ (t + 1) ≤ 2 * Xn := by
      have h1 : ((y ^ (t + 1) : ℕ) : ℤ) ≤ ((2 * Xn : ℕ) : ℤ) := by
        push_cast; rw [hXn]
        have : (2 : ℤ) ≤ (y : ℤ) ^ (t + 1) := le_trans hyZ hy_le
        linarith
      exact_mod_cast h1
    have hpy : y ≤ 2 * (p ^ j) ^ (t + 1) := by
      rw [← pow_mul, mul_comm j]; omega
    have h4 : y ^ ((t + 1) ^ 2 + 1) ≤ 2 ^ (t + 2) * (Xn * p ^ j) ^ (t + 1) := by
      calc y ^ ((t + 1) ^ 2 + 1) = (y ^ (t + 1)) ^ (t + 1) * y := by ring
        _ ≤ (2 * Xn) ^ (t + 1) * (2 * (p ^ j) ^ (t + 1)) :=
            Nat.mul_le_mul (Nat.pow_le_pow_left hXy _) hpy
        _ = 2 ^ (t + 2) * (Xn * p ^ j) ^ (t + 1) := by ring
    calc n * y ^ ((t + 1) ^ 2 + 1) ≤ (n + 1) * (2 ^ (t + 2) * (Xn * p ^ j) ^ (t + 1)) :=
          Nat.mul_le_mul (Nat.le_succ n) h4
      _ = 2 ^ (t + 2) * ((Xn * p ^ j) ^ (t + 1) * mn ^ (t + 1)) := by rw [hn1]; ring
      _ ≤ 2 ^ (t + 2) * (B (t + 1) n * B (t + 1) (n + 1)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hBn hBn1)

/- ## Main statement for odd `r ≥ 5` -/

theorem erdos_367.variants.odd_full_lower :
    ∀ r k : ℕ, 5 ≤ r → Odd r → 2 ≤ k → ∀ ε : ℝ, 0 < ε →
      ∃ᶠ n : ℕ in atTop,
        (n : ℝ) ^ (1 + ((r : ℝ) ^ 2 + 1) / ((r : ℝ) * ((r : ℝ) ^ 2 - r + 1)) - ε) ≤
          ((∏ m ∈ .Ico n (n + k), B r m : ℕ) : ℝ) := by
  intro r k hr hodd hk ε hε
  obtain ⟨t, rfl⟩ : ∃ t, r = t + 1 := ⟨r - 1, by omega⟩
  have heven : Even t := by
    obtain ⟨u, hu⟩ := hodd
    exact ⟨u, by omega⟩
  have hs := sval_pos (t + 1) (by omega) hodd
  obtain ⟨L, hL⟩ := exists_L t hs.ne'
  obtain ⟨p, a, hp, hps, hpa, hpa'⟩ := exists_good t (by omega) heven L hL
  have := Fact.mk hp
  have hK1 := Kc_ge_one (t + 1) (by omega)
  have hC : (1 : ℤ) ≤ (Kc (t + 1) * sval (t + 1) ^ ((t + 1) * t)) ^ (t + 1) :=
    one_le_pow₀ (one_le_mul_of_one_le_of_one_le hK1 (one_le_pow₀ (by omega)))
  refine freq_of_family _ ((t + 1) ^ 2 + 1) ((t + 1) * ((t + 1) * t + 1)) 1 (by positivity)
    (by positivity) ?_ (((Kc (t + 1) * sval (t + 1) ^ ((t + 1) * t)) ^ (t + 1) : ℤ) : ℝ)
    (2 ^ (t + 2)) (by exact_mod_cast hC) (by positivity)
    (fun n => ∏ m ∈ Finset.Ico n (n + k), B (t + 1) m) ?_ ε hε
  · push_cast
    ring
  · intro Y
    obtain ⟨y0, hy0, hdiv0⟩ :=
      hensel_lift p (Lam t L) a hpa hpa' ((t + 1) * (Y + (Kc (t + 1)).toNat + 2))
    set j := Y + (Kc (t + 1)).toNat + 2 with hj
    set y := y0 + p ^ ((t + 1) * j) with hy
    have hlt : (t + 1) * j < p ^ ((t + 1) * j) := Nat.lt_pow_self hp.one_lt
    have hjle : j ≤ (t + 1) * j := Nat.le_mul_of_pos_left _ (by omega)
    have hdiv : ((p ^ ((t + 1) * j) : ℕ) : ℤ) ∣ L.eval ((sval (t + 1) * (y : ℤ)) ^ (t + 1)) := by
      rw [← eval_Lam]
      have h1 := sub_dvd_eval_sub (y : ℤ) (y0 : ℤ) (Lam t L)
      have h2 : (y : ℤ) - y0 = ((p ^ ((t + 1) * j) : ℕ) : ℤ) := by rw [hy]; push_cast; ring
      rw [h2] at h1
      have h3 := dvd_add h1 hdiv0
      rwa [sub_add_cancel] at h3
    have hKt : Kc (t + 1) = ((Kc (t + 1)).toNat : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
    have hyK : Kc (t + 1) + 1 ≤ (y : ℤ) := by
      rw [hKt]
      have : (Kc (t + 1)).toNat + 1 ≤ y := by omega
      exact_mod_cast this
    obtain ⟨n, hyn, hnC, hB⟩ := core_odd t (by omega) heven L hL p hp hps j y (by omega)
      hdiv hyK (by omega)
    refine ⟨n, y, by omega, hyn, ?_, ?_⟩
    · have : ((n : ℤ) : ℝ) ≤ (((Kc (t + 1) * sval (t + 1) ^ ((t + 1) * t)) ^ (t + 1) *
          (y : ℤ) ^ ((t + 1) * ((t + 1) * t + 1)) : ℤ) : ℝ) := by exact_mod_cast hnC
      push_cast at this ⊢
      exact this
    · have h1 := le_trans hB (Nat.mul_le_mul_left _ (B_mul_B_le_prod (t + 1) k n hk))
      have h2 : ((n * y ^ ((t + 1) ^ 2 + 1) : ℕ) : ℝ) ≤
          ((2 ^ (t + 2) * ∏ m ∈ Finset.Ico n (n + k), B (t + 1) m : ℕ) : ℝ) := by
        exact_mod_cast h1
      push_cast at h2 ⊢
      simpa using h2

end ErdosLean.Erdos367OddR5
