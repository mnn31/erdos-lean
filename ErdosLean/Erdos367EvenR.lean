import FormalConjectures.ErdosProblems.«367»
import FormalConjectures.Wikipedia.ABC

/-!
# Erdős Problem 367: the sharp exponent `r / (r - 1)` for even `r`

Let `B r m` be the `r`-full part of `m` (`Erdos367.B`). We prove two variants of
`erdos_367.variants.higher_full_parts`.

* `erdos_367.variants.higher_full_parts_even` (unconditional): for every even `r ≥ 2`, every
  `k ≥ 2` and every `ε < 1 / (r - 1)`,
  `limsup (∏_{n ≤ m < n + k} B r m) / n ^ (1 + ε) = ⊤`.
  Put `z 0 = x ≥ 2`, `z (i + 1) = 2 z(i) ^ r - 1` (this is `|y_i|` for `y_{i+1} = 1 - 2 y_i ^ r`)
  and `n = z(L) ^ r - 1`. Then `B r (n + 1) = z(L) ^ r`. From
  `z(i+1) ^ 2 - 1 = 4 z(i) ^ r (z(i) ^ r - 1)` and `z ^ 2 - 1 ∣ z ^ r - 1` (`r` even), induction
  gives `(z 0 ⋯ z (L - 1)) ^ r ∣ n`, so
  `B r n ≥ (z 0 ⋯ z (L - 1)) ^ r ≥ x ^ (r (1 + r + ⋯ + r ^ (L - 1)))`,
  while `n < (2 x) ^ (r ^ (L + 1))`. Letting `x → ∞` with `L` fixed gives the exponent
  `1 + r⁻¹ + ⋯ + r⁻ᴸ`, and `L` is chosen large in terms of `ε`.
* `erdos_367.variants.higher_full_parts_abc_two` (conditional on `ABC.abc`): for every `r ≥ 2`
  and every `ε > 1 / (r - 1)`, `B r n * B r (n + 1) / n ^ (1 + ε) → 0`.
  Every prime exponent of `B r m` is at least `r`, so `rad(m) ^ r * B r m ^ (r - 1) ≤ m ^ r`.
  Applying `ABC.abc` to the triple `(n, 1, n + 1)` gives `n + 1 ≤ rad(n (n + 1)) ^ (1 + η)` for
  all large `n`, hence `B r n * B r (n + 1) ≪ n ^ ((1 + 2 η) r / (r - 1))`.

The statements are not in formal-conjectures at the commit pinned in `lakefile.toml`; they are
copied verbatim from the proposed variants in `FormalConjectures/ErdosProblems/367.lean`. They use
`Erdos367.B` and `ABC.abc`, `ABC.radical` from formal-conjectures, unchanged.
-/

namespace ErdosLean.Erdos367EvenR

open _root_.Erdos367 Filter

/- ### Elementary facts about `B r` -/

/-- `B r m` is positive. -/
lemma B_pos (r m : ℕ) : 0 < B r m := by
  unfold B
  apply Finset.prod_pos
  intro i hi
  have h := (Finset.mem_filter.mp hi).1
  rw [Nat.support_factorization] at h
  exact pow_pos (Nat.prime_of_mem_primeFactors h).pos _

/-- `n = B r n * (the product of the prime powers p ^ a ∥ n with a < r)`. -/
lemma B_mul_rest (r n : ℕ) (hn : n ≠ 0) :
    B r n * (∏ i ∈ n.factorization.support with ¬ r ≤ n.factorization i,
      i ^ n.factorization i) = n := by
  unfold B
  rw [Finset.prod_filter_mul_prod_filter_not]
  have := Nat.prod_factorization_pow_eq_self hn
  rwa [Finsupp.prod] at this

/-- If `A ^ r ∣ n` with `n ≠ 0` and `r ≥ 1`, then `A ^ r ∣ B r n`. -/
lemma pow_dvd_B {r n A : ℕ} (hn : n ≠ 0) (hA : A ^ r ∣ n) : A ^ r ∣ B r n := by
  have hcop : Nat.Coprime (A ^ r) (∏ i ∈ n.factorization.support with ¬ r ≤ n.factorization i,
      i ^ n.factorization i) := by
    apply Nat.Coprime.prod_right
    intro p hp
    rw [Finset.mem_filter, Nat.support_factorization] at hp
    obtain ⟨hpf, hlt⟩ := hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpf
    apply Nat.Coprime.pow_right
    rcases Nat.eq_zero_or_pos r with hr | hr
    · subst hr; simp
    apply Nat.Coprime.pow_left
    rw [Nat.coprime_comm, hpp.coprime_iff_not_dvd]
    intro hpA
    apply hlt
    have : p ^ r ∣ n := (pow_dvd_pow_of_dvd hpA r).trans hA
    exact (hpp.pow_dvd_iff_le_factorization hn).mp this
  have h2 := hA
  rw [← B_mul_rest r n hn] at h2
  exact hcop.dvd_of_dvd_mul_right h2

/-- If `A ^ r ∣ n` with `n ≠ 0`, then `A ^ r ≤ B r n`. -/
lemma pow_le_B {r n A : ℕ} (hn : n ≠ 0) (hA : A ^ r ∣ n) : A ^ r ≤ B r n :=
  Nat.le_of_dvd (B_pos r n) (pow_dvd_B hn hA)

/-- The `r`-full part of an `r`-th power is the number itself. -/
lemma B_pow_self {r z : ℕ} (hz : z ≠ 0) : B r (z ^ r) = z ^ r := by
  have hn : z ^ r ≠ 0 := pow_ne_zero _ hz
  unfold B
  rw [Finset.filter_true_of_mem]
  · have := Nat.prod_factorization_pow_eq_self hn
    rwa [Finsupp.prod] at this
  · intro p hp
    rw [Nat.support_factorization] at hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hd : p ∣ z := hpp.dvd_of_dvd_pow (Nat.dvd_of_mem_primeFactors hp)
    have h1 : 1 ≤ z.factorization p := (hpp.dvd_iff_one_le_factorization hz).mp hd
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    calc r = r * 1 := (mul_one r).symm
      _ ≤ r * z.factorization p := Nat.mul_le_mul_left r h1

/-- The product over `[n, n + k)` with `k ≥ 2` is at least `B r n * B r (n + 1)`. -/
lemma two_le_prod {r n k : ℕ} (hk : 2 ≤ k) :
    B r n * B r (n + 1) ≤ ∏ m ∈ Finset.Ico n (n + k), B r m := by
  have hsub : Finset.Ico n (n + 2) ⊆ Finset.Ico n (n + k) :=
    Finset.Ico_subset_Ico_right (by omega)
  have h2 : ∏ m ∈ Finset.Ico n (n + 2), B r m = B r n * B r (n + 1) := by
    rw [Finset.prod_Ico_eq_prod_range]
    simp [Finset.prod_range_succ]
  rw [← h2]
  exact Nat.le_of_dvd (Finset.prod_pos fun i _ ↦ B_pos r i)
    (Finset.prod_dvd_prod_of_subset _ _ _ hsub)

/- ### The iteration `z (i + 1) = 2 z(i) ^ r - 1`

This is `|y_i|` for `y_0 = x`, `y_{i+1} = 1 - 2 y_i ^ r` (with `r` even). -/

/-- `z r x 0 = x`, `z r x (i + 1) = 2 * z r x i ^ r - 1`. -/
def z (r x : ℕ) : ℕ → ℕ
  | 0 => x
  | i + 1 => 2 * z r x i ^ r - 1

lemma pow_le_z {r x : ℕ} (hx : 1 ≤ x) : ∀ i, x ^ (r ^ i) ≤ z r x i
  | 0 => by simp [z]
  | i + 1 => by
    have ih := pow_le_z (r := r) hx i
    have h1 : 1 ≤ x ^ (r ^ i) := Nat.one_le_pow _ _ hx
    have h2 : (x ^ (r ^ i)) ^ r ≤ z r x i ^ r := Nat.pow_le_pow_left ih r
    have h3 : 1 ≤ (x ^ (r ^ i)) ^ r := Nat.one_le_pow _ _ h1
    simp only [z]
    rw [pow_succ, pow_mul]
    generalize z r x i ^ r = a at *
    generalize (x ^ (r ^ i)) ^ r = b at *
    omega

lemma one_le_z {r x : ℕ} (hx : 1 ≤ x) (i : ℕ) : 1 ≤ z r x i :=
  le_trans (Nat.one_le_pow _ _ hx) (pow_le_z hx i)

lemma two_mul_z_le {r x : ℕ} (hr : 2 ≤ r) : ∀ i, 2 * z r x i ≤ (2 * x) ^ (r ^ i)
  | 0 => by simp [z]
  | i + 1 => by
    have ih := two_mul_z_le (x := x) hr i
    have h4 : 4 ≤ 2 ^ r :=
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr
    have h2 : (2 * z r x i) ^ r ≤ ((2 * x) ^ (r ^ i)) ^ r := Nat.pow_le_pow_left ih r
    rw [mul_pow] at h2
    have h5 : 4 * z r x i ^ r ≤ 2 ^ r * z r x i ^ r := Nat.mul_le_mul_right _ h4
    simp only [z]
    rw [pow_succ, pow_mul]
    calc 2 * (2 * z r x i ^ r - 1) ≤ 4 * z r x i ^ r := by omega
      _ ≤ 2 ^ r * z r x i ^ r := h5
      _ ≤ ((2 * x) ^ (r ^ i)) ^ r := h2

lemma z_succ_int {r x : ℕ} (hx : 1 ≤ x) (i : ℕ) :
    (z r x (i + 1) : ℤ) = 2 * (z r x i : ℤ) ^ r - 1 := by
  have : 1 ≤ z r x i ^ r := Nat.one_le_pow _ _ (one_le_z hx i)
  simp only [z]
  rw [Nat.cast_sub (by omega)]
  push_cast
  ring

/-- The key divisibility: `(∏_{i < L} z_i) ^ r ∣ z_L ^ r - 1` for even `r`. -/
lemma prod_pow_dvd_int {r x : ℕ} (hr : Even r) (hx : 1 ≤ x) : ∀ L,
    (∏ i ∈ Finset.range L, (z r x i : ℤ)) ^ r ∣ (z r x L : ℤ) ^ r - 1
  | 0 => by simp
  | L + 1 => by
    have ih := prod_pow_dvd_int hr hx L
    obtain ⟨s, hs⟩ := hr
    have h1 : (z r x (L + 1) : ℤ) ^ 2 - 1 ∣ (z r x (L + 1) : ℤ) ^ r - 1 := by
      have := sub_dvd_pow_sub_pow ((z r x (L + 1) : ℤ) ^ 2) 1 s
      rwa [one_pow, ← pow_mul, show 2 * s = r by omega] at this
    refine dvd_trans ?_ h1
    rw [Finset.prod_range_succ, mul_pow, z_succ_int hx]
    obtain ⟨c, hc⟩ := ih
    refine ⟨4 * c, ?_⟩
    have : (z r x L : ℤ) ^ r - 1 = (∏ i ∈ Finset.range L, (z r x i : ℤ)) ^ r * c := hc
    linear_combination (4 * (z r x L : ℤ) ^ r) * this

lemma prod_pow_dvd {r x : ℕ} (hr : Even r) (hx : 1 ≤ x) (L : ℕ) :
    (∏ i ∈ Finset.range L, z r x i) ^ r ∣ z r x L ^ r - 1 := by
  have h := prod_pow_dvd_int hr hx L
  have h1 : 1 ≤ z r x L ^ r := Nat.one_le_pow _ _ (one_le_z hx L)
  rw [← Int.natCast_dvd_natCast]
  push_cast [Nat.cast_sub h1]
  exact h

lemma pow_sum_le_prod {r x : ℕ} (hx : 1 ≤ x) (L : ℕ) :
    x ^ (∑ i ∈ Finset.range L, r ^ i) ≤ ∏ i ∈ Finset.range L, z r x i := by
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod' fun i _ ↦ pow_le_z hx i


/- ### The estimate for fixed `L` -/

/-- For fixed `L` and `x ≥ 2`, with `n = z_L ^ r - 1`: if
`M * 2 ^ c ≤ x ^ (S r - c)` where `S = ∑_{i < L} r ^ i` and `c = r ^ (L + 1) ε`, then
`M * n ^ (1 + ε) ≤ B r n * B r (n + 1)`. -/
lemma key_bound {r x L : ℕ} {ε M : ℝ} (hr : 2 ≤ r) (hre : Even r) (hx : 2 ≤ x) (hε : 0 ≤ ε)
    (hM : 0 ≤ M)
    (hbig : M * 2 ^ (((r ^ (L + 1) : ℕ) : ℝ) * ε) ≤
      (x : ℝ) ^ ((((∑ i ∈ Finset.range L, r ^ i) * r : ℕ) : ℝ) - ((r ^ (L + 1) : ℕ) : ℝ) * ε)) :
    M * ((z r x L ^ r - 1 : ℕ) : ℝ) ^ (1 + ε) ≤
      ((B r (z r x L ^ r - 1) * B r (z r x L ^ r - 1 + 1) : ℕ) : ℝ) := by
  have hx1 : 1 ≤ x := by omega
  have hZ1 : 1 ≤ z r x L := one_le_z hx1 L
  have hZr : 1 ≤ z r x L ^ r := Nat.one_le_pow _ _ hZ1
  have hZx : x ≤ z r x L :=
    le_trans (Nat.le_self_pow (pow_ne_zero _ (by omega)) x) (pow_le_z hx1 L)
  have hZZr : z r x L ≤ z r x L ^ r := Nat.le_self_pow (by omega) _
  have hBn1 : B r (z r x L ^ r - 1 + 1) = z r x L ^ r := by
    rw [Nat.sub_add_cancel hZr]
    exact B_pow_self (by omega)
  have hBn : (∏ i ∈ Finset.range L, z r x i) ^ r ≤ B r (z r x L ^ r - 1) :=
    pow_le_B (by omega) (prod_pow_dvd hre hx1 L)
  have hAS := pow_sum_le_prod (r := r) hx1 L
  have hZup : z r x L ≤ (2 * x) ^ (r ^ L) := by
    have := two_mul_z_le (x := x) hr L
    omega
  set Z := z r x L with hZdef
  set A := ∏ i ∈ Finset.range L, z r x i with hAdef
  set S := ∑ i ∈ Finset.range L, r ^ i with hSdef
  set c : ℝ := ((r ^ (L + 1) : ℕ) : ℝ) * ε with hcdef
  have hxpos : (0 : ℝ) < x := by exact_mod_cast (by omega : 0 < x)
  have hZpos : (0 : ℝ) < Z := by exact_mod_cast (by omega : 0 < Z)
  have hZrpos : (0 : ℝ) < (Z : ℝ) ^ r := pow_pos hZpos r
  have hn_le : ((Z ^ r - 1 : ℕ) : ℝ) ≤ (Z : ℝ) ^ r := by
    have : Z ^ r - 1 ≤ Z ^ r := Nat.sub_le _ _
    exact_mod_cast this
  have h1 : ((Z ^ r - 1 : ℕ) : ℝ) ^ (1 + ε) ≤ ((Z : ℝ) ^ r) ^ (1 + ε) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) hn_le (by linarith)
  have h2 : ((Z : ℝ) ^ r) ^ (1 + ε) = (Z : ℝ) ^ r * ((Z : ℝ) ^ r) ^ ε := by
    rw [Real.rpow_add hZrpos, Real.rpow_one]
  have hZup' : (Z : ℝ) ^ r ≤ ((2 * x : ℕ) : ℝ) ^ (r ^ (L + 1)) := by
    have : Z ^ r ≤ (2 * x) ^ (r ^ (L + 1)) := by
      rw [pow_succ, pow_mul]
      exact Nat.pow_le_pow_left hZup r
    exact_mod_cast this
  have h3 : ((Z : ℝ) ^ r) ^ ε ≤ (2 : ℝ) ^ c * (x : ℝ) ^ c := by
    calc ((Z : ℝ) ^ r) ^ ε ≤ (((2 * x : ℕ) : ℝ) ^ (r ^ (L + 1))) ^ ε :=
          Real.rpow_le_rpow hZrpos.le hZup' hε
      _ = ((2 * x : ℕ) : ℝ) ^ c := by
          rw [hcdef, Real.rpow_natCast_mul (Nat.cast_nonneg _)]
      _ = (2 : ℝ) ^ c * (x : ℝ) ^ c := by
          push_cast
          rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)]
  have hxc : (x : ℝ) ^ (((S * r : ℕ) : ℝ) - c) * (x : ℝ) ^ c = (x : ℝ) ^ (S * r) := by
    rw [← Real.rpow_add hxpos, sub_add_cancel, Real.rpow_natCast]
  have hA' : (x : ℝ) ^ (S * r) ≤ (A : ℝ) ^ r := by
    have : x ^ (S * r) ≤ A ^ r := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left hAS r
    exact_mod_cast this
  have hfinal : ((A ^ r * Z ^ r : ℕ) : ℝ) ≤
      ((B r (Z ^ r - 1) * B r (Z ^ r - 1 + 1) : ℕ) : ℝ) := by
    rw [hBn1]
    exact_mod_cast Nat.mul_le_mul_right _ hBn
  calc M * ((Z ^ r - 1 : ℕ) : ℝ) ^ (1 + ε) ≤ M * ((Z : ℝ) ^ r * ((Z : ℝ) ^ r) ^ ε) := by
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hM
    _ ≤ M * ((Z : ℝ) ^ r * ((2 : ℝ) ^ c * (x : ℝ) ^ c)) := by gcongr
    _ = (Z : ℝ) ^ r * ((M * (2 : ℝ) ^ c) * (x : ℝ) ^ c) := by ring
    _ ≤ (Z : ℝ) ^ r * ((x : ℝ) ^ (((S * r : ℕ) : ℝ) - c) * (x : ℝ) ^ c) := by gcongr
    _ = (Z : ℝ) ^ r * (x : ℝ) ^ (S * r) := by rw [hxc]
    _ ≤ (Z : ℝ) ^ r * (A : ℝ) ^ r := by gcongr
    _ = ((A ^ r * Z ^ r : ℕ) : ℝ) := by push_cast; ring
    _ ≤ _ := hfinal

/-- For `0 ≤ ε < 1 / (r - 1)` there is `L` with `ε r ^ L < ∑_{i < L} r ^ i`. -/
lemma exists_L {r : ℕ} {ε : ℝ} (hr : 2 ≤ r) (hε : ε < 1 / ((r : ℝ) - 1)) :
    ∃ L : ℕ, ε * (r : ℝ) ^ L < ∑ i ∈ Finset.range L, (r : ℝ) ^ i := by
  have hr1 : (1 : ℝ) < r := by exact_mod_cast (by omega : 1 < r)
  have hpos : (0 : ℝ) < (r : ℝ) - 1 := by linarith
  have hθ : 0 < 1 - ε * ((r : ℝ) - 1) := by
    rw [lt_div_iff₀ hpos] at hε
    linarith
  obtain ⟨L, hL⟩ := pow_unbounded_of_one_lt (1 / (1 - ε * ((r : ℝ) - 1))) hr1
  refine ⟨L, ?_⟩
  have hgeom := geom_sum_mul (r : ℝ) L
  rw [div_lt_iff₀ hθ] at hL
  by_contra h
  push Not at h
  have := mul_le_mul_of_nonneg_right h hpos.le
  nlinarith

/- ### The main theorem -/

/--
For every even $r \geq 2$, every $k \geq 2$ and every $\epsilon < 1/(r-1)$,
$\limsup \frac{\prod_{n \leq m < n+k} B_r(m)}{n^{1+\epsilon}} = \infty$.
-/
theorem erdos_367.variants.higher_full_parts_even :
    ∀ r k : ℕ, 2 ≤ r → Even r → 2 ≤ k → ∀ ε : ℝ, ε < 1 / ((r : ℝ) - 1) →
      atTop.limsup (fun n ↦
        ((∏ m ∈ .Ico n (n + k), B r m : ℕ) / (n : ℝ) ^ (1 + ε) |>.toEReal)) = ⊤ := by
  intro r k hr hre hk ε hε
  have hr1 : (1 : ℝ) < r := by exact_mod_cast (by omega : 1 < r)
  set ε' := max ε 0 with hε'
  have hε'0 : 0 ≤ ε' := le_max_right _ _
  have hεε' : ε ≤ ε' := le_max_left _ _
  have hε'lt : ε' < 1 / ((r : ℝ) - 1) := by
    refine max_lt hε ?_
    have : (0 : ℝ) < (r : ℝ) - 1 := by linarith
    positivity
  obtain ⟨L, hL⟩ := exists_L hr hε'lt
  set S := ∑ i ∈ Finset.range L, r ^ i with hS
  set c : ℝ := ((r ^ (L + 1) : ℕ) : ℝ) * ε' with hc
  have hd : 0 < ((S * r : ℕ) : ℝ) - c := by
    have h : ((S * r : ℕ) : ℝ) - c =
        (r : ℝ) * ((∑ i ∈ Finset.range L, (r : ℝ) ^ i) - ε' * (r : ℝ) ^ L) := by
      rw [hS, hc]
      push_cast
      ring
    rw [h]
    exact mul_pos (by positivity) (by linarith)
  have htend : Tendsto (fun x : ℕ ↦ (x : ℝ) ^ (((S * r : ℕ) : ℝ) - c)) atTop atTop :=
    (tendsto_rpow_atTop hd).comp tendsto_natCast_atTop_atTop
  rw [EReal.eq_top_iff_forall_lt]
  intro y
  set M := max (y + 1) 0 with hM
  have hfreq : ∃ᶠ n in atTop, (((y + 1 : ℝ)) : EReal) ≤
      ((∏ m ∈ .Ico n (n + k), B r m : ℕ) / (n : ℝ) ^ (1 + ε) |>.toEReal) := by
    rw [frequently_atTop]
    intro N
    obtain ⟨x, hxbig, hxN⟩ :=
      ((htend.eventually (eventually_ge_atTop (M * 2 ^ c))).and
        (eventually_ge_atTop (N + 2))).exists
    have hZx : x ≤ z r x L :=
      le_trans (Nat.le_self_pow (pow_ne_zero _ (by omega)) x) (pow_le_z (by omega) L)
    have hZZr : z r x L ≤ z r x L ^ r := Nat.le_self_pow (by omega) _
    refine ⟨z r x L ^ r - 1, by omega, ?_⟩
    have key := key_bound hr hre (by omega : 2 ≤ x) hε'0 (le_max_right _ _) hxbig
    set n := z r x L ^ r - 1 with hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have hnpos : (0 : ℝ) < (n : ℝ) ^ (1 + ε') := Real.rpow_pos_of_pos (by linarith) _
    have hnpos2 : (0 : ℝ) < (n : ℝ) ^ (1 + ε) := Real.rpow_pos_of_pos (by linarith) _
    have hBB : M ≤ ((B r n * B r (n + 1) : ℕ) : ℝ) / (n : ℝ) ^ (1 + ε') :=
      (le_div_iff₀ hnpos).mpr key
    have hP : ((B r n * B r (n + 1) : ℕ) : ℝ) ≤ ((∏ m ∈ .Ico n (n + k), B r m : ℕ) : ℝ) := by
      exact_mod_cast two_le_prod hk
    have hmono : (n : ℝ) ^ (1 + ε) ≤ (n : ℝ) ^ (1 + ε') :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    have hfin : y + 1 ≤ ((∏ m ∈ .Ico n (n + k), B r m : ℕ) : ℝ) / (n : ℝ) ^ (1 + ε) :=
      calc y + 1 ≤ M := le_max_left _ _
        _ ≤ ((B r n * B r (n + 1) : ℕ) : ℝ) / (n : ℝ) ^ (1 + ε') := hBB
        _ ≤ ((∏ m ∈ .Ico n (n + k), B r m : ℕ) : ℝ) / (n : ℝ) ^ (1 + ε') := by gcongr
        _ ≤ ((∏ m ∈ .Ico n (n + k), B r m : ℕ) : ℝ) / (n : ℝ) ^ (1 + ε) :=
          div_le_div_of_nonneg_left (by positivity) hnpos2 hmono
    exact_mod_cast hfin
  have hle := le_limsup_of_frequently_le hfreq
  exact lt_of_lt_of_le (by exact_mod_cast (by linarith : y < y + 1)) hle

/- ### The upper bound under abc for `k = 2` -/

/-- `rad(m) ^ r * B r m ^ (r - 1) ≤ m ^ r` (Lemma C2 for a single integer). -/
lemma radical_pow_mul_B_pow_le {r m : ℕ} (hm : m ≠ 0) :
    ABC.radical m ^ r * B r m ^ (r - 1) ≤ m ^ r := by
  have hB : B r m = ∏ p ∈ m.primeFactors,
      (if r ≤ m.factorization p then p ^ m.factorization p else 1) := by
    unfold B
    rw [Nat.support_factorization, Finset.prod_filter]
  have hm' : m ^ r = (∏ p ∈ m.primeFactors, p ^ m.factorization p) ^ r := by
    congr 1
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hm]
    rw [Finsupp.prod, Nat.support_factorization]
  have hrad : ABC.radical m = ∏ p ∈ m.primeFactors, p := rfl
  rw [hB, hrad, hm', ← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_pow,
    ← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod'
  intro p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  have h1 : 1 ≤ m.factorization p :=
    (hpp.dvd_iff_one_le_factorization hm).mp (Nat.dvd_of_mem_primeFactors hp)
  split_ifs with h
  · rw [← pow_mul, ← pow_mul, ← pow_add]
    apply Nat.pow_le_pow_right hpp.pos
    rcases r with _ | s
    · simp
    · simp only [Nat.add_sub_cancel]
      nlinarith
  · rw [one_pow, mul_one, ← pow_mul]
    apply Nat.pow_le_pow_right hpp.pos
    nlinarith

lemma radical_le {m : ℕ} (hm : m ≠ 0) : ABC.radical m ≤ m :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (Nat.prod_primeFactors_dvd m)

lemma radical_pos (m : ℕ) : 0 < ABC.radical m :=
  Finset.prod_pos fun _ hp ↦ (Nat.prime_of_mem_primeFactors hp).pos

lemma radical_mul_succ (n : ℕ) :
    ABC.radical (n * (n + 1)) = ABC.radical n * ABC.radical (n + 1) := by
  have hc : Nat.Coprime n (n + 1) := by simp
  unfold ABC.radical
  rw [Nat.Coprime.primeFactors_mul hc, Finset.prod_union hc.disjoint_primeFactors]

lemma pairwise_coprime_triple (n : ℕ) : ({n, 1, n + 1} : Set ℕ).Pairwise Nat.Coprime := by
  have h1 : Nat.Coprime n (n + 1) := by simp
  intro a ha b hb _
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    simp_all [Nat.coprime_comm]

/-- Under abc: for every `η > 0`, eventually `n + 1 ≤ rad(n (n + 1)) ^ (1 + η)`. -/
lemma abc_eventually (habc : type_of% ABC.abc) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ((n + 1 : ℕ) : ℝ) ≤ (ABC.radical (n * (n + 1)) : ℝ) ^ (1 + η) := by
  obtain ⟨N, hN⟩ := ((habc η hη).image Prod.fst).bddAbove
  filter_upwards [eventually_gt_atTop N] with n hn
  by_contra h
  push Not at h
  have hmem : (n, 1, n + 1) ∈ {(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ 0 < c ∧
      ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧ a + b = c ∧
      (ABC.radical <| a * b * c : ℝ) ^ (1 + η) < c} := by
    refine ⟨by omega, by norm_num, by omega, pairwise_coprime_triple n, rfl, ?_⟩
    simpa using h
  have := hN ⟨_, hmem, rfl⟩
  simp only at this
  omega

/-- The real-number step: from `n + 1 ≤ R ^ (1 + η)`, `R ≤ (n + 1) ^ 2` and
`R ^ r P ^ (r - 1) ≤ (n (n + 1)) ^ r` we get `P ^ (r - 1) ≤ (n + 1) ^ (r (1 + 2 η))`. -/
lemma real_step {X R P η : ℝ} {r : ℕ} (hX : 1 ≤ X) (hR : 1 ≤ R) (hP : 0 ≤ P) (hη : 0 ≤ η)
    (h1 : X ≤ R ^ (1 + η)) (h2 : R ≤ X ^ 2) (h3 : R ^ r * P ^ (r - 1) ≤ X ^ (2 * r)) :
    P ^ (r - 1) ≤ X ^ ((r : ℝ) * (1 + 2 * η)) := by
  have hX0 : 0 < X := by linarith
  have hR0 : 0 < R := by linarith
  have hXr : X ^ r ≤ R ^ r * X ^ (2 * (r : ℝ) * η) := by
    calc X ^ r ≤ (R ^ (1 + η)) ^ r := pow_le_pow_left₀ hX0.le h1 r
      _ = R ^ r * (R ^ ((r : ℝ) * η)) := by
          rw [← Real.rpow_mul_natCast hR0.le, ← Real.rpow_natCast R r, ← Real.rpow_add hR0]
          congr 1
          ring
      _ ≤ R ^ r * (X ^ 2) ^ ((r : ℝ) * η) := by
          gcongr
      _ = R ^ r * X ^ (2 * (r : ℝ) * η) := by
          rw [← Real.rpow_natCast X 2, ← Real.rpow_mul hX0.le]
          push_cast
          ring_nf
  have hXr0 : 0 < X ^ r := pow_pos hX0 r
  have key : P ^ (r - 1) * X ^ r ≤ X ^ (2 * r) * X ^ (2 * (r : ℝ) * η) := by
    calc P ^ (r - 1) * X ^ r ≤ P ^ (r - 1) * (R ^ r * X ^ (2 * (r : ℝ) * η)) := by gcongr
      _ = (R ^ r * P ^ (r - 1)) * X ^ (2 * (r : ℝ) * η) := by ring
      _ ≤ X ^ (2 * r) * X ^ (2 * (r : ℝ) * η) := by gcongr
  have hrhs : X ^ (2 * r) * X ^ (2 * (r : ℝ) * η) = X ^ ((r : ℝ) * (1 + 2 * η)) * X ^ r := by
    rw [← Real.rpow_natCast X (2 * r), ← Real.rpow_natCast X r, ← Real.rpow_add hX0,
      ← Real.rpow_add hX0]
    congr 1
    push_cast
    ring
  rw [hrhs] at key
  exact le_of_mul_le_mul_right key hXr0

/-- Under abc, for every `r ≥ 2` and `ε > 1 / (r - 1)`,
`B r n * B r (n + 1) / n ^ (1 + ε) → 0`. -/
theorem erdos_367.variants.higher_full_parts_abc_two (habc : type_of% ABC.abc) :
    ∀ r : ℕ, 2 ≤ r → ∀ ε : ℝ, 1 / ((r : ℝ) - 1) < ε →
      Tendsto (fun n ↦ ((∏ m ∈ .Ico n (n + 2), B r m : ℕ) : ℝ) / (n : ℝ) ^ (1 + ε))
        atTop (nhds 0) := by
  intro r hr ε hε
  have hr1 : (1 : ℝ) < r := by exact_mod_cast (by omega : 1 < r)
  have hpos : (0 : ℝ) < (r : ℝ) - 1 := by linarith
  have hε1 : 1 < ε * ((r : ℝ) - 1) := by rwa [div_lt_iff₀ hpos] at hε
  set η : ℝ := (ε * ((r : ℝ) - 1) - 1) / (4 * r) with hηdef
  have hη : 0 < η := by positivity
  set θ : ℝ := (r : ℝ) * (1 + 2 * η) / ((r : ℝ) - 1) with hθdef
  have hθ : θ < 1 + ε := by
    rw [hθdef, div_lt_iff₀ hpos, hηdef]
    field_simp
    nlinarith
  have hθ0 : 0 < θ := by positivity
  -- the comparison function
  have hlim : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ θ * (n : ℝ) ^ (θ - (1 + ε))) atTop (nhds 0) := by
    have h := (tendsto_rpow_neg_atTop (by linarith : 0 < 1 + ε - θ)).comp
      tendsto_natCast_atTop_atTop
    have h2 := h.const_mul ((2 : ℝ) ^ θ)
    rw [mul_zero] at h2
    refine h2.congr' ?_
    filter_upwards with n
    simp only [Function.comp, neg_sub]
  apply squeeze_zero' (Eventually.of_forall fun n ↦ by positivity) _ hlim
  filter_upwards [abc_eventually habc hη, eventually_ge_atTop 1] with n hn hn1
  have hP : ∏ m ∈ Finset.Ico n (n + 2), B r m = B r n * B r (n + 1) := by
    rw [Finset.prod_Ico_eq_prod_range]
    simp [Finset.prod_range_succ]
  rw [hP]
  set P := B r n * B r (n + 1) with hPdef
  set R := ABC.radical (n * (n + 1)) with hRdef
  -- the integer inequality R ^ r * P ^ (r - 1) ≤ (n (n + 1)) ^ r
  have hint : R ^ r * P ^ (r - 1) ≤ (n * (n + 1)) ^ r := by
    have ha := radical_pow_mul_B_pow_le (r := r) (m := n) (by omega)
    have hb := radical_pow_mul_B_pow_le (r := r) (m := n + 1) (by omega)
    rw [hRdef, radical_mul_succ, hPdef, mul_pow, mul_pow, mul_pow]
    calc ABC.radical n ^ r * ABC.radical (n + 1) ^ r * (B r n ^ (r - 1) * B r (n + 1) ^ (r - 1))
        = (ABC.radical n ^ r * B r n ^ (r - 1)) *
          (ABC.radical (n + 1) ^ r * B r (n + 1) ^ (r - 1)) := by ring
      _ ≤ n ^ r * (n + 1) ^ r := Nat.mul_le_mul ha hb
  have hRle : R ≤ (n + 1) ^ 2 := by
    calc R ≤ n * (n + 1) := radical_le (by positivity)
      _ ≤ (n + 1) ^ 2 := by nlinarith
  set X : ℝ := ((n + 1 : ℕ) : ℝ) with hX
  have hX1 : 1 ≤ X := by rw [hX]; exact_mod_cast (by omega : 1 ≤ n + 1)
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast radical_pos _
  have h2 : (R : ℝ) ≤ X ^ 2 := by rw [hX]; exact_mod_cast hRle
  have h3 : (R : ℝ) ^ r * (P : ℝ) ^ (r - 1) ≤ X ^ (2 * r) := by
    have : R ^ r * P ^ (r - 1) ≤ (n + 1) ^ (2 * r) := by
      calc R ^ r * P ^ (r - 1) ≤ (n * (n + 1)) ^ r := hint
        _ ≤ ((n + 1) ^ 2) ^ r := Nat.pow_le_pow_left (by nlinarith) r
        _ = (n + 1) ^ (2 * r) := by rw [← pow_mul]
    rw [hX]
    exact_mod_cast this
  have hstep := real_step hX1 hR1 (Nat.cast_nonneg P) hη.le hn h2 h3
  -- P ≤ X ^ θ
  have hPθ : (P : ℝ) ≤ X ^ θ := by
    have hr1' : r - 1 ≠ 0 := by omega
    have hX0' : (0 : ℝ) ≤ X := by linarith
    refine le_of_pow_le_pow_left₀ hr1' (Real.rpow_nonneg hX0' _) ?_
    have hcast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]
      simp
    have hexp : θ * ((r - 1 : ℕ) : ℝ) = (r : ℝ) * (1 + 2 * η) := by
      rw [hcast, hθdef, div_mul_cancel₀ _ hpos.ne']
    rw [← Real.rpow_natCast (X ^ θ), ← Real.rpow_mul hX0', hexp]
    exact hstep
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hX2 : X ≤ 2 * n := by
    rw [hX]
    push_cast
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    linarith
  calc (P : ℝ) / (n : ℝ) ^ (1 + ε) ≤ X ^ θ / (n : ℝ) ^ (1 + ε) := by gcongr
    _ ≤ (2 * n : ℝ) ^ θ / (n : ℝ) ^ (1 + ε) := by gcongr
    _ = (2 : ℝ) ^ θ * (n : ℝ) ^ (θ - (1 + ε)) := by
        rw [Real.mul_rpow (by norm_num) hn0.le, Real.rpow_sub hn0]
        ring

end ErdosLean.Erdos367EvenR
