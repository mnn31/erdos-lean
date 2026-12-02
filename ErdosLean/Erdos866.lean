import Mathlib

/-!
# Erdős Problem 866: `g₇(N) ≫ N^{2/3}`

Let `g k N` be the least `t` such that every `A ⊆ {1, ..., 2N}` with `|A| ≥ N + t` contains all
pairwise sums of `k` distinct integers, and `h k N` the same with positive integers
(erdosproblems.com/866; Choi, Erdős and Szemerédi 1975; van Doorn, arXiv:2605.00040).

* `erdos_866.variants.lower_bound_prime_power` (Theorem A): for every odd prime power `q` and every
  `N ≥ q³ - 2`, `g₇(N), h₇(N), g₈(N), h₈(N) ≥ q(q-1)/2 + 1`.
* `erdos_866.variants.lower_bound_explicit` (Theorem C): for every `N ≥ 62` the same four
  quantities exceed `(N+2)^{2/3}/8 - (N+2)^{1/3}/4 + 1` (Bertrand's postulate).
* `g7_asymptotic_of_primes_in_short_intervals` (Theorem B, conditional): if for every `ε > 0`
  every interval `((1-ε)x, x]` with `x` large contains a prime (a consequence of the prime number
  theorem, which is not in Mathlib), then `g₇(N) ≥ (1/2 - ε) N^{2/3}` for all large `N`.

The construction. Let `L = 𝔽_q`, `K/L` cubic, `g` a generator of `Kˣ`, `m = (q³ - 1)/2`, and pick
`μ ∈ K` such that `Tr(μ x y)` is the diagonal form `∑ Aᵢ xᵢ yᵢ` in some `L`-basis with
`-(A₀ A₁ A₂)` a non-square (`exists_good`). Put `F = {a < m | Tr(μ g^a g^a) = 1}` and
`A_N = {odd numbers in [1, 2N]} ∪ {4f + 2 | f ∈ F}`.

* `card_dB_eq_one`: `#{x ∈ L³ | ∑ Aᵢ xᵢ² = 1} = q² - q` (Jacobsthal sums), so `|F| = q(q-1)/2`.
* `no_five_clique`: no five distinct `x ∈ L³` pairwise satisfy `∑ Aᵢ xᵢ yᵢ = 1`. Four vectors in
  `L³` are dependent; pairing a relation with a fifth vector shows at least two of the five have
  `Q x = 1`, and their difference `u` is isotropic and orthogonal to one of them. A Cauchy-Binet
  identity then writes `-(A₀ A₁ A₂)` as a square.
* `no_seven`: seven distinct integers with all pairwise sums in `A_N` have at most two even
  members (even elements of `A_N` are `2 mod 4`), and `u ↦ g^{(u-1)/2}` sends five odd ones to
  five distinct elements of `K` with `Tr(μ v w) = 1`.

The definitions `Erdos866.g` and `Erdos866.h` are not in formal-conjectures at the commit pinned in
`lakefile.toml`; they are copied verbatim from the proposed
`FormalConjectures/ErdosProblems/866.lean`.
-/

namespace Erdos866

/--
Let $k \geq 3$ and let $g_k(N)$ be minimal such that if $A \subseteq \{1, \ldots, 2N\}$ has
$\lvert A\rvert \geq N + g_k(N)$ then there exist integers $b_1, \ldots, b_k$ such that all
$\binom{k}{2}$ pairwise sums are in $A$ (but the $b_i$ themselves need not be in $A$).
Erdős problem 866 asks to estimate $g_k(N)$.

As in [CES75] and [vD26] the $b_i$ are distinct; they may have any sign. Here `g k N` is the
least `t` such that every `A ⊆ {1, ..., 2N}` with `N + t ≤ |A|` admits an injective
`b : Fin k → ℤ` with `b i + b j ∈ A` for all `i ≠ j`.
-/
noncomputable def g (k N : ℕ) : ℕ :=
  sInf {t : ℕ | ∀ A ⊆ Finset.Icc 1 (2 * N), N + t ≤ A.card →
    ∃ b : Fin k → ℤ, Function.Injective b ∧ ∀ i j, i ≠ j → ∃ a ∈ A, (a : ℤ) = b i + b j}

/--
The variant $h_k(N)$ of [vD26]: defined as `g k N`, except that the $b_i$ must be positive.
-/
noncomputable def h (k N : ℕ) : ℕ :=
  sInf {t : ℕ | ∀ A ⊆ Finset.Icc 1 (2 * N), N + t ≤ A.card →
    ∃ b : Fin k → ℤ, Function.Injective b ∧ (∀ i, 0 < b i) ∧
      ∀ i j, i ≠ j → ∃ a ∈ A, (a : ℤ) = b i + b j}

end Erdos866

namespace ErdosLean.Erdos866

open Finset

section Coord

variable {L : Type*} [Field L] [DecidableEq L]

/-- The diagonal symmetric bilinear form `∑ i, a i * x i * y i` on `L³`. -/
def dB (a x y : Fin 3 → L) : L := ∑ i, a i * x i * y i

omit [DecidableEq L] in
lemma dB_comm (a x y : Fin 3 → L) : dB a x y = dB a y x := by
  simp only [dB]; exact Finset.sum_congr rfl fun i _ => by ring

omit [DecidableEq L] in
lemma dB_sub_left (a x y z : Fin 3 → L) : dB a (x - y) z = dB a x z - dB a y z := by
  simp only [dB, Pi.sub_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

omit [DecidableEq L] in
lemma dB_zero_right (a x : Fin 3 → L) : dB a x 0 = 0 := by simp [dB]

omit [DecidableEq L] in
lemma dB_sum_right (a x : Fin 3 → L) (s : Finset (Fin 3 → L)) (f : (Fin 3 → L) → L) :
    dB a x (∑ e ∈ s, f e • e) = ∑ e ∈ s, f e * dB a x e := by
  simp only [dB, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun i _ => by ring

/-- Cauchy-Binet step: if `Q v = 1`, `B u v = 0`, `Q u = 0` and `u ≠ 0`, then `-(a₀ a₁ a₂)` is a
square. -/
lemma isSquare_of_isotropic (a v u : Fin 3 → L) (hv : dB a v v = 1) (huv : dB a u v = 0)
    (hu : dB a u u = 0) (hu0 : u ≠ 0) : IsSquare (-(a 0 * a 1 * a 2)) := by
  by_contra hns
  simp only [dB, Fin.sum_univ_three] at hv huv hu
  have key : ∀ c t : L, a 0 * a 1 * a 2 * c ^ 2 = -t ^ 2 → t = 0 := by
    intro c t h
    by_cases hc : c = 0
    · subst hc
      have : t ^ 2 = 0 := by linear_combination h
      exact pow_eq_zero_iff (two_ne_zero) |>.mp this
    · exfalso
      apply hns
      refine ⟨t / c, ?_⟩
      rw [div_mul_div_comm, eq_div_iff (mul_ne_zero hc hc)]
      linear_combination -h
  have ha : ∀ i, a i ≠ 0 := by
    intro i hi
    apply hns
    refine ⟨0, ?_⟩
    have hp : ∏ j, a j = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hi
    rw [Fin.prod_univ_three] at hp
    rw [hp, neg_zero, mul_zero]
  have h0 := key (v 1 * u 2 - v 2 * u 1) (a 0 * u 0) (by
    linear_combination (-(a 0 ^ 2 * u 0 ^ 2)) * hv
      + (-(a 0 * (a 0 * u 0 * v 0 + a 1 * u 1 * v 1 + a 2 * u 2 * v 2)) + 2 * a 0 ^ 2 * u 0 * v 0)
        * huv
      + (a 0 * (a 0 * v 0 * v 0 + a 1 * v 1 * v 1 + a 2 * v 2 * v 2) - a 0 ^ 2 * v 0 ^ 2) * hu)
  have h1 := key (v 2 * u 0 - v 0 * u 2) (a 1 * u 1) (by
    linear_combination (-(a 1 ^ 2 * u 1 ^ 2)) * hv
      + (-(a 1 * (a 0 * u 0 * v 0 + a 1 * u 1 * v 1 + a 2 * u 2 * v 2)) + 2 * a 1 ^ 2 * u 1 * v 1)
        * huv
      + (a 1 * (a 0 * v 0 * v 0 + a 1 * v 1 * v 1 + a 2 * v 2 * v 2) - a 1 ^ 2 * v 1 ^ 2) * hu)
  have h2 := key (v 0 * u 1 - v 1 * u 0) (a 2 * u 2) (by
    linear_combination (-(a 2 ^ 2 * u 2 ^ 2)) * hv
      + (-(a 2 * (a 0 * u 0 * v 0 + a 1 * u 1 * v 1 + a 2 * u 2 * v 2)) + 2 * a 2 ^ 2 * u 2 * v 2)
        * huv
      + (a 2 * (a 0 * v 0 * v 0 + a 1 * v 1 * v 1 + a 2 * v 2 * v 2) - a 2 ^ 2 * v 2 ^ 2) * hu)
  apply hu0
  funext i
  fin_cases i
  · exact (mul_eq_zero.mp h0).resolve_left (ha 0)
  · exact (mul_eq_zero.mp h1).resolve_left (ha 1)
  · exact (mul_eq_zero.mp h2).resolve_left (ha 2)

/-- Among vectors that pairwise pair to `1`, at most three have `Q x ≠ 1`
(four vectors in `L³` are dependent; pair a relation with a fifth vector and with itself). -/
lemma card_filter_ne_one_le (a : Fin 3 → L) (S : Finset (Fin 3 → L)) (hS : 5 ≤ S.card)
    (hcl : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → dB a x y = 1) :
    (S.filter (fun x => dB a x x ≠ 1)).card ≤ 3 := by
  classical
  by_contra! h
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq (s := S.filter fun x => dB a x x ≠ 1)
    (n := 4) h
  have hTS : T ⊆ S := hTsub.trans (filter_subset _ _)
  obtain ⟨w, hwS, hwT⟩ : ∃ w ∈ S, w ∉ T := by
    by_contra! hc
    have := card_le_card (show S ⊆ T from hc)
    omega
  have hfr : Module.finrank L (Fin 3 → L) < T.card := by simp [hTcard]
  obtain ⟨f, hsum, x, hxT, hfx⟩ := Module.exists_nontrivial_relation_of_finrank_lt_card hfr
  have h1 : ∑ e ∈ T, f e = 0 := by
    have := congrArg (dB a w) hsum
    rw [dB_sum_right, dB_zero_right] at this
    rw [← this]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [hcl w hwS e (hTS he) (fun h => hwT (h ▸ he)), mul_one]
  have h2 := congrArg (dB a x) hsum
  rw [dB_sum_right, dB_zero_right, ← Finset.add_sum_erase T _ hxT] at h2
  rw [← Finset.add_sum_erase T _ hxT] at h1
  have h3 : ∑ e ∈ T.erase x, f e * dB a x e = ∑ e ∈ T.erase x, f e := by
    refine Finset.sum_congr rfl fun e he => ?_
    rw [hcl x (hTS hxT) e (hTS (Finset.mem_of_mem_erase he)) (Finset.ne_of_mem_erase he).symm,
      mul_one]
  rw [h3] at h2
  have hx1 : dB a x x ≠ 1 := (Finset.mem_filter.mp (hTsub hxT)).2
  have : f x * (dB a x x - 1) = 0 := by linear_combination h2 - h1
  rcases mul_eq_zero.mp this with h | h
  · exact hfx h
  · exact hx1 (sub_eq_zero.mp h)

/-- **No 5-clique** for a diagonal form with `-(a₀ a₁ a₂)` a non-square. -/
theorem no_five_clique (a : Fin 3 → L) (ha : ¬ IsSquare (-(a 0 * a 1 * a 2)))
    (S : Finset (Fin 3 → L)) (hS : 5 ≤ S.card)
    (hcl : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → dB a x y = 1) : False := by
  classical
  have h3 := card_filter_ne_one_le a S hS hcl
  have hsplit := Finset.card_filter_add_card_filter_not (s := S) (fun x => dB a x x = 1)
  have h2 : 1 < (S.filter fun x => dB a x x = 1).card := by
    simp only [ne_eq] at h3
    omega
  obtain ⟨v1, hv1, v2, hv2, hne⟩ := Finset.one_lt_card.mp h2
  rw [Finset.mem_filter] at hv1 hv2
  have h12 := hcl v1 hv1.1 v2 hv2.1 hne
  apply ha
  refine isSquare_of_isotropic a v1 (v1 - v2) hv1.2 ?_ ?_ (sub_ne_zero.mpr hne)
  · rw [dB_sub_left, hv1.2, dB_comm, h12, sub_self]
  · rw [dB_sub_left, dB_comm a v1, dB_comm a v2, dB_sub_left, dB_sub_left, hv1.2, hv2.2, h12,
      dB_comm, h12]
    ring

end Coord
section Count

variable {L : Type*} [Field L] [Fintype L] [DecidableEq L]

/-- `#{y | y² = t} = χ(t) + 1`. -/
lemma card_sq_eq (hL : ringChar L ≠ 2) (t : L) :
    ((univ.filter fun y : L => y ^ 2 = t).card : ℤ) = quadraticChar L t + 1 := by
  have h := quadraticChar_card_sqrts hL t
  have e : ({x : L | x ^ 2 = t}.toFinset) = univ.filter (fun y : L => y ^ 2 = t) := by
    ext; simp
  rw [e] at h
  exact h

lemma sum_ite_eq_card {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p] :
    ∑ y : α, (if p y then (1 : ℤ) else 0) = ((univ.filter p).card : ℤ) := by
  rw [Finset.card_filter]; push_cast; rfl

/-- `∑_z [c z² = r] = χ(c) χ(r) + 1` for `c ≠ 0`. -/
lemma sum_ind_mul_sq (hL : ringChar L ≠ 2) (c r : L) (hc : c ≠ 0) :
    ∑ z : L, (if c * z ^ 2 = r then (1 : ℤ) else 0) =
      quadraticChar L c * quadraticChar L r + 1 := by
  have h1 : ∀ z : L, (c * z ^ 2 = r) ↔ (z ^ 2 = r / c) := by
    intro z
    rw [eq_div_iff hc]
    constructor <;> intro h <;> linear_combination h
  simp only [h1]
  rw [sum_ite_eq_card, card_sq_eq hL]
  have h2 : r / c = (c * r) * (c⁻¹) ^ 2 := by field_simp
  rw [h2, map_mul, map_mul, quadraticChar_sq_one' (inv_ne_zero hc), mul_one]

/-- `∑_y χ(y²) = q - 1`. -/
lemma sum_quadraticChar_sq :
    ∑ y : L, quadraticChar L (y ^ 2) = (Fintype.card L : ℤ) - 1 := by
  have h : ∀ y : L, quadraticChar L (y ^ 2) = 1 - (if y = 0 then 1 else 0) := by
    intro y
    by_cases hy : y = 0
    · simp [hy]
    · simp [hy, quadraticChar_sq_one' hy]
  simp only [h, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

/-- **Jacobsthal sum**: `∑_y χ(y² - d) = -1` for `d ≠ 0`. -/
lemma sum_quadraticChar_sq_sub (hL : ringChar L ≠ 2) (d : L) (hd : d ≠ 0) :
    ∑ y : L, quadraticChar L (y ^ 2 - d) = -1 := by
  have h2 : (2 : L) ≠ 0 := Ring.two_ne_zero hL
  -- each term is `#{z | z² = y² - d} - 1`
  have hterm : ∀ y : L, quadraticChar L (y ^ 2 - d) =
      (∑ z : L, if z ^ 2 = y ^ 2 - d then (1 : ℤ) else 0) - 1 := by
    intro y
    rw [sum_ite_eq_card, card_sq_eq hL]
    ring
  simp only [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one]
  -- count the pairs `(y, z)` with `z² = y² - d` via `(s, t) ↦ ((s + t)/2, (t - s)/2)`
  let E : L × L ≃ L × L :=
    { toFun := fun p => ((p.1 + p.2) / 2, (p.2 - p.1) / 2)
      invFun := fun p => (p.1 - p.2, p.1 + p.2)
      left_inv := fun p => by
        ext
        · simp only; field_simp; ring
        · simp only; field_simp; ring
      right_inv := fun p => by
        ext
        · simp only; field_simp; ring
        · simp only; field_simp; ring }
  have hpair : ∑ y : L, ∑ z : L, (if z ^ 2 = y ^ 2 - d then (1 : ℤ) else 0) =
      ∑ p : L × L, (if p.1 * p.2 = d then (1 : ℤ) else 0) := by
    rw [← Fintype.sum_prod_type' (fun y z => if z ^ 2 = y ^ 2 - d then (1 : ℤ) else 0)]
    rw [← Equiv.sum_comp E]
    refine Finset.sum_congr rfl fun p _ => ?_
    have key : ((p.1 + p.2) / 2) ^ 2 - ((p.2 - p.1) / 2) ^ 2 = p.1 * p.2 := by
      field_simp; ring
    have : (((p.2 - p.1) / 2) ^ 2 = ((p.1 + p.2) / 2) ^ 2 - d) ↔ (p.1 * p.2 = d) := by
      constructor
      · intro h; linear_combination -key - h
      · intro h; linear_combination -key - h
    simp only [E, Equiv.coe_fn_mk, this]
  have hcount : ∑ p : L × L, (if p.1 * p.2 = d then (1 : ℤ) else 0) =
      (Fintype.card L : ℤ) - 1 := by
    rw [Fintype.sum_prod_type]
    have hs : ∀ s : L, ∑ t : L, (if s * t = d then (1 : ℤ) else 0) =
        1 - (if s = 0 then 1 else 0) := by
      intro s
      by_cases hs : s = 0
      · simp [hs, Ne.symm hd]
      · have : ∀ t : L, (s * t = d) ↔ (t = d / s) := by
          intro t; rw [eq_div_iff hs]; constructor <;> intro h <;> linear_combination h
        simp only [this, Finset.sum_ite_eq', Finset.mem_univ, if_true, hs, if_false]
        ring
    simp only [hs, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [hpair, hcount]
  ring

/-- `∑_y χ(t - b y²) = χ(-b) (q [t = 0] - 1)` for `b ≠ 0`. -/
lemma sum_quadraticChar_sub_mul_sq (hL : ringChar L ≠ 2) (b t : L) (hb : b ≠ 0) :
    ∑ y : L, quadraticChar L (t - b * y ^ 2) =
      quadraticChar L (-b) * ((Fintype.card L : ℤ) * (if t = 0 then 1 else 0) - 1) := by
  have h : ∀ y : L, t - b * y ^ 2 = (-b) * (y ^ 2 - t / b) := by
    intro y; field_simp; ring
  simp only [h, map_mul, ← Finset.mul_sum]
  congr 1
  by_cases ht : t = 0
  · simp only [ht, zero_div, sub_zero, if_true, mul_one]
    exact sum_quadraticChar_sq
  · simp only [ht, if_false, mul_zero, zero_sub]
    exact sum_quadraticChar_sq_sub hL _ (div_ne_zero ht hb)

/-- Coordinates `(Fin 3 → L) ≃ L × L × L`. -/
def e3 : (Fin 3 → L) ≃ L × L × L where
  toFun x := (x 0, x 1, x 2)
  invFun p := ![p.1, p.2.1, p.2.2]
  left_inv x := by funext i; fin_cases i <;> rfl
  right_inv p := rfl

omit [Field L] [Fintype L] [DecidableEq L] in
lemma e3_symm_apply (p : L × L × L) : (e3 (L := L)).symm p = ![p.1, p.2.1, p.2.2] := rfl

/-- **Ternary count** (PROOF Lemma Q4 for good forms): if `-(a₀ a₁ a₂)` is a non-square then
`#{x ∈ L³ | Q x = 1} = q² - q`. -/
theorem card_dB_eq_one (hL : ringChar L ≠ 2) (a : Fin 3 → L)
    (ha : ¬ IsSquare (-(a 0 * a 1 * a 2))) :
    ((univ.filter fun x : Fin 3 → L => dB a x x = 1).card : ℤ) =
      (Fintype.card L : ℤ) ^ 2 - Fintype.card L := by
  have hai : ∀ i, a i ≠ 0 := by
    intro i hi
    apply ha
    refine ⟨0, ?_⟩
    have hp : ∏ j, a j = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hi
    rw [Fin.prod_univ_three] at hp
    rw [hp, neg_zero, mul_zero]
  set q : ℤ := (Fintype.card L : ℤ) with hq
  rw [← sum_ite_eq_card]
  rw [← Equiv.sum_comp (e3 (L := L)).symm, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  have hQ : ∀ x0 x1 x2 : L, dB a ((e3 (L := L)).symm (x0, x1, x2)) ((e3 (L := L)).symm (x0, x1, x2))
      = a 0 * x0 ^ 2 + a 1 * x1 ^ 2 + a 2 * x2 ^ 2 := by
    intro x0 x1 x2
    rw [e3_symm_apply]
    simp [dB, Fin.sum_univ_three]
    ring
  simp only [hQ]
  have step1 : ∀ x0 x1 : L, ∑ x2 : L,
      (if a 0 * x0 ^ 2 + a 1 * x1 ^ 2 + a 2 * x2 ^ 2 = 1 then (1 : ℤ) else 0) =
      quadraticChar L (a 2) * quadraticChar L (1 - a 0 * x0 ^ 2 - a 1 * x1 ^ 2) + 1 := by
    intro x0 x1
    rw [← sum_ind_mul_sq hL (a 2) _ (hai 2)]
    have : ∀ x2 : L, (a 0 * x0 ^ 2 + a 1 * x1 ^ 2 + a 2 * x2 ^ 2 = 1) ↔
        (a 2 * x2 ^ 2 = 1 - a 0 * x0 ^ 2 - a 1 * x1 ^ 2) := by
      intro x2; constructor <;> intro h <;> linear_combination h
    simp only [this]
  simp only [step1, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one]
  simp only [sum_quadraticChar_sub_mul_sq hL (a 1) _ (hai 1)]
  have step3 : ∑ x0 : L, ((Fintype.card L : ℤ) *
      (if 1 - a 0 * x0 ^ 2 = 0 then 1 else 0) - 1) = q * quadraticChar L (a 0) := by
    have : ∀ x0 : L, (1 - a 0 * x0 ^ 2 = 0) ↔ (a 0 * x0 ^ 2 = 1) := by
      intro x0; constructor <;> intro h <;> linear_combination -h
    simp only [this, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_ind_mul_sq hL (a 0) 1 (hai 0),
      map_one, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← hq]; ring
  rw [← Finset.mul_sum, step3]
  have hchi : quadraticChar L (a 2) * (quadraticChar L (-a 1) * (q * quadraticChar L (a 0))) =
      q * quadraticChar L (-(a 0 * a 1 * a 2)) := by
    have : -(a 0 * a 1 * a 2) = a 2 * (-a 1) * a 0 := by ring
    rw [this, map_mul, map_mul]; ring
  rw [hchi, quadraticChar_neg_one_iff_not_isSquare.mpr ha, hq]
  ring

end Count
section FieldPart

variable {L K : Type*} [Field L] [Fintype L] [DecidableEq L] [Field K] [Fintype K]
  [DecidableEq K] [Algebra L K]

omit [Fintype L] [DecidableEq L] [Fintype K] [DecidableEq K] in
lemma trace_algebraMap_mul [Module.Finite L K] (c : L) (z : K) :
    Algebra.trace L K (algebraMap L K c * z) = c * Algebra.trace L K z := by
  rw [← Algebra.smul_def, LinearMap.map_smul, smul_eq_mul]

omit [Fintype L] [DecidableEq L] [Fintype K] [DecidableEq K] in
lemma trace_expand_left [Module.Finite L K] (μ : K) (e : Module.Basis (Fin 3) L K) (x z : K) :
    Algebra.trace L K (μ * x * z) = ∑ i, e.equivFun x i * Algebra.trace L K (μ * e i * z) := by
  conv_lhs => rw [← e.sum_equivFun x]
  rw [Finset.mul_sum, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.smul_def,
    show μ * (algebraMap L K (e.equivFun x i) * e i) * z
      = algebraMap L K (e.equivFun x i) * (μ * e i * z) by ring,
    trace_algebraMap_mul]

omit [Fintype L] [DecidableEq L] [Fintype K] [DecidableEq K] in
/-- In an orthogonal basis the pairing `Tr(μ x y)` is the diagonal form `dB A`. -/
lemma trace_eq_dB [Module.Finite L K] (μ : K) (e : Module.Basis (Fin 3) L K) (A : Fin 3 → L)
    (hA : ∀ i j, Algebra.trace L K (μ * e i * e j) = if i = j then A i else 0) (x y : K) :
    Algebra.trace L K (μ * x * y) = dB A (e.equivFun x) (e.equivFun y) := by
  rw [trace_expand_left μ e x y]
  simp only [dB]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show μ * e i * y = μ * y * e i by ring, trace_expand_left μ e y (e i)]
  simp only [hA, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

omit [DecidableEq K] in
/-- A good `μ`: the trace pairing `Tr(μ x y)` is diagonal in some basis, with
`-(A₀ A₁ A₂)` a non-square. -/
theorem exists_good (hL : ringChar L ≠ 2) (h3 : Module.finrank L K = 3) :
    ∃ (μ : K) (e : Module.Basis (Fin 3) L K) (A : Fin 3 → L),
      (∀ x y, Algebra.trace L K (μ * x * y) = dB A (e.equivFun x) (e.equivFun y)) ∧
      ¬ IsSquare (-(A 0 * A 1 * A 2)) := by
  have : Invertible (2 : L) := invertibleOfNonzero (Ring.two_ne_zero hL)
  have : FiniteDimensional L K := Module.finite_of_finrank_pos (by omega)
  obtain ⟨v, hv⟩ := LinearMap.BilinForm.exists_orthogonal_basis
    (LinearMap.BilinForm.isSymm_iff.mp (Algebra.traceForm_isSymm L (S := K)))
  let e : Module.Basis (Fin 3) L K := v.reindex (finCongr h3)
  have hnd := traceForm_nondegenerate L K
  let A : Fin 3 → L := fun i => Algebra.trace L K (e i * e i)
  have hA0 : ∀ i, A i ≠ 0 := by
    intro i
    have := LinearMap.BilinForm.iIsOrtho.not_isOrtho_basis_self_of_nondegenerate hv hnd
      ((finCongr h3).symm i)
    simpa [A, e, Module.Basis.reindex_apply, Algebra.traceForm_apply] using this
  have horth : ∀ i j, Algebra.trace L K (e i * e j) = if i = j then A i else 0 := by
    intro i j
    by_cases hij : i = j
    · subst hij; simp [A]
    · rw [if_neg hij]
      have := hv (show (finCongr h3).symm i ≠ (finCongr h3).symm j from
        fun h => hij ((finCongr h3).symm.injective h))
      simpa [e, Module.Basis.reindex_apply, Algebra.traceForm_apply] using this
  by_cases hsq : IsSquare (-(A 0 * A 1 * A 2))
  · obtain ⟨c, hc⟩ := FiniteField.exists_nonsquare hL
    refine ⟨algebraMap L K c, e, fun i => c * A i, ?_, ?_⟩
    · intro x y
      apply trace_eq_dB
      intro i j
      rw [mul_assoc, trace_algebraMap_mul, horth]
      split_ifs <;> simp
    · rintro ⟨s, hs⟩
      obtain ⟨r, hr⟩ := hsq
      have hr0 : r ≠ 0 := by
        rintro rfl
        have : A 0 * A 1 * A 2 = 0 := by linear_combination -hr
        rcases mul_eq_zero.mp this with h | h
        · rcases mul_eq_zero.mp h with h | h
          · exact hA0 0 h
          · exact hA0 1 h
        · exact hA0 2 h
      apply hc
      refine ⟨s / (c * r), ?_⟩
      have hc0 : c ≠ 0 := by rintro rfl; exact hc ⟨0, by simp⟩
      rw [div_mul_div_comm, eq_div_iff (mul_ne_zero (mul_ne_zero hc0 hr0) (mul_ne_zero hc0 hr0))]
      linear_combination (-(c ^ 3)) * hr + hs
  · exact ⟨1, e, A, fun x y => trace_eq_dB 1 e A (fun i j => by rw [one_mul]; exact horth i j) x y,
      hsq⟩

omit [Fintype L] [Fintype K] [DecidableEq K] in
variable (L) in
/-- **No 5-clique in `K`** for a good `μ`. -/
theorem no_five_clique_K {μ : K} {e : Module.Basis (Fin 3) L K} {A : Fin 3 → L}
    (hT : ∀ x y, Algebra.trace L K (μ * x * y) = dB A (e.equivFun x) (e.equivFun y))
    (hA : ¬ IsSquare (-(A 0 * A 1 * A 2))) (S : Finset K) (hS : 5 ≤ S.card)
    (hcl : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Algebra.trace L K (μ * x * y) = 1) : False := by
  refine no_five_clique A hA (S.map e.equivFun.toEquiv.toEmbedding) (by simpa using hS) ?_
  intro x hx y hy hxy
  obtain ⟨x', hx', rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨y', hy', rfl⟩ := Finset.mem_map.mp hy
  have hne : x' ≠ y' := fun h => hxy (by rw [h])
  have := hcl x' hx' y' hy' hne
  rw [hT] at this
  simpa using this

omit [DecidableEq K] in
variable (L) in
/-- `#{x ∈ K | Tr(μ x²) = 1} = q² - q` for a good `μ`. -/
theorem card_trace_eq_one (hL : ringChar L ≠ 2) {μ : K} {e : Module.Basis (Fin 3) L K}
    {A : Fin 3 → L}
    (hT : ∀ x y, Algebra.trace L K (μ * x * y) = dB A (e.equivFun x) (e.equivFun y))
    (hA : ¬ IsSquare (-(A 0 * A 1 * A 2))) :
    ((univ.filter fun x : K => Algebra.trace L K (μ * x * x) = 1).card : ℤ) =
      (Fintype.card L : ℤ) ^ 2 - Fintype.card L := by
  rw [← card_dB_eq_one hL A hA]
  congr 1
  exact_mod_cast Finset.card_equiv e.equivFun.toEquiv (fun x => by simp [hT])

end FieldPart
section Construction

variable {L K : Type*} [Field L] [Fintype L] [DecidableEq L] [Field K] [Fintype K]
  [DecidableEq K] [Algebra L K]

variable (L) in
/-- The exponent set `F = {a < m | Tr(μ g^a g^a) = 1}` (PROOF Section 1, with `h^a = g^{2a}`). -/
noncomputable def Fset (μ : K) (g : Kˣ) (m : ℕ) : Finset ℕ :=
  (range m).filter fun a => Algebra.trace L K (μ * (g : K) ^ a * (g : K) ^ a) = 1

omit [Fintype L] in
/-- `2 |F| = #{x ∈ K | Tr(μ x²) = 1}` (PROOF Lemma 6.1, first half). -/
theorem two_mul_card_Fset (μ : K) (g : Kˣ) (hg : ∀ x, x ∈ Subgroup.zpowers g) (m : ℕ)
    (hm : orderOf g = 2 * m) :
    2 * (Fset L μ g m).card =
      (univ.filter fun x : K => Algebra.trace L K (μ * x * x) = 1).card := by
  have himg : (univ.filter fun x : K => Algebra.trace L K (μ * x * x) = 1) =
      ((range (2 * m)).filter fun k =>
        Algebra.trace L K (μ * (g : K) ^ k * (g : K) ^ k) = 1).image (fun k => (g : K) ^ k) := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_image, mem_range]
    constructor
    · intro hx
      have hx0 : x ≠ 0 := by
        rintro rfl
        simp at hx
      have hu := IsCyclic.image_range_orderOf hg
      have hmem : Units.mk0 x hx0 ∈ Finset.image (fun i => g ^ i) (range (orderOf g)) := by
        rw [hu]; exact mem_univ _
      obtain ⟨k, hk, hk'⟩ := mem_image.mp hmem
      have hkx : (g : K) ^ k = x := by
        rw [← Units.val_pow_eq_pow_val, hk']; rfl
      exact ⟨k, ⟨by rw [← hm]; exact mem_range.mp hk, by rw [hkx]; exact hx⟩, hkx⟩
    · rintro ⟨k, ⟨_, hk⟩, rfl⟩
      exact hk
  have hinj : Set.InjOn (fun k => (g : K) ^ k) ((range (2 * m)).filter fun k =>
      Algebra.trace L K (μ * (g : K) ^ k * (g : K) ^ k) = 1) := by
    intro i hi j hj hij
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hi hj
    have : g ^ i = g ^ j := Units.ext (by simpa [Units.val_pow_eq_pow_val] using hij)
    exact pow_injOn_Iio_orderOf (by rw [hm]; exact hi.1) (by rw [hm]; exact hj.1) this
  rw [himg, card_image_of_injOn hinj]
  have h1 : (g : K) ^ (2 * m) = 1 := by
    rw [← hm, ← Units.val_pow_eq_pow_val, pow_orderOf_eq_one, Units.val_one]
  have hper : ∀ x : ℕ, (Algebra.trace L K (μ * (g : K) ^ (m + x) * (g : K) ^ (m + x)) = 1) ↔
      (Algebra.trace L K (μ * (g : K) ^ x * (g : K) ^ x) = 1) := by
    intro x
    rw [show μ * (g : K) ^ (m + x) * (g : K) ^ (m + x) =
      μ * (g : K) ^ x * (g : K) ^ x * (g : K) ^ (2 * m) by ring, h1, mul_one]
  rw [Fset, card_filter, card_filter, show 2 * m = m + m by ring, Finset.sum_range_add]
  simp only [hper]
  ring

/-- The set `A_N = {odd numbers in [1, 2N]} ∪ {4f + 2 : f ∈ F}`. -/
def Aset (N : ℕ) (F : Finset ℕ) : Finset ℕ :=
  (Icc 1 (2 * N)).filter Odd ∪ F.image (fun f => 4 * f + 2)

omit [DecidableEq L] [Fintype L] in
lemma card_odd_Icc (N : ℕ) : ((Icc 1 (2 * N)).filter Odd).card = N := by
  have : (Icc 1 (2 * N)).filter Odd = (range N).image (fun k => 2 * k + 1) := by
    ext x
    simp only [mem_filter, mem_Icc, mem_image, mem_range]
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨k, rfl⟩⟩
      exact ⟨k, by omega, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨⟨by omega, by omega⟩, ⟨k, rfl⟩⟩
  rw [this, card_image_of_injective _ (fun a b h => by simpa using h), card_range]

lemma Aset_subset (N : ℕ) (F : Finset ℕ) (hF : ∀ f ∈ F, 4 * f + 2 ≤ 2 * N) :
    Aset N F ⊆ Icc 1 (2 * N) := by
  intro a ha
  rcases mem_union.mp ha with h | h
  · exact (mem_filter.mp h).1
  · obtain ⟨f, hf, rfl⟩ := mem_image.mp h
    have := hF f hf
    exact mem_Icc.mpr ⟨by omega, this⟩

lemma card_Aset (N : ℕ) (F : Finset ℕ) : (Aset N F).card = N + F.card := by
  rw [Aset, card_union_of_disjoint, card_odd_Icc,
    card_image_of_injective _ (fun a b h => by simpa using h)]
  rw [Finset.disjoint_left]
  intro a ha hb
  obtain ⟨k, hk⟩ := (mem_filter.mp ha).2
  obtain ⟨f, -, hf⟩ := mem_image.mp hb
  omega

lemma even_mem_Aset {N : ℕ} {F : Finset ℕ} {a : ℕ} (ha : a ∈ Aset N F) (he : a % 2 = 0) :
    ∃ f ∈ F, a = 4 * f + 2 := by
  rcases mem_union.mp ha with h | h
  · obtain ⟨k, hk⟩ := (mem_filter.mp h).2
    omega
  · obtain ⟨f, hf, rfl⟩ := mem_image.mp h
    exact ⟨f, hf, rfl⟩

omit [Fintype L] [Fintype K] in
variable (L) in
/-- **No 7 witnesses** (PROOF Section 2 with Remark 2.5): seven distinct integers with all
pairwise sums in `A_N` would give five distinct `w(u) = g^{(u-1)/2}` with `Tr(μ w w') = 1`. -/
theorem no_seven (μ : K) (g : Kˣ) (m : ℕ) (hm : orderOf g = 2 * m)
    (hcl5 : ∀ S : Finset K, 5 ≤ S.card →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → Algebra.trace L K (μ * x * y) = 1) → False) (N : ℕ) :
    ¬ ∃ b : Fin 7 → ℤ, Function.Injective b ∧
      ∀ i j, i ≠ j → ∃ a ∈ Aset N (Fset L μ g m), (a : ℤ) = b i + b j := by
  rintro ⟨b, hb, hsum⟩
  set F := Fset L μ g m with hFdef
  set B : Finset ℤ := univ.image b with hBdef
  have hB : B.card = 7 := by rw [card_image_of_injective _ hb]; simp
  have hpair : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → ∃ a ∈ Aset N F, (a : ℤ) = x + y := by
    intro x hx y hy hxy
    obtain ⟨i, -, rfl⟩ := mem_image.mp hx
    obtain ⟨j, -, rfl⟩ := mem_image.mp hy
    exact hsum i j (fun h => hxy (by rw [h]))
  have heven : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → (x + y) % 2 = 0 →
      ∃ f ∈ F, x + y = 4 * (f : ℤ) + 2 := by
    intro x hx y hy hxy h2
    obtain ⟨a, ha, hax⟩ := hpair x hx y hy hxy
    obtain ⟨f, hf, rfl⟩ := even_mem_Aset ha (by omega)
    exact ⟨f, hf, by push_cast at hax; omega⟩
  -- at most two even elements
  have hE : (B.filter (fun x => x % 2 = 0)).card ≤ 2 := by
    by_contra h
    push Not at h
    obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card_iff.mp h
    rw [mem_filter] at hx hy hz
    obtain ⟨f1, -, h1⟩ := heven x hx.1 y hy.1 hxy (by omega)
    obtain ⟨f2, -, h2⟩ := heven x hx.1 z hz.1 hxz (by omega)
    obtain ⟨f3, -, h3⟩ := heven y hy.1 z hz.1 hyz (by omega)
    omega
  set Bo := B.filter (fun x => x % 2 = 1) with hBodef
  have hBo : 5 ≤ Bo.card := by
    have hsplit := Finset.card_filter_add_card_filter_not (s := B) (fun x => x % 2 = 0)
    have e : B.filter (fun x => ¬ x % 2 = 0) = Bo := by
      ext x
      simp only [mem_filter, hBodef]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
    rw [e] at hsplit
    omega
  let W : ℤ → K := fun u => ((g ^ ((u - 1) / 2) : Kˣ) : K)
  have hmul : ∀ (u v : ℤ) (f : ℕ), u % 2 = 1 → v % 2 = 1 → u + v = 4 * (f : ℤ) + 2 →
      W u * W v = (g : K) ^ f * (g : K) ^ f := by
    intro u v f hu hv huv
    simp only [W]
    rw [← Units.val_mul, ← zpow_add,
      show (u - 1) / 2 + (v - 1) / 2 = ((f + f : ℕ) : ℤ) by push_cast; omega,
      zpow_natCast, pow_add, Units.val_mul, Units.val_pow_eq_pow_val]
  have hW : Set.InjOn W Bo := by
    intro u hu v hv huv
    by_contra hne
    simp only [coe_filter, Set.mem_ofPred_eq, hBodef] at hu hv
    obtain ⟨z, hz, hzu, hzv⟩ : ∃ z ∈ Bo, z ≠ u ∧ z ≠ v := by
      by_contra hc
      push Not at hc
      have hsub : Bo ⊆ {u, v} := by
        intro z hz
        by_cases h : z = u
        · simp [h]
        · simp [hc z hz h]
      have h1 := card_le_card hsub
      have h2 := card_insert_le u ({v} : Finset ℤ)
      simp only [card_singleton] at h2
      omega
    have hz' := (mem_filter.mp hz)
    obtain ⟨f1, hf1, h1⟩ := heven u hu.1 z hz'.1 (Ne.symm hzu) (by omega)
    obtain ⟨f2, hf2, h2⟩ := heven v hv.1 z hz'.1 (Ne.symm hzv) (by omega)
    have hf1m : f1 < m := mem_range.mp (mem_filter.mp hf1).1
    have hf2m : f2 < m := mem_range.mp (mem_filter.mp hf2).1
    have hgg : g ^ ((u - 1) / 2) = g ^ ((v - 1) / 2) := Units.ext huv
    rw [zpow_eq_zpow_iff_modEq, hm] at hgg
    have hd := Int.ModEq.dvd hgg
    have h0 : (v - 1) / 2 - (u - 1) / 2 = 0 := by
      refine Int.eq_zero_of_abs_lt_dvd hd ?_
      rw [abs_lt]
      push_cast
      constructor <;> omega
    omega
  apply hcl5 (Bo.image W) (by rw [card_image_of_injOn hW]; exact hBo)
  intro x hx y hy hxy
  obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
  obtain ⟨v, hv, rfl⟩ := mem_image.mp hy
  have huv : u ≠ v := fun h => hxy (by rw [h])
  have hu' := mem_filter.mp hu
  have hv' := mem_filter.mp hv
  obtain ⟨f, hf, hsumf⟩ := heven u hu'.1 v hv'.1 huv (by omega)
  rw [mul_assoc, hmul u v f hu'.2 hv'.2 hsumf, ← mul_assoc]
  exact (mem_filter.mp hf).2

variable (L K) in
/-- **Theorem A, field form.** For finite fields `L ⊆ K` with `[K : L] = 3` and `q = |L|` odd,
and `|K| ≤ N + 2`, there is `A ⊆ [1, 2N]` with `|A| = N + q(q-1)/2` and no seven distinct
integers with all pairwise sums in `A`. -/
theorem exists_set_field (hL : ringChar L ≠ 2) (h3 : Module.finrank L K = 3) (N : ℕ)
    (hN : Fintype.card K ≤ N + 2) :
    ∃ A ⊆ Icc 1 (2 * N), A.card = N + Fintype.card L * (Fintype.card L - 1) / 2 ∧
      ¬ ∃ b : Fin 7 → ℤ, Function.Injective b ∧
        ∀ i j, i ≠ j → ∃ a ∈ A, (a : ℤ) = b i + b j := by
  obtain ⟨μ, e, A, hT, hA⟩ := exists_good hL h3
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  have hord : orderOf g = Fintype.card K - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units]
  have hqodd := FiniteField.odd_card_of_char_ne_two hL
  have hK : Fintype.card K = Fintype.card L ^ 3 := by
    rw [Module.card_eq_pow_finrank (K := L) (V := K), h3]
  have hKodd : Fintype.card K % 2 = 1 := by
    rw [hK, Nat.pow_mod, hqodd]
  have hKpos : 0 < Fintype.card K := Fintype.card_pos
  set m := (Fintype.card K - 1) / 2 with hmdef
  have hm : orderOf g = 2 * m := by omega
  set F := Fset L μ g m with hFdef
  have hF2 : 2 * F.card = Fintype.card L * (Fintype.card L - 1) := by
    have h1 := two_mul_card_Fset (L := L) μ g hg m hm
    have h2 := card_trace_eq_one L hL hT hA
    have hq1 : 1 ≤ Fintype.card L := Fintype.card_pos
    rw [← h1] at h2
    have : ((Fintype.card L * (Fintype.card L - 1) : ℕ) : ℤ) =
        (Fintype.card L : ℤ) ^ 2 - Fintype.card L := by
      push_cast [Nat.cast_sub hq1]; ring
    exact_mod_cast h2.trans this.symm
  refine ⟨Aset N F, Aset_subset N F ?_, ?_, no_seven L μ g m hm
    (fun S hS hcl => no_five_clique_K L hT hA S hS hcl) N⟩
  · intro f hf
    have := mem_range.mp (mem_filter.mp hf).1
    omega
  · rw [card_Aset]
    congr 1
    omega

end Construction
section Final

open _root_.Erdos866

/-- If some `A ⊆ [1, 2N]` with `|A| = N + s` has no `k` witnesses, then `s + 1 ≤ g k N`. -/
theorem le_g {k N s : ℕ} {A : Finset ℕ} (hA : A ⊆ Icc 1 (2 * N)) (hc : A.card = N + s)
    (hno : ¬ ∃ b : Fin k → ℤ, Function.Injective b ∧
      ∀ i j, i ≠ j → ∃ a ∈ A, (a : ℤ) = b i + b j) :
    s + 1 ≤ g k N := by
  rw [g]
  apply le_csInf
  · refine ⟨N + 1, fun A' hA' hc' => ?_⟩
    exfalso
    have := card_le_card hA'
    simp only [Nat.card_Icc] at this
    omega
  · intro t ht
    by_contra hlt
    push Not at hlt
    exact hno (ht A hA (by omega))

/-- The same for `h k N` (positive witnesses are witnesses). -/
theorem le_h {k N s : ℕ} {A : Finset ℕ} (hA : A ⊆ Icc 1 (2 * N)) (hc : A.card = N + s)
    (hno : ¬ ∃ b : Fin k → ℤ, Function.Injective b ∧
      ∀ i j, i ≠ j → ∃ a ∈ A, (a : ℤ) = b i + b j) :
    s + 1 ≤ h k N := by
  rw [h]
  apply le_csInf
  · refine ⟨N + 1, fun A' hA' hc' => ?_⟩
    exfalso
    have := card_le_card hA'
    simp only [Nat.card_Icc] at this
    omega
  · intro t ht
    by_contra hlt
    push Not at hlt
    obtain ⟨b, hb, -, hs⟩ := ht A hA (by omega)
    exact hno ⟨b, hb, hs⟩

/-- Eight witnesses contain seven. -/
theorem no_eight {A : Finset ℕ}
    (hno : ¬ ∃ b : Fin 7 → ℤ, Function.Injective b ∧
      ∀ i j, i ≠ j → ∃ a ∈ A, (a : ℤ) = b i + b j) :
    ¬ ∃ b : Fin 8 → ℤ, Function.Injective b ∧
      ∀ i j, i ≠ j → ∃ a ∈ A, (a : ℤ) = b i + b j := by
  rintro ⟨b, hb, hs⟩
  exact hno ⟨b ∘ Fin.castSucc, hb.comp (Fin.castSucc_injective 7),
    fun i j hij => hs _ _ (fun h => hij (Fin.castSucc_injective 7 h))⟩

/-- **Theorem A (set form).** For an odd prime power `q` and `N ≥ q³ - 2` there is
`A ⊆ [1, 2N]` with `|A| = N + q(q-1)/2` and no seven witnesses. -/
theorem exists_set (q N : ℕ) (hq : IsPrimePow q) (hodd : Odd q) (hN : q ^ 3 - 2 ≤ N) :
    ∃ A ⊆ Icc 1 (2 * N), A.card = N + q * (q - 1) / 2 ∧
      ¬ ∃ b : Fin 7 → ℤ, Function.Injective b ∧
        ∀ i j, i ≠ j → ∃ a ∈ A, (a : ℤ) = b i + b j := by
  obtain ⟨p, k, hp, hk, rfl⟩ := hq
  have hp' : p.Prime := Nat.prime_iff.mpr hp
  have : Fact p.Prime := ⟨hp'⟩
  let : Fintype (GaloisField p k) := Fintype.ofFinite _
  let : Fintype (FiniteField.Extension (GaloisField p k) p 3) := Fintype.ofFinite _
  classical
  have hcardL : Fintype.card (GaloisField p k) = p ^ k := by
    rw [Fintype.card_eq_nat_card, GaloisField.card p k hk.ne']
  have hchar : ringChar (GaloisField p k) ≠ 2 := by
    rw [ringChar.eq (GaloisField p k) p]
    intro h2
    subst h2
    exact (Nat.not_even_iff_odd.mpr hodd) (Nat.even_pow.mpr ⟨even_two, hk.ne'⟩)
  have h3 := FiniteField.finrank_extension (GaloisField p k) p 3
  have hK : Fintype.card (FiniteField.Extension (GaloisField p k) p 3) = (p ^ k) ^ 3 := by
    rw [Module.card_eq_pow_finrank (K := GaloisField p k), h3, hcardL]
  obtain ⟨A, hA, hc, hno⟩ := exists_set_field (GaloisField p k)
    (FiniteField.Extension (GaloisField p k) p 3) hchar h3 N (by rw [hK]; omega)
  exact ⟨A, hA, by rw [hc, hcardL], hno⟩

/-- **Theorem A.** For every odd prime power `q` and every `N ≥ q³ - 2`,
`g₇(N), h₇(N), g₈(N), h₈(N) ≥ q(q-1)/2 + 1`. -/
theorem erdos_866.variants.lower_bound_prime_power (q N : ℕ) (hq : IsPrimePow q) (hodd : Odd q)
    (hN : q ^ 3 - 2 ≤ N) :
    q * (q - 1) / 2 + 1 ≤ g 7 N ∧ q * (q - 1) / 2 + 1 ≤ h 7 N ∧
      q * (q - 1) / 2 + 1 ≤ g 8 N ∧ q * (q - 1) / 2 + 1 ≤ h 8 N := by
  obtain ⟨A, hA, hc, hno⟩ := exists_set q N hq hodd hN
  exact ⟨le_g hA hc hno, le_h hA hc hno, le_g hA hc (no_eight hno), le_h hA hc (no_eight hno)⟩

/-- Bertrand step of Theorem C: for `N ≥ 62` there is a prime `p ≥ 3` with `p³ ≤ N + 2` and
`p(p-1)/2 + 1 > x²/8 - x/4 + 1`, where `x = (N + 2)^{1/3}`. -/
theorem exists_prime_explicit (N : ℕ) (hN : 62 ≤ N) :
    ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ^ 3 ≤ N + 2 ∧
      (N + 2 : ℝ) ^ ((2 : ℝ) / 3) / 8 - (N + 2 : ℝ) ^ ((1 : ℝ) / 3) / 4 + 1 <
        ((p * (p - 1) / 2 + 1 : ℕ) : ℝ) := by
  set x : ℝ := (N + 2 : ℝ) ^ ((1 : ℝ) / 3) with hxdef
  have hN2 : (0 : ℝ) ≤ N + 2 := by positivity
  have hx0 : 0 ≤ x := Real.rpow_nonneg hN2 _
  have hx3 : x ^ 3 = N + 2 := by
    rw [hxdef, ← Real.rpow_natCast, ← Real.rpow_mul hN2]; norm_num
  have hx2 : (N + 2 : ℝ) ^ ((2 : ℝ) / 3) = x ^ 2 := by
    rw [hxdef, ← Real.rpow_natCast, ← Real.rpow_mul hN2]; norm_num
  have hx4 : 4 ≤ x := by
    by_contra hlt
    push Not at hlt
    have h1 : x ^ 3 < 4 ^ 3 := pow_lt_pow_left₀ hlt hx0 (by norm_num)
    have hN' : (62 : ℝ) ≤ N := by exact_mod_cast hN
    nlinarith
  set n := ⌊x / 2⌋₊ with hn
  have hn2 : 2 ≤ n := Nat.le_floor (by norm_num; linarith)
  obtain ⟨p, hp, hnp, hp2n⟩ := Nat.exists_prime_lt_and_le_two_mul n (by omega)
  have hnx : (n : ℝ) ≤ x / 2 := Nat.floor_le (by positivity)
  have hpx : (p : ℝ) ≤ x := by
    have : (p : ℝ) ≤ 2 * n := by exact_mod_cast hp2n
    linarith
  have hpx2 : x / 2 < p := by
    have h1 := Nat.lt_floor_add_one (x / 2)
    have : (n : ℝ) + 1 ≤ p := by exact_mod_cast hnp
    linarith
  refine ⟨p, hp, by omega, ?_, ?_⟩
  · have : (p : ℝ) ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ (by positivity) hpx 3
    rw [hx3] at this
    exact_mod_cast this
  · rw [hx2]
    have hdvd : 2 ∣ p * (p - 1) := (Nat.even_mul_pred_self p).two_dvd
    have hp1 : 1 ≤ p := hp.one_lt.le
    rw [Nat.cast_add, Nat.cast_div hdvd (by norm_num), Nat.cast_mul, Nat.cast_sub hp1]
    push_cast
    nlinarith [mul_pos (sub_pos.mpr hpx2) (show (0 : ℝ) < p + x / 2 - 1 by linarith)]

/-- **Theorem C.** For every `N ≥ 62`,
`g₇(N), h₇(N), g₈(N), h₈(N) > (N + 2)^{2/3}/8 - (N + 2)^{1/3}/4 + 1`. -/
theorem erdos_866.variants.lower_bound_explicit (N : ℕ) (hN : 62 ≤ N) :
    (N + 2 : ℝ) ^ ((2 : ℝ) / 3) / 8 - (N + 2 : ℝ) ^ ((1 : ℝ) / 3) / 4 + 1 < g 7 N ∧
      (N + 2 : ℝ) ^ ((2 : ℝ) / 3) / 8 - (N + 2 : ℝ) ^ ((1 : ℝ) / 3) / 4 + 1 < h 7 N ∧
      (N + 2 : ℝ) ^ ((2 : ℝ) / 3) / 8 - (N + 2 : ℝ) ^ ((1 : ℝ) / 3) / 4 + 1 < g 8 N ∧
      (N + 2 : ℝ) ^ ((2 : ℝ) / 3) / 8 - (N + 2 : ℝ) ^ ((1 : ℝ) / 3) / 4 + 1 < h 8 N := by
  obtain ⟨p, hp, hp3, hpN, hlt⟩ := exists_prime_explicit N hN
  obtain ⟨h1, h2, h3, h4⟩ := erdos_866.variants.lower_bound_prime_power p N hp.isPrimePow
    (hp.odd_of_ne_two (by omega)) (by omega)
  have c : ∀ t : ℕ, p * (p - 1) / 2 + 1 ≤ t →
      (N + 2 : ℝ) ^ ((2 : ℝ) / 3) / 8 - (N + 2 : ℝ) ^ ((1 : ℝ) / 3) / 4 + 1 < (t : ℝ) :=
    fun t ht => lt_of_lt_of_le hlt (by exact_mod_cast ht)
  exact ⟨c _ h1, c _ h2, c _ h3, c _ h4⟩

/-- **Theorem B, conditional form.** If every interval `((1 - ε) x, x]` with `x` large
contains a prime (a consequence of the prime number theorem, which Mathlib does not contain),
then `g₇(N) ≥ (1/2 - ε) N^{2/3}` for every `ε > 0` and all large `N`, that is
`liminf g₇(N) / N^{2/3} ≥ 1/2`. -/
theorem g7_asymptotic_of_primes_in_short_intervals
    (hP : ∀ ε > 0, ∃ x₀ : ℝ, ∀ x ≥ x₀, ∃ p : ℕ, p.Prime ∧ (1 - ε) * x < p ∧ (p : ℝ) ≤ x) :
    ∀ ε > 0, ∀ᶠ N : ℕ in Filter.atTop, (1 / 2 - ε) * (N : ℝ) ^ ((2 : ℝ) / 3) ≤ g 7 N := by
  intro ε hε
  by_cases hε2 : 1 / 2 ≤ ε
  · refine Filter.Eventually.of_forall fun N => ?_
    have : (1 / 2 - ε) * (N : ℝ) ^ ((2 : ℝ) / 3) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.rpow_nonneg (by positivity) _)
    exact this.trans (by positivity)
  push Not at hε2
  obtain ⟨x₀, hx₀⟩ := hP (ε / 2) (by positivity)
  set C : ℝ := max (max x₀ 4) (1 / ε) with hC
  have hC4 : 4 ≤ C := le_trans (le_max_right _ _) (le_max_left _ _)
  have hCx₀ : x₀ ≤ C := le_trans (le_max_left _ _) (le_max_left _ _)
  have hCε : 1 / ε ≤ C := le_max_right _ _
  refine Filter.eventually_atTop.mpr ⟨⌈C ^ 3⌉₊, fun N hN => ?_⟩
  have hNC : C ^ 3 ≤ N := Nat.ceil_le.mp hN
  set x : ℝ := (N + 2 : ℝ) ^ ((1 : ℝ) / 3) with hxdef
  have hN2 : (0 : ℝ) ≤ N + 2 := by positivity
  have hx0 : 0 ≤ x := Real.rpow_nonneg hN2 _
  have hx3 : x ^ 3 = N + 2 := by
    rw [hxdef, ← Real.rpow_natCast, ← Real.rpow_mul hN2]; norm_num
  have hx2 : (N + 2 : ℝ) ^ ((2 : ℝ) / 3) = x ^ 2 := by
    rw [hxdef, ← Real.rpow_natCast, ← Real.rpow_mul hN2]; norm_num
  have hxC : C ≤ x := by
    by_contra hlt
    push Not at hlt
    have : x ^ 3 < C ^ 3 := pow_lt_pow_left₀ hlt hx0 (by norm_num)
    linarith
  obtain ⟨p, hp, hpl, hpu⟩ := hx₀ x (hCx₀.trans hxC)
  have hx4 : 4 ≤ x := hC4.trans hxC
  have hεx : 1 ≤ ε * x := by
    have : 1 / ε ≤ x := hCε.trans hxC
    rw [div_le_iff₀ hε] at this
    linarith
  have hp3 : 3 < p := by
    have : (3 : ℝ) < p := by nlinarith
    exact_mod_cast this
  have hpN : p ^ 3 ≤ N + 2 := by
    have : (p : ℝ) ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ (by positivity) hpu 3
    rw [hx3] at this
    exact_mod_cast this
  have hg := (erdos_866.variants.lower_bound_prime_power p N hp.isPrimePow
    (hp.odd_of_ne_two (by omega)) (by omega)).1
  have hgR : ((p * (p - 1) / 2 + 1 : ℕ) : ℝ) ≤ g 7 N := by exact_mod_cast hg
  have hdvd : 2 ∣ p * (p - 1) := (Nat.even_mul_pred_self p).two_dvd
  have hp1 : 1 ≤ p := hp.one_lt.le
  rw [Nat.cast_add, Nat.cast_div hdvd (by norm_num), Nat.cast_mul, Nat.cast_sub hp1] at hgR
  push_cast at hgR
  -- `y = (1 - ε/2) x < p`
  set y : ℝ := (1 - ε / 2) * x with hy
  have hy0 : 1 ≤ y := by nlinarith
  have hpy : (p : ℝ) * (p - 1) ≥ y * (y - 1) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hpl.le) (show (0 : ℝ) ≤ p + y - 1 by linarith)]
  have hyx : y * (y - 1) ≥ (1 - 2 * ε) * x ^ 2 := by
    have h1 : y * (y - 1) = (1 - ε) * x ^ 2 + (ε / 2) ^ 2 * x ^ 2 - (1 - ε / 2) * x := by
      rw [hy]; ring
    have h2 : ε * x ^ 2 ≥ x := by nlinarith
    nlinarith [sq_nonneg (ε / 2 * x)]
  have hNx : (N : ℝ) ^ ((2 : ℝ) / 3) ≤ x ^ 2 := by
    rw [← hx2]
    exact Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
  have hpos : 0 < 1 / 2 - ε := by linarith
  calc (1 / 2 - ε) * (N : ℝ) ^ ((2 : ℝ) / 3) ≤ (1 / 2 - ε) * x ^ 2 :=
        mul_le_mul_of_nonneg_left hNx hpos.le
    _ ≤ (p : ℝ) * (p - 1) / 2 := by nlinarith
    _ ≤ g 7 N := by linarith

end Final

end ErdosLean.Erdos866
