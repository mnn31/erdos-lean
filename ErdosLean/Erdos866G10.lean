import Mathlib
import ErdosLean.Erdos866

/-!
# Erdős Problem 866: `g₁₀(N) ≫ N^{3/4}`

Let `g k N` be the least `t` such that every `A ⊆ {1, ..., 2N}` with `|A| ≥ N + t` contains all
pairwise sums of `k` distinct integers, and `h k N` the same with positive integers
(erdosproblems.com/866; Choi, Erdős and Szemerédi 1975; van Doorn, arXiv:2605.00040).

* `erdos_866.variants.ten_witness_free_set` (Theorem D(a), set form): for every odd prime power
  `q` and `N ≥ 2(q⁴ + q³ + q² + q + 1) - 1` there is `A ⊆ [1, 2N]` with `|A| = N + q³ + q²` such
  that no ten distinct integers (of any sign) have all 45 pairwise sums in `A`.
* `erdos_866.variants.g10_lower_bound_prime_power` (Theorem D(a)): for the same `q, N`,
  `g₁₀(N), h₁₀(N), g₁₁(N), h₁₁(N) ≥ q³ + q² + 1`.
* `erdos_866.variants.g10_lower_bound_explicit` (Theorem D(c)): for every `N ≥ 4802` the same
  four quantities exceed `((N/2)^{1/4} - 1)³ / 8` (Bertrand's postulate).
* `g10_asymptotic_of_primes_in_short_intervals` (Theorem D(b), conditional): if for every
  `ε > 0` every interval `((1 - ε) x, x]` with `x` large contains a prime (a consequence of the
  prime number theorem, which is not in Mathlib at the pinned version), then
  `g₁₀(N) ≥ (2^{-3/4} - ε) N^{3/4}` for all large `N`, i.e. `liminf g₁₀(N) / N^{3/4} ≥ 2^{-3/4}`.

The construction. Let `L = 𝔽_q`, `K/L` of degree five, `M = q⁴ + q³ + q² + q + 1`, `g` a
generator of `Kˣ` and `t = g^{q-1}` (of order `M`; its powers form the norm-one torus). Pick
`μ ∈ K` such that `Tr(μ x y)` is the diagonal form `∑ Aᵢ xᵢ yᵢ` in some `L`-basis with
`∏ Aᵢ` a non-square (`exists_good`). For `x ∈ Kˣ` put
`F_x = {a < M | Tr(μ x² t^{2a}) = 1}` and `A_N = {odd numbers in [1, 2N]} ∪ {4f + 2 | f ∈ F}`
with `F ⊆ F_x` of size `q³ + q²`.

* `card_dB_eq_one`: `#{y ∈ L⁵ | ∑ Aᵢ yᵢ² = 1} = q⁴ - q²`; averaging over `x ∈ Kˣ`
  (`exists_large_Fset`) gives some `x` with `|F_x| ≥ q³ + q²`.
* `no_eight_clique`: if every affine line meets a set `S ⊆ L⁵` in at most five points, `S` has
  no eight points pairwise satisfying `∑ Aᵢ yᵢ zᵢ = 1`. Seven vectors force two with `Q = 1`;
  their difference is isotropic and orthogonal to the clique; a determinant identity
  (`exists_smul_of_isotropic_pair`, Lemma W) puts all `Q = 1` points on one line; six vectors
  in `L⁵` are dependent, which leaves at most two points with `Q ≠ 1`.
* `card_line_le`: a line `v + L u` meets each coset `{z | z^M = κ}` in at most five points, as
  `(v + c u)^M = ∏_{i<5} (v^{q^i} + c u^{q^i})` has degree five in `c`.
* `no_ten`: ten distinct integers with all pairwise sums in `A_N` have at most two even members
  (even elements of `A_N` are `2 mod 4`), and `u ↦ x t^{(u-1)/2}` sends eight odd ones to eight
  distinct points `z` with `z^M = x^M` and `Tr(μ z z') = 1`.

This follows `claims/g10-three-quarters/PROOF.md`, with two simplifications: one good `μ` is used
throughout (the clique for `λ = μ x²` on the torus becomes a clique for `μ` on a coset of it), and
the witness map handles both odd residue classes mod 4 at once.

The definitions `Erdos866.g` and `Erdos866.h` are not in formal-conjectures at the commit pinned in
`lakefile.toml`; they are copied verbatim from the proposed
`FormalConjectures/ErdosProblems/866.lean`.
-/


namespace ErdosLean.Erdos866G10

open Finset

section Coord

variable {L : Type*} [Field L]

/-- The diagonal symmetric bilinear form `∑ i, a i * x i * y i` on `Lⁿ`. -/
def dB {n : ℕ} (a x y : Fin n → L) : L := ∑ i, a i * x i * y i

lemma dB_comm {n : ℕ} (a x y : Fin n → L) : dB a x y = dB a y x := by
  simp only [dB]; exact Finset.sum_congr rfl fun i _ => by ring

lemma dB_sub_left {n : ℕ} (a x y z : Fin n → L) : dB a (x - y) z = dB a x z - dB a y z := by
  simp only [dB, Pi.sub_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma dB_sub_right {n : ℕ} (a x y z : Fin n → L) : dB a z (x - y) = dB a z x - dB a z y := by
  rw [dB_comm, dB_sub_left, dB_comm a x, dB_comm a y]

lemma dB_zero_right {n : ℕ} (a x : Fin n → L) : dB a x 0 = 0 := by simp [dB]

lemma dB_single_right {n : ℕ} (a x : Fin n → L) (j : Fin n) :
    dB a x (Pi.single j 1) = a j * x j := by
  simp only [dB]
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb; simp [hb]
  · simp

lemma dB_sum_right {n : ℕ} (a x : Fin n → L) (s : Finset (Fin n → L)) (f : (Fin n → L) → L) :
    dB a x (∑ e ∈ s, f e • e) = ∑ e ∈ s, f e * dB a x e := by
  simp only [dB, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun i _ => by ring

lemma dB_fsum_right {n m : ℕ} (a x : Fin n → L) (w : Fin m → Fin n → L) (f : Fin m → L) :
    dB a x (∑ i, f i • w i) = ∑ i, f i * dB a x (w i) := by
  simp only [dB, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun i _ => by ring

lemma ne_zero_of_not_isSquare_prod {n : ℕ} (a : Fin n → L) (ha : ¬ IsSquare (∏ i, a i))
    (i : Fin n) : a i ≠ 0 := by
  intro hi
  apply ha
  exact ⟨0, by rw [Finset.prod_eq_zero (Finset.mem_univ i) hi, mul_zero]⟩

/-- Among vectors of `Lⁿ` that pairwise pair to `1`, if there are at least `n + 2` of them,
at most `n` have `Q x ≠ 1` (`n + 1` vectors are dependent; pair a relation with another vector
and with itself). -/
lemma card_filter_ne_one_le {n : ℕ} [DecidableEq L] (a : Fin n → L) (S : Finset (Fin n → L))
    (hS : n + 2 ≤ S.card)
    (hcl : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → dB a x y = 1) :
    (S.filter (fun x => dB a x x ≠ 1)).card ≤ n := by
  by_contra! h
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq (s := S.filter fun x => dB a x x ≠ 1)
    (n := n + 1) h
  have hTS : T ⊆ S := hTsub.trans (filter_subset _ _)
  obtain ⟨w, hwS, hwT⟩ : ∃ w ∈ S, w ∉ T := by
    by_contra! hc
    have := card_le_card (show S ⊆ T from hc)
    omega
  have hfr : Module.finrank L (Fin n → L) < T.card := by simp [hTcard]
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

/-- A 5 × 5 determinant: `det [[1,0,0,*,*],[0,0,0,β],[0,0,0,β],[*,γ,*],[*,γ,*]] = det β det γ`. -/
lemma det_special (x1 x2 b11 b12 b21 b22 y1 y2 c11 c12 c21 c22 z11 z12 z21 z22 : L) :
    Matrix.det !![1, 0, 0, x1, x2;
                  0, 0, 0, b11, b12;
                  0, 0, 0, b21, b22;
                  y1, c11, c12, z11, z12;
                  y2, c21, c22, z21, z22] =
      (b11 * b22 - b12 * b21) * (c11 * c22 - c12 * c21) := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_succ_row_zero, Matrix.submatrix,
    Fin.succAbove_of_castSucc_lt, Fin.succAbove_of_le_castSucc]
  ring


lemma dB_single_left {n : ℕ} (a x : Fin n → L) (j : Fin n) :
    dB a (Pi.single j 1) x = a j * x j := by
  rw [dB_comm, dB_single_right]

/-- The determinant of a matrix of the shape of `det_special`, read off from its entries. -/
lemma det_of_entries (G : Matrix (Fin 5) (Fin 5) L) (h00 : G 0 0 = 1) (h01 : G 0 1 = 0)
    (h02 : G 0 2 = 0) (h10 : G 1 0 = 0) (h11 : G 1 1 = 0) (h12 : G 1 2 = 0) (h20 : G 2 0 = 0)
    (h21 : G 2 1 = 0) (h22 : G 2 2 = 0) :
    G.det = (G 1 3 * G 2 4 - G 1 4 * G 2 3) * (G 3 1 * G 4 2 - G 3 2 * G 4 1) := by
  have hG : G = !![G 0 0, G 0 1, G 0 2, G 0 3, G 0 4;
                   G 1 0, G 1 1, G 1 2, G 1 3, G 1 4;
                   G 2 0, G 2 1, G 2 2, G 2 3, G 2 4;
                   G 3 0, G 3 1, G 3 2, G 3 3, G 3 4;
                   G 4 0, G 4 1, G 4 2, G 4 3, G 4 4] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [hG, h00, h01, h02, h10, h11, h12, h20, h21, h22, det_special]
  simp

/-- **Lemma W in coordinates.** Let `∏ aᵢ` be a non-square, `Q v₀ = 1`, and let `u, d` span a
totally isotropic subspace orthogonal to `v₀`, with `u ≠ 0`. Then `d ∈ L u`. (Otherwise the
Gram matrix of `v₀, u, d, e_j, e_k` has determinant
`det(P)² ∏ aᵢ = (a_j a_k (u_j d_k - u_k d_j))²`.)
-/
lemma exists_smul_of_isotropic_pair (a : Fin 5 → L) (ha : ¬ IsSquare (∏ i, a i))
    (v0 u d : Fin 5 → L) (hv0 : dB a v0 v0 = 1) (hv0u : dB a v0 u = 0) (hv0d : dB a v0 d = 0)
    (hu : dB a u u = 0) (hd : dB a d d = 0) (hud : dB a u d = 0) (hu0 : u ≠ 0) :
    ∃ c : L, d = c • u := by
  classical
  obtain ⟨j, hj⟩ : ∃ j, u j ≠ 0 := by
    by_contra! h; exact hu0 (funext h)
  by_contra hne
  obtain ⟨k, hk⟩ : ∃ k, u j * d k - u k * d j ≠ 0 := by
    by_contra! h
    apply hne
    refine ⟨d j / u j, funext fun k => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination (h k)
  have hai := ne_zero_of_not_isSquare_prod a ha
  let w : Fin 5 → Fin 5 → L := ![v0, u, d, Pi.single j 1, Pi.single k 1]
  let P : Matrix (Fin 5) (Fin 5) L := Matrix.of fun i l => w l i
  let G : Matrix (Fin 5) (Fin 5) L := Matrix.of fun l m => dB a (w l) (w m)
  have hG : P.transpose * Matrix.diagonal a * P = G := by
    ext l m
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply, P, G, Matrix.of_apply, dB]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hdetG := det_of_entries G hv0 hv0u hv0d (by simp [G, w, dB_comm a u v0, hv0u]) hu hud
    (by simp [G, w, dB_comm a d v0, hv0d]) (by simp [G, w, dB_comm a d u, hud]) hd
  have e13 : G 1 3 = a j * u j := dB_single_right a u j
  have e14 : G 1 4 = a k * u k := dB_single_right a u k
  have e23 : G 2 3 = a j * d j := dB_single_right a d j
  have e24 : G 2 4 = a k * d k := dB_single_right a d k
  have e31 : G 3 1 = a j * u j := dB_single_left a u j
  have e32 : G 3 2 = a j * d j := dB_single_left a d j
  have e41 : G 4 1 = a k * u k := dB_single_left a u k
  have e42 : G 4 2 = a k * d k := dB_single_left a d k
  rw [e13, e14, e23, e24, e31, e32, e41, e42, ← hG, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose, Matrix.det_diagonal] at hdetG
  set r := a j * a k * (u j * d k - u k * d j) with hr
  have hr0 : r ≠ 0 := mul_ne_zero (mul_ne_zero (hai j) (hai k)) hk
  have key : P.det * (∏ i, a i) * P.det = r * r := by rw [hdetG, hr]; ring
  have hP : P.det ≠ 0 := by
    intro h0
    rw [h0, zero_mul, zero_mul] at key
    exact hr0 (mul_self_eq_zero.mp key.symm)
  apply ha
  refine ⟨r / P.det, ?_⟩
  field_simp
  linear_combination key

/-- **At most two clique vectors have `Q ≠ 1`** once there is a nonzero isotropic `u`
orthogonal to the whole clique and a clique vector `v₀` with `Q v₀ = 1`. -/
lemma card_filter_ne_one_le_two [DecidableEq L] (a : Fin 5 → L) (hai : ∀ i, a i ≠ 0)
    (S : Finset (Fin 5 → L)) (hcl : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → dB a x y = 1)
    (v0 : Fin 5 → L) (hv0S : v0 ∈ S) (hv0 : dB a v0 v0 = 1)
    (u : Fin 5 → L) (hu0 : u ≠ 0) (huS : ∀ x ∈ S, dB a u x = 0) (hu : dB a u u = 0) :
    (S.filter (fun x => dB a x x ≠ 1)).card ≤ 2 := by
  by_contra! h
  obtain ⟨e1, he1, e2, he2, e3, he3, h12, h13, h23⟩ := Finset.two_lt_card.mp h
  rw [mem_filter] at he1 he2 he3
  obtain ⟨j, hj⟩ : ∃ j, u j ≠ 0 := by
    by_contra! h; exact hu0 (funext h)
  have n1 : v0 ≠ e1 := fun h => he1.2 (h ▸ hv0)
  have n2 : v0 ≠ e2 := fun h => he2.2 (h ▸ hv0)
  have n3 : v0 ≠ e3 := fun h => he3.2 (h ▸ hv0)
  let w : Fin 6 → Fin 5 → L := ![v0, e1, e2, e3, u, Pi.single j 1]
  have hli : ¬ LinearIndependent L w := by
    intro hli
    have := hli.fintype_card_le_finrank
    simp at this
  obtain ⟨f, hsum, i, hi⟩ := Fintype.not_linearIndependent_iff.mp hli
  have pair : ∀ x, ∑ i, f i * dB a x (w i) = 0 := fun x => by
    rw [← dB_fsum_right, hsum, dB_zero_right]
  have pu := pair u
  have p0 := pair v0
  have p1 := pair e1
  have p2 := pair e2
  have p3 := pair e3
  have w0 : w 0 = v0 := rfl
  have w1 : w 1 = e1 := rfl
  have w2 : w 2 = e2 := rfl
  have w3 : w 3 = e3 := rfl
  have w4 : w 4 = u := rfl
  have w5 : w 5 = Pi.single j 1 := rfl
  simp only [Fin.sum_univ_six, w0, w1, w2, w3, w4, w5] at pu p0 p1 p2 p3
  rw [huS v0 hv0S, huS e1 he1.1, huS e2 he2.1, huS e3 he3.1, hu, dB_single_right] at pu
  have f5 : f 5 = 0 := by
    have : f 5 * (a j * u j) = 0 := by linear_combination pu
    exact (mul_eq_zero.mp this).resolve_right (mul_ne_zero (hai j) hj)
  have c0u : dB a v0 u = 0 := by rw [dB_comm]; exact huS v0 hv0S
  have c1u : dB a e1 u = 0 := by rw [dB_comm]; exact huS e1 he1.1
  have c2u : dB a e2 u = 0 := by rw [dB_comm]; exact huS e2 he2.1
  have c3u : dB a e3 u = 0 := by rw [dB_comm]; exact huS e3 he3.1
  rw [hv0, hcl v0 hv0S e1 he1.1 n1, hcl v0 hv0S e2 he2.1 n2, hcl v0 hv0S e3 he3.1 n3, c0u, f5]
    at p0
  rw [hcl e1 he1.1 v0 hv0S n1.symm, hcl e1 he1.1 e2 he2.1 h12, hcl e1 he1.1 e3 he3.1 h13, c1u,
    f5] at p1
  rw [hcl e2 he2.1 v0 hv0S n2.symm, hcl e2 he2.1 e1 he1.1 h12.symm, hcl e2 he2.1 e3 he3.1 h23,
    c2u, f5] at p2
  rw [hcl e3 he3.1 v0 hv0S n3.symm, hcl e3 he3.1 e1 he1.1 h13.symm,
    hcl e3 he3.1 e2 he2.1 h23.symm, c3u, f5] at p3
  have f1 : f 1 = 0 := by
    have : f 1 * (dB a e1 e1 - 1) = 0 := by linear_combination p1 - p0
    exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr he1.2)
  have f2 : f 2 = 0 := by
    have : f 2 * (dB a e2 e2 - 1) = 0 := by linear_combination p2 - p0
    exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr he2.2)
  have f3 : f 3 = 0 := by
    have : f 3 * (dB a e3 e3 - 1) = 0 := by linear_combination p3 - p0
    exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr he3.2)
  have f0 : f 0 = 0 := by linear_combination p0 - f1 - f2 - f3
  have f4 : f 4 = 0 := by
    simp only [Fin.sum_univ_six, w0, w1, w2, w3, w4, w5, f0, f1, f2, f3, f5, zero_smul,
      zero_add, add_zero] at hsum
    exact (smul_eq_zero.mp hsum).resolve_right hu0
  fin_cases i
  · exact hi f0
  · exact hi f1
  · exact hi f2
  · exact hi f3
  · exact hi f4
  · exact hi f5

/-- **No 8-clique** (PROOF Proposition 5.2, in coordinates): if `∏ aᵢ` is a non-square, there
are no eight distinct `x ∈ L⁵` with `∑ aᵢ xᵢ yᵢ = 1` pairwise, provided every affine line meets
the set in at most five points. -/
theorem no_eight_clique [DecidableEq L] (a : Fin 5 → L) (ha : ¬ IsSquare (∏ i, a i))
    (S : Finset (Fin 5 → L)) (hS : 8 ≤ S.card)
    (hcl : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → dB a x y = 1)
    (hline : ∀ v u : Fin 5 → L, u ≠ 0 → ∀ T ⊆ S, (∀ x ∈ T, ∃ c : L, x = v + c • u) →
      T.card ≤ 5) :
    False := by
  have hai := ne_zero_of_not_isSquare_prod a ha
  have hA := card_filter_ne_one_le a S (by omega) hcl
  have hsplit := Finset.card_filter_add_card_filter_not (s := S) (fun x => dB a x x = 1)
  set Z := S.filter (fun x => dB a x x = 1) with hZ
  have hZ2 : 1 < Z.card := by
    simp only [ne_eq] at hA
    omega
  obtain ⟨v0, hv0, v1, hv1, hne⟩ := Finset.one_lt_card.mp hZ2
  have hrad : ∀ z ∈ Z, ∀ z' ∈ Z, ∀ x ∈ S, dB a (z - z') x = 0 := by
    intro z hz z' hz' x hx
    rw [mem_filter] at hz hz'
    rw [dB_sub_left]
    by_cases hzz : z = z'
    · rw [hzz, sub_self]
    by_cases hxz : x = z
    · rw [hxz, hz.2, hcl z' hz'.1 z hz.1 (Ne.symm hzz), sub_self]
    by_cases hxz' : x = z'
    · rw [hxz', hz'.2, hcl z hz.1 z' hz'.1 hzz, sub_self]
    · rw [hcl z hz.1 x hx (Ne.symm hxz), hcl z' hz'.1 x hx (Ne.symm hxz'), sub_self]
  have hv0' := mem_filter.mp hv0
  have hv1' := mem_filter.mp hv1
  set u := v1 - v0 with hudef
  have hu0 : u ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have huS : ∀ x ∈ S, dB a u x = 0 := hrad v1 hv1 v0 hv0
  have hu : dB a u u = 0 := by
    rw [hudef, dB_sub_right, huS v1 hv1'.1, huS v0 hv0'.1, sub_self]
  have hlineZ : ∀ z ∈ Z, ∃ c : L, z = v0 + c • u := by
    intro z hz
    have hz' := mem_filter.mp hz
    have hdS : ∀ x ∈ S, dB a (z - v0) x = 0 := hrad z hz v0 hv0
    obtain ⟨c, hc⟩ := exists_smul_of_isotropic_pair a ha v0 u (z - v0) hv0'.2
      (by rw [dB_comm]; exact huS v0 hv0'.1)
      (by rw [dB_comm]; exact hdS v0 hv0'.1) hu
      (by rw [dB_sub_right, hdS z hz'.1, hdS v0 hv0'.1, sub_self])
      (by rw [dB_sub_right, huS z hz'.1, huS v0 hv0'.1, sub_self]) hu0
    exact ⟨c, by rw [← hc]; abel⟩
  have hZ5 := hline v0 u hu0 Z (filter_subset _ _) hlineZ
  have hD := card_filter_ne_one_le_two a hai S hcl v0 hv0'.1 hv0'.2 u hu0 huS hu
  simp only [ne_eq] at hD
  omega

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
  have hterm : ∀ y : L, quadraticChar L (y ^ 2 - d) =
      (∑ z : L, if z ^ 2 = y ^ 2 - d then (1 : ℤ) else 0) - 1 := by
    intro y
    rw [sum_ite_eq_card, card_sq_eq hL]
    ring
  simp only [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one]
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

/-- **Binary count** (PROOF Lemma Q2): `#{(x, y) | b x² + c y² = t} = q - δ + δ q [t = 0]` with
`δ = χ(-(b c))`. -/
lemma sum_binary (hL : ringChar L ≠ 2) (b c t : L) (hb : b ≠ 0) (hc : c ≠ 0) :
    ∑ x : L, ∑ y : L, (if b * x ^ 2 + c * y ^ 2 = t then (1 : ℤ) else 0) =
      ((Fintype.card L : ℤ) - quadraticChar L (-(b * c))) +
        quadraticChar L (-(b * c)) * (Fintype.card L : ℤ) * (if t = 0 then 1 else 0) := by
  have h1 : ∀ x : L, ∑ y : L, (if b * x ^ 2 + c * y ^ 2 = t then (1 : ℤ) else 0) =
      quadraticChar L c * quadraticChar L (t - b * x ^ 2) + 1 := by
    intro x
    rw [← sum_ind_mul_sq hL c _ hc]
    have : ∀ y : L, (b * x ^ 2 + c * y ^ 2 = t) ↔ (c * y ^ 2 = t - b * x ^ 2) := by
      intro y; constructor <;> intro h <;> linear_combination h
    simp only [this]
  simp only [h1, Finset.sum_add_distrib, ← Finset.mul_sum, sum_quadraticChar_sub_mul_sq hL b t hb,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have : quadraticChar L (-(b * c)) = quadraticChar L c * quadraticChar L (-b) := by
    rw [show -(b * c) = c * (-b) by ring, map_mul]
  rw [this]
  ring

/-- **Quinary count** (PROOF Lemma Q5, diagonal form): the number of solutions of
`∑ aᵢ xᵢ² = 1` in `L⁵` is `q⁴ + χ(∏ aᵢ) q²`. -/
lemma sum_five (hL : ringChar L ≠ 2) (a : Fin 5 → L) (hai : ∀ i, a i ≠ 0) :
    ∑ x0 : L, ∑ x1 : L, ∑ x2 : L, ∑ x3 : L, ∑ x4 : L,
      (if a 0 * x0 ^ 2 + a 1 * x1 ^ 2 + a 2 * x2 ^ 2 + a 3 * x3 ^ 2 + a 4 * x4 ^ 2 = 1
        then (1 : ℤ) else 0) =
      (Fintype.card L : ℤ) ^ 4 + quadraticChar L (∏ i, a i) * (Fintype.card L : ℤ) ^ 2 := by
  have h34 : ∀ x0 x1 x2 : L, ∑ x3 : L, ∑ x4 : L,
      (if a 0 * x0 ^ 2 + a 1 * x1 ^ 2 + a 2 * x2 ^ 2 + a 3 * x3 ^ 2 + a 4 * x4 ^ 2 = 1
        then (1 : ℤ) else 0) =
      ((Fintype.card L : ℤ) - quadraticChar L (-(a 3 * a 4))) +
        quadraticChar L (-(a 3 * a 4)) * (Fintype.card L : ℤ) *
          (if a 0 * x0 ^ 2 + a 1 * x1 ^ 2 + a 2 * x2 ^ 2 = 1 then 1 else 0) := by
    intro x0 x1 x2
    have e1 : ∀ x3 x4 : L,
        (a 0 * x0 ^ 2 + a 1 * x1 ^ 2 + a 2 * x2 ^ 2 + a 3 * x3 ^ 2 + a 4 * x4 ^ 2 = 1) ↔
        (a 3 * x3 ^ 2 + a 4 * x4 ^ 2 = 1 - a 0 * x0 ^ 2 - a 1 * x1 ^ 2 - a 2 * x2 ^ 2) := by
      intro x3 x4; constructor <;> intro h <;> linear_combination h
    simp only [e1]
    rw [sum_binary hL _ _ _ (hai 3) (hai 4)]
    have e2 : (1 - a 0 * x0 ^ 2 - a 1 * x1 ^ 2 - a 2 * x2 ^ 2 = 0) ↔
        (a 0 * x0 ^ 2 + a 1 * x1 ^ 2 + a 2 * x2 ^ 2 = 1) := by
      constructor <;> intro h <;> linear_combination -h
    simp only [e2]
  have h12 : ∀ x0 : L, ∑ x1 : L, ∑ x2 : L,
      (if a 0 * x0 ^ 2 + a 1 * x1 ^ 2 + a 2 * x2 ^ 2 = 1 then (1 : ℤ) else 0) =
      ((Fintype.card L : ℤ) - quadraticChar L (-(a 1 * a 2))) +
        quadraticChar L (-(a 1 * a 2)) * (Fintype.card L : ℤ) *
          (if a 0 * x0 ^ 2 = 1 then 1 else 0) := by
    intro x0
    have e1 : ∀ x1 x2 : L, (a 0 * x0 ^ 2 + a 1 * x1 ^ 2 + a 2 * x2 ^ 2 = 1) ↔
        (a 1 * x1 ^ 2 + a 2 * x2 ^ 2 = 1 - a 0 * x0 ^ 2) := by
      intro x1 x2; constructor <;> intro h <;> linear_combination h
    simp only [e1]
    rw [sum_binary hL _ _ _ (hai 1) (hai 2)]
    have e2 : (1 - a 0 * x0 ^ 2 = 0) ↔ (a 0 * x0 ^ 2 = 1) := by
      constructor <;> intro h <;> linear_combination -h
    simp only [e2]
  have h0 := sum_ind_mul_sq hL (a 0) 1 (hai 0)
  simp only [map_one, mul_one] at h0
  simp only [h34, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum, h12, h0]
  have hprod : ∏ i, a i = (-(a 3 * a 4)) * (-(a 1 * a 2)) * a 0 := by
    rw [Fin.prod_univ_five]; ring
  rw [hprod, map_mul, map_mul]
  ring

/-- Coordinates `(Fin 5 → L) ≃ L × L × L × L × L`. -/
def e5 : (Fin 5 → L) ≃ L × L × L × L × L where
  toFun x := (x 0, x 1, x 2, x 3, x 4)
  invFun p := ![p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2]
  left_inv x := by funext i; fin_cases i <;> rfl
  right_inv p := rfl

omit [Field L] [Fintype L] [DecidableEq L] in
lemma e5_symm_apply (p : L × L × L × L × L) :
    (e5 (L := L)).symm p = ![p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2] := rfl

/-- `#{x ∈ L⁵ | ∑ aᵢ xᵢ² = 1} = q⁴ - q²` when `∏ aᵢ` is a non-square. -/
theorem card_dB_eq_one (hL : ringChar L ≠ 2) (a : Fin 5 → L) (ha : ¬ IsSquare (∏ i, a i)) :
    ((univ.filter fun x : Fin 5 → L => dB a x x = 1).card : ℤ) =
      (Fintype.card L : ℤ) ^ 4 - (Fintype.card L : ℤ) ^ 2 := by
  have hai := ne_zero_of_not_isSquare_prod a ha
  rw [← sum_ite_eq_card, ← Equiv.sum_comp (e5 (L := L)).symm]
  simp only [Fintype.sum_prod_type]
  have hQ : ∀ x0 x1 x2 x3 x4 : L,
      dB a ((e5 (L := L)).symm (x0, x1, x2, x3, x4)) ((e5 (L := L)).symm (x0, x1, x2, x3, x4)) =
      a 0 * x0 ^ 2 + a 1 * x1 ^ 2 + a 2 * x2 ^ 2 + a 3 * x3 ^ 2 + a 4 * x4 ^ 2 := by
    intro x0 x1 x2 x3 x4
    rw [e5_symm_apply]
    simp [dB, Fin.sum_univ_five]
    ring
  simp only [hQ]
  rw [sum_five hL a hai, quadraticChar_neg_one_iff_not_isSquare.mpr ha]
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
lemma trace_expand_left [Module.Finite L K] {n : ℕ} (μ : K) (e : Module.Basis (Fin n) L K)
    (x z : K) :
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
lemma trace_eq_dB [Module.Finite L K] {n : ℕ} (μ : K) (e : Module.Basis (Fin n) L K)
    (A : Fin n → L)
    (hA : ∀ i j, Algebra.trace L K (μ * e i * e j) = if i = j then A i else 0) (x y : K) :
    Algebra.trace L K (μ * x * y) = dB A (e.equivFun x) (e.equivFun y) := by
  rw [trace_expand_left μ e x y]
  simp only [dB]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show μ * e i * y = μ * y * e i by ring, trace_expand_left μ e y (e i)]
  simp only [hA, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

omit [DecidableEq K] in
/-- A good `μ` (PROOF Section 4): the trace pairing `Tr(μ x y)` is diagonal in some basis, with
`∏ Aᵢ` (the discriminant) a non-square. -/
theorem exists_good (hL : ringChar L ≠ 2) (h5 : Module.finrank L K = 5) :
    ∃ (μ : K) (e : Module.Basis (Fin 5) L K) (A : Fin 5 → L),
      (∀ x y, Algebra.trace L K (μ * x * y) = dB A (e.equivFun x) (e.equivFun y)) ∧
      ¬ IsSquare (∏ i, A i) := by
  have : Invertible (2 : L) := invertibleOfNonzero (Ring.two_ne_zero hL)
  have : FiniteDimensional L K := Module.finite_of_finrank_pos (by omega)
  obtain ⟨v, hv⟩ := LinearMap.BilinForm.exists_orthogonal_basis
    (LinearMap.BilinForm.isSymm_iff.mp (Algebra.traceForm_isSymm L (S := K)))
  let e : Module.Basis (Fin 5) L K := v.reindex (finCongr h5)
  have hnd := traceForm_nondegenerate L K
  let A : Fin 5 → L := fun i => Algebra.trace L K (e i * e i)
  have hA0 : ∀ i, A i ≠ 0 := by
    intro i
    have := LinearMap.BilinForm.iIsOrtho.not_isOrtho_basis_self_of_nondegenerate hv hnd
      ((finCongr h5).symm i)
    simpa [A, e, Module.Basis.reindex_apply, Algebra.traceForm_apply] using this
  have horth : ∀ i j, Algebra.trace L K (e i * e j) = if i = j then A i else 0 := by
    intro i j
    by_cases hij : i = j
    · subst hij; simp [A]
    · rw [if_neg hij]
      have := hv (show (finCongr h5).symm i ≠ (finCongr h5).symm j from
        fun h => hij ((finCongr h5).symm.injective h))
      simpa [e, Module.Basis.reindex_apply, Algebra.traceForm_apply] using this
  by_cases hsq : IsSquare (∏ i, A i)
  · obtain ⟨c, hc⟩ := FiniteField.exists_nonsquare hL
    refine ⟨algebraMap L K c, e, fun i => c * A i, ?_, ?_⟩
    · intro x y
      apply trace_eq_dB
      intro i j
      rw [mul_assoc, trace_algebraMap_mul, horth]
      split_ifs <;> simp
    · rintro ⟨s, hs⟩
      obtain ⟨r, hr⟩ := hsq
      have hP0 : ∏ i, A i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hA0 i
      have hr0 : r ≠ 0 := by
        rintro rfl
        exact hP0 (by rw [hr, mul_zero])
      have hc0 : c ≠ 0 := by rintro rfl; exact hc ⟨0, by simp⟩
      have hprod : ∏ i, c * A i = c ^ 5 * ∏ i, A i := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [hprod, hr] at hs
      apply hc
      refine ⟨s / (c ^ 2 * r), ?_⟩
      rw [div_mul_div_comm, eq_div_iff (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hc0) hr0)
        (mul_ne_zero (pow_ne_zero 2 hc0) hr0))]
      linear_combination hs
  · exact ⟨1, e, A, fun x y => trace_eq_dB 1 e A (fun i j => by rw [one_mul]; exact horth i j) x y,
      hsq⟩

omit [DecidableEq K] in
variable (L) in
/-- `#{x ∈ K | Tr(μ x²) = 1} = q⁴ - q²` for a good `μ`. -/
theorem card_trace_eq_one (hL : ringChar L ≠ 2) {μ : K} {e : Module.Basis (Fin 5) L K}
    {A : Fin 5 → L}
    (hT : ∀ x y, Algebra.trace L K (μ * x * y) = dB A (e.equivFun x) (e.equivFun y))
    (hA : ¬ IsSquare (∏ i, A i)) :
    ((univ.filter fun x : K => Algebra.trace L K (μ * x * x) = 1).card : ℤ) =
      (Fintype.card L : ℤ) ^ 4 - (Fintype.card L : ℤ) ^ 2 := by
  rw [← card_dB_eq_one hL A hA]
  congr 1
  exact_mod_cast Finset.card_equiv e.equivFun.toEquiv (fun x => by simp [hT])

end FieldPart

section Lines

variable {L K : Type*} [Field L] [Fintype L] [DecidableEq L] [Field K] [Fintype K]
  [DecidableEq K] [Algebra L K]

/-- `M(q) = 1 + q + q² + q³ + q⁴`. -/
def Mq (q : ℕ) : ℕ := ∑ i ∈ range 5, q ^ i

lemma Mq_eq (q : ℕ) : Mq q = q ^ 4 + q ^ 3 + q ^ 2 + q + 1 := by
  simp [Mq, Finset.sum_range_succ]; ring

omit [DecidableEq L] [Fintype K] [DecidableEq K] in
lemma frob_pow_apply (i : ℕ) (x : K) :
    ((FiniteField.frobeniusAlgHom L K) ^ i) x = x ^ (Fintype.card L ^ i) := by
  rw [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate]

omit [DecidableEq L] [Fintype K] [DecidableEq K] in
/-- `∏_{i<5} z^{q^i} = z^M`. -/
lemma prod_frob (z : K) :
    ∏ i ∈ range 5, ((FiniteField.frobeniusAlgHom L K) ^ i) z = z ^ Mq (Fintype.card L) := by
  simp only [frob_pow_apply, Finset.prod_pow_eq_pow_sum, Mq]

omit [DecidableEq L] [Fintype K] in
open Polynomial in
/-- **Lines meet the cosets of the norm-one torus in at most five points** (PROOF Lemma 5.1):
`c ↦ (v + c u)^M` is a polynomial of degree five in `c ∈ L`. -/
lemma card_line_le (v u κ : K) (hu : u ≠ 0) :
    (univ.filter fun c : L => (v + algebraMap L K c * u) ^ Mq (Fintype.card L) = κ).card ≤ 5 := by
  set φ := FiniteField.frobeniusAlgHom L K with hφ
  have hφu : ∀ i, (φ ^ i) u ≠ 0 := by
    intro i; rw [frob_pow_apply]; exact pow_ne_zero _ hu
  let P : K[X] := ∏ i ∈ range 5, (C ((φ ^ i) u) * X + C ((φ ^ i) v))
  have hfac : ∀ i ∈ range 5, (C ((φ ^ i) u) * X + C ((φ ^ i) v)) ≠ 0 := by
    intro i _ h
    have := congrArg natDegree h
    rw [natDegree_add_C, natDegree_C_mul_X _ (hφu i), natDegree_zero] at this
    exact one_ne_zero this
  have hdeg : P.natDegree = 5 := by
    have h1 : ∀ i ∈ range 5, (C ((φ ^ i) u) * X + C ((φ ^ i) v)).natDegree = 1 :=
      fun i _ => by rw [natDegree_add_C, natDegree_C_mul_X _ (hφu i)]
    rw [natDegree_prod _ _ hfac, Finset.sum_congr rfl h1]
    simp
  have hne : P - C κ ≠ 0 := by
    intro h
    have := congrArg natDegree h
    rw [natDegree_sub_C, hdeg, natDegree_zero] at this
    omega
  have heval : ∀ c : L, (P - C κ).eval (algebraMap L K c) =
      (v + algebraMap L K c * u) ^ Mq (Fintype.card L) - κ := by
    intro c
    rw [eval_sub, eval_C, eval_prod, ← prod_frob (L := L)]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [eval_add, eval_mul, eval_C, eval_X, map_add, map_mul, AlgHom.commutes]
    ring
  calc (univ.filter fun c : L => (v + algebraMap L K c * u) ^ Mq (Fintype.card L) = κ).card
      = ((univ.filter fun c : L => (v + algebraMap L K c * u) ^ Mq (Fintype.card L) = κ).image
          (algebraMap L K)).card :=
        (card_image_of_injective _ (algebraMap L K).injective).symm
    _ ≤ (P - C κ).natDegree := by
        apply card_le_degree_of_subset_roots
        intro z hz
        obtain ⟨c, hc, rfl⟩ := mem_image.mp (Finset.mem_val.mp hz)
        rw [mem_roots hne, IsRoot.def, heval, (mem_filter.mp hc).2, sub_self]
    _ = 5 := by rw [natDegree_sub_C, hdeg]

omit [Fintype K] [DecidableEq L] in
lemma card_le_five_of_line (v u κ : K) (hu : u ≠ 0) (T : Finset K)
    (hTκ : ∀ z ∈ T, z ^ Mq (Fintype.card L) = κ)
    (hTline : ∀ z ∈ T, ∃ c : L, z = v + algebraMap L K c * u) : T.card ≤ 5 := by
  classical
  refine le_trans (card_le_card (s := T) (t := (univ.filter fun c : L =>
      (v + algebraMap L K c * u) ^ Mq (Fintype.card L) = κ).image
        fun c => v + algebraMap L K c * u) ?_) (card_image_le.trans (card_line_le v u κ hu))
  intro z hz
  obtain ⟨c, rfl⟩ := hTline z hz
  exact mem_image.mpr ⟨c, mem_filter.mpr ⟨mem_univ _, hTκ _ hz⟩, rfl⟩

omit [Fintype K] [DecidableEq L] in
variable (L) in
/-- **No 8-clique in a coset** (PROOF Proposition 5.2): for a good `μ` there are no eight
distinct `z ∈ K` with `z^M = κ` and `Tr(μ z z') = 1` pairwise. -/
theorem no_eight_clique_K {μ : K} {e : Module.Basis (Fin 5) L K} {A : Fin 5 → L}
    (hT : ∀ x y, Algebra.trace L K (μ * x * y) = dB A (e.equivFun x) (e.equivFun y))
    (hA : ¬ IsSquare (∏ i, A i)) (κ : K) (S : Finset K) (hS : 8 ≤ S.card)
    (hSκ : ∀ z ∈ S, z ^ Mq (Fintype.card L) = κ)
    (hcl : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Algebra.trace L K (μ * x * y) = 1) : False := by
  classical
  refine no_eight_clique A hA (S.map e.equivFun.toEquiv.toEmbedding) (by simpa using hS) ?_ ?_
  · intro x hx y hy hxy
    obtain ⟨x', hx', rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨y', hy', rfl⟩ := Finset.mem_map.mp hy
    have hne : x' ≠ y' := fun h => hxy (by rw [h])
    have := hcl x' hx' y' hy' hne
    rw [hT] at this
    simpa using this
  · intro v u hu T hTS hTline
    have hu' : e.equivFun.symm u ≠ 0 := (e.equivFun.symm.map_ne_zero_iff).mpr hu
    rw [← Finset.card_map e.equivFun.symm.toEquiv.toEmbedding]
    apply card_le_five_of_line (L := L) (e.equivFun.symm v) (e.equivFun.symm u) κ hu'
    · intro z hz
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hz
      obtain ⟨z', hz', hzx⟩ := Finset.mem_map.mp (hTS hx)
      have : e.equivFun.symm x = z' := by rw [← hzx]; simp
      simp only [Equiv.coe_toEmbedding, LinearEquiv.coe_toEquiv]
      rw [this]
      exact hSκ z' hz'
    · intro z hz
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hz
      obtain ⟨c, rfl⟩ := hTline x hx
      refine ⟨c, ?_⟩
      show e.equivFun.symm (v + c • u) = _
      rw [map_add, map_smul, Algebra.smul_def]

end Lines

section Construction

variable {L K : Type*} [Field L] [Fintype L] [DecidableEq L] [Field K] [Fintype K]
  [DecidableEq K] [Algebra L K]

variable (L) in
/-- The exponent set `F_x = {a < M | Tr(μ x² t^{2a}) = 1}` (PROOF Section 0.4 with
`λ = μ x²`, `h = t²`). -/
noncomputable def Fset (μ : K) (x t : Kˣ) (M : ℕ) : Finset ℕ :=
  (range M).filter fun a => Algebra.trace L K (μ * x * x * (t : K) ^ a * (t : K) ^ a) = 1

omit [Fintype L] in
lemma sum_units_eq_card (μ : K) :
    ∑ x : Kˣ, (if Algebra.trace L K (μ * x * x) = 1 then 1 else 0) =
      (univ.filter fun z : K => Algebra.trace L K (μ * z * z) = 1).card := by
  rw [← card_filter]
  refine Finset.card_bij (fun (x : Kˣ) _ => (x : K)) ?_ ?_ ?_
  · intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    exact hx
  · intro x _ y _ h
    exact Units.ext h
  · intro z hz
    simp only [mem_filter, mem_univ, true_and] at hz
    have hz0 : z ≠ 0 := by
      rintro rfl
      simp at hz
    exact ⟨Units.mk0 z hz0, by simpa using hz, rfl⟩

omit [Fintype L] in
/-- `∑_{x ∈ K^*} |F_x| = M · #{z ∈ K | Tr(μ z²) = 1}` (PROOF Lemma 6.1, exchange of sums). -/
lemma sum_card_Fset (μ : K) (t : Kˣ) (M : ℕ) :
    ∑ x : Kˣ, (Fset L μ x t M).card =
      M * (univ.filter fun z : K => Algebra.trace L K (μ * z * z) = 1).card := by
  simp only [Fset, card_filter]
  rw [Finset.sum_comm]
  have h1 : ∀ a : ℕ, ∑ x : Kˣ,
      (if Algebra.trace L K (μ * x * x * (t : K) ^ a * (t : K) ^ a) = 1 then 1 else 0) =
      ∑ x : Kˣ, (if Algebra.trace L K (μ * x * x) = 1 then 1 else 0) := by
    intro a
    rw [← Equiv.sum_comp (Equiv.mulRight (t ^ a))
      (fun x : Kˣ => if Algebra.trace L K (μ * x * x) = 1 then 1 else 0)]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Equiv.coe_mulRight, Units.val_mul, Units.val_pow_eq_pow_val]
    have e : μ * (↑x * ↑t ^ a) * (↑x * ↑t ^ a) = μ * ↑x * ↑x * ↑t ^ a * ↑t ^ a := by ring
    simp only [e]
  simp only [h1, Finset.sum_const, card_range, smul_eq_mul]
  rw [sum_units_eq_card, card_filter]

omit [Fintype L] in
/-- **Averaging** (PROOF Lemma 6.1): some `x` has `|F_x| ≥ q³ + q²`. -/
theorem exists_large_Fset (q : ℕ) (hq : 1 ≤ q) (μ : K) (t : Kˣ) (M : ℕ)
    (hKu : Fintype.card Kˣ = (q - 1) * M)
    (hcount : (univ.filter fun z : K => Algebra.trace L K (μ * z * z) = 1).card = q ^ 4 - q ^ 2) :
    ∃ x : Kˣ, q ^ 3 + q ^ 2 ≤ (Fset L μ x t M).card := by
  obtain ⟨x, -, hx⟩ := Finset.exists_le_of_sum_le (s := univ) univ_nonempty
    (f := fun _ => q ^ 3 + q ^ 2) (g := fun x => (Fset L μ x t M).card) (by
      rw [sum_card_Fset, hcount, sum_const, card_univ, hKu, smul_eq_mul]
      obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
      have h1 : (r + 1) ^ 4 - (r + 1) ^ 2 = r * ((r + 1) ^ 3 + (r + 1) ^ 2) :=
        Nat.sub_eq_of_eq_add (by ring)
      rw [h1, Nat.add_sub_cancel]
      apply le_of_eq
      ring)
  exact ⟨x, hx⟩

/-- The set `A_N = {odd numbers in [1, 2N]} ∪ {4f + 2 : f ∈ F}`. -/
def Aset (N : ℕ) (F : Finset ℕ) : Finset ℕ :=
  (Icc 1 (2 * N)).filter Odd ∪ F.image (fun f => 4 * f + 2)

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

omit [Fintype L] [DecidableEq L] [Fintype K] in
variable (L) in
/-- **No 10 witnesses** (PROOF Section 2, Corollary 5.3, with the unified map of Remark 2.7):
ten distinct integers with all pairwise sums in `A_N` have at most two even members, and
`u ↦ x t^{(u-1)/2}` sends eight odd ones to eight distinct points `z` of the coset
`z^M = x^M` with `Tr(μ z z') = 1`. -/
theorem no_ten (μ : K) (x t : Kˣ) (M : ℕ) (hM : orderOf t = M) (hModd : Odd M)
    (F : Finset ℕ)
    (hF : ∀ f ∈ F, f < M ∧ Algebra.trace L K (μ * x * x * (t : K) ^ f * (t : K) ^ f) = 1)
    (hcl8 : ∀ S : Finset K, 8 ≤ S.card → (∀ z ∈ S, z ^ M = (x : K) ^ M) →
      (∀ y ∈ S, ∀ z ∈ S, y ≠ z → Algebra.trace L K (μ * y * z) = 1) → False) (N : ℕ) :
    ¬ ∃ b : Fin 10 → ℤ, Function.Injective b ∧
      ∀ i j, i ≠ j → ∃ a ∈ Aset N F, (a : ℤ) = b i + b j := by
  rintro ⟨b, hb, hsum⟩
  set B : Finset ℤ := univ.image b with hBdef
  have hB : B.card = 10 := by rw [card_image_of_injective _ hb]; simp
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
  have hBo : 8 ≤ Bo.card := by
    have hsplit := Finset.card_filter_add_card_filter_not (s := B) (fun x => x % 2 = 0)
    have e : B.filter (fun x => ¬ x % 2 = 0) = Bo := by
      ext x
      simp only [mem_filter, hBodef]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
    rw [e] at hsplit
    omega
  let W : ℤ → K := fun u => (x : K) * ((t ^ ((u - 1) / 2) : Kˣ) : K)
  have hmul : ∀ (u v : ℤ) (f : ℕ), u % 2 = 1 → v % 2 = 1 → u + v = 4 * (f : ℤ) + 2 →
      W u * W v = (x : K) * x * (t : K) ^ f * (t : K) ^ f := by
    intro u v f hu hv huv
    have ht : ((t ^ ((u - 1) / 2) : Kˣ) : K) * ((t ^ ((v - 1) / 2) : Kˣ) : K) =
        (t : K) ^ f * (t : K) ^ f := by
      rw [← Units.val_mul, ← zpow_add,
        show (u - 1) / 2 + (v - 1) / 2 = ((f + f : ℕ) : ℤ) by push_cast; omega,
        zpow_natCast, pow_add, Units.val_mul, Units.val_pow_eq_pow_val]
    simp only [W]
    rw [show (x : K) * ((t ^ ((u - 1) / 2) : Kˣ) : K) * ((x : K) * ((t ^ ((v - 1) / 2) : Kˣ) : K))
      = (x : K) * x * (((t ^ ((u - 1) / 2) : Kˣ) : K) * ((t ^ ((v - 1) / 2) : Kˣ) : K)) by ring,
      ht]
    ring
  have hpowM : ∀ u : ℤ, (W u) ^ M = (x : K) ^ M := by
    intro u
    have h1 : (t ^ ((u - 1) / 2)) ^ M = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ← hM,
        pow_orderOf_eq_one, one_zpow]
    simp only [W, mul_pow]
    rw [← Units.val_pow_eq_pow_val (t ^ ((u - 1) / 2)) M, h1, Units.val_one, mul_one]
  have hcop : IsCoprime (M : ℤ) 2 := by
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by norm_num, Nat.isCoprime_iff_coprime]
    exact Nat.coprime_two_right.mpr hModd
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
    have hf1m : f1 < M := (hF f1 hf1).1
    have hf2m : f2 < M := (hF f2 hf2).1
    have hx0 : (x : K) ≠ 0 := x.ne_zero
    have hgg : t ^ ((u - 1) / 2) = t ^ ((v - 1) / 2) :=
      Units.ext (mul_left_cancel₀ hx0 huv)
    rw [zpow_eq_zpow_iff_modEq, hM] at hgg
    have hd := Int.ModEq.dvd hgg
    rw [show (v - 1) / 2 - (u - 1) / 2 = ((f2 : ℤ) - f1) * 2 by omega] at hd
    have hd' := hcop.dvd_of_dvd_mul_right hd
    have h0 : (f2 : ℤ) - f1 = 0 := by
      refine Int.eq_zero_of_abs_lt_dvd hd' ?_
      rw [abs_lt]
      constructor <;> omega
    omega
  apply hcl8 (Bo.image W) (by rw [card_image_of_injOn hW]; exact hBo)
  · intro z hz
    obtain ⟨u, -, rfl⟩ := mem_image.mp hz
    exact hpowM u
  intro y hy z hz hyz
  obtain ⟨u, hu, rfl⟩ := mem_image.mp hy
  obtain ⟨v, hv, rfl⟩ := mem_image.mp hz
  have huv : u ≠ v := fun h => hyz (by rw [h])
  have hu' := mem_filter.mp hu
  have hv' := mem_filter.mp hv
  obtain ⟨f, hf, hsumf⟩ := heven u hu'.1 v hv'.1 huv (by omega)
  rw [mul_assoc, hmul u v f hu'.2 hv'.2 hsumf]
  rw [show μ * ((x : K) * x * (t : K) ^ f * (t : K) ^ f) =
    μ * x * x * (t : K) ^ f * (t : K) ^ f by ring]
  exact (hF f hf).2

variable (L K) in
/-- **Theorem D(a), field form.** For finite fields `L ⊆ K` with `[K : L] = 5`, `q = |L|` odd,
and `N ≥ 2M(q) - 1`, there is `A ⊆ [1, 2N]` with `|A| = N + q³ + q²` and no ten distinct
integers with all pairwise sums in `A`. -/
theorem exists_set_field (hL : ringChar L ≠ 2) (h5 : Module.finrank L K = 5) (N : ℕ)
    (hN : 2 * Mq (Fintype.card L) - 1 ≤ N) :
    ∃ A ⊆ Icc 1 (2 * N), A.card = N + (Fintype.card L ^ 3 + Fintype.card L ^ 2) ∧
      ¬ ∃ b : Fin 10 → ℤ, Function.Injective b ∧
        ∀ i j, i ≠ j → ∃ a ∈ A, (a : ℤ) = b i + b j := by
  obtain ⟨μ, e, A, hT, hA⟩ := exists_good hL h5
  set q := Fintype.card L with hqdef
  set M := Mq q with hMdef
  have hq1 : 1 < q := Fintype.one_lt_card
  have hqodd : q % 2 = 1 := FiniteField.odd_card_of_char_ne_two hL
  have hK : Fintype.card K = q ^ 5 := by
    rw [Module.card_eq_pow_finrank (K := L) (V := K), h5]
  have hMe : M = q ^ 4 + q ^ 3 + q ^ 2 + q + 1 := Mq_eq q
  have hqM : (q - 1) * M = q ^ 5 - 1 := by
    rw [hMe]
    obtain ⟨r, hr⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
    rw [hr, Nat.add_sub_cancel]
    refine (Nat.sub_eq_of_eq_add ?_).symm
    ring
  have hMpos : 0 < M := by rw [hMe]; omega
  have hModd : Odd M := by
    rw [Nat.odd_iff, hMe, Nat.add_mod, Nat.add_mod (q ^ 4 + q ^ 3 + q ^ 2), Nat.add_mod
      (q ^ 4 + q ^ 3), Nat.add_mod (q ^ 4), Nat.pow_mod, Nat.pow_mod q 3, Nat.pow_mod q 2, hqodd]
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  have hKu : Fintype.card Kˣ = (q - 1) * M := by rw [Fintype.card_units, hK, hqM]
  have hord : orderOf g = (q - 1) * M := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, hKu]
  set t := g ^ (q - 1) with htdef
  have ht : orderOf t = M := by
    have h0 : orderOf g ≠ 0 := by
      rw [hord]; exact Nat.mul_ne_zero (by omega) hMpos.ne'
    have := orderOf_pow_orderOf_div h0 (show M ∣ orderOf g by rw [hord]; exact dvd_mul_left _ _)
    rwa [hord, Nat.mul_div_cancel _ hMpos] at this
  have hcount : (univ.filter fun z : K => Algebra.trace L K (μ * z * z) = 1).card =
      q ^ 4 - q ^ 2 := by
    have h := card_trace_eq_one L hL hT hA
    have hle : q ^ 2 ≤ q ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have : ((q ^ 4 - q ^ 2 : ℕ) : ℤ) = (q : ℤ) ^ 4 - (q : ℤ) ^ 2 := by
      push_cast [Nat.cast_sub hle]; ring
    exact_mod_cast h.trans this.symm
  obtain ⟨x, hx⟩ := exists_large_Fset q (by omega) μ t M hKu hcount
  obtain ⟨F, hFsub, hFcard⟩ := Finset.exists_subset_card_eq hx
  have hF : ∀ f ∈ F, f < M ∧
      Algebra.trace L K (μ * x * x * (t : K) ^ f * (t : K) ^ f) = 1 := by
    intro f hf
    have := mem_filter.mp (hFsub hf)
    exact ⟨mem_range.mp this.1, this.2⟩
  refine ⟨Aset N F, Aset_subset N F ?_, by rw [card_Aset, hFcard], no_ten L μ x t M ht hModd F hF
    (fun S hS hSκ hcl => no_eight_clique_K L hT hA _ S hS hSκ hcl) N⟩
  intro f hf
  have := (hF f hf).1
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

/-- Eleven witnesses contain ten. -/
theorem no_eleven {A : Finset ℕ}
    (hno : ¬ ∃ b : Fin 10 → ℤ, Function.Injective b ∧
      ∀ i j, i ≠ j → ∃ a ∈ A, (a : ℤ) = b i + b j) :
    ¬ ∃ b : Fin 11 → ℤ, Function.Injective b ∧
      ∀ i j, i ≠ j → ∃ a ∈ A, (a : ℤ) = b i + b j := by
  rintro ⟨b, hb, hs⟩
  exact hno ⟨b ∘ Fin.castSucc, hb.comp (Fin.castSucc_injective 10),
    fun i j hij => hs _ _ (fun h => hij (Fin.castSucc_injective 10 h))⟩

/-- **Theorem D(a), set form.** For an odd prime power `q` and `N ≥ 2(q⁴ + q³ + q² + q + 1) - 1`
there is `A ⊆ [1, 2N]` with `|A| = N + q³ + q²` such that no ten distinct integers have all
pairwise sums in `A`. -/
theorem erdos_866.variants.ten_witness_free_set (q N : ℕ) (hq : IsPrimePow q) (hodd : Odd q)
    (hN : 2 * (q ^ 4 + q ^ 3 + q ^ 2 + q + 1) - 1 ≤ N) :
    ∃ A ⊆ Finset.Icc 1 (2 * N), A.card = N + q ^ 3 + q ^ 2 ∧
      ¬ ∃ b : Fin 10 → ℤ, Function.Injective b ∧
        ∀ i j, i ≠ j → ∃ a ∈ A, (a : ℤ) = b i + b j := by
  obtain ⟨p, k, hp, hk, rfl⟩ := hq
  have hp' : p.Prime := Nat.prime_iff.mpr hp
  have : Fact p.Prime := ⟨hp'⟩
  let : Fintype (GaloisField p k) := Fintype.ofFinite _
  let : Fintype (FiniteField.Extension (GaloisField p k) p 5) := Fintype.ofFinite _
  classical
  have hcardL : Fintype.card (GaloisField p k) = p ^ k := by
    rw [Fintype.card_eq_nat_card, GaloisField.card p k hk.ne']
  have hchar : ringChar (GaloisField p k) ≠ 2 := by
    rw [ringChar.eq (GaloisField p k) p]
    intro h2
    subst h2
    exact (Nat.not_even_iff_odd.mpr hodd) (Nat.even_pow.mpr ⟨even_two, hk.ne'⟩)
  have h5 := FiniteField.finrank_extension (GaloisField p k) p 5
  obtain ⟨A, hA, hc, hno⟩ := exists_set_field (GaloisField p k)
    (FiniteField.Extension (GaloisField p k) p 5) hchar h5 N (by rw [hcardL, Mq_eq]; exact hN)
  exact ⟨A, hA, by rw [hc, hcardL, add_assoc], hno⟩

/-- **Theorem D(a).** For every odd prime power `q` and every `N ≥ 2(q⁴ + q³ + q² + q + 1) - 1`,
`g₁₀(N), h₁₀(N), g₁₁(N), h₁₁(N) ≥ q³ + q² + 1`. -/
theorem erdos_866.variants.g10_lower_bound_prime_power (q N : ℕ) (hq : IsPrimePow q)
    (hodd : Odd q) (hN : 2 * (q ^ 4 + q ^ 3 + q ^ 2 + q + 1) - 1 ≤ N) :
    q ^ 3 + q ^ 2 + 1 ≤ g 10 N ∧ q ^ 3 + q ^ 2 + 1 ≤ h 10 N ∧
      q ^ 3 + q ^ 2 + 1 ≤ g 11 N ∧ q ^ 3 + q ^ 2 + 1 ≤ h 11 N := by
  obtain ⟨A, hA, hc, hno⟩ := erdos_866.variants.ten_witness_free_set q N hq hodd hN
  have hc' : A.card = N + (q ^ 3 + q ^ 2) := by rw [hc, add_assoc]
  exact ⟨le_g hA hc' hno, le_h hA hc' hno, le_g hA hc' (no_eleven hno),
    le_h hA hc' (no_eleven hno)⟩

/-- `x = (N/2)^{1/4}` satisfies `x ≥ 0` and `x⁴ = N/2`. -/
lemma quarter_root (N : ℕ) :
    0 ≤ ((N : ℝ) / 2) ^ ((1 : ℝ) / 4) ∧ (((N : ℝ) / 2) ^ ((1 : ℝ) / 4)) ^ 4 = (N : ℝ) / 2 := by
  have hN2 : (0 : ℝ) ≤ (N : ℝ) / 2 := by positivity
  refine ⟨Real.rpow_nonneg hN2 _, ?_⟩
  rw [← Real.rpow_natCast, ← Real.rpow_mul hN2]
  norm_num

/-- A prime `p` with `p + 1 ≤ (N/2)^{1/4}` satisfies `2 M(p) - 1 ≤ N`
(since `2(p+1)⁴ > 2 M(p) - 1`, PROOF Section 8). -/
lemma le_of_le_quarter_root (N p : ℕ) (hp : (p : ℝ) + 1 ≤ ((N : ℝ) / 2) ^ ((1 : ℝ) / 4)) :
    2 * (p ^ 4 + p ^ 3 + p ^ 2 + p + 1) - 1 ≤ N := by
  obtain ⟨hx0, hx4⟩ := quarter_root N
  have h1 : ((p : ℝ) + 1) ^ 4 ≤ (((N : ℝ) / 2) ^ ((1 : ℝ) / 4)) ^ 4 :=
    pow_le_pow_left₀ (by positivity) hp 4
  rw [hx4] at h1
  have h2 : 2 * (p + 1) ^ 4 ≤ N := by
    have : (2 * ((p : ℝ) + 1) ^ 4) ≤ N := by linarith
    exact_mod_cast this
  have h3 : (p + 1) ^ 4 = p ^ 4 + 4 * p ^ 3 + 6 * p ^ 2 + 4 * p + 1 := by ring
  omega

/-- Bertrand step of Theorem D(c): for `N ≥ 4802` there is a prime `p ≥ 3` with
`2 M(p) - 1 ≤ N` and `p³ + p² + 1 > ((N/2)^{1/4} - 1)³ / 8`. -/
theorem exists_prime_explicit (N : ℕ) (hN : 4802 ≤ N) :
    ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ 2 * (p ^ 4 + p ^ 3 + p ^ 2 + p + 1) - 1 ≤ N ∧
      (((N : ℝ) / 2) ^ ((1 : ℝ) / 4) - 1) ^ 3 / 8 < ((p ^ 3 + p ^ 2 + 1 : ℕ) : ℝ) := by
  obtain ⟨hx0, hx4⟩ := quarter_root N
  set x : ℝ := ((N : ℝ) / 2) ^ ((1 : ℝ) / 4) with hxdef
  have hx7 : 7 ≤ x := by
    by_contra hlt
    push Not at hlt
    have h1 : x ^ 4 < 7 ^ 4 := pow_lt_pow_left₀ hlt hx0 (by norm_num)
    have hN' : (4802 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  set n := ⌊(x - 1) / 2⌋₊ with hn
  have hn3 : 3 ≤ n := Nat.le_floor (by norm_num; linarith)
  obtain ⟨p, hp, hnp, hp2n⟩ := Nat.exists_prime_lt_and_le_two_mul n (by omega)
  have hnx : (n : ℝ) ≤ (x - 1) / 2 := Nat.floor_le (by linarith)
  have hpx : (p : ℝ) ≤ x - 1 := by
    have : (p : ℝ) ≤ 2 * n := by exact_mod_cast hp2n
    linarith
  have hpx2 : (x - 1) / 2 < p := by
    have h1 := Nat.lt_floor_add_one ((x - 1) / 2)
    have : (n : ℝ) + 1 ≤ p := by exact_mod_cast hnp
    linarith
  refine ⟨p, hp, by omega, le_of_le_quarter_root N p (by linarith), ?_⟩
  have h3 : ((x - 1) / 2) ^ 3 < (p : ℝ) ^ 3 := pow_lt_pow_left₀ hpx2 (by linarith) (by norm_num)
  push_cast
  have : (x - 1) ^ 3 / 8 = ((x - 1) / 2) ^ 3 := by ring
  rw [this]
  nlinarith [sq_nonneg (p : ℝ)]

/-- **Theorem D(c).** For every `N ≥ 4802`, each of `g₁₀(N), h₁₀(N), g₁₁(N), h₁₁(N)` exceeds
`((N/2)^{1/4} - 1)³ / 8` (Bertrand's postulate). -/
theorem erdos_866.variants.g10_lower_bound_explicit (N : ℕ) (hN : 4802 ≤ N) :
    (((N : ℝ) / 2) ^ ((1 : ℝ) / 4) - 1) ^ 3 / 8 < g 10 N ∧
      (((N : ℝ) / 2) ^ ((1 : ℝ) / 4) - 1) ^ 3 / 8 < h 10 N ∧
      (((N : ℝ) / 2) ^ ((1 : ℝ) / 4) - 1) ^ 3 / 8 < g 11 N ∧
      (((N : ℝ) / 2) ^ ((1 : ℝ) / 4) - 1) ^ 3 / 8 < h 11 N := by
  obtain ⟨p, hp, hp3, hpN, hlt⟩ := exists_prime_explicit N hN
  obtain ⟨h1, h2, h3, h4⟩ := erdos_866.variants.g10_lower_bound_prime_power p N hp.isPrimePow
    (hp.odd_of_ne_two (by omega)) hpN
  have c : ∀ t : ℕ, p ^ 3 + p ^ 2 + 1 ≤ t →
      (((N : ℝ) / 2) ^ ((1 : ℝ) / 4) - 1) ^ 3 / 8 < (t : ℝ) :=
    fun t ht => lt_of_lt_of_le hlt (by exact_mod_cast ht)
  exact ⟨c _ h1, c _ h2, c _ h3, c _ h4⟩

/-- `2^{-3/4} N^{3/4} = ((N/2)^{1/4})³`. -/
lemma two_rpow_mul_eq (N : ℕ) :
    (2 : ℝ) ^ (-(3 : ℝ) / 4) * (N : ℝ) ^ ((3 : ℝ) / 4) = (((N : ℝ) / 2) ^ ((1 : ℝ) / 4)) ^ 3 := by
  have hN : (0 : ℝ) ≤ N := by positivity
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Real.div_rpow hN (by norm_num),
    neg_div, Real.rpow_neg (by norm_num)]
  norm_num
  ring

/-- The prime step of Theorem D(b), assuming `P`: primes in `((1 - ε) x, x]` for large `x`. -/
theorem eventually_exists_prime
    (hP : ∀ ε > 0, ∃ x₀ : ℝ, ∀ x ≥ x₀, ∃ p : ℕ, p.Prime ∧ (1 - ε) * x < p ∧ (p : ℝ) ≤ x)
    (ε : ℝ) (hε : 0 < ε) (hεc : ε < (2 : ℝ) ^ (-(3 : ℝ) / 4)) :
    ∀ᶠ N : ℕ in Filter.atTop, ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧
      2 * (p ^ 4 + p ^ 3 + p ^ 2 + p + 1) - 1 ≤ N ∧
      ((2 : ℝ) ^ (-(3 : ℝ) / 4) - ε) * (N : ℝ) ^ ((3 : ℝ) / 4) ≤ (p : ℝ) ^ 3 := by
  set c : ℝ := (2 : ℝ) ^ (-(3 : ℝ) / 4) with hcdef
  have hc0 : 0 < c := Real.rpow_pos_of_pos (by norm_num) _
  set η : ℝ := ε / c with hηdef
  have hη0 : 0 < η := div_pos hε hc0
  have hη1 : η < 1 := (div_lt_one hc0).mpr hεc
  obtain ⟨x₀, hx₀⟩ := hP (η / 6) (by positivity)
  set X : ℝ := max (max (x₀ + 1) (6 / η)) 9 with hX
  have hX9 : 9 ≤ X := le_max_right _ _
  have hXx₀ : x₀ + 1 ≤ X := le_trans (le_max_left _ _) (le_max_left _ _)
  have hXη : 6 / η ≤ X := le_trans (le_max_right _ _) (le_max_left _ _)
  refine Filter.eventually_atTop.mpr ⟨⌈2 * X ^ 4⌉₊, fun N hN => ?_⟩
  have hNX : 2 * X ^ 4 ≤ N := Nat.ceil_le.mp hN
  obtain ⟨hx0, hx4⟩ := quarter_root N
  set x : ℝ := ((N : ℝ) / 2) ^ ((1 : ℝ) / 4) with hxdef
  have hxX : X ≤ x := by
    by_contra hlt
    push Not at hlt
    have : x ^ 4 < X ^ 4 := pow_lt_pow_left₀ hlt hx0 (by norm_num)
    linarith
  obtain ⟨p, hp, hpl, hpu⟩ := hx₀ (x - 1) (by linarith)
  have hηx : 6 ≤ η * x := by
    have : 6 / η ≤ x := hXη.trans hxX
    rw [div_le_iff₀ hη0] at this
    linarith
  have hp4 : (4 : ℝ) < p := by nlinarith
  have hp3 : 3 ≤ p := by
    have : (3 : ℝ) < p := by linarith
    exact_mod_cast this.le
  refine ⟨p, hp, hp3, le_of_le_quarter_root N p (by linarith), ?_⟩
  -- `(1 - η/3) x ≤ (1 - η/6)(x - 1) < p`
  have hlow : (1 - η / 3) * x < p := by nlinarith
  have hlow0 : 0 ≤ (1 - η / 3) * x := mul_nonneg (by linarith) hx0
  have hcube : ((1 - η / 3) * x) ^ 3 < (p : ℝ) ^ 3 := pow_lt_pow_left₀ hlow hlow0 (by norm_num)
  have hbern : 1 - η ≤ (1 - η / 3) ^ 3 := by nlinarith [sq_nonneg η]
  have hx3 : 0 ≤ x ^ 3 := by positivity
  have hmain : (c - ε) * (N : ℝ) ^ ((3 : ℝ) / 4) = (1 - η) * x ^ 3 := by
    have h1 : c * (N : ℝ) ^ ((3 : ℝ) / 4) = x ^ 3 := two_rpow_mul_eq N
    have h2 : ε = η * c := by rw [hηdef]; field_simp
    rw [h2, sub_mul, h1, mul_assoc, h1]
    ring
  rw [hmain]
  calc (1 - η) * x ^ 3 ≤ (1 - η / 3) ^ 3 * x ^ 3 := mul_le_mul_of_nonneg_right hbern hx3
    _ = ((1 - η / 3) * x) ^ 3 := by ring
    _ ≤ (p : ℝ) ^ 3 := hcube.le

/-- **Theorem D(b), conditional form.** If every interval `((1 - ε) x, x]` with `x` large
contains a prime (a consequence of the prime number theorem, which is not in Mathlib at the
pinned version), then for every `ε > 0` and all large `N`, each of `g₁₀(N), h₁₀(N), g₁₁(N),
h₁₁(N)` is at least `(2^{-3/4} - ε) N^{3/4}`; that is, `liminf g₁₀(N) / N^{3/4} ≥ 2^{-3/4}`. -/
theorem g10_asymptotic_of_primes_in_short_intervals
    (hP : ∀ ε > 0, ∃ x₀ : ℝ, ∀ x ≥ x₀, ∃ p : ℕ, p.Prime ∧ (1 - ε) * x < p ∧ (p : ℝ) ≤ x) :
    ∀ ε > 0, ∀ᶠ N : ℕ in Filter.atTop,
      ((2 : ℝ) ^ (-(3 : ℝ) / 4) - ε) * (N : ℝ) ^ ((3 : ℝ) / 4) ≤ g 10 N ∧
      ((2 : ℝ) ^ (-(3 : ℝ) / 4) - ε) * (N : ℝ) ^ ((3 : ℝ) / 4) ≤ h 10 N ∧
      ((2 : ℝ) ^ (-(3 : ℝ) / 4) - ε) * (N : ℝ) ^ ((3 : ℝ) / 4) ≤ g 11 N ∧
      ((2 : ℝ) ^ (-(3 : ℝ) / 4) - ε) * (N : ℝ) ^ ((3 : ℝ) / 4) ≤ h 11 N := by
  intro ε hε
  by_cases hεc : (2 : ℝ) ^ (-(3 : ℝ) / 4) ≤ ε
  · refine Filter.Eventually.of_forall fun N => ?_
    have h0 : ((2 : ℝ) ^ (-(3 : ℝ) / 4) - ε) * (N : ℝ) ^ ((3 : ℝ) / 4) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.rpow_nonneg (by positivity) _)
    exact ⟨h0.trans (by positivity), h0.trans (by positivity), h0.trans (by positivity),
      h0.trans (by positivity)⟩
  push Not at hεc
  filter_upwards [eventually_exists_prime hP ε hε hεc] with N hN
  obtain ⟨p, hp, hp3, hpN, hle⟩ := hN
  obtain ⟨h1, h2, h3, h4⟩ := erdos_866.variants.g10_lower_bound_prime_power p N hp.isPrimePow
    (hp.odd_of_ne_two (by omega)) hpN
  have c : ∀ t : ℕ, p ^ 3 + p ^ 2 + 1 ≤ t →
      ((2 : ℝ) ^ (-(3 : ℝ) / 4) - ε) * (N : ℝ) ^ ((3 : ℝ) / 4) ≤ (t : ℝ) := by
    intro t ht
    have : ((p ^ 3 + p ^ 2 + 1 : ℕ) : ℝ) ≤ t := by exact_mod_cast ht
    push_cast at this
    nlinarith [sq_nonneg (p : ℝ)]
  exact ⟨c _ h1, c _ h2, c _ h3, c _ h4⟩

end Final

end ErdosLean.Erdos866G10
