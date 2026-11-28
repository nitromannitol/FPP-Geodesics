/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Shape.DiameterAux
public import AhlbergHoffman.Infra.Shape.Theorem

/-!
# Helper: the deterministic fixed-root shape theorem

The argument of `Shape.tendsto_of_good` in the A1 development, with the column-good bound
replaced by the dyadic diameter bound:

* `passageTime_le_of_near`: two points at Euclidean distance `≤ s` lie in a common square of
  dyadic side `2^j ≤ 2s + 2` contained in `box N` (for `N ≥ |x|_∞ + 2s + 2`), so
  `T(x, y) ≤ C_p (2s + 2)^α E_{box N}^{1/p}`;
* `tendsto_of_radial_of_energy'`: round the direction of a large `x` to a lattice point `z₀` of
  `box (M + 1)` and take `g = n z₀` with `n = ⌊|x| / M⌋`; then
  `|T(0, x) - μ(x)| ≤ T(g, x) + |T(0, g) - μ(g)| + A |x - g|` with `|x - g| ≤ θ |x|`; the energy
  bound `E_{box N} ≤ C (2N + 1)²` gives `T(g, x) ≤ K θ^α |x|` (as `α + 2/p = 1`), the radial limits
  along the finitely many `z₀` give `|T(0, g) - μ(g)| ≤ η |x|`.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.A2

/-- **Two near points.** -/
theorem passageTime_le_of_near {p : ℝ} (hp : 2 < p) (ω : Config) {x y : ℤ × ℤ} {s : ℝ}
    (hs : 0 ≤ s) (hxy : ‖toPlane x - toPlane y‖ ≤ s) {N : ℕ}
    (hN1 : |(x.1 : ℝ)| + 2 * s + 2 ≤ N) (hN2 : |(x.2 : ℝ)| + 2 * s + 2 ≤ N) :
    (passageTime ω x y : ℝ) ≤ 10 / (1 - (2 : ℝ) ^ (-(1 - 2 / p))) * (2 * s + 2) ^ (1 - 2 / p) *
      (∑ z ∈ Shape.box N, vertexWeight ω z ^ p) ^ (1 / p) := by
  have hα : 0 < 1 - 2 / p := by
    have : 2 / p < 1 := by rw [div_lt_one (by linarith)]; exact hp
    linarith
  set m : ℕ := ⌊s⌋₊ + 1 with hmdef
  have hm1 : s < m := by rw [hmdef]; push_cast; exact Nat.lt_floor_add_one s
  have hm2 : (m : ℝ) ≤ s + 1 := by
    rw [hmdef]
    push_cast
    linarith [Nat.floor_le hs]
  set j : ℕ := Nat.log 2 m + 1 with hjdef
  have hj1 : m < 2 ^ j := Nat.lt_pow_succ_log_self (by norm_num) m
  have hj2 : 2 ^ j ≤ 2 * m := by
    rw [hjdef, pow_succ]
    have := Nat.pow_log_le_self 2 (show m ≠ 0 by omega)
    omega
  have hjR : ((2 : ℝ) ^ j) ≤ 2 * s + 2 := by
    have h : ((2 ^ j : ℕ) : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by exact_mod_cast hj2
    push_cast at h
    linarith
  -- coordinate distances
  have c1 : |(x.1 : ℝ) - y.1| ≤ s := by
    rw [← Shape.toPlane_sub_apply_zero]
    exact (Convex.abs_apply_le_norm _ 0).trans hxy
  have c2 : |(x.2 : ℝ) - y.2| ≤ s := by
    rw [← Shape.toPlane_sub_apply_one]
    exact (Convex.abs_apply_le_norm _ 1).trans hxy
  -- integer facts
  have hmL : (m : ℤ) < ((2 ^ j : ℕ) : ℤ) := by exact_mod_cast hj1
  have hLm : ((2 ^ j : ℕ) : ℤ) ≤ 2 * (m : ℤ) := by exact_mod_cast hj2
  have i1 : x.1 - y.1 < (m : ℤ) ∧ y.1 - x.1 < (m : ℤ) := by
    rw [abs_le] at c1
    constructor
    · have : ((x.1 - y.1 : ℤ) : ℝ) < (m : ℝ) := by push_cast; linarith
      exact_mod_cast this
    · have : ((y.1 - x.1 : ℤ) : ℝ) < (m : ℝ) := by push_cast; linarith
      exact_mod_cast this
  have i2 : x.2 - y.2 < (m : ℤ) ∧ y.2 - x.2 < (m : ℤ) := by
    rw [abs_le] at c2
    constructor
    · have : ((x.2 - y.2 : ℤ) : ℝ) < (m : ℝ) := by push_cast; linarith
      exact_mod_cast this
    · have : ((y.2 - x.2 : ℤ) : ℝ) < (m : ℝ) := by push_cast; linarith
      exact_mod_cast this
  have hmR : (2 * (m : ℤ) : ℝ) ≤ 2 * s + 2 := by push_cast; linarith
  have n1 : |x.1| + 2 * (m : ℤ) ≤ (N : ℤ) := by
    have : ((|x.1| + 2 * (m : ℤ) : ℤ) : ℝ) ≤ ((N : ℤ) : ℝ) := by
      push_cast
      push_cast at hmR
      linarith
    exact_mod_cast this
  have n2 : |x.2| + 2 * (m : ℤ) ≤ (N : ℤ) := by
    have : ((|x.2| + 2 * (m : ℤ) : ℤ) : ℝ) ≤ ((N : ℤ) : ℝ) := by
      push_cast
      push_cast at hmR
      linarith
    exact_mod_cast this
  have a1 := abs_le.1 (le_refl |x.1|)
  have a2 := abs_le.1 (le_refl |x.2|)
  set L : ℕ := 2 ^ j with hLdef
  set a : ℤ × ℤ := (min x.1 y.1, min x.2 y.2) with hadef
  have hm1' := min_le_left x.1 y.1
  have hm2' := min_le_right x.1 y.1
  have hm3' := min_le_left x.2 y.2
  have hm4' := min_le_right x.2 y.2
  have hmin1 : min x.1 y.1 = x.1 ∨ min x.1 y.1 = y.1 := min_choice x.1 y.1
  have hmin2 : min x.2 y.2 = x.2 ∨ min x.2 y.2 = y.2 := min_choice x.2 y.2
  have hxQ : x ∈ square a L := by
    rw [mem_square]
    refine ⟨hm1', ?_, hm3', ?_⟩ <;> simp only [hadef] <;> omega
  have hyQ : y ∈ square a L := by
    rw [mem_square]
    refine ⟨hm2', ?_, hm4', ?_⟩ <;> simp only [hadef] <;> omega
  have hQ : square a L ⊆ Shape.box N := by
    intro z hz
    rw [mem_square] at hz
    simp only [Shape.box, Finset.mem_product, Finset.mem_Icc]
    simp only [hadef] at hz
    omega
  have hT := passageTime_le_of_mem_square' hp ω a j hxQ hyQ
  have hE : (∑ z ∈ square a L, vertexWeight ω z ^ p) ^ (1 / p) ≤
      (∑ z ∈ Shape.box N, vertexWeight ω z ^ p) ^ (1 / p) :=
    Real.rpow_le_rpow (energy_nonneg ω p _) (energy_mono ω p hQ) (by positivity)
  have hpow : ((2 : ℝ) ^ j) ^ (1 - 2 / p) ≤ (2 * s + 2) ^ (1 - 2 / p) :=
    Real.rpow_le_rpow (by positivity) hjR hα.le
  have hden : 0 < 1 - (2 : ℝ) ^ (-(1 - 2 / p)) := by
    have : (2 : ℝ) ^ (-(1 - 2 / p)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    linarith
  have hCp : 0 ≤ 10 / (1 - (2 : ℝ) ^ (-(1 - 2 / p))) := by positivity
  have hE0 : 0 ≤ (∑ z ∈ square a L, vertexWeight ω z ^ p) ^ (1 / p) :=
    Real.rpow_nonneg (energy_nonneg ω p _) _
  calc (passageTime ω x y : ℝ)
      ≤ 10 / (1 - (2 : ℝ) ^ (-(1 - 2 / p))) * ((2 : ℝ) ^ j) ^ (1 - 2 / p) *
        (∑ z ∈ square a L, vertexWeight ω z ^ p) ^ (1 / p) := hT
    _ ≤ 10 / (1 - (2 : ℝ) ^ (-(1 - 2 / p))) * (2 * s + 2) ^ (1 - 2 / p) *
        (∑ z ∈ Shape.box N, vertexWeight ω z ^ p) ^ (1 / p) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hpow hCp) hE hE0
        (mul_nonneg hCp (Real.rpow_nonneg (by positivity) _))

/-- The constant `C_p 3^α (81 C)^{1/p}` of the near-point bound. -/
noncomputable def shapeConst (p C : ℝ) : ℝ :=
  10 / (1 - (2 : ℝ) ^ (-(1 - 2 / p))) * 3 ^ (1 - 2 / p) * (81 * C) ^ (1 / p)

theorem shapeConst_nonneg {p C : ℝ} (hp : 2 < p) (hC0 : 0 ≤ C) : 0 ≤ shapeConst p C := by
  have hden : 0 < 1 - (2 : ℝ) ^ (-(1 - 2 / p)) := by
    have h2p : 2 / p < 1 := by rw [div_lt_one (by linarith)]; exact hp
    have : (2 : ℝ) ^ (-(1 - 2 / p)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    linarith
  unfold shapeConst
  have h1 : 0 ≤ (3 : ℝ) ^ (1 - 2 / p) := Real.rpow_nonneg (by norm_num) _
  have h2 : 0 ≤ (81 * C) ^ (1 / p) := Real.rpow_nonneg (by positivity) _
  positivity

/-- **Near points with the energy bound**: if `|g - x| ≤ θ |x|` then
`T(g, x) ≤ shapeConst p C · θ^α · |x|`. -/
theorem passageTime_le_of_near_energy {p : ℝ} (hp : 2 < p) (ω : Config) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ N : ℕ, ∑ z ∈ Shape.box N, vertexWeight ω z ^ p ≤ C * (2 * N + 1) ^ 2)
    {x g : ℤ × ℤ} {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1 / 2)
    (hgx : ‖toPlane g - toPlane x‖ ≤ θ * ‖toPlane x‖) (hθR : 2 ≤ θ * ‖toPlane x‖) :
    (passageTime ω g x : ℝ) ≤ shapeConst p C * θ ^ (1 - 2 / p) * ‖toPlane x‖ := by
  have hα : 0 < 1 - 2 / p := by
    have : 2 / p < 1 := by rw [div_lt_one (by linarith)]; exact hp
    linarith
  set R := ‖toPlane x‖ with hRdef
  have hR4 : 4 ≤ R := le_of_mul_le_mul_left (by linarith only [hθ1, hθR]) hθ0
  have hRpos : 0 < R := by linarith
  set s := θ * R with hsdef
  have hs0 : 0 ≤ s := by positivity
  have hsR : s ≤ R / 2 := by
    rw [hsdef]
    linarith only [mul_le_mul_of_nonneg_right hθ1 hRpos.le]
  have hgR : ‖toPlane g‖ ≤ R + s := by
    have h := norm_le_insert' (toPlane g) (toPlane x)
    linarith only [h, hgx]
  have hg1 : |(g.1 : ℝ)| ≤ R + s := (Shape.abs_fst_le_norm_toPlane g).trans hgR
  have hg2 : |(g.2 : ℝ)| ≤ R + s := (Shape.abs_snd_le_norm_toPlane g).trans hgR
  set N : ℕ := ⌈R + 3 * s + 2⌉₊ with hNdef
  have hN : R + 3 * s + 2 ≤ N := Nat.le_ceil _
  have hN' : (N : ℝ) < R + 3 * s + 2 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hT := passageTime_le_of_near hp ω hs0 hgx (N := N) (by linarith) (by linarith)
  have h2N : (2 * (N : ℝ) + 1) ^ 2 ≤ 81 * R ^ 2 := by
    have h1 : 2 * (N : ℝ) + 1 ≤ 9 * R := by linarith
    have h0 : 0 ≤ 2 * (N : ℝ) + 1 := by positivity
    linarith only [mul_le_mul h1 h1 h0 (by linarith)]
  have hEb : (∑ z ∈ Shape.box N, vertexWeight ω z ^ p) ^ (1 / p) ≤ (81 * C * R ^ 2) ^ (1 / p) := by
    refine Real.rpow_le_rpow (energy_nonneg ω p _) ?_ (by positivity)
    calc ∑ z ∈ Shape.box N, vertexWeight ω z ^ p ≤ C * (2 * N + 1) ^ 2 := hC N
      _ ≤ C * (81 * R ^ 2) := mul_le_mul_of_nonneg_left h2N hC0
      _ = 81 * C * R ^ 2 := by ring
  have hs2 : 2 * s + 2 ≤ 3 * θ * R := by rw [hsdef] at *; linarith
  have hpw : (2 * s + 2) ^ (1 - 2 / p) ≤ (3 * θ * R) ^ (1 - 2 / p) :=
    Real.rpow_le_rpow (by positivity) hs2 hα.le
  have hRR : R ^ (1 - 2 / p) * (R ^ 2) ^ (1 / p) = R := by
    rw [← Real.rpow_natCast R 2, ← Real.rpow_mul hRpos.le, ← Real.rpow_add hRpos]
    have e : 1 - 2 / p + ((2 : ℕ) : ℝ) * (1 / p) = 1 := by push_cast; ring
    rw [e, Real.rpow_one]
  have halg : 10 / (1 - (2 : ℝ) ^ (-(1 - 2 / p))) * (3 * θ * R) ^ (1 - 2 / p) *
      (81 * C * R ^ 2) ^ (1 / p) = shapeConst p C * θ ^ (1 - 2 / p) * R := by
    rw [Real.mul_rpow (by positivity) hRpos.le, Real.mul_rpow (by norm_num) hθ0.le,
      Real.mul_rpow (by positivity) (by positivity), shapeConst]
    calc 10 / (1 - (2 : ℝ) ^ (-(1 - 2 / p))) * ((3 : ℝ) ^ (1 - 2 / p) * θ ^ (1 - 2 / p) *
          R ^ (1 - 2 / p)) * ((81 * C) ^ (1 / p) * (R ^ 2) ^ (1 / p))
        = 10 / (1 - (2 : ℝ) ^ (-(1 - 2 / p))) * 3 ^ (1 - 2 / p) * (81 * C) ^ (1 / p) *
          θ ^ (1 - 2 / p) * (R ^ (1 - 2 / p) * (R ^ 2) ^ (1 / p)) := by ring
      _ = _ := by rw [hRR]
  have hCp : 0 ≤ 10 / (1 - (2 : ℝ) ^ (-(1 - 2 / p))) := by
    have : (2 : ℝ) ^ (-(1 - 2 / p)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    have : 0 < 1 - (2 : ℝ) ^ (-(1 - 2 / p)) := by linarith
    positivity
  have hE0 : 0 ≤ (∑ z ∈ Shape.box N, vertexWeight ω z ^ p) ^ (1 / p) :=
    Real.rpow_nonneg (energy_nonneg ω p _) _
  calc (passageTime ω g x : ℝ)
      ≤ 10 / (1 - (2 : ℝ) ^ (-(1 - 2 / p))) * (2 * s + 2) ^ (1 - 2 / p) *
        (∑ z ∈ Shape.box N, vertexWeight ω z ^ p) ^ (1 / p) := hT
    _ ≤ 10 / (1 - (2 : ℝ) ^ (-(1 - 2 / p))) * (3 * θ * R) ^ (1 - 2 / p) *
        (81 * C * R ^ 2) ^ (1 / p) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hpw hCp) hEb hE0
        (mul_nonneg hCp (Real.rpow_nonneg (by positivity) _))
    _ = shapeConst p C * θ ^ (1 - 2 / p) * R := halg

/-- **The deterministic fixed-root shape theorem (helper).** -/
theorem tendsto_of_radial_of_energy' (μ : Seminorm ℝ Plane) {A : ℝ} (hA : ∀ v, μ v ≤ A * ‖v‖)
    {p : ℝ} (hp : 2 < p) (ω : Config)
    (hrad : ∀ q : ℤ × ℤ, Tendsto (fun n : ℕ => (passageTime ω 0 (n • q) : ℝ) / n) atTop
      (𝓝 (μ (toPlane q))))
    (hen : ∃ C : ℝ, ∀ N : ℕ, ∑ z ∈ Shape.box N, vertexWeight ω z ^ p ≤ C * (2 * N + 1) ^ 2) :
    Tendsto (fun z : ℤ × ℤ => |(passageTime ω 0 z : ℝ) - μ (toPlane z)| / ‖toPlane z‖) cofinite
      (𝓝 0) := by
  obtain ⟨C, hC⟩ := hen
  have hC0 : 0 ≤ C := by
    have h := hC 0
    have h0 : 0 ≤ ∑ z ∈ Shape.box 0, vertexWeight ω z ^ p :=
      Finset.sum_nonneg fun z _ => Real.rpow_nonneg (vertexWeight_nonneg ω z) p
    norm_num at h
    linarith
  have hα : 0 < 1 - 2 / p := by
    have : 2 / p < 1 := by rw [div_lt_one (by linarith)]; exact hp
    linarith
  have hK := shapeConst_nonneg hp hC0
  set A' : ℝ := max A 0 with hA'def
  have hA'0 : 0 ≤ A' := le_max_right _ _
  rw [tendsto_order]
  refine ⟨fun b hb => Eventually.of_forall fun z => lt_of_lt_of_le hb (by positivity),
    fun ε hε => ?_⟩
  -- the parameter `θ`
  set θ : ℝ := min (min (1 / 2) ((ε / (4 * (shapeConst p C + 1))) ^ (1 / (1 - 2 / p))))
    (ε / (4 * (A' + 1))) with hθdef
  have hθ0 : 0 < θ := lt_min (lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _))
    (by positivity)
  have hθ1 : θ ≤ 1 / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hθK : shapeConst p C * θ ^ (1 - 2 / p) ≤ ε / 4 := by
    have h1 : θ ≤ (ε / (4 * (shapeConst p C + 1))) ^ (1 / (1 - 2 / p)) :=
      (min_le_left _ _).trans (min_le_right _ _)
    have h2 : θ ^ (1 - 2 / p) ≤ ε / (4 * (shapeConst p C + 1)) := by
      have := Real.rpow_le_rpow hθ0.le h1 hα.le
      rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hα.ne', Real.rpow_one] at this
    calc shapeConst p C * θ ^ (1 - 2 / p)
        ≤ shapeConst p C * (ε / (4 * (shapeConst p C + 1))) := mul_le_mul_of_nonneg_left h2 hK
      _ ≤ ε / 4 := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith only [hε]
  have hθA : A' * θ ≤ ε / 4 := by
    have h1 : θ ≤ ε / (4 * (A' + 1)) := min_le_right _ _
    calc A' * θ ≤ A' * (ε / (4 * (A' + 1))) := mul_le_mul_of_nonneg_left h1 hA'0
      _ ≤ ε / 4 := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith only [hε]
  -- the rounding parameters
  set δ : ℝ := θ / 4 with hδdef
  have hδ0 : 0 < δ := by positivity
  set M : ℕ := ⌈4 / θ⌉₊ + 2 with hMdef
  have hM1 : 1 ≤ M := by omega
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hMθ : 1 / (M : ℝ) ≤ θ / 4 := by
    have h1 : 4 / θ ≤ M := by
      have := Nat.le_ceil (4 / θ)
      rw [hMdef]
      push_cast
      linarith only [this]
    rw [div_le_iff₀ hθ0] at h1
    rw [div_le_iff₀ hMpos]
    linarith only [h1]
  set η : ℝ := ε / 4 with hηdef
  have hη0 : 0 < η := by positivity
  set B := Shape.box (M + 1) with hB
  have hE2 : ∀ᶠ n : ℕ in atTop, ∀ z ∈ B,
      dist ((passageTime ω 0 (n • z) : ℝ) / n) (μ (toPlane z)) ≤ η := by
    rw [eventually_all_finset]
    intro z _
    exact (hrad z).eventually (Metric.closedBall_mem_nhds _ hη0)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 hE2
  set R₀ : ℝ := M * (N₂ + 2) + M / δ + 2 / θ + 3 with hR₀
  filter_upwards [tendsto_atTop.1 Shape.tendsto_norm_toPlane_cofinite R₀] with x hx
  set R := ‖toPlane x‖ with hRdef
  have hMN : 0 ≤ (M : ℝ) * (N₂ + 2) := by positivity
  have hMδ : 0 ≤ (M : ℝ) / δ := by positivity
  have h2θ : 0 ≤ 2 / θ := by positivity
  have hR₀1 : (M : ℝ) * (N₂ + 2) ≤ R := by linarith only [hx, hR₀, hMδ, h2θ]
  have hR₀2 : (M : ℝ) / δ ≤ R := by linarith only [hx, hR₀, hMN, h2θ]
  have hR₀3 : 2 / θ ≤ R := by linarith only [hx, hR₀, hMN, hMδ]
  have hRpos : 0 < R := by linarith only [hx, hR₀, hMN, hMδ, h2θ]
  -- the rounded direction and the multiple
  obtain ⟨z₀, hz₀B, hz₀⟩ := Shape.exists_round M hRpos
  set t : ℝ := R / M with htdef
  have ht0 : 0 ≤ t := by positivity
  set n : ℕ := ⌊t⌋₊ with hndef
  have hn2 : (n : ℝ) ≤ t := Nat.floor_le ht0
  have hn3 : t < n + 1 := Nat.lt_floor_add_one t
  have htN : (N₂ : ℝ) + 2 ≤ t := by
    rw [htdef, le_div_iff₀ hMpos]
    linarith only [hR₀1]
  have htδ : 1 / δ ≤ t := by
    rw [htdef, le_div_iff₀ hMpos]
    have : (M : ℝ) / δ = 1 / δ * M := by ring
    linarith only [this, hR₀2]
  have hn1 : (1 - δ) * t ≤ n := by
    have h1 : 1 ≤ δ * t := by
      rw [div_le_iff₀ hδ0] at htδ
      linarith only [htδ]
    linarith only [hn3, h1]
  have hnN : N₂ ≤ n := by
    have : (N₂ : ℝ) ≤ n := by linarith only [htN, hn3]
    exact_mod_cast this
  have hnpos : (0 : ℝ) < n := by linarith only [htN, hn3, (Nat.cast_nonneg N₂ : (0 : ℝ) ≤ N₂)]
  set g := n • z₀ with hg
  have hD : ‖toPlane x - toPlane g‖ ≤ R / M + 2 * δ * R :=
    Shape.norm_sub_nsmul_le hM1 hRpos hz₀ hδ0.le hn1 hn2
  have hDθ : ‖toPlane x - toPlane g‖ ≤ θ * R := by
    have h1 : R / M = R * (1 / M) := by ring
    have h2 : R * (1 / (M : ℝ)) ≤ R * (θ / 4) := mul_le_mul_of_nonneg_left hMθ hRpos.le
    rw [hδdef] at hD
    linarith only [hD, h1, h2, mul_pos hθ0 hRpos]
  -- the radial term
  have hrad' : |(passageTime ω 0 g : ℝ) - μ (toPlane g)| ≤ η * R := by
    have h := hN₂ n hnN z₀ (Shape.mem_box hz₀B)
    rw [Real.dist_eq] at h
    have e : (passageTime ω 0 g : ℝ) - μ (toPlane g) =
        n * ((passageTime ω 0 (n • z₀) : ℝ) / n - μ (toPlane z₀)) := by
      rw [hg, Shape.toPlane_nsmul, map_smul_eq_mul, Real.norm_of_nonneg (Nat.cast_nonneg n)]
      field_simp
    rw [e, abs_mul, abs_of_pos hnpos]
    have htR : t ≤ R := by
      rw [htdef, div_le_iff₀ hMpos]
      have : (1 : ℝ) ≤ M := by exact_mod_cast hM1
      exact le_mul_of_one_le_right hRpos.le this
    calc (n : ℝ) * |(passageTime ω 0 (n • z₀) : ℝ) / n - μ (toPlane z₀)| ≤ t * η :=
          mul_le_mul hn2 h (abs_nonneg _) ht0
      _ ≤ R * η := mul_le_mul_of_nonneg_right htR hη0.le
      _ = η * R := mul_comm _ _
  -- the near term
  have hgx : (passageTime ω g x : ℝ) ≤ shapeConst p C * θ ^ (1 - 2 / p) * R := by
    refine passageTime_le_of_near_energy hp ω hC0 hC hθ0 hθ1 ?_ ?_
    · rw [norm_sub_rev]
      exact hDθ
    · rw [div_le_iff₀ hθ0] at hR₀3
      linarith only [hR₀3]
  have hmain := Shape.abs_passageTime_sub_le μ hA ω g x
  have hAx : A * ‖toPlane x - toPlane g‖ ≤ A' * θ * R := by
    calc A * ‖toPlane x - toPlane g‖ ≤ A' * ‖toPlane x - toPlane g‖ :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
      _ ≤ A' * (θ * R) := mul_le_mul_of_nonneg_left hDθ hA'0
      _ = A' * θ * R := by ring
  have hK' : shapeConst p C * θ ^ (1 - 2 / p) * R ≤ ε / 4 * R :=
    mul_le_mul_of_nonneg_right hθK hRpos.le
  have hA'' : A' * θ * R ≤ ε / 4 * R := mul_le_mul_of_nonneg_right hθA hRpos.le
  have hfinal : |(passageTime ω 0 x : ℝ) - μ (toPlane x)| ≤ 3 * ε / 4 * R := by
    rw [hηdef] at hrad'
    linarith only [hmain, hrad', hgx, hAx, hK', hA'']
  calc |(passageTime ω 0 x : ℝ) - μ (toPlane x)| / R ≤ 3 * ε / 4 * R / R :=
        div_le_div_of_nonneg_right hfinal hRpos.le
    _ = 3 * ε / 4 := by field_simp
    _ < ε := by linarith

end AhlbergHoffman.A2
