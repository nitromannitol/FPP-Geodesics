/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartE.Core
public import AhlbergHoffman.A2.PartE.Route.CrossOrbit
public import AhlbergHoffman.A2.PartE.Route.NearestParams
public import AhlbergHoffman.A2.PartE.Route.DriftLinear
public import AhlbergHoffman.A2.PartE.Route.DriftSmall
public import AhlbergHoffman.A2.PartE.Route.ShortFacts
public import AhlbergHoffman.A2.PartE.Route.VelocityParallel
public import AhlbergHoffman.A2.PartE.Route.CrossMeasurable

/-!
# The backward Birkhoff sums of the drift observable and zero drift

Facts for the first step of the gap-emptiness theorem.

* `ae_driftObservable_crossBack_iterate_route`: `f(S^{-j} χ) = (b_{t^+} - B_a)(x̃_{-j}^-, x̃_{-(j+1)}^-)`,
  from the orbit bookkeeping for backward iterates, the covariance `b^{θ_z ω}_{r_z(t)}(x - z, y - z) = b^ω_t(x, y)` and
  `t^+(θ_z ω) = r_z(t^+(ω))`.
* `ae_sum_driftObservable_route`: the backward Birkhoff sum telescopes, by additivity of the cocycles.
* `ae_abs_driftSum_le_route`: `|S_N^{(-)}| ≤ |(b - a)(x̃_{-N}^- - x̃_0^-)| + ε N` for large `N`, from the
  confinement of the crossed vertices (the velocity of a state of `Σ_cross^+`) and the linear bounds for `B_a` and `b_u`.
* `ae_tendsto_driftSum_div_route`: `N⁻¹ S_N^{(-)} → 0`, from the previous bound, the parallelism of the crossing
  velocity to `u_J` and the fact that the gap direction touches both endpoints.
-/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology

namespace AhlbergHoffman.A2.PartE

open PartB.CornerFlux PartB.CornerFlux.Contour PartD

section Shift

variable {P : Measure Config} {Gm Ga Gb : Config → Vertex → Ray} {D : VarData} {G : ContourField}
  {Ω : Set Config}

/-- `P_+`-almost every state lies in `Σ_cross^+`. -/
theorem driftSum_ae_mem_plusSet (hD : IsVarParam P Ga Gb D) [IsProbabilityMeasure P]
    (hΩ : IsContourEvent P Gm Ga Gb D G Ω) (u : Plane) :
    ∀ᵐ ξ ∂(plusMeasure P D Ω u), ξ ∈ plusSet D Ω u :=
  ae_cond_mem (measurableSet_crossSet_plusSet_route hD hΩ u).2.1

/-- The nearest upper parameter of a shifted state: if `η` is in the environment `θ_z ω` at the parameter `r_z(t)`,
then `t^+(η) = r_z(t^+(ξ))`. -/
theorem driftSum_tUpper_shift [IsProbabilityMeasure P]
    (hΩ : IsContourEvent P Gm Ga Gb D G Ω) {ξ η : CrossState D} {z : Vertex} (hω : ξ.ω ∈ Ω)
    (ht : ξ.t ∈ D.goodTimes ξ.ω) (hηω : η.ω = latticeShift z ξ.ω)
    (hηt : η.t = rParam D.L D.b ξ.ω z ξ.t) :
    D.tUpper η.ω η.t (Ioo_subset_Icc_self η.time_window) =
      rParam D.L D.b ξ.ω z (D.tUpper ξ.ω ξ.t (Ioo_subset_Icc_self ξ.time_window)) := by
  have key : ∀ (ω' : Config) (t' : ℝ) (h' : t' ∈ Icc 0 (D.L ω')), ω' = latticeShift z ξ.ω →
      t' = rParam D.L D.b ξ.ω z ξ.t →
      D.tUpper ω' t' h' = rParam D.L D.b ξ.ω z (D.tUpper ξ.ω ξ.t (Ioo_subset_Icc_self ht.1)) := by
    rintro ω' t' h' rfl rfl
    exact ((tLower_tUpper_covariant_route hΩ hω ht z h').2).symm
  exact key _ _ _ hηω hηt

/-- The `b`-increment of a shifted state: with `η` in the environment `θ_z ω` at the parameter `r_z(t)`,
`b^{η.ω}_{s}(x - z, y - z) = b^ω_{s'}(x, y)` for `s = r_z(s')`, `s' ∈ [0, 𝔏(ω)]`. -/
theorem driftSum_b_shift (hΩ : IsContourEvent P Gm Ga Gb D G Ω) {ω : Config} (hω : ω ∈ Ω) (z : Vertex)
    {s : ℝ} (hs : s ∈ Icc 0 (D.L ω)) (x y : Vertex) :
    D.b (latticeShift z ω) (rParam D.L D.b ω z s) (x - z) (y - z) = D.b ω s x y := by
  rw [hΩ.cocycle_covariant ω hω z s hs, sub_add_cancel, sub_add_cancel]

/-- The drift observable of a backward iterate, at a state `χ` of `Σ_cross` along whose backward orbit the orbit
bookkeeping holds. -/
theorem driftSum_observable_iterate [IsProbabilityMeasure P]
    (hΩ : IsContourEvent P Gm Ga Gb D G Ω) {ξ : CrossState D} (hω : ξ.ω ∈ Ω)
    (ht : ξ.t ∈ D.goodTimes ξ.ω) (j : ℕ)
    (horb : ∀ k : ℤ, xMinus D ((crossBack D)^[j] ξ) k = xMinus D ξ (k - (j : ℤ)) - zPos D ξ (-(j : ℤ)))
    (hηω : ((crossBack D)^[j] ξ).ω = latticeShift (zPos D ξ (-(j : ℤ))) ξ.ω)
    (hηt : ((crossBack D)^[j] ξ).t = rParam D.L D.b ξ.ω (zPos D ξ (-(j : ℤ))) ξ.t) :
    driftObservable D ((crossBack D)^[j] ξ) =
      D.b ξ.ω (sideTime D ξ false) (xMinus D ξ (-(j : ℤ))) (xMinus D ξ (-(j : ℤ) - 1)) -
        D.b ξ.ω 0 (xMinus D ξ (-(j : ℤ))) (xMinus D ξ (-(j : ℤ) - 1)) := by
  have hpath := hΩ.path ξ.ω hω
  have hL : (0 : ℝ) ≤ D.L ξ.ω := hpath.length_pos.le
  have hup : D.tUpper ξ.ω ξ.t (Ioo_subset_Icc_self ξ.time_window) ∈ Icc 0 (D.L ξ.ω) :=
    Ioo_subset_Icc_self (tLower_tUpper_mem_nodes_route hΩ hω ht).2.1.2
  have hs : sideTime D ξ false = D.tUpper ξ.ω ξ.t (Ioo_subset_Icc_self ξ.time_window) := by
    simp [sideTime]
  have htu := driftSum_tUpper_shift hΩ hω ht hηω hηt
  have hx0 := horb 0
  have hx1 := horb (-1)
  rw [driftObservable, htu, hηω, hx0, hx1, hs]
  have hz : D.b (latticeShift (zPos D ξ (-(j : ℤ))) ξ.ω) 0 =
      D.b (latticeShift (zPos D ξ (-(j : ℤ))) ξ.ω) (rParam D.L D.b ξ.ω (zPos D ξ (-(j : ℤ))) 0) := by
    rw [hΩ.param_zero ξ.ω hω]
  rw [hz, driftSum_b_shift hΩ hω _ hup, driftSum_b_shift hΩ hω _ ⟨le_rfl, hL⟩]
  have e0 : (0 : ℤ) - (j : ℤ) = -(j : ℤ) := zero_sub _
  have e1 : (-1 : ℤ) - (j : ℤ) = -(j : ℤ) - 1 := by ring
  rw [e0, e1]

/-- `f(S^{-j}χ) = (b_{t^+} - B_a)(x̃_{-j}^-,
x̃_{-(j+1)}^-)` for `P_+`-almost every `χ` and every `j ≥ 0`. -/
theorem ae_driftObservable_crossBack_iterate_route (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P)
    {Gm Ga Gb : Config → Vertex → Ray}
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {u : Plane} :
    ∀ᵐ ξ ∂(plusMeasure P D Ω u), ∀ j : ℕ,
      driftObservable D ((crossBack D)^[j] ξ) =
        D.b ξ.ω (sideTime D ξ false) (xMinus D ξ (-(j : ℤ))) (xMinus D ξ (-(j : ℤ) - 1)) -
          D.b ξ.ω 0 (xMinus D ξ (-(j : ℤ))) (xMinus D ξ (-(j : ℤ) - 1)) := by
  filter_upwards [ae_crossBack_iterate_orbit_route P hP hD hΩ u,
    driftSum_ae_mem_plusSet hD hΩ u] with ξ horb hmem j
  obtain ⟨-, hω, ht⟩ := plusSet_subset_crossSet Ω u hmem
  obtain ⟨-, hηω, hηt, hx⟩ := horb j
  exact driftSum_observable_iterate hΩ hω ht j (fun k => (hx k).1) hηω hηt

/-- The backward Birkhoff sum telescopes,
`S_N^{(-)}(χ) = (b_{t^+} - B_a)(x̃_0^-, x̃_{-N}^-)`, for `P_+`-almost every `χ` and every `N ≥ 0`. -/
theorem ae_sum_driftObservable_route (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {Gm Ga Gb : Config → Vertex → Ray}
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {u : Plane} :
    ∀ᵐ ξ ∂(plusMeasure P D Ω u), ∀ N : ℕ,
      ∑ j ∈ Finset.range N, driftObservable D ((crossBack D)^[j] ξ) =
        D.b ξ.ω (sideTime D ξ false) (xMinus D ξ 0) (xMinus D ξ (-(N : ℤ))) -
          D.b ξ.ω 0 (xMinus D ξ 0) (xMinus D ξ (-(N : ℤ))) := by
  filter_upwards [ae_driftObservable_crossBack_iterate_route P hP hD hΩ,
    driftSum_ae_mem_plusSet hD hΩ u] with ξ h3 hmem N
  obtain ⟨-, hω, ht⟩ := plusSet_subset_crossSet Ω u hmem
  have hpath := hΩ.path ξ.ω hω
  have hup : sideTime D ξ false ∈ Icc 0 (D.L ξ.ω) := by
    have hs : sideTime D ξ false = D.tUpper ξ.ω ξ.t (Ioo_subset_Icc_self ξ.time_window) := by
      simp [sideTime]
    rw [hs]
    exact Ioo_subset_Icc_self (tLower_tUpper_mem_nodes_route hΩ hω ht).2.1.2
  have hadd1 := hpath.additive _ hup
  have hadd0 := hpath.additive 0 ⟨le_rfl, hpath.length_pos.le⟩
  have hself1 : ∀ x, D.b ξ.ω (sideTime D ξ false) x x = 0 := fun x => by
    have := hadd1 x x x
    linarith
  have hself0 : ∀ x, D.b ξ.ω 0 x x = 0 := fun x => by
    have := hadd0 x x x
    linarith
  induction N with
  | zero => simp [hself1, hself0]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, h3 N, hadd1 (xMinus D ξ 0) (xMinus D ξ (-(N : ℤ)))
      (xMinus D ξ (-((N + 1 : ℕ) : ℤ))), hadd0 (xMinus D ξ 0) (xMinus D ξ (-(N : ℤ)))
      (xMinus D ξ (-((N + 1 : ℕ) : ℤ)))]
    have : -((N + 1 : ℕ) : ℤ) = -(N : ℤ) - 1 := by push_cast; ring
    rw [this]
    ring

end Shift

section Linear

variable {D : VarData}

private theorem driftSum_toPlane_sub (x y : Vertex) : toPlane (x - y) = toPlane x - toPlane y := by
  ext i
  fin_cases i <;> simp [toPlane]

/-- A convergent sequence `n⁻¹ y_n` of reals has `|y_n| ≤ R n` for a natural number `R` and all `n ≥ 1`. -/
private theorem driftSum_exists_nat_bound {y : ℕ → ℝ} {c : ℝ}
    (hy : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * y n) atTop (𝓝 c)) :
    ∃ R : ℕ, ∀ N : ℕ, 1 ≤ N → |y N| ≤ R * N := by
  obtain ⟨C, hC⟩ := (hy.abs).bddAbove_range
  obtain ⟨R, hR⟩ := exists_nat_ge C
  refine ⟨R, fun N hN => ?_⟩
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : |(N : ℝ)⁻¹ * y N| ≤ C := hC ⟨N, rfl⟩
  have h2 : |y N| / N ≤ C := by
    rwa [abs_mul, abs_of_pos (inv_pos.2 hN0), inv_mul_eq_div] at h1
  rw [div_le_iff₀ hN0] at h2
  nlinarith

/-- The confinement `x̃_0^-, x̃_{-N}^- ∈ K_{R N}` from the backward velocity limit of the crossed vertices. -/
theorem driftSum_confinement {ξ : CrossState D} {w : Plane}
    (hneg : Tendsto (fun n : ℕ => ((n : ℝ)⁻¹) • toPlane (xMinus D ξ (-(n : ℤ)))) atTop (𝓝 w)) :
    ∃ R : ℕ, ∀ N : ℕ, 1 ≤ N →
      (|((xMinus D ξ 0).1 : ℝ)| ≤ R * N ∧ |((xMinus D ξ 0).2 : ℝ)| ≤ R * N) ∧
        (|((xMinus D ξ (-(N : ℤ))).1 : ℝ)| ≤ R * N ∧ |((xMinus D ξ (-(N : ℤ))).2 : ℝ)| ≤ R * N) := by
  have h0 : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ((xMinus D ξ (-(n : ℤ))).1 : ℝ)) atTop (𝓝 (w 0)) := by
    have := ((EuclideanSpace.proj (0 : Fin 2)).continuous.tendsto _).comp hneg
    refine this.congr fun n => ?_
    simp [toPlane]
  have h1 : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ((xMinus D ξ (-(n : ℤ))).2 : ℝ)) atTop (𝓝 (w 1)) := by
    have := ((EuclideanSpace.proj (1 : Fin 2)).continuous.tendsto _).comp hneg
    refine this.congr fun n => ?_
    simp [toPlane]
  obtain ⟨R₁, hR₁⟩ := driftSum_exists_nat_bound h0
  obtain ⟨R₂, hR₂⟩ := driftSum_exists_nat_bound h1
  obtain ⟨R₃, hR₃⟩ := exists_nat_ge |((xMinus D ξ 0).1 : ℝ)|
  obtain ⟨R₄, hR₄⟩ := exists_nat_ge |((xMinus D ξ 0).2 : ℝ)|
  refine ⟨R₁ + R₂ + R₃ + R₄, fun N hN => ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hR₁' := hR₁ N hN
  have hR₂' := hR₂ N hN
  have hcast : ((R₁ + R₂ + R₃ + R₄ : ℕ) : ℝ) = R₁ + R₂ + R₃ + R₄ := by push_cast; ring
  rw [hcast]
  have hR₁0 : (0 : ℝ) ≤ R₁ := Nat.cast_nonneg _
  have hR₂0 : (0 : ℝ) ≤ R₂ := Nat.cast_nonneg _
  have hR₃0 : (0 : ℝ) ≤ R₃ := Nat.cast_nonneg _
  have hR₄0 : (0 : ℝ) ≤ R₄ := Nat.cast_nonneg _
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith

/-- The pointwise form of the bound on the drift sum: for a state whose backward crossed vertices have a velocity limit, whose
environment satisfies the linear bounds for `B_a` and `b_u`, and `t' ∈ K(ω)`, `|(b_{t'} - b_0)(x̃_0^-, x̃_{-N}^-)| ≤
|(b - a)(x̃_{-N}^- - x̃_0^-)| + ε N` for all large `N`. -/
theorem driftSum_abs_le_of_linear {a b : Plane →L[ℝ] ℝ} {ξ : CrossState D} {w : Plane} {t' : ℝ}
    (hneg : Tendsto (fun n : ℕ => ((n : ℝ)⁻¹) • toPlane (xMinus D ξ (-(n : ℤ)))) atTop (𝓝 w))
    (h10 : ∀ R : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ x y : Vertex,
      (|(x.1 : ℝ)| ≤ R * n ∧ |(x.2 : ℝ)| ≤ R * n) →
        (|(y.1 : ℝ)| ≤ R * n ∧ |(y.2 : ℝ)| ≤ R * n) →
          |D.b ξ.ω 0 x y - a (toPlane (y - x))| ≤ ε * n)
    (h11 : ∀ R : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ u ∈ D.nodes ξ.ω, ∀ x y : Vertex,
      (|(x.1 : ℝ)| ≤ R * n ∧ |(x.2 : ℝ)| ≤ R * n) →
        (|(y.1 : ℝ)| ≤ R * n ∧ |(y.2 : ℝ)| ≤ R * n) →
          min (a (toPlane (y - x))) (b (toPlane (y - x))) - ε * n ≤ D.b ξ.ω u x y ∧
            D.b ξ.ω u x y ≤ max (a (toPlane (y - x))) (b (toPlane (y - x))) + ε * n)
    (ht' : t' ∈ D.nodes ξ.ω) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      |D.b ξ.ω t' (xMinus D ξ 0) (xMinus D ξ (-(N : ℤ))) -
          D.b ξ.ω 0 (xMinus D ξ 0) (xMinus D ξ (-(N : ℤ)))| ≤
        |(b - a) (toPlane (xMinus D ξ (-(N : ℤ)) - xMinus D ξ 0))| + ε * N := by
  obtain ⟨R, hR⟩ := driftSum_confinement hneg
  have hε2 : 0 < ε / 2 := half_pos hε
  filter_upwards [h10 R (ε / 2) hε2, h11 R (ε / 2) hε2, eventually_ge_atTop 1] with N hN10 hN11 hN
  obtain ⟨hx, hy⟩ := hR N hN
  have e10 := hN10 _ _ hx hy
  obtain ⟨e11a, e11b⟩ := hN11 t' ht' _ _ hx hy
  have hsub : (b - a) (toPlane (xMinus D ξ (-(N : ℤ)) - xMinus D ξ 0)) =
      b (toPlane (xMinus D ξ (-(N : ℤ)) - xMinus D ξ 0)) -
        a (toPlane (xMinus D ξ (-(N : ℤ)) - xMinus D ξ 0)) := rfl
  rw [hsub]
  set W := toPlane (xMinus D ξ (-(N : ℤ)) - xMinus D ξ 0) with hW
  have hNn : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  rw [abs_le] at e10
  have habs := abs_cases (b W - a W)
  rcases le_total (a W) (b W) with hle | hle
  · rw [min_eq_left hle] at e11a
    rw [max_eq_right hle] at e11b
    rw [abs_le]
    constructor <;> nlinarith [e10.1, e10.2, abs_nonneg (b W - a W), le_abs_self (b W - a W),
      neg_abs_le (b W - a W)]
  · rw [min_eq_right hle] at e11a
    rw [max_eq_left hle] at e11b
    rw [abs_le]
    constructor <;> nlinarith [e10.1, e10.2, abs_nonneg (b W - a W), le_abs_self (b W - a W),
      neg_abs_le (b W - a W)]

/-- A real sequence bounded by `|g N| + ε N` for every `ε`, with `N⁻¹ |g N| → 0`, has `N⁻¹ S N → 0`. -/
theorem driftSum_tendsto_div_aux {S g : ℕ → ℝ}
    (hg : Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * |g N|) atTop (𝓝 0))
    (h13 : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, |S N| ≤ |g N| + ε * N) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * S N) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  have hg' := (Metric.tendsto_nhds.1 hg) (ε / 2) hε2
  filter_upwards [h13 (ε / 2) hε2, hg', eventually_ge_atTop 1] with N h1 h2 hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hinv : (0 : ℝ) < (N : ℝ)⁻¹ := inv_pos.2 hN0
  rw [Real.dist_eq, sub_zero] at h2 ⊢
  rw [abs_mul, abs_of_pos hinv]
  rw [abs_of_nonneg (mul_nonneg hinv.le (abs_nonneg _))] at h2
  have h3 : (N : ℝ)⁻¹ * |S N| ≤ (N : ℝ)⁻¹ * |g N| + ε / 2 := by
    calc (N : ℝ)⁻¹ * |S N| ≤ (N : ℝ)⁻¹ * (|g N| + ε / 2 * N) :=
          mul_le_mul_of_nonneg_left h1 hinv.le
      _ = (N : ℝ)⁻¹ * |g N| + ε / 2 := by field_simp
  linarith

/-- The pointwise form of the sublinearity: if `(b - a)(u) = 0`, `x̃_{-N}^- / N → -c u` and the bound on the drift sum holds, then
`N⁻¹ (b_{t'} - b_0)(x̃_0^-, x̃_{-N}^-) → 0`. -/
theorem driftSum_tendsto_div_of_bound {a b : Plane →L[ℝ] ℝ} {ξ : CrossState D} {t' c : ℝ} {u : Plane}
    (hu : (b - a) u = 0)
    (hneg : Tendsto (fun n : ℕ => ((n : ℝ)⁻¹) • toPlane (xMinus D ξ (-(n : ℤ)))) atTop (𝓝 (-(c • u))))
    (h13 : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      |D.b ξ.ω t' (xMinus D ξ 0) (xMinus D ξ (-(N : ℤ))) -
          D.b ξ.ω 0 (xMinus D ξ 0) (xMinus D ξ (-(N : ℤ)))| ≤
        |(b - a) (toPlane (xMinus D ξ (-(N : ℤ)) - xMinus D ξ 0))| + ε * N) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ *
      (D.b ξ.ω t' (xMinus D ξ 0) (xMinus D ξ (-(N : ℤ))) -
        D.b ξ.ω 0 (xMinus D ξ 0) (xMinus D ξ (-(N : ℤ))))) atTop (𝓝 0) := by
  refine driftSum_tendsto_div_aux (g := fun N : ℕ => (b - a) (toPlane (xMinus D ξ (-(N : ℤ)) - xMinus D ξ 0)))
    ?_ h13
  have h1 : Tendsto (fun N : ℕ => (b - a) (((N : ℝ)⁻¹) • toPlane (xMinus D ξ (-(N : ℤ))))) atTop
      (𝓝 ((b - a) (-(c • u)))) := ((b - a).continuous.tendsto _).comp hneg
  have h2 : (b - a) (-(c • u)) = 0 := by
    rw [map_neg, map_smul, hu]
    simp
  rw [h2] at h1
  have h3 : Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * (b - a) (toPlane (xMinus D ξ 0))) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const
      ((b - a) (toPlane (xMinus D ξ 0)))
  have h4 := (h1.sub h3).abs
  rw [sub_zero, abs_zero] at h4
  refine h4.congr fun N => ?_
  rw [map_smul, smul_eq_mul, driftSum_toPlane_sub, map_sub, ← mul_sub, abs_mul,
    abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg N))]

end Linear

/-- `|S_N^{(-)}(χ)| ≤ |(b - a)(x̃_{-N}^- - x̃_0^-)| +
ε N` for all large `N`, for `P_+`-almost every `χ`. -/
theorem ae_abs_driftSum_le_route (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (hGa : IsCanonicalFamily P Ga a) (hGb : IsCanonicalFamily P Gb b) {D : VarData}
    (hD : IsVarParam P Ga Gb D) {G : ContourField} {Ω : Set Config}
    (hΩ : IsContourEvent P Gm Ga Gb D G Ω) {u : Plane} :
    ∀ᵐ ξ ∂(plusMeasure P D Ω u), ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      |D.b ξ.ω (sideTime D ξ false) (xMinus D ξ 0) (xMinus D ξ (-(N : ℤ))) -
          D.b ξ.ω 0 (xMinus D ξ 0) (xMinus D ξ (-(N : ℤ)))| ≤
        |(b - a) (toPlane (xMinus D ξ (-(N : ℤ)) - xMinus D ξ 0))| + ε * N := by
  have hac := map_env_plusMeasure_ac_of_varParam (Ω := Ω) (u := u) P hD
  have hmeasω : Measurable (fun ξ : CrossState D => ξ.ω) := crossMeas_measurable_ω D
  have h10 := ae_of_ae_map hmeasω.aemeasurable
    (hac.ae_le (ae_busemann_zero_linear_route P hGa hD))
  have h11 := ae_of_ae_map hmeasω.aemeasurable
    (hac.ae_le (ae_nodes_segment_route P hP hab hGa hGb hD))
  filter_upwards [h10, h11, driftSum_ae_mem_plusSet hD hΩ u] with ξ h10 h11 hmem ε hε
  obtain ⟨hcs, v, ⟨-, hneg⟩, -⟩ := hmem
  obtain ⟨-, hω, ht⟩ := hcs
  have hs : sideTime D ξ false = D.tUpper ξ.ω ξ.t (Ioo_subset_Icc_self ξ.time_window) := by
    simp [sideTime]
  have hnode : sideTime D ξ false ∈ D.nodes ξ.ω := by
    rw [hs]
    exact (tLower_tUpper_mem_nodes_route hΩ hω ht).2.1.1
  exact driftSum_abs_le_of_linear hneg h10 h11 hnode hε

/-- `N⁻¹ S_N^{(-)}(χ) → 0` for `P_+`-almost every `χ`.
The velocity of a state of `Σ_cross^+` is a positive multiple of `u_J`, so `(b - a)(v) = 0`. -/
theorem ae_tendsto_driftSum_div_route (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {u : Plane} (hu : IsGapDirection μ a b u) :
    ∀ᵐ ξ ∂(plusMeasure P D Ω u), Tendsto (fun N : ℕ => (N : ℝ)⁻¹ *
      (D.b ξ.ω (sideTime D ξ false) (xMinus D ξ 0) (xMinus D ξ (-(N : ℤ))) -
        D.b ξ.ω 0 (xMinus D ξ 0) (xMinus D ξ (-(N : ℤ))))) atTop (𝓝 0) := by
  obtain ⟨ha, hb, -⟩ := gapDirection_apply_eq_route P hP hab hμ hu
  have hu0 : (b - a) u = 0 := by
    rw [sub_apply, ha, hb, sub_self]
  have hac : plusMeasure P D Ω u ≪ crossMeasure P D Ω := cond_absolutelyContinuous
  have hpar := hac.ae_le (ae_crossVelocity_parallel_route P hP hab hGa hGb hD hΩ hμ hu)
  filter_upwards [ae_abs_driftSum_le_route P hP hab hGa hGb hD hΩ, hpar,
    driftSum_ae_mem_plusSet hD hΩ u] with ξ h13 hparξ hmem
  obtain ⟨-, v, hvel, -⟩ := hmem
  have hv := hparξ v hvel
  have hneg : Tendsto (fun n : ℕ => ((n : ℝ)⁻¹) • toPlane (xMinus D ξ (-(n : ℤ)))) atTop
      (𝓝 (-(inner ℝ v u • u))) := by
    rw [← hv]
    exact hvel.2
  exact driftSum_tendsto_div_of_bound hu0 hneg h13

end AhlbergHoffman.A2.PartE
