/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R418.Basic.Family
public import AhlbergHoffman.R418.Basic.Directed
public import AhlbergHoffman.R418.Cshape.Main
public import AhlbergHoffman.R418.Rayb.Supporting

/-!
# The existence proposition: calibrated graphs give directed geodesic rays

Deterministic statements, for one configuration:

* `isRay_forwardPath`: if a successor map points to neighbours, and an additive cocycle dominated
  by `T` equals the weight on every arrow, every forward path is a geodesic ray calibrated by the
  cocycle (a directed cycle would have positive total cost but zero cocycle sum, and every directed
  segment has cost equal to its cocycle increment and hence to the passage time);
* `isDirectedIn_of_calibrated`: a ray calibrated by an additive cocycle with
  `b(0, z) = ρ(z) + o(|z|)` is directed in `S_ρ` (with the shape estimate at its root). This does
  not need to identify `b` with the Busemann function of the ray.
-/

@[expose] public section

open MeasureTheory Filter Set Metric
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.R418.Exist

/-- The cost of a segment of a nearest-neighbour path. -/
theorem walkCost_raySegment (ω : Config) (g : ℕ → ℤ × ℤ) (hg : ∀ k, grid.Adj (g k) (g (k + 1)))
    (i n : ℕ) : (walkCost ω (raySegment g hg i n) : ℝ) =
      ∑ k ∈ Finset.range n, (ω ⟨s(g (i + k), g (i + k + 1)), hg (i + k)⟩ : ℝ) := by
  induction n with
  | zero => simp [raySegment, walkCost]
  | succ n ih =>
    rw [raySegment, SimpleGraph.Walk.concat_eq_append, Glue.walkCost_append, NNReal.coe_add, ih,
      Finset.sum_range_succ]
    simp [walkCost]
    rfl

/-- Forward paths of a calibrated successor map are geodesic rays, calibrated by the cocycle. -/
theorem isRay_forwardPath {ω : Config} {s : ℤ × ℤ → ℤ × ℤ} {b : ℤ × ℤ → ℤ × ℤ → ℝ}
    (hadj : ∀ y, grid.Adj y (s y)) (hcal : ∀ y, b y (s y) = ω ⟨s(y, s y), hadj y⟩)
    (hadd : ∀ x y w, b x w = b x y + b y w) (hdom : ∀ x y, b x y ≤ passageTime ω x y)
    (x : ℤ × ℤ) :
    IsRay ω (forwardPath s x) ∧ ∀ i n, b (forwardPath s x i) (forwardPath s x (i + n)) =
      passageTime ω (forwardPath s x i) (forwardPath s x (i + n)) := by
  set g := forwardPath s x with hgdef
  have hgs : ∀ k, g (k + 1) = s (g k) := fun k => forwardPath_succ s x k
  have hg : ∀ k, grid.Adj (g k) (g (k + 1)) := fun k => by rw [hgs]; exact hadj (g k)
  have hstep : ∀ k, (ω ⟨s(g k, g (k + 1)), hg k⟩ : ℝ) = b (g k) (g (k + 1)) := by
    intro k
    have h := hcal (g k)
    have e : (⟨s(g k, g (k + 1)), hg k⟩ : Edge) = ⟨s(g k, s (g k)), hadj (g k)⟩ := by
      apply Subtype.ext; simp only [hgs]
    rw [e, ← h, hgs]
  have hsum : ∀ i n, (walkCost ω (raySegment g hg i n) : ℝ) = b (g i) (g (i + n)) := by
    intro i n
    rw [walkCost_raySegment]
    induction n with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, add_zero]
      have := hadd (g i) (g i) (g i)
      linarith
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, hstep, ← add_assoc, ← hadd]
  have hgeo : ∀ i n, (walkCost ω (raySegment g hg i n) : ℝ) = passageTime ω (g i) (g (i + n)) := by
    intro i n
    refine le_antisymm ?_ (by exact_mod_cast Glue.passageTime_le ω _)
    rw [hsum]; exact hdom _ _
  refine ⟨⟨hg, fun i n => ?_⟩, fun i n => (hsum i n).symm.trans (hgeo i n)⟩
  exact_mod_cast hgeo i n

variable {μ : PlaneNorm} {ρ : Plane →L[ℝ] ℝ}

/-- Points of the unit circle on which `μ - ρ` is small are near the contact arc. -/
theorem tendsto_nhdsSet_contactArc (hρ : IsSupporting μ ρ) {u : ℕ → Plane}
    (hu : ∀ᶠ n in atTop, ‖u n‖ = 1) (h : Tendsto (fun n => μ.1 (u n) - ρ (u n)) atTop (𝓝 0)) :
    Tendsto u atTop (𝓝ˢ (contactArc μ ρ)) := by
  refine (hasBasis_nhdsSet _).tendsto_right_iff.2 fun U ⟨hUo, hSU⟩ => ?_
  set K := sphere (0 : Plane) 1 \ U with hK
  have hKc : IsCompact K := (isCompact_sphere 0 1).diff hUo
  rcases K.eq_empty_or_nonempty with hKe | hKne
  · filter_upwards [hu] with n hn
    by_contra hnU
    have : u n ∈ K := ⟨by simpa using hn, hnU⟩
    rw [hKe] at this
    exact this
  have hcont : Continuous fun v : Plane => μ.1 v - ρ v :=
    (Convex.continuous_seminorm μ.1).sub ρ.continuous
  obtain ⟨v₀, hv₀K, hmin⟩ := hKc.exists_isMinOn hKne hcont.continuousOn
  have hpos : 0 < μ.1 v₀ - ρ v₀ := by
    have hle := Convex.IsSupporting.le μ.2 hρ v₀
    rcases hle.lt_or_eq with hlt | heq
    · linarith
    · exfalso
      exact hv₀K.2 (hSU ⟨by simpa using hv₀K.1, heq.symm⟩)
  filter_upwards [hu, h.eventually (gt_mem_nhds hpos)] with n hn hsmall
  by_contra hnU
  have hnK : u n ∈ K := ⟨by simpa using hn, hnU⟩
  have := isMinOn_iff.1 hmin _ hnK
  linarith

/-- **Directedness of calibrated rays.** -/
theorem isDirectedIn_of_calibrated {ω : Config} (hU : UniformShape μ ω) (hρ : IsSupporting μ ρ)
    {g : ℕ → ℤ × ℤ} (hinj : Function.Injective g) {b : ℤ × ℤ → ℤ × ℤ → ℝ}
    (hadd : ∀ x y w, b x w = b x y + b y w)
    (hcal : ∀ n, b (g 0) (g n) = passageTime ω (g 0) (g n)) (hlin : AsympLinearTo (b 0) ρ) :
    IsDirectedIn (contactArc μ ρ) g := by
  have hesc : Tendsto g atTop cofinite := by
    have := hinj.tendsto_cofinite
    rwa [Nat.cofinite_eq_atTop] at this
  refine ⟨hesc, tendsto_nhdsSet_contactArc hρ ?_ ?_⟩
  · filter_upwards [hesc.eventually (Filter.eventually_cofinite_ne (0 : ℤ × ℤ))] with n hn
    rw [unitDir, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (Shape.toPlane_ne_zero hn))]
  -- `0 ≤ (μ - ρ)(g n / |g n|) → 0`
  set x := g 0 with hx
  have hnorm := Shape.tendsto_norm_toPlane_cofinite.comp hesc
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨K₁, hK₁0, hK₁⟩ := exists_bound_of_tendsto (f := fun z => b 0 z - ρ (toPlane z)) hlin
    (half_pos (half_pos hδ))
  obtain ⟨K₂, hK₂0, hK₂⟩ := hU (δ / 8) (by positivity)
  set c := |b 0 x| + μ.1 (toPlane x) + δ / 8 * ‖toPlane x‖ + K₁ + K₂ with hc
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((hnorm.eventually (eventually_gt_atTop (4 * c / δ))).and
    (hnorm.eventually (eventually_gt_atTop 0)))
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨h1, h0⟩ := hN n hn
  set y := g n with hy
  set r := ‖toPlane y‖ with hr
  have hr0 : 0 < r := h0
  have hunit : unitDir y = r⁻¹ • toPlane y := rfl
  have hμρ : μ.1 (unitDir y) - ρ (unitDir y) = (μ.1 (toPlane y) - ρ (toPlane y)) / r := by
    rw [hunit, map_smul_eq_mul, map_smul, smul_eq_mul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 hr0)]
    field_simp
  have hge : 0 ≤ μ.1 (toPlane y) - ρ (toPlane y) := by
    linarith [Convex.IsSupporting.le μ.2 hρ (toPlane y)]
  -- the upper bound
  have e1 : b x y = passageTime ω x y := hcal n
  have e2 : b 0 y = b 0 x + b x y := hadd 0 x y
  have e3 := hK₁ y
  have e4 := hK₂ x y
  have e5 : μ.1 (toPlane y) ≤ μ.1 (toPlane y - toPlane x) + μ.1 (toPlane x) := by
    have := map_add_le_add μ.1 (toPlane y - toPlane x) (toPlane x)
    rwa [sub_add_cancel] at this
  rw [abs_le] at e3 e4
  have hc0 : 0 ≤ c := by
    have := apply_nonneg μ.1 (toPlane x)
    have := abs_nonneg (b 0 x)
    have := norm_nonneg (toPlane x)
    positivity
  have hup : μ.1 (toPlane y) - ρ (toPlane y) ≤ 3 * δ / 8 * r + c := by
    have := neg_abs_le (b 0 x)
    linarith
  rw [Real.dist_eq, sub_zero, hμρ, abs_of_nonneg (div_nonneg hge hr0.le), div_lt_iff₀ hr0]
  rw [div_lt_iff₀ hδ] at h1
  have h1' : 4 * c < r * δ := h1
  linarith

end AhlbergHoffman.R418.Exist
