/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartE.Core
public import AhlbergHoffman.A2.PartB.Obligations.Corner
public import AhlbergHoffman.A2.PartB.CornerFlux.Variation.Closure

/-!
# The linear bounds for `B_a` and for the node cocycles `b_u`

First step of the gap-emptiness theorem.

* `driftLinear_box_bound`: a cocycle `B` with `B(0, y) = c(y) + o(|y|)` as `|y| → ∞` satisfies
  `|B(x, y) - c(y - x)| ≤ ε n` uniformly for `x, y` in the box of size `R n`, for large `n`.
* `ae_busemann_zero_linear_route`: `b_0` is the Busemann function of `G_a(0)`, which is linear to `a`
  (the second clause of `IsCanonicalFamily`), so the box bound applies.
* `driftLinear_coordinate_continuousOn`: `t ↦ b_t(x, y)` is continuous on `[0, 𝔏]` (edge Lipschitz bounds).
* `ae_nodes_segment_route`: the segment bound holds for the Busemann functions of the rays of
  `𝒪_J` (`PartB.ae_gap_segment`), hence for `b_{τ n}`; the set of parameters `t ∈ [0, 𝔏]` for which it holds at fixed
  `n, x, y` is closed, and `K(ω) = cl V(𝒯)` lies in the closure of `{τ n}` (the parameters `0` and `𝔏` are
  accumulation points of the interior parameters).
-/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology

namespace AhlbergHoffman.A2.PartE

open PartB.CornerFlux PartB.CornerFlux.Contour PartD

private theorem driftLinear_toPlane_sub (a b : Vertex) : toPlane (a - b) = toPlane a - toPlane b := by
  ext i
  fin_cases i <;> simp [toPlane]

private theorem driftLinear_norm_toPlane_le {x : Vertex} {c : ℝ} (h1 : |(x.1 : ℝ)| ≤ c)
    (h2 : |(x.2 : ℝ)| ≤ c) : ‖toPlane x‖ ≤ 2 * c := by
  have hnorm : ‖toPlane x‖ ^ 2 = (x.1 : ℝ) ^ 2 + (x.2 : ℝ) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp [toPlane]
  have h1' := abs_nonneg (x.1 : ℝ)
  have h2' := abs_nonneg (x.2 : ℝ)
  nlinarith only [hnorm, sq_abs (x.1 : ℝ), sq_abs (x.2 : ℝ), norm_nonneg (toPlane x), h1, h2, h1', h2',
    mul_nonneg h1' h2']

/-- A cocycle that is linear to `c` at the root `0` is linear to `c` uniformly on boxes: for every `R` and `ε > 0`
and all large `n`, `|B(x, y) - c(y - x)| ≤ ε n` for `x, y` in the box of size `R n`. -/
theorem driftLinear_box_bound {B : Cocycle} {c : Plane →L[ℝ] ℝ} (hadd : Additive B)
    (hlin : Tendsto (fun y : Vertex => |B 0 y - c (toPlane y)| / ‖toPlane y‖) cofinite (𝓝 0))
    (R : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ x y : Vertex,
      (|(x.1 : ℝ)| ≤ R * n ∧ |(x.2 : ℝ)| ≤ R * n) →
        (|(y.1 : ℝ)| ≤ R * n ∧ |(y.2 : ℝ)| ≤ R * n) →
          |B x y - c (toPlane (y - x))| ≤ ε * n := by
  set δ : ℝ := ε / (8 * ((R : ℝ) + 1)) with hδdef
  have hR1 : (0 : ℝ) < (R : ℝ) + 1 := by positivity
  have hδ : 0 < δ := by positivity
  have hev : ∀ᶠ y in cofinite, |B 0 y - c (toPlane y)| ≤ δ * ‖toPlane y‖ := by
    have h1 : ∀ᶠ y in cofinite, |B 0 y - c (toPlane y)| / ‖toPlane y‖ < δ :=
      hlin.eventually (gt_mem_nhds hδ)
    have h2 : ∀ᶠ y in cofinite, (1 : ℝ) ≤ ‖toPlane y‖ :=
      Shape.tendsto_norm_toPlane_cofinite.eventually_ge_atTop 1
    filter_upwards [h1, h2] with y hy1 hy2
    have hpos : 0 < ‖toPlane y‖ := lt_of_lt_of_le one_pos hy2
    have := (div_lt_iff₀ hpos).1 hy1
    linarith
  have hfin : {y : Vertex | ¬ |B 0 y - c (toPlane y)| ≤ δ * ‖toPlane y‖}.Finite :=
    Filter.eventually_cofinite.1 hev
  set C : ℝ := ∑ y ∈ hfin.toFinset, |B 0 y - c (toPlane y)| with hCdef
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hpt : ∀ y : Vertex, |B 0 y - c (toPlane y)| ≤ δ * ‖toPlane y‖ + C := by
    intro y
    by_cases hy : |B 0 y - c (toPlane y)| ≤ δ * ‖toPlane y‖
    · have : 0 ≤ δ * ‖toPlane y‖ := by positivity
      linarith
    · have hmem : y ∈ hfin.toFinset := by simpa using hy
      have : |B 0 y - c (toPlane y)| ≤ C :=
        Finset.single_le_sum (f := fun y => |B 0 y - c (toPlane y)|) (fun _ _ => abs_nonneg _) hmem
      have : 0 ≤ δ * ‖toPlane y‖ := by positivity
      linarith
  filter_upwards [eventually_ge_atTop ⌈4 * C / ε⌉₊] with n hn x y hx hy
  have hn' : 4 * C / ε ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn)
  have hCn : 2 * C ≤ ε * n / 2 := by
    have := (div_le_iff₀ hε).1 hn'
    linarith
  have hnx : ‖toPlane x‖ ≤ 2 * (R * n) := driftLinear_norm_toPlane_le hx.1 hx.2
  have hny : ‖toPlane y‖ ≤ 2 * (R * n) := driftLinear_norm_toPlane_le hy.1 hy.2
  have hxy : B x y = B 0 y - B 0 x := by
    have := hadd 0 x y
    linarith
  have hlinsub : c (toPlane (y - x)) = c (toPlane y) - c (toPlane x) := by
    rw [driftLinear_toPlane_sub, map_sub]
  have heq : B x y - c (toPlane (y - x)) =
      (B 0 y - c (toPlane y)) - (B 0 x - c (toPlane x)) := by
    rw [hxy, hlinsub]; ring
  have hbound : |B x y - c (toPlane (y - x))| ≤
      δ * ‖toPlane y‖ + C + (δ * ‖toPlane x‖ + C) := by
    rw [heq]
    exact (abs_sub _ _).trans (add_le_add (hpt y) (hpt x))
  have hδR : δ * (4 * (R * n)) ≤ ε * n / 2 := by
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
    have : δ * (4 * (R * n)) = ε * n * (R / (2 * ((R : ℝ) + 1))) := by
      rw [hδdef]; field_simp; ring
    rw [this]
    have hq : (R : ℝ) / (2 * ((R : ℝ) + 1)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have : 0 ≤ ε * n := by positivity
    nlinarith
  have hsum : δ * ‖toPlane y‖ + δ * ‖toPlane x‖ ≤ δ * (4 * (R * n)) := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith) hδ.le
  linarith

/-- **Linearity of `B_a = b_0`:**
the Busemann function `B_a = b_0` of `G_a` is linear to `a`, uniformly on boxes: almost surely, for every `R` and
`ε > 0`, for all large `n` and all `x, y ∈ K_{Rn}`, `|b_0(x, y) - a(y - x)| ≤ ε n`. -/
theorem ae_busemann_zero_linear_route (P : Measure Config) [IsProbabilityMeasure P]
    {a : Plane →L[ℝ] ℝ} {Ga Gb : Config → Vertex → Ray}
    (hGa : IsCanonicalFamily P Ga a)
    {D : VarData} (hD : IsVarParam P Ga Gb D) :
    ∀ᵐ ω ∂P, ∀ R : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ x y : Vertex,
      (|(x.1 : ℝ)| ≤ R * n ∧ |(x.2 : ℝ)| ≤ R * n) →
        (|(y.1 : ℝ)| ≤ R * n ∧ |(y.2 : ℝ)| ≤ R * n) →
          |D.b ω 0 x y - a (toPlane (y - x))| ≤ ε * n := by
  filter_upwards [hD.path, hGa.2] with ω hpath hlin R ε hε
  obtain ⟨B, hB, hlinB⟩ := hlin
  have hBa : D.b ω 0 = B := by
    funext x y
    exact tendsto_nhds_unique (hpath.left_busemann x y) (hB x y)
  have hadd : Additive (D.b ω 0) :=
    hpath.additive 0 ⟨le_rfl, hpath.length_pos.le⟩
  rw [hBa] at hadd ⊢
  exact driftLinear_box_bound hadd hlinB R hε

/-- The coordinates `t ↦ b_t(x, y)` of the variation path are continuous on `[0, 𝔏]`. -/
theorem driftLinear_coordinate_continuousOn {ω : Config} {Ga Gb : Config → Vertex → Ray} {L : ℝ}
    {B : ℝ → Cocycle} {τ : ℕ → ℝ} {σ : ℕ → Ray} {Ba Bb : Cocycle}
    (h : VariationPath ω Ga Gb L B τ σ Ba Bb) (x y : Vertex) :
    ContinuousOn (fun t => B t x y) (Icc 0 L) := by
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_coordinate (s := Icc 0 L) h.additive
    (fun e u v hu hv => h.edge_lipschitz e u v hu hv) x y
  exact hK.continuousOn

/-- The nodes `K(ω) = cl V(𝒯)` lie in the closure of the parameters of the interior rays: the parameters `0` and `𝔏`
are accumulation points of them. -/
theorem driftLinear_nodes_subset_closure {ω : Config} {Ga Gb : Config → Vertex → Ray} {L : ℝ}
    {B : ℝ → Cocycle} {τ : ℕ → ℝ} {σ : ℕ → Ray} {Ba Bb : Cocycle}
    (h : VariationPath ω Ga Gb L B τ σ Ba Bb) :
    closure (insert 0 (insert L (range τ))) ⊆ closure (range τ) := by
  refine closure_minimal ?_ isClosed_closure
  intro t ht
  rcases ht with rfl | rfl | ht
  · exact h.lower_param_mem
  · exact h.upper_param_mem
  · exact subset_closure ht

/-- **The segment bound for `b_u`:** the segment bound
extends from the rays of `𝒪_J` to the interpolating cocycles `b_u` for every `u ∈ K(ω)`
(`D.nodes`): almost surely, for every `R` and `ε > 0`, for all large `n`, every `u ∈ K(ω)` and all `x, y ∈ K_{Rn}`,
`min(a, b)(y - x) - ε n ≤ b_u(x, y) ≤ max(a, b)(y - x) + ε n`. -/
theorem ae_nodes_segment_route (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Ga Gb : Config → Vertex → Ray}
    (hGa : IsCanonicalFamily P Ga a) (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) :
    ∀ᵐ ω ∂P, ∀ R : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ u ∈ D.nodes ω, ∀ x y : Vertex,
      (|(x.1 : ℝ)| ≤ R * n ∧ |(x.2 : ℝ)| ≤ R * n) →
        (|(y.1 : ℝ)| ≤ R * n ∧ |(y.2 : ℝ)| ≤ R * n) →
          min (a (toPlane (y - x))) (b (toPlane (y - x))) - ε * n ≤ D.b ω u x y ∧
            D.b ω u x y ≤ max (a (toPlane (y - x))) (b (toPlane (y - x))) + ε * n := by
  have hseg : ∀ᵐ ω ∂P, ∀ R : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ x₀ : Vertex, ∀ g ∈ rays ω x₀,
      EndsCCW (Ga ω x₀) g (Gb ω x₀) → ∀ B : Cocycle, IsBusemann ω g B →
        ∀ x y : Vertex, (|(x.1 : ℝ)| ≤ R * n ∧ |(x.2 : ℝ)| ≤ R * n) →
          (|(y.1 : ℝ)| ≤ R * n ∧ |(y.2 : ℝ)| ≤ R * n) →
            min (a (toPlane (y - x))) (b (toPlane (y - x))) - ε * n ≤ B x y ∧
              B x y ≤ max (a (toPlane (y - x))) (b (toPlane (y - x))) + ε * n :=
    ae_all_iff.2 fun R => PartB.ae_gap_segment P hP hab hGa hGb (R : ℝ)
  filter_upwards [hD.path, hseg] with ω hpath hsegω R ε hε
  filter_upwards [hsegω R ε hε] with n hn u hu x y hx hy
  set lo : ℝ := min (a (toPlane (y - x))) (b (toPlane (y - x))) - ε * n with hlo
  set hi : ℝ := max (a (toPlane (y - x))) (b (toPlane (y - x))) + ε * n with hhi
  set S : Set ℝ := Icc 0 (D.L ω) ∩ (fun t => D.b ω t x y) ⁻¹' Icc lo hi with hS
  have hSclosed : IsClosed S :=
    (driftLinear_coordinate_continuousOn hpath x y).preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_Icc
  have hrange : range (D.τ ω) ⊆ S := by
    rintro _ ⟨k, rfl⟩
    obtain ⟨⟨hk0, hkL⟩, hint⟩ := hpath.selected_interior k
    obtain ⟨C, hC, hBC⟩ := hpath.selected_busemann k
    obtain ⟨h1, h2⟩ := hn _ _ hint.1 hint.2 C hC x y hx hy
    refine ⟨⟨hk0.le, hkL.le⟩, ?_⟩
    show D.b ω (D.τ ω k) x y ∈ Icc lo hi
    rw [hBC]
    exact ⟨h1, h2⟩
  have hclosure : closure (range (D.τ ω)) ⊆ S := hSclosed.closure_subset_iff.2 hrange
  have hu' : u ∈ S := hclosure (driftLinear_nodes_subset_closure hpath hu)
  exact hu'.2
