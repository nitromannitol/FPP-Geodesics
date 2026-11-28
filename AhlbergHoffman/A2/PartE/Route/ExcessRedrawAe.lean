/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartE.Core
public import AhlbergHoffman.A2.PartE.Route.Bridge
public import AhlbergHoffman.A2.PartE.Route.CanonicalDiverge
public import AhlbergHoffman.A2.PartE.Route.LoweringHeavy
public import AhlbergHoffman.A2.PartE.Infra.Excess.UpdateBound
public import AhlbergHoffman.A2.PartD.Route.FusionOld.Pieces

/-!
# Proofs for the redraw of the excess argument

* `exists_excess_heavy_edge_events_route`: the result `exists_eligible_heavy_edges_in_box`
  (the cap `ω_e ≤ M` and the last-visit clause are dropped; `n ≤ k ≤ j`);
* `ae_excess_lowered_canonical_ray_route`: the lowered ray `g = G(ω)(0)` is a ray of `ω' = lowerEdge ω e s`
  (`PartB.Transfer.mem_rays_update_of_edge`) with a Busemann function linear to `r`, and the uniqueness of the canonical ray
  identifies it with `G(ω')(0)` for almost every `ω'`;
* `ae_excessPhi_lowered_le_route`: the per-ray bound of the lowering (`excessLoweredRayExcess_le`, the
  version of `Infra/Excess/UpdateBound` for a ray `g` that is only known to be a ray of `ω`) for the
  canonical ray, which is unchanged by the previous item, and the supremum over the cylinder.
-/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal NNReal

namespace AhlbergHoffman.A2.PartE

open PartB.CornerFlux PartB.CornerFlux.Contour PartD

/-! ### Heavy edge events -/

theorem exists_excess_heavy_edge_events_route (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) :
    ∃ (t δ γ L : ℝ) (C : ℕ → Set Config), 0 < t ∧ 0 < δ ∧ 0 < γ ∧ 0 ≤ L ∧
      (∀ e : Edge, ∀ᵐ ω ∂P, δ < condExp (otherEdges e) P
        ({ω' : Config | (ω' e : ℝ) < t - δ}.indicator fun _ => (1 : ℝ)) ω) ∧
      (∀ n, MeasurableSet (C n)) ∧ Tendsto (fun n => P (C n)) atTop (𝓝 1) ∧
      ∀ (n : ℕ) (ω : Config), ω ∈ C n →
        (∀ x y : Vertex, max |x.1| |x.2| ≤ ((2 * n : ℕ) : ℤ) → max |y.1| |y.2| ≤ ((2 * n : ℕ) : ℤ) →
          ∀ p : grid.Walk x y, p.IsPath → IsGeodesic ω p → (p.length : ℝ) ≤ L * ((2 * n : ℕ) : ℝ)) ∧
        (IsMetricConfig ω → ∀ h ∈ rays ω 0, ∃ F : Finset Edge, γ * n / 2 ≤ (F.card : ℝ) ∧
          ∀ e ∈ F, ¬ PartB.IsBoxEdge n e ∧ PartB.IsBoxEdge (2 * n) e ∧ t < (ω e : ℝ) ∧
            ∃ j, n ≤ j ∧ s(h j, h (j + 1)) = (e : Sym2 Vertex)) := by
  obtain ⟨t, δ, γ, A0, M, L, C, ht, hδ, hγ, hA0, hL, hM, hlow, hC, hlim, hmain⟩ :=
    exists_eligible_heavy_edges_in_box P hP
  refine ⟨t, δ, γ, L, C, ht, hδ, hγ, hL, hlow, hC, hlim, fun n ω hω => ?_⟩
  obtain ⟨hlen, hray⟩ := hmain n ω hω
  refine ⟨hlen, fun hmet h hh => ?_⟩
  obtain ⟨k, hnk, -, F, hF, hFe⟩ := hray hmet h hh
  refine ⟨F, hF, fun e he => ?_⟩
  obtain ⟨h1, h2, h3, -, j, hj, hje⟩ := hFe e he
  exact ⟨h1, h2, h3, j, hnk.trans hj, hje⟩

/-! ### The lowered canonical ray -/

theorem ae_excess_lowered_canonical_ray_route (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {r : Plane →L[ℝ] ℝ} {G : Config → Vertex → Ray}
    (hG : IsCanonicalFamily P G r) :
    ∀ᵐ ω' ∂P, ∀ (ω : Config) (e : Edge) (s : ℝ≥0) (j : ℕ), ω' = lowerEdge ω e s → s ≤ ω e →
      IsMetricConfig ω → G ω 0 ∈ rays ω 0 → BusemannLinearTo ω (G ω 0) r →
      s(G ω 0 j, G ω 0 (j + 1)) = (e : Sym2 Vertex) → G ω' 0 = G ω 0 := by
  filter_upwards [PartD.ae_lowered_ray_eq_canonical_proof P hP hG] with ω' hae ω e s j hω' hs hmet hray
    hlin hj
  have hray' : G ω 0 ∈ rays ω' 0 := by
    subst hω'
    exact PartB.Transfer.mem_rays_update_of_edge hmet hs hray hj
  exact (hae ω e s hω' hs _ hray hray' hlin).symm

/-! ### The lowered excess bound -/

/-- The excess bound after lowering (see `Infra/Excess/UpdateBound`) for a ray `g` of `ω` from `x` through the lowered edge `e`
(at index `i`): if `ω` and `ω^{e → s}` are metric and the excess of every `g m` over every ray of `Cyl_x(P₁; ω)`
is at most `c`, then the excess of every `g m` over every ray of `Cyl_x(P₁; ω^{e → s})` is at most `c - (ω e - s)`.
Only `g ∈ rays ω x` is used, not that `g` is a canonical ray. -/
theorem excessLoweredRayExcess_le {ω : Config} {e : Edge} {s : ℝ≥0} (hω : IsMetricConfig ω)
    (hω' : IsMetricConfig (Function.update ω e s)) (hs : s ≤ ω e) {x : Vertex} {g : Ray}
    (hgray : g ∈ rays ω x) {i : ℕ} (hi : s(g i, g (i + 1)) = (e : Sym2 Vertex)) {P₁ : List Vertex}
    (hle : P₁.length ≤ i) (hne : pathPrefix g P₁.length ≠ P₁) {c : ℝ}
    (hc : ∀ ρ ∈ cyl ω x P₁, ∀ m, rayExcess ω x (g m) ρ ≤ c) :
    ∀ ρ ∈ cyl (Function.update ω e s) x P₁, ∀ m,
      rayExcess (Function.update ω e s) x (g m) ρ ≤ c - ((ω e : ℝ) - s) := by
  have hgray' : g ∈ rays (Function.update ω e s) x :=
    PartB.Transfer.mem_rays_update_of_edge hω hs hgray hi
  intro ρ hρ m
  obtain ⟨hρω, hT⟩ := cyl_update_subset_of_far_edge hω hω' hs hgray hi hle hne ρ hρ
  have hρ' : ρ ∈ rays (Function.update ω e s) x := hρ.1
  set d : ℝ := (ω e : ℝ) - s with hd
  have hev := PartB.Transfer.eventually_passageTime_gt hω hgray
    ((c + d) / 2 + passageTime ω x (g (i + 1)))
  obtain ⟨M, hMgt, hMge⟩ := (hev.and (eventually_ge_atTop (max m (i + 1)))).exists
  have hmM : m ≤ M := (le_max_left _ _).trans hMge
  have hiM : i + 1 ≤ M := (le_max_right _ _).trans hMge
  have hadd := R418.passageTime_ray_add hgray (Nat.zero_le (i + 1)) hiM
  rw [hgray.1] at hadd
  have hsmall : rayExcess ω x (g M) ρ + d < 2 * passageTime ω (g (i + 1)) (g M) := by
    have h1 := hc ρ hρω M
    linarith
  have hS8c := rayExcess_update_eq_sub hω hω' hs hgray hi hρω.1 hρ' hT hiM hsmall
  have hmono := rayExcess_mono_along_ray hgray' hρ' hmM
  have h2 := hc ρ hρω M
  simp only at hmono
  linarith

theorem ae_excessPhi_lowered_le_route (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {r : Plane →L[ℝ] ℝ} {G : Config → Vertex → Ray} (hG : IsCanonicalFamily P G r)
    (P₁ : List Vertex) :
    ∀ᵐ ω' ∂P, ∀ (ω : Config) (e : Edge) (s : ℝ≥0) (j : ℕ) (c : ℝ), ω' = lowerEdge ω e s →
      s ≤ ω e → IsMetricConfig ω → G ω 0 ∈ rays ω 0 → BusemannLinearTo ω (G ω 0) r →
      s(G ω 0 j, G ω 0 (j + 1)) = (e : Sym2 Vertex) → P₁.length ≤ j →
      pathPrefix (G ω 0) P₁.length ≠ P₁ → excessPhi G ω 0 P₁ ≤ (c : EReal) →
      excessPhi G ω' 0 P₁ ≤ ((c - ((ω e : ℝ) - s) : ℝ) : EReal) := by
  obtain ⟨Ω₀, -, hΩ₀, hgood⟩ := exists_isFixedSlopeGood_set P hP hG
  filter_upwards [hΩ₀, ae_excess_lowered_canonical_ray_route P hP hG] with ω' hω'mem hcanon
    ω e s j c hω' hs hmet hray hlin hj hle hne hΦ
  have hG' : G ω' 0 = G ω 0 := hcanon ω e s j hω' hs hmet hray hlin hj
  have hmet' : IsMetricConfig (Function.update ω e s) := by have := (hgood ω' hω'mem).1; rwa [hω'] at this
  have hc : ∀ ρ ∈ cyl ω 0 P₁, ∀ m, rayExcess ω 0 (G ω 0 m) ρ ≤ c := by
    intro ρ hρ m
    have h1 : ((rayExcess ω 0 (G ω 0 m) ρ : ℝ) : EReal) ≤ excessPhi G ω 0 P₁ := by
      rw [excessPhi_eq_iSup_rayExcess]
      exact le_iSup_of_le m (le_iSup_of_le ρ (le_iSup_of_le hρ le_rfl))
    exact EReal.coe_le_coe_iff.1 (h1.trans hΦ)
  have hb := excessLoweredRayExcess_le hmet hmet' hs hray hj hle hne hc
  have hupd : ω' = Function.update ω e s := hω'
  subst hupd
  rw [excessPhi_eq_iSup_rayExcess, hG']
  exact iSup_le fun m => iSup_le fun ρ => iSup_le fun hρ => EReal.coe_le_coe_iff.2 (hb ρ hρ m)

end AhlbergHoffman.A2.PartE
