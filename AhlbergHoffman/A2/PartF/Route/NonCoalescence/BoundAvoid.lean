/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.NonCoalescence
public import AhlbergHoffman.R418.Basic.Geodesic
public import AhlbergHoffman.Infra.RayGlue

/-!
# The non-coalescence bound: the geodesics to far vertices avoid an initial segment

* `Route.F455`: if for arbitrarily large `r` some geodesic from `z` to `g_r`
  met `g[0, m]`, one index `k ≤ m` would occur for infinitely many `r`; passage times add along the two geodesics
  through `g_k`, so `T(z, g_r) - T(x₂, g_r) = T(z, g_k) - T(x₂, g_k)` for these `r`; the Busemann limit gives
  `T(z, g_k) = T(x₂, g_k) - B₂(x₂, z)`, hence `B₂(x₂, z) ≤ T(x₂, g_k) ≤ C_m`, which contradicts the choice of `z`.
-/

@[expose] public section

open Filter Set
open scoped Topology NNReal

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux

namespace NonCoalescenceAux

/-- Passage times add along a geodesic walk through one of its vertices. -/
theorem passageTime_add_of_isGeodesic_of_mem_support {ω : Config} {a b u : Vertex} {p : grid.Walk a b}
    (hp : IsGeodesic ω p) (hu : u ∈ p.support) :
    (passageTime ω a b : ℝ) = passageTime ω a u + passageTime ω u b := by
  refine le_antisymm (R418.passageTime_tri ω a u b) ?_
  have h1 : (passageTime ω a u : ℝ) ≤ walkCost ω (p.takeUntil u hu) := by
    exact_mod_cast Glue.passageTime_le ω (p.takeUntil u hu)
  have h2 : (passageTime ω u b : ℝ) ≤ walkCost ω (p.dropUntil u hu) := by
    exact_mod_cast Glue.passageTime_le ω (p.dropUntil u hu)
  have h3 : walkCost ω p = walkCost ω (p.takeUntil u hu) + walkCost ω (p.dropUntil u hu) := by
    conv_lhs => rw [← p.take_spec hu]
    rw [Glue.walkCost_append]
  have h4 : (passageTime ω a b : ℝ) = walkCost ω p := by
    exact_mod_cast hp.symm
  have h5 : (walkCost ω p : ℝ) = walkCost ω (p.takeUntil u hu) + walkCost ω (p.dropUntil u hu) := by
    exact_mod_cast h3
  linarith

/-- If a sequence tends to `L` and equals `c` for arbitrarily large indices, then `L = c`. -/
theorem eq_of_tendsto_of_frequently_eq {f : ℕ → ℝ} {L c : ℝ} (hf : Tendsto f atTop (𝓝 L))
    (hfreq : ∃ᶠ r in atTop, f r = c) : L = c := by
  by_contra hne
  obtain ⟨r, hr, hr'⟩ := (hfreq.and_eventually (hf.eventually_ne hne)).exists
  exact hr' hr

end NonCoalescenceAux

/-- **Avoidance**: the geodesics from `z` to far vertices of `g` avoid `g[0, m]`. -/
theorem Route.F455 : Stmt.F455 := by
  intro ω x₂ g hg B₂ hB m Cm hCm x₁ z hz₁ hz₂
  by_contra hcon
  push Not at hcon
  obtain ⟨k, hkm, hkfreq⟩ : ∃ k ≤ m, ∃ᶠ r in atTop,
      ∃ p : grid.Walk z (g r), IsGeodesic ω p ∧ g k ∈ p.support := by
    by_contra hno
    have hall : ∀ k ∈ Finset.range (m + 1), ∀ᶠ r in atTop,
        ¬ ∃ p : grid.Walk z (g r), IsGeodesic ω p ∧ g k ∈ p.support := fun k hk =>
      not_frequently.1 fun h => hno ⟨k, Nat.lt_succ_iff.1 (Finset.mem_range.1 hk), h⟩
    obtain ⟨R, hR⟩ := eventually_atTop.1 (Filter.eventually_all_finset _ |>.2 hall)
    obtain ⟨r, hr, p, hp, hgeo, k, hk, hkp⟩ := hcon R
    exact hR r hr k (Finset.mem_range.2 (Nat.lt_succ_of_le hk)) ⟨p, hgeo, hkp⟩
  have hfreq : ∃ᶠ r in atTop, (passageTime ω z (g r) : ℝ) - passageTime ω x₂ (g r) =
      (passageTime ω z (g k) : ℝ) - passageTime ω x₂ (g k) := by
    refine (hkfreq.and_eventually (eventually_ge_atTop k)).mono ?_
    rintro r ⟨⟨p, hpgeo, hkp⟩, hkr⟩
    have h1 := NonCoalescenceAux.passageTime_add_of_isGeodesic_of_mem_support hpgeo hkp
    have h2 := R418.passageTime_ray_add hg (Nat.zero_le k) hkr
    rw [hg.1] at h2
    linarith
  have hlim := NonCoalescenceAux.eq_of_tendsto_of_frequently_eq (hB z x₂) hfreq
  have hanti : B₂ x₂ z = -B₂ z x₂ := by
    refine tendsto_nhds_unique (hB x₂ z) ?_
    simpa only [neg_sub] using (hB z x₂).neg
  have hnn : (0 : ℝ) ≤ passageTime ω z (g k) := NNReal.coe_nonneg _
  have hCk := hCm k hkm
  linarith
