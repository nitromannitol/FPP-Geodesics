/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.AssumptionA1
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.BiDir
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsBigeodesic
public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Ordinary.Core.Law
public import AhlbergHoffman.Ordinary.Core.Terminal
public import AhlbergHoffman.Ordinary.Core.Excess

/-!
# A ray whose directions lie in a contact tends to it

Source: Part I, Sections 9 and 11 (a ray of slope f has vertices tending to S_f; its Busemann differences are therefore pointwise subsequential limits of ordinary differences at that contact).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **A ray whose directions lie in a contact tends to it** (Part I, Sections 9 and 11). If an injective path `g` has all
its accumulation directions in the contact of a form `ρ`, then `|g n| → ∞` and `dist(ĝ n, S_ρ) → 0`; and the Busemann
function of `g`, if any, is an ordinary limit of passage-time differences at that contact. -/
theorem tendsto_toContact_of_dir_subset (ω : Config) (μ : PlaneNorm) (ρ : Plane →L[ℝ] ℝ) (g : ℕ → ℤ × ℤ)
    (hg : Function.Injective g) (hdir : dir g ⊆ contactArc μ ρ) :
    Tendsto g atTop (toContact (contactArc μ ρ)) ∧
      ∀ B : ℤ × ℤ → ℤ × ℤ → ℝ, IsBusemann ω g B → IsContactLimit ω (contactArc μ ρ) B := by
  have hcof : Tendsto g atTop cofinite := by
    simpa only [Nat.cofinite_eq_atTop] using hg.tendsto_cofinite
  have hsphere : ∀ᶠ n in atTop, unitDir (g n) ∈ Metric.sphere (0 : Plane) 1 := by
    filter_upwards [hcof.eventually (Filter.eventually_cofinite_ne 0)] with n hn
    have hne : toPlane (g n) ≠ 0 := by
      intro h
      apply hn
      have h0 := congrArg (fun v : Plane => v 0) h
      have h1 := congrArg (fun v : Plane => v 1) h
      simp [toPlane] at h0 h1
      exact Prod.ext h0 h1
    rw [mem_sphere_zero_iff_norm, unitDir, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hne)]
  have hcontact : Tendsto (fun n => unitDir (g n)) atTop (𝓝ˢ (contactArc μ ρ)) :=
    (isCompact_sphere (0 : Plane) 1).tendsto_nhdsSet_of_mapClusterPt hsphere
      (fun u hu hc => hdir ⟨mem_sphere_zero_iff_norm.1 hu, hc⟩)
  have ht : Tendsto g atTop (toContact (contactArc μ ρ)) :=
    tendsto_inf.2 ⟨hcof, tendsto_comap_iff.2 hcontact⟩
  exact ⟨ht, fun B hB => ⟨g, ht, hB⟩⟩

end AhlbergHoffman.Ordinary
