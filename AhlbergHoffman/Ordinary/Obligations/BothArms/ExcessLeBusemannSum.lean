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
import AhlbergHoffman.Ordinary.Obligations.BothArms.RayTendsToContact
import AhlbergHoffman.Ordinary.Obligations.BothArms.LineExcessAndArmFields
import AhlbergHoffman.R418.Rayb.Busemann
import AhlbergHoffman.R418.Sector.Bigeodesic

/-!
# The excess of a line is bounded by minus the sum of two ordinary limits (13.1)

Source: Part I, Section 13 (P(x, y) ≤ B_{q_i^+}(x, y) and Q(x, y) ≤ B_{q_i^-}(x, y) by (8.2); the field of an arm is an ordinary limit at its contact by §7; hence (11.1) yields 0 ≤ d_{q_i}(y) ≤ -(P + Q)(x, y)).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **The excess of a line is bounded by minus the sum of two ordinary limits (13.1)** (Part I, Section 13). Let `q` be an
injective bigeodesic whose arms have directions in the contacts of `ρ` and `-ρ`, and suppose that at the pair
`(q 0, y)` every ordinary limit at the contact of `fa` is at most every ordinary limit at the contact of `ρ`, and every
ordinary limit at the contact of `fb` is at most every ordinary limit at the contact of `-ρ`. Then for ordinary limits
`Pa` at `S_{fa}` and `Pb` at `S_{fb}`, the limiting excess of `q` through `y` is at most `-(Pa + Pb)(q 0, y)`. -/
theorem iInf_passExcess_le_neg_add_contactLimits (ω : Config) (μ : PlaneNorm) (q : ℤ → ℤ × ℤ)
    (hqi : Function.Injective q) (hq : IsBigeodesic ω q) (ρ : Plane →L[ℝ] ℝ)
    (hdp : dir (fun j : ℕ => q j) ⊆ contactArc μ ρ) (hdm : dir (fun j : ℕ => q (-(j : ℤ))) ⊆ contactArc μ (-ρ))
    (fa fb : Plane →L[ℝ] ℝ) (y : ℤ × ℤ)
    (hup : ∀ Ps Pt : ℤ × ℤ → ℤ × ℤ → ℝ, IsContactLimit ω (contactArc μ fa) Ps →
      IsContactLimit ω (contactArc μ ρ) Pt → Ps (q 0) y ≤ Pt (q 0) y)
    (hlow : ∀ Ps Pt : ℤ × ℤ → ℤ × ℤ → ℝ, IsContactLimit ω (contactArc μ fb) Ps →
      IsContactLimit ω (contactArc μ (-ρ)) Pt → Ps (q 0) y ≤ Pt (q 0) y)
    (Pa Pb : ℤ × ℤ → ℤ × ℤ → ℝ) (hPa : IsContactLimit ω (contactArc μ fa) Pa)
    (hPb : IsContactLimit ω (contactArc μ fb) Pb) :
    (⨅ N : ℕ, passExcess ω y (q (-(N : ℤ))) (q N)) ≤ -(Pa (q 0) y + Pb (q 0) y) := by
  have hrp : IsRay ω (fun j : ℕ => q j) := by simpa using hq 0
  have hrm : IsRay ω (fun j : ℕ => q (-(j : ℤ))) := by
    simpa using R418.Sector.isBigeodesic_neg hq 0
  obtain ⟨Bp, hBp⟩ := R418.exists_isBusemann ω hrp
  obtain ⟨Bm, hBm⟩ := R418.exists_isBusemann ω hrm
  have hip : Function.Injective (fun j : ℕ => q j) := fun a b h => by
    exact_mod_cast hqi h
  have him : Function.Injective (fun j : ℕ => q (-(j : ℤ))) := fun a b h => by
    have h' := hqi h
    exact_mod_cast neg_injective h'
  -- the Busemann functions of the two arms are ordinary limits at the contacts of `ρ` and `-ρ`
  have hCp := (tendsto_toContact_of_dir_subset ω μ ρ _ hip hdp).2 Bp hBp
  have hCm := (tendsto_toContact_of_dir_subset ω μ (-ρ) _ him hdm).2 Bm hBm
  have h1 := hup Pa Bp hPa hCp
  have h2 := hlow Pb Bm hPb hCm
  -- (11.1): the finite excesses decrease to `(Bm + Bp)(y, q 0)`
  obtain ⟨hanti, hlim⟩ := (tendsto_passExcess_of_isBigeodesic ω q q hq hq).1 y
  obtain ⟨ht, -⟩ := hlim Bp Bm hBp hBm
  have hbdd : BddBelow (Set.range fun N : ℕ => passExcess ω y (q (-(N : ℤ))) (q N)) :=
    ⟨0, by rintro _ ⟨N, rfl⟩; exact passExcess_nonneg ω y _ _⟩
  rw [tendsto_nhds_unique (tendsto_atTop_ciInf hanti hbdd) ht]
  -- antisymmetry of the Busemann functions
  have hanti' : ∀ {g : ℕ → ℤ × ℤ} {B : ℤ × ℤ → ℤ × ℤ → ℝ}, IsBusemann ω g B →
      ∀ a b : ℤ × ℤ, B b a = -B a b := fun {g B} hB a b => by
    have hself : B a a = 0 := by
      have := R418.isBusemann_add hB a a a
      linarith
    have := R418.isBusemann_add hB a b a
    linarith
  rw [hanti' hBp (q 0) y, hanti' hBm (q 0) y]
  linarith

end AhlbergHoffman.Ordinary
