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
public import AhlbergHoffman.R413.Chunk.Path
import AhlbergHoffman.Ordinary.Obligations.BothArms.ExcessAfterLowering
import AhlbergHoffman.Ordinary.Obligations.BothArms.ErrorsDivergeAlongRow
import AhlbergHoffman.Ordinary.Obligations.BothArms.LineExcessAndArmFields
import AhlbergHoffman.R418.Rayb.Busemann
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Lowering a heavy edge of the positive arm of a witness line gives a witness one level higher

Source: Part I, Section 12 (on A take every witnessing input line and decrease a late high edge on its positive arm to [0, l]: the same line still minimizes; (12.2) preserves (12.3) if imposed and increases the excess by more than δ eventually along the row, which gives the assertion at m+1 in the output).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **Lowering a heavy edge of the positive arm of a witness line gives a witness one level higher** (Part I, Section 12).
Let `q` be an injective bigeodesic through `o` with the properties (12.1) and (12.3) and eventual excess `≥ m δ` along the
row through `o`, whose forward arm is Busemann-linear to a supporting form `ρ` with contact in the open upper half-plane
and whose backward arm is Busemann-linear to `-ρ`, and assume the rooted shape asymptotics. If the `ie`-th edge of the
forward arm is lowered to `s` with `s + δ` below its weight, then `q` has the same properties in the lowered
configuration with `(m + 1) δ`. -/
theorem isWitness_update_succ (ω : Config) (μ : PlaneNorm) (J : Set (Plane →L[ℝ] ℝ)) (o : ℤ × ℤ) (n₀ : ℕ)
    (I : Set ℤ) (δ : ℝ) (hδ : 0 < δ) (m : ℕ) (q : ℤ → ℤ × ℤ)
    (hq : Function.Injective q ∧ IsBigeodesic ω q ∧ q 0 = o ∧
        (∀ j : ℕ, n₀ ≤ j → fderiv ℝ (⇑μ.1) (toPlane (q j - o)) ∈ J ∧
          fderiv ℝ (⇑μ.1) (-toPlane (q (-(j : ℤ)) - o)) ∈ J) ∧
        (∀ i ∈ I, ∀ N : ℕ, δ ≤ passExcess ω (o + (i, 0)) (q (-(N : ℤ))) (q N)) ∧
        (∃ i₁ : ℤ, ∀ i : ℤ, i₁ ≤ i → ∀ N : ℕ,
          (m : ℝ) * δ ≤ passExcess ω (o + (i, 0)) (q (-(N : ℤ))) (q N)))
    (ρ : Plane →L[ℝ] ℝ) (hρ : IsSupporting μ ρ) (hρc : ∀ u ∈ contactArc μ ρ, 0 < u 1)
    (hlp : BusemannLinearTo ω (fun j : ℕ => q j) ρ) (hlm : BusemannLinearTo ω (fun j : ℕ => q (-(j : ℤ))) (-ρ))
    (hshape : ∀ x : ℤ × ℤ, Tendsto (fun z : ℤ × ℤ =>
      |(passageTime ω x (x + z) : ℝ) - μ.1 (toPlane z)| / ‖toPlane z‖) cofinite (𝓝 0))
    (ie : ℕ) (s : ℝ≥0) (hs : (s : ℝ) + δ < ω (R413.toEdge (q (ie : ℤ)) (q ((ie : ℤ) + 1)))) :
    Function.Injective q ∧ IsBigeodesic (Function.update ω (R413.toEdge (q (ie : ℤ)) (q ((ie : ℤ) + 1))) s) q ∧ q 0 = o ∧
        (∀ j : ℕ, n₀ ≤ j → fderiv ℝ (⇑μ.1) (toPlane (q j - o)) ∈ J ∧
          fderiv ℝ (⇑μ.1) (-toPlane (q (-(j : ℤ)) - o)) ∈ J) ∧
        (∀ i ∈ I, ∀ N : ℕ, δ ≤ passExcess (Function.update ω (R413.toEdge (q (ie : ℤ)) (q ((ie : ℤ) + 1))) s) (o + (i, 0)) (q (-(N : ℤ))) (q N)) ∧
        (∃ i₁ : ℤ, ∀ i : ℤ, i₁ ≤ i → ∀ N : ℕ,
          ((m + 1 : ℕ) : ℝ) * δ ≤ passExcess (Function.update ω (R413.toEdge (q (ie : ℤ)) (q ((ie : ℤ) + 1))) s) (o + (i, 0)) (q (-(N : ℤ))) (q N)) := by
  obtain ⟨hinj, hline, hroot, hdir, hI, i₀, hi₀⟩ := hq
  obtain ⟨Bp, hBp, hlinp⟩ := hlp
  obtain ⟨Bm, hBm, hlinm⟩ := hlm
  let e := R413.toEdge (q (ie : ℤ)) (q ((ie : ℤ) + 1))
  let ω' := Function.update ω e s
  let d : ℝ := (ω e : ℝ) - s
  let D := fun y => Bm y (q 0) + Bp y (q 0)
  let Ap := fun y => (passageTime ω y (q (ie : ℤ)) : ℝ) - Bp y (q (ie : ℤ))
  let Am := fun y => (passageTime ω y (q ((ie : ℤ) + 1)) : ℝ) -
    Bm y (q ((ie : ℤ) + 1))
  let D' := fun y => D y + min d (min (Ap y) (Am y))
  have hd : δ < d := by dsimp [d, e]; linarith only [hs]
  have hsle : s ≤ ω e := by
    exact_mod_cast (show (s : ℝ) ≤ (ω e : ℝ) by
      change (s : ℝ) + δ < (ω e : ℝ) at hs
      linarith only [hs, hδ])
  obtain ⟨hline', hlim'⟩ := tendsto_passExcess_update ω q hline ie s hsle Bp Bm hBp hBm
  have hold := (tendsto_passExcess_of_isBigeodesic ω q q hline hline).1
  have hnew := (tendsto_passExcess_of_isBigeodesic ω' q q hline' hline').1
  have hlim (y : ℤ × ℤ) :
      Tendsto (fun N : ℕ => passExcess ω y (q (-(N : ℤ))) (q N)) atTop (𝓝 (D y)) :=
    ((hold y).2 Bp Bm hBp hBm).1
  have hbelow (y : ℤ × ℤ) (N : ℕ) :
      D' y ≤ passExcess ω' y (q (-(N : ℤ))) (q N) :=
    (hnew y).1.le_of_tendsto (hlim' y) N
  have hAp (y : ℤ × ℤ) : 0 ≤ Ap y := by
    exact sub_nonneg.mpr ((le_abs_self _).trans (R418.isBusemann_abs_le hBp _ _))
  have hAm (y : ℤ × ℤ) : 0 ≤ Am y := by
    exact sub_nonneg.mpr ((le_abs_self _).trans (R418.isBusemann_abs_le hBm _ _))
  have hDD' (y : ℤ × ℤ) : D y ≤ D' y :=
    le_add_of_nonneg_right (le_min (hδ.le.trans hd.le) (le_min (hAp y) (hAm y)))
  refine ⟨hinj, hline', hroot, hdir, ?_, ?_⟩
  · intro i hi N
    exact (ge_of_tendsto' (hlim (o + (i, 0))) (hI i hi)).trans
      ((hDD' _).trans (hbelow _ N))
  · obtain ⟨hp, hm⟩ := tendsto_sub_busemann_cofinite ω μ ρ hρ hρc hshape Bp Bm
      hlinp hlinm (R418.isBusemann_add hBp) (R418.isBusemann_add hBm)
      (q (ie : ℤ)) (q ((ie : ℤ) + 1)) o
    have hp' : ∀ᶠ i : ℤ in atTop, δ ≤ Ap (o + (i, 0)) :=
      (hp.mono_left atTop_le_cofinite).eventually (eventually_ge_atTop δ)
    have hm' : ∀ᶠ i : ℤ in atTop, δ ≤ Am (o + (i, 0)) :=
      (hm.mono_left atTop_le_cofinite).eventually (eventually_ge_atTop δ)
    obtain ⟨i₁, hi₁⟩ := eventually_atTop.1 (hp'.and hm')
    refine ⟨max i₀ i₁, ?_⟩
    intro i hi N
    have hmi : (m : ℝ) * δ ≤ D (o + (i, 0)) :=
      ge_of_tendsto' (hlim _) (hi₀ i ((le_max_left _ _).trans hi))
    have herr := hi₁ i ((le_max_right _ _).trans hi)
    have hgain : δ ≤ min d (min (Ap (o + (i, 0))) (Am (o + (i, 0)))) :=
      le_min hd.le (le_min herr.1 herr.2)
    have hstep : ((m + 1 : ℕ) : ℝ) * δ ≤ D' (o + (i, 0)) := by
      dsimp [D']
      push_cast
      linarith only [hmi, hgain]
    exact hstep.trans (hbelow _ N)

end AhlbergHoffman.Ordinary
