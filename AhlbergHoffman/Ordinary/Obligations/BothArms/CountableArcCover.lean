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
import AhlbergHoffman.Ordinary.Obligations.Contact.SupportingFamily
import AhlbergHoffman.Ordinary.Obligations.Contact.SupportingFamilyAuxGeometry
import Mathlib.Topology.Bases

/-!
# A countable cover of the supporting forms by arcs

Source: Part I, Sections 8 and 12 (finitely many arcs J of supporting forms with continuous coefficient parametrization, compact unions U of contacts; every oriented line has its slope in the interior of one of them).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **A countable cover of the supporting forms by arcs** (Part I, Sections 8 and 12). Let `μ` be a norm with the
coordinate symmetries that is differentiable away from the origin. There are countably many arcs, each given by an
interval `[lo i, hi i]` of first coefficients, a continuous family `φ i` of supporting forms with first coefficient `s`
and positive second coefficient, and a compact set `U i` of unit vectors in the open upper half-plane that contains
the contacts of the forms of the arc and of the derivative of `μ` at each of its points, with the contacts ordered from
left to right as `s` increases, such that every supporting form with positive second coefficient has its first
coefficient in the open interval of one arc and equals the arc's form there. -/
theorem exists_countable_supportingFamily_cover (μ : PlaneNorm)
    (hswap : ∀ x : Plane, μ.1 (!₂[x 1, x 0]) = μ.1 x) (hrefl : ∀ x : Plane, μ.1 (!₂[-x 0, x 1]) = μ.1 x)
    (hdiff : ∀ x : Plane, x ≠ 0 → DifferentiableAt ℝ μ.1 x) :
    ∃ (ι : Type) (_ : Countable ι) (lo hi : ι → ℝ) (φ : ι → ℝ → Plane →L[ℝ] ℝ) (U : ι → Set Plane),
      (∀ i, lo i < hi i) ∧ (∀ i, ContinuousOn (φ i) (Icc (lo i) (hi i))) ∧
      (∀ i, ∀ s ∈ Icc (lo i) (hi i), IsSupporting μ (φ i s) ∧ φ i s (!₂[1, 0]) = s ∧
        0 < φ i s (!₂[0, 1]) ∧ contactArc μ (φ i s) ⊆ U i) ∧
      (∀ i, IsCompact (U i) ∧ (∀ u ∈ U i, ‖u‖ = 1 ∧ 0 < u 1) ∧
        ∀ u ∈ U i, ∀ g : Plane →L[ℝ] ℝ, HasFDerivAt (⇑μ.1) g u → contactArc μ g ⊆ U i) ∧
      (∀ i, ∀ s ∈ Icc (lo i) (hi i), ∀ t ∈ Icc (lo i) (hi i), s < t →
        ∀ u ∈ contactArc μ (φ i s), ∀ v ∈ contactArc μ (φ i t), u 0 * v 1 < v 0 * u 1) ∧
      ∀ g : Plane →L[ℝ] ℝ, IsSupporting μ g → 0 < g (!₂[0, 1]) →
        ∃ i, lo i < g (!₂[1, 0]) ∧ g (!₂[1, 0]) < hi i ∧ g = φ i (g (!₂[1, 0])) := by
  classical
  let F := {f : Plane →L[ℝ] ℝ // IsSupporting μ f ∧ 0 < f (!₂[0, 1])}
  have hlocal (f : F) := exists_continuous_supporting_family μ hswap hrefl hdiff
    f.val f.property.1 f.property.2
  choose a b ψ V ha hb hψf hcont hψ hcompact hpos hderiv using hlocal
  obtain ⟨T, hT, hcover⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun f : F => Ioo (a f) (b f)) (fun _ => isOpen_Ioo)
  have : Countable T := hT.to_subtype
  refine ⟨T, inferInstance, (fun i => a i.val), (fun i => b i.val),
    (fun i => ψ i.val), (fun i => V i.val), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact (ha i.val).trans (hb i.val)
  · intro i
    exact hcont i.val
  · intro i s hs
    exact hψ i.val s hs
  · intro i
    exact ⟨hcompact i.val, hpos i.val, hderiv i.val⟩
  · intro i s hs t ht hst
    have hfs := hψ i.val s hs
    have hft := hψ i.val t ht
    apply (contactArc_pos_and_lt_of_firstCoeff_lt μ hswap hrefl hdiff
      (ψ i.val s) (ψ i.val t) hfs.1 hft.1 hfs.2.2.1 hft.2.2.1).2
    rw [hfs.2.1, hft.2.1]
    exact hst
  · intro g hg hg2
    let f : F := ⟨g, hg, hg2⟩
    have hgcover : g (!₂[1, 0]) ∈ ⋃ f : F, Ioo (a f) (b f) :=
      mem_iUnion.mpr ⟨f, ha f, hb f⟩
    rw [← hcover] at hgcover
    obtain ⟨j, hj, hgj⟩ := mem_iUnion₂.mp hgcover
    refine ⟨⟨j, hj⟩, hgj.1, hgj.2, ?_⟩
    have hform := hψ j (g (!₂[1, 0])) ⟨hgj.1.le, hgj.2.le⟩
    exact SupportingFamilyAux.supporting_eq_of_first_eq μ hswap hrefl hdiff
      g (ψ j (g (!₂[1, 0]))) hg hform.1 hg2 hform.2.2.1 hform.2.1.symm

end AhlbergHoffman.Ordinary
