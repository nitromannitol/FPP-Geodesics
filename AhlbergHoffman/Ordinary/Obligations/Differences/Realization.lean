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
import AhlbergHoffman.Ordinary.Main.Differentiability
import AhlbergHoffman.Ordinary.Obligations.Differences.NearlyMinimizingDirections
import AhlbergHoffman.Ordinary.Obligations.Differences.RaysLinear
import AhlbergHoffman.Ordinary.Obligations.Differences.PrefixLimitRay
import AhlbergHoffman.Ordinary.Obligations.Differences.RealizationAuxGeometry
import AhlbergHoffman.Ordinary.Obligations.Inputs.SimpleMinimizers

/-!
# Simultaneous realization

Source: Part I, Section 7 (simultaneous realization in 2.6).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **Simultaneous realization** (Part I, Section 7.6). Under the broader law, almost surely at every root and for
every supporting form `ρ` there is an injective ray whose Busemann function is asymptotically linear to `ρ` and whose
directions lie in the contact of `ρ`. -/
theorem ae_exists_injective_ray_busemannLinearTo (P : Measure Config) [IsProbabilityMeasure P]
    (hP : BroaderLaw P) (μ : PlaneNorm) (hμ : IsShapeNorm P μ) :
    ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, ∀ ρ, IsSupporting μ ρ →
      ∃ g ∈ rays ω x, Function.Injective g ∧ BusemannLinearTo ω g ρ ∧ dir g ⊆ contactArc μ ρ := by
  have hd := Main.differentiableAt_of_broaderLaw P hP μ hμ
  filter_upwards [ae_mem_contactArc_of_passExcess P hP μ hμ, ae_exists_isPath_isGeodesic P hP μ hμ,
    ae_busemannLinearTo_of_injective_ray P hP μ hμ] with ω hdir hsimple hlin x ρ hρ
  -- a unit direction `u` of contact of `ρ`; `μ` is differentiable there with derivative `ρ`
  obtain ⟨u, hu⟩ := RealizationAux.exists_mem_contactArc hρ
  have hu0 : u ≠ 0 := by
    rintro rfl
    simpa using hu.1
  have hρu : ρ = fderiv ℝ (⇑μ.1) u := RealizationAux.eq_fderiv_of_mem_contactArc μ hρ hu (hd u hu0)
  -- terminals tending to `u`, simple geodesics to them, and a prefix limit `g`
  obtain ⟨z, hz⟩ := RealizationAux.exists_seq_toContact hu.1
  have hzc : Tendsto z atTop cofinite := hz.mono_right inf_le_left
  choose p hpath hgeo using fun n => hsimple x (z n)
  obtain ⟨g, hg, hinj, hpre⟩ := exists_injective_isRay_of_isPath_isGeodesic ω x z hzc p hpath hgeo
  have hesc : Tendsto g atTop cofinite := by
    rw [← Nat.cofinite_eq_atTop]
    exact hinj.tendsto_cofinite
  -- the directions of `g` lie in the contact of `ρ`, by (7.5)
  have hsub : dir g ⊆ contactArc μ ρ := by
    intro v hv
    obtain ⟨ψ, hψ, hψt⟩ := MapClusterPt.tendsto_subseq hv.2
    set k : ℕ → ℕ := fun j => ψ (j + 1) with hk
    have hkt : Tendsto k atTop atTop :=
      hψ.tendsto_atTop.comp (tendsto_add_atTop_nat 1)
    have hk0 : ∀ j, k j ≠ 0 := fun j => (Nat.succ_pos j).trans_le (hψ.id_le (j + 1)) |>.ne'
    choose m hmj hmpre using fun j => Filter.Frequently.forall_exists_of_atTop (hpre (k j)) j
    have hmt : Tendsto m atTop atTop := tendsto_atTop_mono hmj tendsto_id
    have hzm : Tendsto (fun j => z (m j)) atTop (toContact {u}) := hz.comp hmt
    have hgk : Tendsto (fun j => g (k j)) atTop cofinite := hesc.comp hkt
    have hgkx : Tendsto (fun j => g (k j) - x) atTop cofinite := RealizationAux.tendsto_cofinite_sub hgk x
    refine hdir {u} ρ isCompact_singleton ?_ (fun _ => x) (fun j => g (k j)) (fun j => z (m j))
      ?_ ?_ ?_ hzm ?_ v ?_
    · intro u' hu'
      rw [Set.mem_singleton_iff.1 hu']
      exact ⟨hu.1, hρu ▸ (hd u hu0).hasFDerivAt⟩
    · exact RealizationAux.tendsto_norm_toPlane hgkx
    · refine ⟨‖toPlane x‖, fun j => ?_⟩
      have hne : g (k j) - x ≠ 0 := by
        intro h
        have h0 : g (k j) = g 0 := by rw [sub_eq_zero.1 h, hg.1]
        exact hk0 j (hinj h0)
      have := RealizationAux.one_le_norm_toPlane hne
      nlinarith [norm_nonneg (toPlane x)]
    · exact tendsto_const_nhds.div_atTop
        (RealizationAux.tendsto_norm_toPlane (hzc.comp hmt))
    · have h0 : ∀ j, passExcess ω (g (k j)) x (z (m j)) = 0 := fun j => by
        have := RealizationAux.passExcess_getVert_eq_zero (hgeo (m j)) (k j)
        rwa [hmpre j (k j) le_rfl] at this
      simp only [h0, zero_div]
      exact tendsto_const_nhds
    · refine Tendsto.mapClusterPt ?_
      have h1 := (RealizationAux.tendsto_unitDir_sub hgk x).add (hψt.comp (tendsto_add_atTop_nat 1))
      rw [zero_add] at h1
      exact h1.congr fun n => sub_add_cancel _ _
  -- the Busemann slope of `g` is a supporting form with the same contact direction, hence `ρ`
  obtain ⟨ρ', hρ', hB, hdir'⟩ := hlin x g hg hinj
  obtain ⟨v, hv⟩ := RealizationAux.exists_mem_dir hesc
  have hv0 : v ≠ 0 := by
    rintro rfl
    simpa using hv.1
  have hρρ' : ρ' = ρ :=
    (RealizationAux.eq_fderiv_of_mem_contactArc μ hρ' (hdir' hv) (hd v hv0)).trans
      (RealizationAux.eq_fderiv_of_mem_contactArc μ hρ (hsub hv) (hd v hv0)).symm
  exact ⟨g, hg, hinj, hρρ' ▸ hB, hsub⟩

end AhlbergHoffman.Ordinary
