/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.Selector.SingleEdge
public import AhlbergHoffman.A2.PartD.Route.Wrappers
public import AhlbergHoffman.A2.PartD.Route.NonAffineBorel
public import AhlbergHoffman.A2.PartB.TransferAux.Select

/-! # Measurable minimum and slope coordinates for the single-edge selector -/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartF.SelectorAux

open PartB.CornerFlux

def prefixSeed (v : Vertex) (p : List Vertex) : Ray :=
  fun i => if i = 0 then v else p.getD (i - 1) v

theorem agree_seed_iff {ω : Config} {v : Vertex} {p : List Vertex} {g : Ray}
    (hg : g ∈ rays ω v) :
    AgreeUpTo g (prefixSeed v p) p.length ↔ g ∈ PartD.cyl ω v p := by
  constructor
  · intro h
    refine ⟨hg, fun i hi => ?_⟩
    have he := h (i + 1) (by omega)
    simpa [prefixSeed, List.getElem?_eq_getElem hi] using he
  · intro h i hi
    cases i with
    | zero => simpa [prefixSeed] using hg.1
    | succ i =>
      simpa [prefixSeed, List.getElem?_eq_getElem (show i < p.length by omega)] using
        h.2 i (by omega)

theorem exists_measurable_cylMin (v : Vertex) (p : List Vertex) :
    ∃ g : Config → Ray, Measurable g ∧
      ∀ ω, IsMetricConfig ω → ∀ E ∈ rays ω v,
        p ≠ PartD.pathPrefix E p.length → (PartD.cyl ω v p).Nonempty →
          g ω ∈ PartD.cyl ω v p ∧ ∀ h ∈ PartD.cyl ω v p, PartD.EndsLE E (g ω) h := by
  obtain ⟨g, hgm, hprop⟩ := PartB.Transfer.exists_measurable_cylinder_extremum false v
    (prefixSeed v p) p.length
  refine ⟨g, hgm, fun ω hω E hE hne hnon => ?_⟩
  obtain ⟨h, hh⟩ := hnon
  obtain ⟨hg, hagree, hmin⟩ := hprop ω hω ⟨h, hh.1, (agree_seed_iff hh.1).mpr hh⟩
  have hgc := (agree_seed_iff hg).mp hagree
  refine ⟨hgc, fun h hh => ?_⟩
  apply (PartD.cutCylinder_endsLE_iff_rayCode_le hω hE hne hgc hh).mpr
  exact hmin h hh.1 ((agree_seed_iff hh.1).mpr hh)

theorem radial_limit {f : Vertex → ℝ} {ρ : Slope} (hf : R418.AsympLinearTo f ρ)
    (v : Vertex) (hv : ‖toPlane v‖ = 1) :
    Tendsto (fun n : ℕ => f (n • v) / n) atTop (𝓝 (ρ (toPlane v))) := by
  have hinj : Function.Injective (fun n : ℕ => n • v) := by
    intro n m he
    have hnorm := congrArg (fun z => ‖toPlane z‖) he
    have hnorm' (k : ℕ) : ‖toPlane (k • v)‖ = (k : ℝ) := by
      rw [← natCast_zsmul, R418.toPlane_zsmul, norm_smul, hv]
      simp
    rw [hnorm', hnorm'] at hnorm
    exact_mod_cast hnorm
  have hcof : Tendsto (fun n : ℕ => n • v) atTop cofinite :=
    by simpa only [Nat.cofinite_eq_atTop] using hinj.tendsto_cofinite
  have hlim := hf.comp hcof
  apply (tendsto_iff_norm_sub_tendsto_zero).mpr
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hplane : toPlane (n • v) = (n : ℝ) • toPlane v := by
    rw [← natCast_zsmul, R418.toPlane_zsmul, Int.cast_natCast]
  dsimp only [Function.comp_apply]
  rw [hplane, norm_smul, hv, Real.norm_eq_abs, abs_of_pos hnR, mul_one,
    map_smul, smul_eq_mul, Real.norm_eq_abs, ← abs_of_pos hnR, ← abs_div]
  congr 1
  field_simp
  rw [abs_of_pos hnR]
  ring

end AhlbergHoffman.A2.PartF.SelectorAux
