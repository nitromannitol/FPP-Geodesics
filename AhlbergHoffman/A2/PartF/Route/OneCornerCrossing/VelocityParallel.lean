/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.OneCornerCrossing.VelocityOrbit
public import AhlbergHoffman.A2.PartF.Route.OneCornerCrossing.Shift
public import AhlbergHoffman.A2.PartB.CornerFlux.Separation
public import AhlbergHoffman.A2.PartE.Route.VelocityParallel

/-!
# The crossing velocity is parallel to the corner direction

Apply lattice separation to the reversed cell line.
The high and low phase rays avoid every crossed edge and have the same unique
direction, which lies in both closed semicircles of the velocity.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux PartB.CornerFlux.Contour OneCorner
namespace OneCornerCrossingAux

/-- The reversed cell line satisfies the successor convention of lattice separation. -/
theorem velocity_reversed_step {A : Config → Vertex → ℝ} {ξ : State}
    (hξ : IsCrossing A ξ) (n : ℤ) :
    (crossAt A ξ (-(n + 1))).q =
      (crossAt A ξ (-n)).q + step (crossAt A ξ (-n)).i := by
  have he := at_at hξ (-n) (-1)
  change crossPrev A (crossAt A ξ (-n)) = crossAt A ξ (-1 + -n) at he
  rw [show -(n + 1) = -1 + -n by omega, ← he]
  rfl

/-- The outgoing inequalities hold at every crossed edge in the fixed environment. -/
theorem velocity_crossing_phase {A : Config → Vertex → ℝ} {ξ : State}
    (hξ : IsCrossing A ξ) (n : ℤ) :
    ξ.s < A ξ.ω (xMinus A ξ n) ∧ A ξ.ω (xPlus A ξ n) < ξ.s := by
  have h := at_structure hξ n
  have ho := h.1.2
  change (crossAt A ξ n).s < A (crossAt A ξ n).ω (xMinus A ξ n) ∧
    A (crossAt A ξ n).ω (xPlus A ξ n) < (crossAt A ξ n).s at ho
  rwa [h.2.1, h.2.2] at ho

/-- The two endpoint limits give the linear asymptotics of the reversed cell line. -/
theorem velocity_reversed_asym {A : Config → Vertex → ℝ} {ξ : State} {v : Plane}
    (hv : HasVelocity A ξ v) :
    Separation.Asym (fun n => (crossAt A ξ (-n)).q) (-v 0) (-v 1) := by
  have hc : ∀ n : ℤ,
      ‖toPlane (crossAt A ξ n).q - toPlane (xMinus A ξ n)‖ ≤ 2 := by
    intro n
    rw [norm_sub_rev]
    exact PartE.crossVel_norm_toPlane_corner_sub_le _ _
  have hf := PartE.crossVel_tendsto_of_bounded hv.1.2 (fun n => hc (-(n : ℤ)))
  have hb := PartE.crossVel_tendsto_of_bounded hv.1.1 (fun n => hc (n : ℤ))
  have ha (i : Fin 2) := asym_of_two_sided
    (fun n : ℤ => toPlane (crossAt A ξ (-n)).q i) (-v i)
    (by simpa only [PiLp.smul_apply, smul_eq_mul, PiLp.neg_apply] using tendsto_coord hf i)
    (by simpa only [neg_neg, PiLp.smul_apply, smul_eq_mul] using tendsto_coord hb i)
  intro ε hε
  obtain ⟨N₀, h₀⟩ := ha 0 ε hε
  obtain ⟨N₁, h₁⟩ := ha 1 ε hε
  refine ⟨max N₀ N₁, fun n hn => ⟨?_, ?_⟩⟩
  · simpa [toPlane] using
      h₀ n ((by exact_mod_cast le_max_left N₀ N₁ : (N₀ : ℝ) ≤ max N₀ N₁).trans hn)
  · simpa [toPlane] using
      h₁ n ((by exact_mod_cast le_max_right N₀ N₁ : (N₁ : ℝ) ≤ max N₀ N₁).trans hn)

/-- Deterministic separation for crossing endpoints with a common singleton ray direction. -/
theorem velocity_parallel_of_phase_rays {A : Config → Vertex → ℝ} {ξ : State}
    (hξ : IsCrossing A ξ) {gh gl : Ray} {u v : Plane}
    (hgh0 : gh 0 = xMinus A ξ 0) (hgl0 : gl 0 = xPlus A ξ 0)
    (hadjh : ∀ k, Planar.squareLattice.Adj (gh k) (gh (k + 1)))
    (hadjl : ∀ k, Planar.squareLattice.Adj (gl k) (gl (k + 1)))
    (hesch : Tendsto (fun k => ‖toPlane (gh k)‖) atTop atTop)
    (hescl : Tendsto (fun k => ‖toPlane (gl k)‖) atTop atTop)
    (hhigh : ∀ k, ξ.s < A ξ.ω (gh k)) (hlow : ∀ k, A ξ.ω (gl k) < ξ.s)
    (hdirh : dir gh = {u}) (hdirl : dir gl = {u})
    (hv : HasVelocity A ξ v) : v = inner ℝ v u • u := by
  by_cases h0 : v = 0
  · rw [h0]; simp
  let ℓ : ℤ → Vertex := fun n => (crossAt A ξ (-n)).q
  let ι : ℤ → Fin 4 := fun n => (crossAt A ξ (-n)).i
  have hp (n : ℤ) : ξ.s < A ξ.ω (Separation.dualEdge ℓ ι n).1 ∧
      A ξ.ω (Separation.dualEdge ℓ ι n).2 < ξ.s := velocity_crossing_phase hξ (-n)
  have hopp : ∀ n m, Separation.dualEdge ℓ ι n ≠ (Separation.dualEdge ℓ ι m).swap := by
    intro n m he
    have he' := congrArg Prod.fst he
    have hh := (hp n).1
    rw [he'] at hh
    exact (lt_trans (hp m).2 hh).false
  have hnoh : ∀ k n, Separation.dualEdge ℓ ι n ≠ (gh k, gh (k + 1)) ∧
      Separation.dualEdge ℓ ι n ≠ (gh (k + 1), gh k) := by
    intro k n
    constructor
    · intro he
      have he' := congrArg Prod.snd he
      have hh := (hp n).2
      rw [he'] at hh
      exact (lt_trans hh (hhigh (k + 1))).false
    · intro he
      have he' := congrArg Prod.snd he
      have hh := (hp n).2
      rw [he'] at hh
      exact (lt_trans hh (hhigh k)).false
  have hnol : ∀ k n, Separation.dualEdge ℓ ι n ≠ (gl k, gl (k + 1)) ∧
      Separation.dualEdge ℓ ι n ≠ (gl (k + 1), gl k) := by
    intro k n
    constructor
    · intro he
      have he' := congrArg Prod.fst he
      have hh := (hp n).1
      rw [he'] at hh
      exact (lt_trans (hlow k) hh).false
    · intro he
      have he' := congrArg Prod.fst he
      have hh := (hp n).1
      rw [he'] at hh
      exact (lt_trans (hlow (k + 1)) hh).false
  have hab : -v 0 ≠ 0 ∨ -v 1 ≠ 0 := by
    by_contra h
    push Not at h
    apply h0
    ext i
    fin_cases i <;> simp_all
  have hsep := Separation.separation_lattice (velocity_reversed_step hξ) hopp
    (velocity_reversed_asym hv) hab hadjh hadjl hgh0 hgl0 hnoh hnol
    (tendsto_atTop_mono (fun k => norm_toPlane_le_nrm (gh k)) hesch)
    (tendsto_atTop_mono (fun k => norm_toPlane_le_nrm (gl k)) hescl)
  have hv0 : -v ≠ 0 := neg_ne_zero.mpr h0
  have hnorm := norm_unit_smul hv0
  have huh : u ∈ dir gh := hdirh ▸ mem_singleton u
  have hul : u ∈ dir gl := hdirl ▸ mem_singleton u
  have hu : u = ‖-v‖⁻¹ • -v ∨ u = -(‖-v‖⁻¹ • -v) := by
    rcases hsep with ⟨hh, hl⟩ | ⟨hh, hl⟩
    · exact eq_or_eq_neg_of_mem_arcs hnorm
        (dir_subset_upperArc hv0 hh huh) (dir_subset_lowerArc hv0 hl hul)
    · exact eq_or_eq_neg_of_mem_arcs hnorm
        (dir_subset_upperArc hv0 hl hul) (dir_subset_lowerArc hv0 hh huh)
  have hvc : -v = ‖-v‖ • (‖-v‖⁻¹ • -v) :=
    (smul_inv_smul₀ (norm_ne_zero_iff.mpr hv0) (-v)).symm
  simpa only [neg_neg] using PartE.velPar_eq_inner_smul hnorm hu hvc

end OneCornerCrossingAux

/-- The phase rays force every crossing velocity to be parallel to the corner direction. -/
theorem Route.F113 (hF100 : Stmt.F100) (hF102 : Stmt.F102) : Stmt.F113 := by
  intro P inst hP μ hμ C hC p u hu a b r₁ r₂ ha hb hr₁ hr₂ hord
  have hd := (hF100 P hP hμ hC hu hr₁ hr₂).2.2
  have hm := hF102 P hP hC hr₁.1 hr₂.1
  have hg₁ := (hC r₁ hr₁.1).1.1.2.1
  have hg₂ := (hC r₂ hr₂.1).1.1.2.1
  filter_upwards [OneCornerCrossingAux.ae_mem_crossSet
      (OneCornerCrossingAux.aemeasurable_level_coordinate hC hr₁.1 hr₂.1),
    OneCornerCrossingAux.ae_crossMeasure_environment
      (hd.and (hm.and (hg₁.and (hg₂.and (ae_isMetricConfig P hP)))))] with ξ hξ hω v hv
  obtain ⟨hdir, hmono, hg₁ω, hg₂ω, hmetric⟩ := hω
  let xh := xMinus (level C r₁ r₂) ξ 0
  let xl := xPlus (level C r₁ r₂) ξ 0
  have hgh := hg₂ω xh
  have hgl := hg₁ω xl
  have hph := OneCornerCrossingAux.velocity_crossing_phase hξ.2 0
  apply OneCornerCrossingAux.velocity_parallel_of_phase_rays hξ.2 hgh.1 hgl.1
    (fun k => grid_adj_iff.mp (hgh.2.1 k)) (fun k => grid_adj_iff.mp (hgl.2.1 k))
    (R418.tendsto_norm_toPlane_cofinite.comp (R418.Trap.tendsto_cofinite_of_mem_rays hmetric.1 hgh))
    (R418.tendsto_norm_toPlane_cofinite.comp (R418.Trap.tendsto_cofinite_of_mem_rays hmetric.1 hgl))
    ((hmono xh).2.2.1 ξ.s hph.1) ((hmono xl).2.2.2 ξ.s hph.2)
    (hdir xh).2 (hdir xl).1 hv

end AhlbergHoffman.A2.PartF
