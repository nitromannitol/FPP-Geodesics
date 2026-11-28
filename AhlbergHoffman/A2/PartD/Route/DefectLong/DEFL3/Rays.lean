/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartD.Route.DefectLong.DEFL3.GoodExist
public import AhlbergHoffman.A2.PartD.Route.DefectLong.DEFL3.SiteBusemann

/-!
# Restricted rays and Busemann increments

The construction `exists_fixed_restricted_canonical_rays` (planar enclosure between good indices,
restricted uniqueness, stabilization) yields restricted rays from the sites and the restricted Busemann
function. They are re-packaged in the shared definitions; the rays are made exactly `τ`-covariant by
recentring the ray from `p_0` of the shifted configuration.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.A2.PartD

open AhlbergHoffman.A2 AhlbergHoffman.A2.PartA

local notation "Z2" => (ℤ × ℤ)

theorem dl3_mem_eightNormals {n : Z2} (hn : IsAxialOrDiagonal n) : n ∈ eightNormals := by
  obtain ⟨h0, h1, h2⟩ := hn
  obtain ⟨a, b⟩ := n
  simp only [abs_le] at h1 h2
  have ha : a = -1 ∨ a = 0 ∨ a = 1 := by omega
  have hb : b = -1 ∨ b = 0 ∨ b = 1 := by omega
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    first | exact absurd rfl h0 | simp [eightNormals]

theorem dl3_bdrySite_eq_fixed {n : Z2} (hn : IsAxialOrDiagonal n) (t : Z2) (j : ℤ) :
    bdrySite n t j = fixedBoundaryPoint n t j := by
  obtain ⟨h0, h1, h2⟩ := hn
  obtain ⟨a, b⟩ := n
  simp only [abs_le] at h1 h2
  have ha : a = -1 ∨ a = 0 ∨ a = 1 := by omega
  have hb : b = -1 ∨ b = 0 ∨ b = 1 := by omega
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    first | exact absurd rfl h0 | (ext <;> simp [bdrySite, fixedBoundaryPoint, tangent, cutThickness])

theorem dl3_fwdHalfPlane_shift (n t : Z2) (m : ℤ) (x : Z2) :
    x ∈ fwdHalfPlane n t ↔ x + m • tangent n ∈ fwdHalfPlane n t := by
  rw [dl3_mem_fwdHalfPlane_iff, dl3_mem_fwdHalfPlane_iff, dl3_level_add, dl3_level_smul_tangent,
    add_zero]

/-- **Restricted rays and the restricted Busemann function.** -/
theorem exists_restrictedRays_and_busemann_proof (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {r : Plane →L[ℝ] ℝ} {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hG : IsCanonicalFamily P G r) {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {n : ℤ × ℤ}
    (hn : IsAxialOrDiagonal n) (hpos : ∀ u ∈ contactArc μ r, 0 < (n.1 : ℝ) * u 0 + (n.2 : ℝ) * u 1)
    (t : ℤ × ℤ) :
    ∃ R : Config → ℤ → ℕ → ℤ × ℤ, IsRestrictedRayFamily P n t G R ∧
      ∀ᵐ ω ∂P, ∃ b : ℤ → ℤ → ℝ, IsSiteBusemann ω n t (G ω 0) b := by
  have hn8 := dl3_mem_eightNormals hn
  let p : ℤ → fixedHalfPlane n t := fun j =>
    ⟨bdrySite n t j, (dl3_mem_fwdHalfPlane_iff n t _).2 (dl3_level_bdrySite_ge n t hn j)⟩
  have hp : fixedBoundaryParam n t p := fun j => dl3_bdrySite_eq_fixed hn t j
  have hforward := dl3_ae_escape P hP hG hμ hpos
  obtain ⟨R, B, hRm, -, -, hprops⟩ :=
    exists_fixed_restricted_canonical_rays P hP hG.1 n hn8 t p hp hforward
  let R' : Config → ℤ → ℕ → Z2 := fun ω i k =>
    (R (latticeShift (i • tangent n) ω) 0 k : Z2) + i • tangent n
  refine ⟨R', ⟨?_, ?_, ?_⟩, ?_⟩
  · intro i k
    have h1 : Measurable fun ω => R (latticeShift (i • tangent n) ω) 0 k :=
      (measurable_pi_apply k).comp ((measurable_pi_apply (0 : ℤ)).comp
        (hRm.comp (measurable_latticeShift _)))
    exact (measurable_subtype_coe.comp h1).add_const _
  · have hprops0 : ∀ᵐ ω ∂P, R ω 0 0 = p 0 ∧ fixedRestrictedRay ω (fixedHalfPlane n t) (R ω 0) ∧
        Coalesce (fixedUnderlying (R ω 0)) (G ω 0) ∧
        (fixedGood (G ω) p 0 → fixedUnderlying (R ω 0) = G ω (p 0 : Z2)) := by
      filter_upwards [hprops] with ω h
      obtain ⟨a, b, c, d, -⟩ := h 0
      exact ⟨a, b, c, d⟩
    have hsh : ∀ᵐ ω ∂P, ∀ i : ℤ, (R (latticeShift (i • tangent n) ω) 0 0 = p 0 ∧
        fixedRestrictedRay (latticeShift (i • tangent n) ω) (fixedHalfPlane n t)
          (R (latticeShift (i • tangent n) ω) 0) ∧
        Coalesce (fixedUnderlying (R (latticeShift (i • tangent n) ω) 0))
          (G (latticeShift (i • tangent n) ω) 0) ∧
        (fixedGood (G (latticeShift (i • tangent n) ω)) p 0 →
          fixedUnderlying (R (latticeShift (i • tangent n) ω) 0) =
            G (latticeShift (i • tangent n) ω) (p 0 : Z2))) :=
      ae_all_iff.2 fun i => (hP.ergodic.1 (i • tangent n)).quasiMeasurePreserving.ae hprops0
    filter_upwards [hsh, hG.1.2.2.1, hG.1.2.2.2] with ω hω hcov hcoal i
    obtain ⟨h0, hray, hco, hgood⟩ := hω i
    have hp0 : (p 0 : Z2) + i • tangent n = bdrySite n t i := by
      have := dl3_bdrySite_add_tangent n t 0 i
      rw [zero_add] at this
      exact this
    have hGsh : ∀ k, G (latticeShift (i • tangent n) ω) (p 0 : Z2) k =
        G ω (bdrySite n t i) k - i • tangent n := by
      intro k
      rw [hcov, ← hp0]
    refine ⟨?_, ?_, ?_, ?_⟩
    · show (R (latticeShift (i • tangent n) ω) 0 0 : Z2) + i • tangent n = bdrySite n t i
      rw [h0]; exact hp0
    · exact dl3_isRayIn_shift ω (i • tangent n) (dl3_fwdHalfPlane_shift n t i) _ hray
    · obtain ⟨a, c, hac⟩ := hco
      have h1 : Coalesce (R' ω i) (G ω ((0 : Z2) + i • tangent n)) := by
        refine ⟨a, c, fun k => ?_⟩
        show (R (latticeShift (i • tangent n) ω) 0 (a + k) : Z2) + i • tangent n = _
        have := hac k
        change (R (latticeShift (i • tangent n) ω) 0 (a + k) : Z2) =
          G (latticeShift (i • tangent n) ω) 0 (c + k) at this
        rw [this, hcov]
        exact sub_add_cancel _ _
      exact coalesce_trans h1 (hcoal _ _)
    · intro hg
      have hfg : fixedGood (G (latticeShift (i • tangent n) ω)) p 0 := by
        intro k
        rw [hGsh]
        have := (dl3_fwdHalfPlane_shift n t i (G ω (bdrySite n t i) k - i • tangent n)).2
        rw [sub_add_cancel] at this
        exact this (hg k)
      have hE := hgood hfg
      funext k
      show (R (latticeShift (i • tangent n) ω) 0 k : Z2) + i • tangent n = _
      have hk := congrFun hE k
      change (R (latticeShift (i • tangent n) ω) 0 k : Z2) =
        G (latticeShift (i • tangent n) ω) (p 0 : Z2) k at hk
      rw [hk, hGsh]
      exact sub_add_cancel _ _
  · refine Filter.Eventually.of_forall fun ω m => ?_
    funext i k
    show (R (latticeShift (i • tangent n) (latticeShift (m • tangent n) ω)) 0 k : Z2) +
        i • tangent n = (R (latticeShift ((i + m) • tangent n) ω) 0 k : Z2) +
          (i + m) • tangent n - m • tangent n
    have e : m • tangent n + i • tangent n = (i + m) • tangent n := by
      rw [add_comm, ← add_smul]
    rw [latticeShift_latticeShift, e, add_smul]
    abel
  · filter_upwards [hprops] with ω h
    exact ⟨fun i j => B ω (p i) (p j),
      dl3_isSiteBusemann ω n t (G ω 0) p (fun i => rfl) (fun i => R ω i)
        (fun i => (h i).1) (fun i => (h i).2.1) (fun i => (h i).2.2.1) (h 0).2.2.2.2.1⟩

end AhlbergHoffman.A2.PartD
