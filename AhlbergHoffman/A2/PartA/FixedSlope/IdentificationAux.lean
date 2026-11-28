/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.FixedSlope.BasicAux
public import AhlbergHoffman.A2.PartA.Obligations.Families
public import AhlbergHoffman.R418.Trap.Shift
import AhlbergHoffman.A2.PartA.CompareAuxCone

/-!
# Fixed-slope uniqueness: coalescence from restricted prefixes

A full candidate ray escaping in the normal direction has a last minimum of its normal coordinate.
The half-plane whose boundary point is that minimum contains the whole tail, the tail segments are
restricted minimizers from the boundary point, and prefix convergence identifies the tail with a
restricted ray that coalesces with the reference.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.A2.PartA

local notation "Z2" => (ℤ × ℤ)

private theorem fixedId_boundaryPoint_mem (n a : Z2) (hn : n ∈ eightNormals) (j : ℤ) :
    normalCoord n a ≤ normalCoord n (fixedBoundaryPoint n a j) := by
  have hcut : 0 ≤ cutThickness n * normalCoord n
      (if n.1 = 0 then (0, n.2) else (n.1, 0)) := by
    simp only [eightNormals, Set.mem_insert_iff, Set.mem_singleton_iff] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [normalCoord, cutThickness]
  have hτ : normalCoord n (fixedTau n) = 0 := by simp [normalCoord]; ring
  have hadd : ∀ x y : Z2, normalCoord n (x + y) = normalCoord n x + normalCoord n y := by
    intro x y; simp [normalCoord]; ring
  have hsmul : ∀ (c : ℤ) (x : Z2), normalCoord n (c • x) = c * normalCoord n x := by
    intro c x; simp [normalCoord]; ring
  rw [fixedBoundaryPoint, hadd, hadd, hsmul, hsmul, hτ]
  simp only [mul_zero, add_zero]
  exact le_add_of_nonneg_right hcut

private theorem fixedId_isBusemann_suffix {ω : Config} {g : ℕ → Z2} {B : Z2 → Z2 → ℝ}
    (h : IsBusemann ω g B) (s : ℕ) : IsBusemann ω (fun k => g (s + k)) B := by
  intro x y
  have ht : Tendsto (fun k : ℕ => s + k) atTop atTop :=
    tendsto_atTop_atTop.2 fun b => ⟨b, fun n hn => by omega⟩
  exact (h x y).comp ht

private theorem fixedId_busemannLinearTo_suffix {ω : Config} {g : ℕ → Z2}
    {r : Plane →L[ℝ] ℝ} (h : BusemannLinearTo ω g r) (s : ℕ) :
    BusemannLinearTo ω (fun k => g (s + k)) r := by
  obtain ⟨B, hB, hlim⟩ := h
  exact ⟨B, fixedId_isBusemann_suffix hB s, hlim⟩

private theorem fixedId_coalesce_trans {f g h : ℕ → Z2} (h₁ : Coalesce f g)
    (h₂ : Coalesce g h) : Coalesce f h := by
  obtain ⟨a, b, hab⟩ := h₁
  obtain ⟨c, d, hcd⟩ := h₂
  refine ⟨a + c, d + b, fun n => ?_⟩
  rw [show a + c + n = a + (c + n) by ring, hab, show b + (c + n) = c + (b + n) by ring, hcd]
  congr 1; ring

private theorem fixedId_coalesce_suffix {g h : ℕ → Z2} (s : ℕ)
    (hc : Coalesce (fun k => g (s + k)) h) : Coalesce g h := by
  obtain ⟨i, j, hij⟩ := hc
  exact ⟨s + i, j, fun k => by simpa [add_assoc] using hij k⟩

/-- A tail segment of a full ray lying in `H` is a restricted minimizer. -/
private theorem fixedId_segment_minimizes {ω : Config} {H : Set Z2} {g : ℕ → Z2}
    (hg : ∀ k, grid.Adj (g k) (g (k + 1)))
    (hray : ∀ i n, IsGeodesic ω (raySegment g hg i n)) (s t : ℕ)
    (hH : ∀ k, s ≤ k → g k ∈ H) (x y : H) (hx : (x : Z2) = g s) (hy : (y : Z2) = g (s + t)) :
    ∃ q : grid.Walk (x : Z2) (y : Z2), fixedMinimizes ω H q ∧
      ∀ k ≤ t, q.getVert k = g (s + k) := by
  classical
  let q : grid.Walk (x : Z2) (y : Z2) := (raySegment g hg s t).copy hx.symm hy.symm
  have hsupp : ∀ z ∈ q.support, z ∈ H := by
    intro z hz
    simp only [q, SimpleGraph.Walk.support_copy, Glue.support_raySegment, List.mem_map,
      List.mem_range] at hz
    obtain ⟨j, -, rfl⟩ := hz
    exact hH _ (by omega)
  refine ⟨q, ⟨hsupp, ?_⟩, ?_⟩
  · apply le_antisymm
    · have hcost : (walkCost ω q : ℝ≥0∞) = passageTime ω (g s) (g (s + t)) := by
        have := hray s t
        simp only [q, Glue.walkCost_copy]
        exact_mod_cast this
      have hle : (passageTime ω (x : Z2) (y : Z2) : ℝ≥0∞) ≤
          fixedRestrictedTime ω H x y := by
        apply le_iInf
        intro q'
        exact ENNReal.coe_le_coe.mpr (Glue.passageTime_le ω q'.1)
      rw [hcost]
      rw [hx, hy] at hle
      exact hle
    · exact iInf_le (fun q' : {q : grid.Walk (x : Z2) (y : Z2) //
        ∀ z ∈ q.support, z ∈ H} => (walkCost ω q'.1 : ℝ≥0∞)) ⟨q, hsupp⟩
  · intro k hk
    have hlen : k < q.support.length := by
      simp only [q, SimpleGraph.Walk.support_copy, Glue.support_raySegment, List.length_map,
        List.length_range]
      omega
    rw [SimpleGraph.Walk.getVert_eq_support_getElem _ (by
      simp only [q, SimpleGraph.Walk.length_copy, Glue.length_raySegment]; omega)]
    simp [q, SimpleGraph.Walk.support_copy, Glue.support_raySegment]

/-- Forward escape of Busemann-linear rays for a normal positive on the contact arc. -/
private theorem fixedId_ae_escape
    (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) {r : Plane →L[ℝ] ℝ} (n : Z2)
    (hcone : ∀ u ∈ contactArc μ r, 0 < (n.1 : ℝ) * u 0 + (n.2 : ℝ) * u 1) :
    ∀ᵐ ω ∂P, ∀ v : Z2, ∀ g ∈ rays ω v, BusemannLinearTo ω g r →
      Tendsto (fun k => normalCoord n (g k)) atTop atTop := by
  have hmetric : ∀ᵐ ω ∂P, IsMetricConfig ω := AhlbergHoffman.A2.ae_isMetricConfig P hP
  have hshapeDir := R418.rayb_supporting_direction_ae P μ hμ
  filter_upwards [hmetric, hshapeDir] with ω hω hdir v g hg hraySlope
  obtain ⟨hsupp, hdirs⟩ := hdir hω.1 g r hg.2 hraySlope
  have hDirected : R418.IsDirectedIn (contactArc μ r) g :=
    R418.Deductions.isDirectedIn_of_dir_subset
      (R418.Deductions.tendsto_cofinite_of_isRay hω.1 hg.2) hdirs
  have ht := tendsto_linear_atTop_of_directed (Convex.isCompact_contactArc r)
    (Convex.IsSupporting.contactArc_nonempty hsupp) hDirected
    (R418.linearOfPair (n.1 : ℝ) (n.2 : ℝ)) (fun u hu => by
      simpa only [R418.linearOfPair_apply] using hcone u hu)
  apply (tendsto_intCast_atTop_iff (R := ℝ)).mp
  simpa only [R418.linearOfPair_toPlane, Int.cast_add, Int.cast_mul, normalCoord] using ht

/-- **Coalescence of every Busemann-linear ray with the canonical family**, from the
prefix convergence consequence at every translated half-plane. -/
theorem ae_fixed_coalesce_of_restricted_prefixes
    (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    {G : Config → Z2 → ℕ → Z2} {r : Plane →L[ℝ] ℝ}
    (hG : IsCanonicalFamily P G r) (n : Z2) (hn : n ∈ eightNormals)
    (hpos : ∀ u ∈ contactArc μ r, 0 < (n.1 : ℝ) * u 0 + (n.2 : ℝ) * u 1)
    (hprefix : ∀ (a : Z2) (p : ℤ → fixedHalfPlane n a), fixedBoundaryParam n a p →
      ∀ᵐ ω ∂P, ∀ g : ℕ → fixedHalfPlane n a,
        IsRay ω (fixedUnderlying g) → BusemannLinearTo ω (fixedUnderlying g) r →
        ¬ Coalesce (fixedUnderlying g) (G ω 0) →
        ∀ i : ℤ, ∃ R : ℕ → fixedHalfPlane n a,
          R 0 = p i ∧ fixedRestrictedRay ω (fixedHalfPlane n a) R ∧
          Coalesce (fixedUnderlying R) (G ω 0) ∧
          fixedPrefixConverges ω (fixedHalfPlane n a) (p i) R g) :
    ∀ᵐ ω ∂P, ∀ v : Z2, ∀ g ∈ rays ω v, BusemannLinearTo ω g r →
      Coalesce g (G ω v) := by
  classical
  let p : ∀ a : Z2, ℤ → fixedHalfPlane n a := fun a j =>
    ⟨fixedBoundaryPoint n a j, fixedId_boundaryPoint_mem n a hn j⟩
  have hp : ∀ a, fixedBoundaryParam n a (p a) := fun a j => rfl
  have hpre : ∀ᵐ ω ∂P, ∀ a : Z2, _ := ae_all_iff.2 fun a => hprefix a (p a) (hp a)
  have hesc := fixedId_ae_escape P hP μ hμ n hpos
  filter_upwards [hpre, hesc, hG.1.2.2.2] with ω hω hesc hcoal v g hgv hlin
  by_contra hnc
  have hnc0 : ¬ Coalesce g (G ω 0) := fun h =>
    hnc (fixedId_coalesce_trans h (hcoal 0 v))
  obtain ⟨hg0, hgray⟩ := hgv
  obtain ⟨hadj, hgeo⟩ := hgray
  have hnorm := hesc v g ⟨hg0, hadj, hgeo⟩ hlin
  -- last minimum of the normal coordinate
  obtain ⟨K, hK⟩ := (hnorm.eventually (eventually_ge_atTop (normalCoord n (g 0)))).exists_forall_of_atTop
  obtain ⟨s, -, hs⟩ := Finset.exists_min_image (Finset.range (K + 1))
    (fun k => normalCoord n (g k)) ⟨0, by simp⟩
  have hmin : ∀ k, normalCoord n (g s) ≤ normalCoord n (g k) := by
    intro k
    by_cases hk : k ≤ K
    · exact hs k (by simp; omega)
    · exact (hs 0 (by simp)).trans (hK k (by omega))
  let dir : Z2 := if n.1 = 0 then (0, n.2) else (n.1, 0)
  let a : Z2 := g s - cutThickness n • dir
  have hp0 : (p a 0 : Z2) = g s := by
    change fixedBoundaryPoint n a 0 = g s
    simp [fixedBoundaryPoint, a, dir]
  have hmem : ∀ k, s ≤ k → g k ∈ fixedHalfPlane n a := by
    intro k _
    have h1 := (p a 0).2
    change normalCoord n a ≤ normalCoord n (p a 0 : Z2) at h1
    rw [hp0] at h1
    exact h1.trans (hmin k)
  let gh : ℕ → fixedHalfPlane n a := fun k => ⟨g (s + k), hmem _ (by omega)⟩
  have hray' : IsRay ω (fixedUnderlying gh) := by
    have := R418.Trap.mem_rays_suffix (ω := ω) ⟨hg0, hadj, hgeo⟩ s
    exact this.2
  have hlin' : BusemannLinearTo ω (fixedUnderlying gh) r :=
    fixedId_busemannLinearTo_suffix hlin s
  have hnc' : ¬ Coalesce (fixedUnderlying gh) (G ω 0) := fun h =>
    hnc0 (fixedId_coalesce_suffix s h)
  obtain ⟨R, -, -, hRc, hconv⟩ := hω a gh hray' hlin' hnc' 0
  have hRg : ∀ K, (R K : Z2) = g (s + K) := by
    intro K
    obtain ⟨t, hqt, hKt⟩ := ((hconv K).and (eventually_ge_atTop K)).exists
    obtain ⟨q, hqmin, hqv⟩ := fixedId_segment_minimizes hadj hgeo s t hmem (p a 0) (gh t)
      hp0 rfl
    exact ((hqt q hqmin).2 K le_rfl).symm.trans (hqv K hKt)
  apply hnc0
  apply fixedId_coalesce_suffix s
  have hfun : fixedUnderlying R = fun k => g (s + k) := funext hRg
  rw [← hfun]
  exact hRc

end AhlbergHoffman.A2.PartA
