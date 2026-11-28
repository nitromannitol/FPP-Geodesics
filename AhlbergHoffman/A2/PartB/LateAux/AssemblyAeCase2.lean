/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.LateAux.AssemblyAeCase1
public import AhlbergHoffman.A2.PartB.LateAux.Scales
public import AhlbergHoffman.A2.PartB.LateAux.West.South
public import AhlbergHoffman.A2.PartB.LateAux.AssemblyDir
public import AhlbergHoffman.A2.PartB.LateAux.Frame.PlaneGeometry

/-!
# Almost sure source claims, diamond case

The diamond case of the late-witness lemma, assembled over the probability space.
-/

@[expose] public section

open MeasureTheory Filter Set

namespace AhlbergHoffman.A2.PartB.Late

open AhlbergHoffman AhlbergHoffman.A2

theorem planeRot_apply_zero (x : Plane) : (planeRot x) 0 = -x 1 := by simp [planeRot]

theorem planeRot_apply_one (x : Plane) : (planeRot x) 1 = x 0 := by simp [planeRot]

/-- In the diamond case the vertex `e₁` of the frame lies in both direction sets. -/
theorem east_mem_diamond_dirs (A : Plane ≃ₗᵢ[ℝ] Plane) (hdet : LinearMap.det A.toLinearMap = 1)
    {K : Set Plane} (hK : K = {u : Plane | ‖u‖ = 1 ∧ 0 ≤ (A u) 0 ∧ (A u) 1 ≤ 0}) :
    ∃ u : Plane, u ∈ K ∧ u ∈ planeRot '' K ∧ (A u) 0 = 1 ∧ (A u) 1 = 0 := by
  set u : Plane := A.symm !₂[1, 0] with hu
  have hAu : A u = !₂[1, 0] := A.apply_symm_apply _
  have hA0 : (A u) 0 = 1 := by rw [hAu]; simp
  have hA1 : (A u) 1 = 0 := by rw [hAu]; simp
  have hnorm : ‖u‖ = 1 := by
    rw [hu, A.symm.norm_map]
    simp [EuclideanSpace.norm_eq]
  refine ⟨u, ?_, ?_, hA0, hA1⟩
  · rw [hK]; exact ⟨hnorm, by rw [hA0]; norm_num, by rw [hA1]⟩
  · set w : Plane := planeRot (planeRot (planeRot u)) with hw
    refine ⟨w, ?_, ?_⟩
    · have hAw : A w = planeRot (planeRot (planeRot (A u))) := by
        rw [hw, rot_comm_planeRot A hdet, rot_comm_planeRot A hdet, rot_comm_planeRot A hdet]
      rw [hK]
      refine ⟨by rw [hw, PartA.norm_planeRot, PartA.norm_planeRot, PartA.norm_planeRot, hnorm], ?_, ?_⟩
      · rw [hAw]; simp [planeRot_apply_zero, planeRot_apply_one, hA1]
      · rw [hAw]; simp [planeRot_apply_zero, planeRot_apply_one, hA0]
    · exact planeRot_four u

/-- The two quadrant direction sets of the diamond case lie in the open cone `r > -|s|/2`. -/
theorem diamond_dirs_cone (A : Plane ≃ₗᵢ[ℝ] Plane) {K : Set Plane}
    (hK : K = {u : Plane | ‖u‖ = 1 ∧ 0 ≤ (A u) 0 ∧ (A u) 1 ≤ 0})
    (hNE : ∀ u ∈ planeRot '' K, 0 ≤ (A u) 0 ∧ 0 ≤ (A u) 1) :
    (∀ u ∈ K, -(1 / 2 : ℝ) * |(A u) 1| < (A u) 0) ∧
      ∀ u ∈ planeRot '' K, -(1 / 2 : ℝ) * |(A u) 1| < (A u) 0 := by
  have key : ∀ u : Plane, ‖u‖ = 1 → 0 ≤ (A u) 0 → -(1 / 2 : ℝ) * |(A u) 1| < (A u) 0 := by
    intro u hu h0
    have hn : ‖A u‖ = 1 := by rw [A.norm_map, hu]
    have h2 := plane_norm_sq_coords (A u)
    rw [hn] at h2
    by_contra hcon
    push Not at hcon
    have hs : |(A u) 1| = 0 := by nlinarith [abs_nonneg ((A u) 1)]
    have hs' : (A u) 1 = 0 := abs_eq_zero.mp hs
    have hr : (A u) 0 = 0 := by nlinarith
    rw [hs', hr] at h2
    norm_num at h2
  refine ⟨fun u hu => ?_, fun u hu => ?_⟩
  · rw [hK] at hu
    exact key u hu.1 hu.2.1
  · obtain ⟨w, hw, rfl⟩ := hu
    rw [hK] at hw
    exact key _ (by rw [PartA.norm_planeRot, hw.1]) (hNE _ ⟨w, by rw [hK]; exact hw, rfl⟩).1

theorem ae_claims_case2 (P : Measure Config) [IsProbabilityMeasure P]
    (hP : IsTranslationErgodic P) {μ : PlaneNorm} (hμ : IsShapeNorm P μ)
    (C Pr : Config → Set (ℕ → ℤ × ℤ))
    (hCm : MeasurableSet {p : Config × (ℕ → ℤ × ℤ) | p.2 ∈ C p.1})
    (hPm : MeasurableSet {p : Config × (ℕ → ℤ × ℤ) | p.2 ∈ Pr p.1})
    {FL FU : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hL : IsCoalescingFamily P FL)
    (hU : IsCoalescingFamily P FU)
    (hpos : 0 < P {ω | ∃ g ∈ C ω, g 0 = 0 ∧ g ∈ Pr ω})
    {A : Plane ≃ₗᵢ[ℝ] Plane} (hdet : LinearMap.det A.toLinearMap = 1) {K : Set Plane}
    (hK : K = {u : Plane | ‖u‖ = 1 ∧ 0 ≤ (A u) 0 ∧ (A u) 1 ≤ 0})
    (hNE : ∀ u ∈ planeRot '' K, 0 ≤ (A u) 0 ∧ 0 ≤ (A u) 1)
    {a : ℝ} (ha : 0 < a) (hdiam : ∀ p : Plane, μ.1 p = a * (|(A p) 0| + |(A p) 1|))
    (BL BU : Plane ≃ₗᵢ[ℝ] Plane)
    (hBL0 : ∀ p, (BL p) 0 = (A p) 0) (hBL1 : ∀ p, |(BL p) 1| = |(A p) 1|)
    (hBU0 : ∀ p, (BU p) 0 = (A p) 0) (hBU1 : ∀ p, |(BU p) 1| = |(A p) 1|)
    (hSa : ∀ᵐ ω ∂P, Setup ω (FL ω) (FU ω) A) (hCa : ∀ᵐ ω ∂P, CovData ω FL FU C Pr)
    (hKL : ∀ᵐ ω ∂P, dir (FL ω 0) = K) (hKU : ∀ᵐ ω ∂P, dir (FU ω 0) = planeRot '' K) :
    AeClaims P C Pr FL FU BL BU := by
  obtain ⟨hcL, hcU⟩ := diamond_dirs_cone A hK hNE
  obtain ⟨u, huK, huR, hu0, hu1⟩ := east_mem_diamond_dirs A hdet hK
  have hfin : ∀ᵐ ω ∂P, (badSet A (-(1 / 2)) (FL ω 0)).Finite ∧
      (badSet A (-(1 / 2)) (FU ω 0)).Finite := by
    filter_upwards [hSa, hKL, hKU] with ω hS hl hu'
    refine ⟨finite_bad_of_dir_subset (ray_injective_of_setup hS 0).1 A (κ := -(1 / 2))
      (fun w hw => hcL w (hl ▸ hw)), finite_bad_of_dir_subset (ray_injective_of_setup hS 0).2 A
      (κ := -(1 / 2)) (fun w hw => hcU w (hu' ▸ hw))⟩
  obtain ⟨m, hm⟩ := exists_goodCut_pos P C Pr FL FU A (-(1 / 2)) hfin hpos
  have hE := nullMeasurableSet_sourceEvent P C Pr hCm hPm hL hU A (-(1 / 2)) m
  have hc0' : (!₂[(1 / 2 : ℝ) / 4 + (1 / 1000 : ℝ) / 2, -1 / 4] : Plane) ≠ 0 := by
    intro h
    have := congrArg (fun p : Plane => p 1) h
    simp at this
  have hρ : 0 < (1 / 1000 : ℝ) / 12 := by positivity
  have s1 := ae_exists_source_near_target hP hE hm BL hc0' hρ
  have s2 := ae_exists_source_near_target hP hE hm BU hc0' hρ
  have hdL : ∀ p : Plane, μ.1 p = a * (|(BL p) 0| + |(BL p) 1|) := by
    intro p; rw [hBL0, hBL1, hdiam]
  have hdU : ∀ p : Plane, μ.1 p = a * (|(BU p) 0| + |(BU p) 1|) := by
    intro p; rw [hBU0, hBU1, hdiam]
  have exL := ae_diamond_annulus_exclusion hP hμ BL ha (c := 1 / 2) (ε := 1 / 1000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hdL
  have exU := ae_diamond_annulus_exclusion hP hμ BU ha (c := 1 / 2) (ε := 1 / 1000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hdU
  have hneg : (-1 / 2 : ℝ) = -(1 / 2) := by norm_num
  have visit : ∀ (B : Plane ≃ₗᵢ[ℝ] Plane), (∀ p, (B p) 0 = (A p) 0) → (∀ p, |(B p) 1| = |(A p) 1|) →
      ∀ {H : ℕ → ℤ × ℤ}, Planar.IsRay Planar.squareLattice H → u ∈ dir H →
      ∀ N : ℕ, ∃ n ≥ N, (range H ∩ diamondTarget B (1 / 1000) n).Nonempty := by
    intro B hB0 hB1 H hray huH N
    have hB1' : (B u) 1 = 0 := by
      have := hB1 u
      rw [hu1, abs_zero] at this
      exact abs_eq_zero.mp this
    obtain ⟨n, hn, k, -, hk⟩ := exists_late_visit_diamondTarget hray B huH
      (by rw [hB0, hu0]) hB1' (by norm_num : (0 : ℝ) < 1 / 1000) N 0
    exact ⟨n, hn, H k, ⟨k, rfl⟩, hk⟩
  filter_upwards [hSa, hCa, hfin, s1, s2, exL, exU, hKL, hKU] with ω hS hc hf t1 t2 e1 e2 hl hu'
  refine ⟨fun R => sourceClaims_case2 hS hc BL hBL0 hBL1 (c := 1 / 2) (ε := 1 / 1000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [hneg]; exact hf.1) t1 (e1.mono fun n hn hne => hn _ (hS.rayL 0) hne)
    (fun N => visit BL hBL0 hBL1 (Glue.isRay_planar hS.metric.1 (hS.rayL 0).2) (hl ▸ huK) N) R, fun R => sourceClaims_case2 hS hc BU hBU0 hBU1 (c := 1 / 2) (ε := 1 / 1000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [hneg]; exact hf.2) t2 (e2.mono fun n hn hne => hn _ (hS.rayU 0) hne)
    (fun N => visit BU hBU0 hBU1 (Glue.isRay_planar hS.metric.1 (hS.rayU 0).2) (hu' ▸ huR) N) R⟩

end AhlbergHoffman.A2.PartB.Late
