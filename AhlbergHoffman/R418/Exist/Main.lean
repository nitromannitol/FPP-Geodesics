/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R418.Exist.Limit
public import AhlbergHoffman.R418.Exist.Rays
public import AhlbergHoffman.R418.Metric.Unique
public import AhlbergHoffman.Infra.Convex.Smooth

/-!
# The existence proposition (directed existence)

For a supporting `ρ`, a weak limit `ν` of the averaged laws is a stationary extension
(`Exist.Limit`) carrying the dominated cocycle `bX` (the cocycle coordinates) and the successor map
`succX` (the arrows). The `cshape` lemma gives an invariant `R ≤ μ` with `E R = E b = ρ`
(`integral_b_eq`); at a contact point `p` of `ρ`, `R(p) ≤ 1 = E R(p)` forces `R(p) = 1`, and the
unique supporting line at `p` (differentiability of `μ`, proved in `R413`) forces `R = ρ`. Hence
`b(0, z) = ρ(z) + o(|z|)`; the forward paths are calibrated geodesic rays (`isRay_forwardPath`),
directed in `S_ρ` (`isDirectedIn_of_calibrated`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.R418.Exist

variable {ρ : Plane →L[ℝ] ℝ} {P : Measure Config} {μ : PlaneNorm}

/-- The cocycle of a state. -/
def bX (ξ : Xsp) (x y : ℤ × ℤ) : ℝ := ξ (bIdx x y)

/-- The direction encoded by an arrow code. -/
noncomputable def codeDir (c : ℝ) : Fin 4 :=
  if c = 0 then 0 else if c = 1 then 1 else if c = 2 then 2 else 3

theorem measurable_codeDir : Measurable codeDir := by
  unfold codeDir
  refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
  refine Measurable.ite (measurableSet_singleton 1) measurable_const ?_
  exact Measurable.ite (measurableSet_singleton 2) measurable_const measurable_const

/-- The successor map of a state, read off its arrow codes. -/
noncomputable def succX (ξ : Xsp) (x : ℤ × ℤ) : ℤ × ℤ := x + Planar.unitVec (codeDir (ξ (aIdx x)))

theorem succX_of_eq {ξ : Xsp} {x : ℤ × ℤ} {k : Fin 4} (h : ξ (aIdx x) = (k : ℕ)) :
    succX ξ x = x + Planar.unitVec k := by
  rw [succX, h]
  congr 1
  fin_cases k <;> norm_num [codeDir]

theorem measurable_succX (x : ℤ × ℤ) : Measurable fun ξ : Xsp => succX ξ x :=
  (measurable_from_top (f := fun k : Fin 4 => x + Planar.unitVec k)).comp
    (measurable_codeDir.comp (measurable_pi_apply (aIdx x)))

theorem succX_shiftX (z : ℤ × ℤ) (ξ : Xsp) (x : ℤ × ℤ) :
    succX (shiftX z ξ) x = succX ξ (x + z) - z := by
  show x + Planar.unitVec (codeDir (ξ (aIdx (x + z)))) =
    x + z + Planar.unitVec (codeDir (ξ (aIdx (x + z)))) - z
  abel

theorem walkCost_envOf {ξ : Xsp} (h : ∀ e, 0 ≤ ξ (wIdx e)) {x y : ℤ × ℤ} (p : grid.Walk x y) :
    (walkCost (envOf ξ) p : ℝ) = walkCostX ξ p := by
  rw [walkCost, NNReal.coe_list_sum, List.map_map, walkCostX]
  congr 1
  refine List.map_congr_left fun d _ => ?_
  simp [envOf, Real.coe_toNNReal _ (h _)]

theorem abs_le_passageTime_of_walkCostX {ξ : Xsp} (h : ∀ e, 0 ≤ ξ (wIdx e)) {x y : ℤ × ℤ}
    (hb : ∀ p : grid.Walk x y, |ξ (bIdx x y)| ≤ walkCostX ξ p) :
    |ξ (bIdx x y)| ≤ passageTime (envOf ξ) x y := by
  have := nonempty_walk x y
  have h1 : Real.toNNReal |ξ (bIdx x y)| ≤ passageTime (envOf ξ) x y :=
    le_ciInf fun p => Real.toNNReal_le_iff_le_coe.2 (by rw [walkCost_envOf h]; exact hb p)
  exact Real.toNNReal_le_iff_le_coe.1 h1

/-- **The existence proposition**, on the explicit extension. -/
theorem exist_extension [IsProbabilityMeasure P] (hP : AssumptionA1 P) (hμ : IsShapeNorm P μ)
    (hsmooth : ∀ x ≠ 0, DifferentiableAt ℝ μ.1 x) (hρ : IsSupporting μ ρ) :
    ∃ ν : Measure Xsp, IsStationaryExtension P ν shiftX envOf ∧
      IsDominatedCocycle ν shiftX envOf bX ∧
      (∀ᵐ ξ ∂ν, ∀ x, forwardPath (succX ξ) x ∈ rays (envOf ξ) x ∧
        ∀ i n, bX ξ (forwardPath (succX ξ) x i) (forwardPath (succX ξ) x (i + n)) =
          passageTime (envOf ξ) (forwardPath (succX ξ) x i) (forwardPath (succX ξ) x (i + n))) ∧
      (∀ᵐ ξ ∂ν, AsympLinearTo (bX ξ 0) ρ) ∧
      (∀ᵐ ξ ∂ν, ∀ x, IsDirectedIn (contactArc μ ρ) (forwardPath (succX ξ) x)) := by
  obtain ⟨F, hF, hiid, hatom, -⟩ := id hP
  have hρ0 := ne_zero_of_isSupporting hρ
  obtain ⟨ν, φ, hφ, hν⟩ := exists_tendsto_lawPM (P := P) hρ0
  have hE : IsStationaryExtension P (ν : Measure Xsp) shiftX envOf :=
    ⟨measurePreserving_shiftX hiid hφ hν, shiftX_zero, shiftX_add, measurePreserving_envOf hν,
      envOf_shiftX⟩
  have hcons := ae_constraints hρ0 hν
  have harr := ae_arrow_le hφ hν
  have hb : IsDominatedCocycle (ν : Measure Xsp) shiftX envOf bX := by
    refine ⟨fun x y => measurable_pi_apply _, fun ξ z x y => rfl, ?_, ?_⟩
    · filter_upwards [hcons] with ξ h using h.2.1
    · filter_upwards [hcons] with ξ h x y using
        abs_le_passageTime_of_walkCostX h.1 (h.2.2.1 x y)
  obtain ⟨R, hRm, -, hRasym, hRbd, hRint⟩ := cshape hP hμ hE hb
  have hmean : ∀ q : ℤ × ℤ, ∫ ξ, R ξ (toPlane q) ∂(ν : Measure Xsp) = ρ (toPlane q) := fun q =>
    (hRint q).2.trans (integral_b_eq hP hμ hρ hφ hν q).2
  -- `R = ρ`
  obtain ⟨p, hμp, hρp, hle⟩ := id hρ
  have hp0 : p ≠ 0 := by rintro rfl; simp at hμp
  have e0 : Convex.e0 = toPlane (1, 0) := by rw [Convex.eq_iff]; simp [toPlane]
  have e1 : Convex.e1 = toPlane (0, 1) := by rw [Convex.eq_iff]; simp [toPlane]
  have hRp_eq : ∀ ξ, R ξ p = p 0 * R ξ (toPlane (1, 0)) + p 1 * R ξ (toPlane (0, 1)) := by
    intro ξ
    conv_lhs => rw [Convex.decomp p]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, e0, e1]
  have hRpint : Integrable (fun ξ => R ξ p) (ν : Measure Xsp) := by
    simp only [hRp_eq]
    exact ((hRint _).1.const_mul _).add ((hRint _).1.const_mul _)
  have hRp : ∫ ξ, R ξ p ∂(ν : Measure Xsp) = 1 := by
    simp only [hRp_eq]
    rw [integral_add ((hRint _).1.const_mul _) ((hRint _).1.const_mul _), integral_const_mul,
      integral_const_mul, hmean, hmean, ← e0, ← e1]
    have := congrArg ρ (Convex.decomp p)
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at this
    rw [← this, hρp]
  have hRp1 : ∀ᵐ ξ ∂(ν : Measure Xsp), R ξ p = 1 := by
    have hnn : ∀ᵐ ξ ∂(ν : Measure Xsp), 0 ≤ 1 - R ξ p := by
      filter_upwards [hRbd] with ξ h
      have := (le_abs_self _).trans (h p)
      linarith
    have hint : Integrable (fun ξ => 1 - R ξ p) (ν : Measure Xsp) :=
      (integrable_const 1).sub hRpint
    have h0 : ∫ ξ, (1 - R ξ p) ∂(ν : Measure Xsp) = 0 := by
      rw [integral_sub (integrable_const 1) hRpint, hRp]
      simp
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hnn hint).1 h0] with ξ h
    simp only [Pi.zero_apply] at h
    linarith
  have hRρ : ∀ᵐ ξ ∂(ν : Measure Xsp), R ξ = ρ := by
    filter_upwards [hRp1, hRbd] with ξ h1 h2
    have hsR : Convex.IsSupportAt μ.1 (R ξ) p :=
      ⟨fun q hq => (le_abs_self _).trans ((h2 q).trans hq), by rw [h1, hμp]⟩
    have hsρ : Convex.IsSupportAt μ.1 ρ p := ⟨hle, by rw [hρp, hμp]⟩
    rw [hsR.eq_fderiv μ.2 (hsmooth p hp0), hsρ.eq_fderiv μ.2 (hsmooth p hp0)]
  have hasym : ∀ᵐ ξ ∂(ν : Measure Xsp), AsympLinearTo (bX ξ 0) ρ := by
    filter_upwards [hRasym, hRρ] with ξ h1 h2
    rw [← h2]; exact h1
  -- the graph rays
  have hpos := hE.ae_factor (ae_forall_pos F hatom P hiid)
  have hU := hE.ae_factor (ae_uniformShape_of_assumptionA1 hP hμ)
  have hrays : ∀ᵐ ξ ∂(ν : Measure Xsp), ∀ x, IsRay (envOf ξ) (forwardPath (succX ξ) x) ∧
      ∀ i n, bX ξ (forwardPath (succX ξ) x i) (forwardPath (succX ξ) x (i + n)) =
        passageTime (envOf ξ) (forwardPath (succX ξ) x i) (forwardPath (succX ξ) x (i + n)) := by
    filter_upwards [hcons, harr] with ξ hc ha x
    obtain ⟨hw, hadd, hwalk, hok⟩ := hc
    have hk : ∀ y, ∃ k : Fin 4, ξ (aIdx y) = (k : ℕ) ∧
        ξ (bIdx y (y + Planar.unitVec k)) = ξ (wIdx (nbrEdge y k)) := by
      intro y
      rcases hok y with h4 | h
      · have := ha y; rw [h4] at this; norm_num at this
      · exact h
    have hadj : ∀ y, grid.Adj y (succX ξ y) := by
      intro y
      obtain ⟨k, hk1, -⟩ := hk y
      rw [succX_of_eq hk1]
      exact grid_adj_add_unitVec y k
    refine isRay_forwardPath hadj (fun y => ?_) hadd (fun x y => ?_) x
    · obtain ⟨k, hk1, hk2⟩ := hk y
      have hs := succX_of_eq hk1
      have e : (⟨s(y, succX ξ y), hadj y⟩ : Edge) = nbrEdge y k := by
        apply Subtype.ext; simp [nbrEdge, hs]
      rw [e]
      show ξ (bIdx y (succX ξ y)) = (envOf ξ (nbrEdge y k) : ℝ)
      rw [hs, hk2, envOf, Real.coe_toNNReal _ (hw _)]
    · exact (le_abs_self _).trans (abs_le_passageTime_of_walkCostX hw (hwalk x y))
  refine ⟨ν, hE, hb, ?_, hasym, ?_⟩
  · filter_upwards [hrays] with ξ h x using ⟨⟨forwardPath_zero _ _, (h x).1⟩, (h x).2⟩
  · filter_upwards [hrays, hpos, hU, hasym, hcons] with ξ h hp hu hl hc x
    refine isDirectedIn_of_calibrated hu hρ (isRay_injective_of_pos hp (h x).1) hc.2.1
      (fun n => ?_) hl
    have := (h x).2 0 n
    simp only [zero_add] at this
    exact this

/-- **The existence proposition (directed existence).** For a supporting `ρ`, there is a
stationary extension of the environment carrying a dominated additive covariant cocycle `b` and a
covariant successor map `s` (a directed graph with one outgoing edge at each vertex), whose forward
paths are geodesic rays calibrated by `b`, with `b(0, z) = ρ(z) + o(|z|)`; every forward path is
directed in `S_ρ`. -/
theorem exist [IsProbabilityMeasure P] (hP : AssumptionA1 P) (hμ : IsShapeNorm P μ)
    (hsmooth : ∀ x ≠ 0, DifferentiableAt ℝ μ.1 x) (hρ : IsSupporting μ ρ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (Q : Measure Ω) (τ : ℤ × ℤ → Ω → Ω) (π : Ω → Config)
      (b : Ω → ℤ × ℤ → ℤ × ℤ → ℝ) (s : Ω → ℤ × ℤ → ℤ × ℤ),
      IsStationaryExtension P Q τ π ∧ IsDominatedCocycle Q τ π b ∧
      (∀ x, Measurable fun ω => s ω x) ∧ (∀ ω z x, s (τ z ω) x = s ω (x + z) - z) ∧
      (∀ᵐ ω ∂Q, ∀ x, forwardPath (s ω) x ∈ rays (π ω) x) ∧
      (∀ᵐ ω ∂Q, ∀ x, b ω x (s ω x) = passageTime (π ω) x (s ω x)) ∧
      (∀ᵐ ω ∂Q, AsympLinearTo (b ω 0) ρ) ∧
      (∀ᵐ ω ∂Q, ∀ x, IsDirectedIn (contactArc μ ρ) (forwardPath (s ω) x)) := by
  obtain ⟨ν, hE, hb, hrays, hasym, hdir⟩ := exist_extension hP hμ hsmooth hρ
  refine ⟨Xsp, inferInstance, ν, shiftX, envOf, bX, succX, hE, hb, measurable_succX,
    fun ξ z x => succX_shiftX z ξ x, ?_, ?_, hasym, hdir⟩
  · filter_upwards [hrays] with ξ h x using (h x).1
  · filter_upwards [hrays] with ξ h x
    have := (h x).2 0 1
    simpa [forwardPath_succ, forwardPath_zero] using this

end AhlbergHoffman.R418.Exist
