/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartE.Core
public import AhlbergHoffman.A2.PartE.Route.CrossFlux
public import AhlbergHoffman.A2.PartE.Route.CrossIterCov
public import AhlbergHoffman.A2.PartE.Route.CrossSection
public import AhlbergHoffman.A2.PartE.Route.RecordIntegrable
public import AhlbergHoffman.A2.PartE.Route.RecordLeaves
public import AhlbergHoffman.A2.PartE.Route.StepCocycleMeasurable
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily
public import AhlbergHoffman.A2.Surface.SlopeSet
public import AhlbergHoffman.A2.Surface.IsGap
public import AhlbergHoffman.A2.Surface.EndsCCW

/-!
# The defect `D_Ũ` of the record returns: pointwise bounds and integrability

Facts for the last step of the gap-emptiness theorem.

* `recordDefect_bounds_route_of_recordStep`: for `P_σ`-almost every `χ ∈ Ũ`, with `r = r_Ũ(χ)`,
  `D_Ũ(χ) ≥ 0`, `D_Ũ(χ) = T_ω(w_0, w_r) - B_a^ω(w_0, w_r)`, `D_Ũ(χ) ≤ 2 T_ω(w_0, w_r)` and the triangle
  inequality `T_ω(w_0, w_r) ≤ T_ω(0, y_0(χ)) + ∑_{j<r} T_{ω_j}(0, z_1(S^j χ)) + T_{ω_r}(0, y_0(S^r χ))`
  along `w_0 → 0 → z_r → w_r`. The record step is the hypothesis `h181` (the conclusion of `recordStep_spec`):
  `w_r = ℓ_{K_Ũ}`. The defect sum is the telescoping sum of the defect along a tight trajectory.
* `integrable_recordDefect_route_of_recordStep`: `D_Ũ ∈ L¹(P_σ(· | Ũ))`. By the pointwise bounds the defect is
  bounded by twice `h_{R_0}(χ) + ∑_{j<r} h_1(S^j χ) + h_{R_0}(S_Ũ χ)` with `h_N = ∑_{‖x‖_∞ ≤ N} T(0, x)`
  (`y_0 ∈ [-R_0, R_0]²` on `Ũ ⊆ U`, `z_1 ∈ [-1, 1]²`); the three terms are integrable for `P_σ(· | Ũ)`: the
  first and third by the invariance of `P_σ(· | Ũ)` under `S_Ũ`, the middle one by the weighted Kac
  inequality for the first return to `Ũ` of the measurable equivalence that agrees with `S` almost surely,
  and `h_N ∈ L¹(P_σ)` by the integrability of passage times and `P_σ ≤ P_+ / P_+(Σ_σ)`.
-/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal NNReal

namespace AhlbergHoffman.A2.PartE

open PartB.CornerFlux PartB.CornerFlux.Contour PartD

/-! ### The triangle inequality for passage times -/

/-- The passage time between the ends of a chain is at most the sum along the chain. -/
private theorem recBound_passageTime_chain (ω : Config) (p : ℕ → Vertex) (n : ℕ) :
    (passageTime ω (p 0) (p n) : ℝ) ≤
      ∑ j ∈ Finset.range n, (passageTime ω (p j) (p (j + 1)) : ℝ) := by
  induction n with
  | zero => simp [Shape.passageTime_self]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h : (passageTime ω (p 0) (p (n + 1)) : ℝ) ≤
        passageTime ω (p 0) (p n) + passageTime ω (p n) (p (n + 1)) :=
      by exact_mod_cast Shape.passageTime_triangle ω (p 0) (p n) (p (n + 1))
    linarith

/-- The triangle inequality along `a → 0 → p r → p r + c` for a chain `p` from `0`. -/
private theorem recBound_triangle (ω : Config) (a c : Vertex) (p : ℕ → Vertex) (hp0 : p 0 = 0)
    (r : ℕ) :
    (passageTime ω a (p r + c) : ℝ) ≤ (passageTime ω 0 a : ℝ) +
      ∑ j ∈ Finset.range r, (passageTime ω (p j) (p (j + 1)) : ℝ) +
        (passageTime ω (p r) (p r + c) : ℝ) := by
  have h1 : (passageTime ω a (p r + c) : ℝ) ≤ passageTime ω a 0 + passageTime ω 0 (p r + c) := by
    exact_mod_cast Shape.passageTime_triangle ω a 0 (p r + c)
  have h2 : (passageTime ω 0 (p r + c) : ℝ) ≤ passageTime ω 0 (p r) + passageTime ω (p r) (p r + c) := by
    exact_mod_cast Shape.passageTime_triangle ω 0 (p r) (p r + c)
  have h3 : (passageTime ω a 0 : ℝ) = passageTime ω 0 a := by rw [Shape.passageTime_symm]
  have h4 := recBound_passageTime_chain ω p r
  rw [hp0] at h4
  linarith

/-- The `ℕ`-iterate of `S` is the `ℤ`-iterate at a natural number. -/
private theorem recBound_crossIter_nat {D : VarData} (ξ : CrossState D) (j : ℕ) :
    crossIter D (j : ℤ) ξ = (crossStep D)^[j] ξ := by
  rw [crossIter_of_nonneg (Int.natCast_nonneg j)]
  simp

/-! ### The pointwise bounds -/

/-- The four bounds on the defect at a state of `Σ_cross` with `ω ∈ Ω` whose crossing iterates are covariant, from the
identification `w_r = ℓ_K` of the record step: the defect is a sum along the field ray from `w_0`
(the defect along a tight trajectory), `|b_0| ≤ T`, and the triangle inequality along `w_0 → 0 → z_r → w_r`. -/
private theorem recBound_pointwise {P : Measure Config} {Gm Ga Gb : Config → Vertex → Ray}
    {D : VarData} {G : ContourField} {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    (σ : Bool) {ξ : CrossState D} (hξ : ξ.ω ∈ Ω)
    (hc : ∀ j : ℤ, (crossIter D j ξ).ω = latticeShift (zPos D ξ j) ξ.ω ∧
      ∀ n : ℤ, zPos D (crossIter D j ξ) n = zPos D ξ (n + j) - zPos D ξ j)
    (r K : ℕ) (hK : wPos D G σ ξ (r : ℤ) = lineVertex D G σ ξ K) (S : ℝ)
    (hS : S = ∑ k ∈ Finset.range K, edgeDefect D ξ.ω (lineVertex D G σ ξ k)
      (lineVertex D G σ ξ (k + 1)) (fieldRay_adj G ξ.ω (sideTime D ξ σ) (wPos D G σ ξ 0) k)) :
    0 ≤ S ∧
      S = (passageTime ξ.ω (wPos D G σ ξ 0) (wPos D G σ ξ (r : ℤ)) : ℝ) -
        D.b ξ.ω 0 (wPos D G σ ξ 0) (wPos D G σ ξ (r : ℤ)) ∧
      S ≤ 2 * (passageTime ξ.ω (wPos D G σ ξ 0) (wPos D G σ ξ (r : ℤ)) : ℝ) ∧
      (passageTime ξ.ω (wPos D G σ ξ 0) (wPos D G σ ξ (r : ℤ)) : ℝ) ≤
        (passageTime ξ.ω 0 (y0 D G σ ξ) : ℝ) +
          (∑ j ∈ Finset.range r,
            (passageTime ((crossStep D)^[j] ξ).ω 0 (zPos D ((crossStep D)^[j] ξ) 1) : ℝ)) +
          (passageTime ((crossStep D)^[r] ξ).ω 0 (y0 D G σ ((crossStep D)^[r] ξ)) : ℝ) := by
  have hV := hΩ.path ξ.ω hξ
  have h0Icc : (0 : ℝ) ∈ Set.Icc 0 (D.L ξ.ω) := ⟨le_rfl, hV.length_pos.le⟩
  obtain ⟨hnn, hsum⟩ := edgeDefect_sum_fieldRay_route P hΩ σ hξ (wPos D G σ ξ 0) K
  have hfr : fieldRay G ξ.ω (sideTime D ξ σ) (wPos D G σ ξ 0) K = wPos D G σ ξ (r : ℤ) := hK.symm
  rw [hfr] at hsum
  have hS1 : S = (passageTime ξ.ω (wPos D G σ ξ 0) (wPos D G σ ξ (r : ℤ)) : ℝ) -
      D.b ξ.ω 0 (wPos D G σ ξ 0) (wPos D G σ ξ (r : ℤ)) := hS.trans hsum
  have hdom : -(passageTime ξ.ω (wPos D G σ ξ 0) (wPos D G σ ξ (r : ℤ)) : ℝ) ≤
      D.b ξ.ω 0 (wPos D G σ ξ 0) (wPos D G σ ξ (r : ℤ)) :=
    (abs_le.1 (hV.dominated 0 h0Icc _ _)).1
  have hw0 : wPos D G σ ξ 0 = y0 D G σ ξ := by
    unfold wPos
    rw [zPos_zero, crossIter_zero, zero_add]
  have hwr : wPos D G σ ξ (r : ℤ) = zPos D ξ (r : ℤ) + y0 D G σ ((crossStep D)^[r] ξ) := by
    unfold wPos
    rw [recBound_crossIter_nat]
  set p : ℕ → Vertex := fun j => zPos D ξ (j : ℤ) with hp
  have hp0 : p 0 = 0 := by simp [hp]
  have hTj : ∀ j : ℕ, (passageTime ((crossStep D)^[j] ξ).ω 0 (zPos D ((crossStep D)^[j] ξ) 1) : ℝ) =
      passageTime ξ.ω (p j) (p (j + 1)) := by
    intro j
    obtain ⟨hω, hz⟩ := hc (j : ℤ)
    rw [← recBound_crossIter_nat ξ j, hω, passageTime_latticeShift, hz 1]
    have h1 : (1 : ℤ) + (j : ℤ) = ((j + 1 : ℕ) : ℤ) := by push_cast; ring
    simp only [hp, h1, zero_add, sub_add_cancel]
  have hTr : (passageTime ((crossStep D)^[r] ξ).ω 0 (y0 D G σ ((crossStep D)^[r] ξ)) : ℝ) =
      passageTime ξ.ω (p r) (p r + y0 D G σ ((crossStep D)^[r] ξ)) := by
    rw [← recBound_crossIter_nat ξ r, (hc (r : ℤ)).1, passageTime_latticeShift, recBound_crossIter_nat]
    simp only [hp, zero_add, add_comm]
  have hsumeq : ∑ j ∈ Finset.range r,
      (passageTime ((crossStep D)^[j] ξ).ω 0 (zPos D ((crossStep D)^[j] ξ) 1) : ℝ) =
      ∑ j ∈ Finset.range r, (passageTime ξ.ω (p j) (p (j + 1)) : ℝ) :=
    Finset.sum_congr rfl fun j _ => hTj j
  refine ⟨?_, hS1, ?_, ?_⟩
  · rw [hS]
    exact Finset.sum_nonneg fun k _ => hnn k
  · linarith
  · rw [hsumeq, hTr, hw0, hwr]
    exact recBound_triangle ξ.ω (y0 D G σ ξ) (y0 D G σ ((crossStep D)^[r] ξ)) p hp0 r

/-- **The defect `D_Ũ` and its pointwise bound** (`recordDefect_bounds`). For `P_σ`-almost every `χ ∈ Ũ`, with `r = r_Ũ(χ)`: `D_Ũ(χ) ≥ 0`,
`D_Ũ(χ) = T_ω(w_0, w_r) - B_a^ω(w_0, w_r)`, `D_Ũ(χ) ≤ 2 T_ω(w_0, w_r)`, and
`T_ω(w_0, w_r) ≤ T_ω(0, y_0(χ)) + ∑_{j<r} T_{ω_j}(0, z_1(S^j χ)) + T_{ω_r}(0, y_0(S^r χ))` where `ω_j` is the
environment of `S^j χ`. The record step is the hypothesis `h181` (the conclusion of `recordStep_spec`):
`w_r = ℓ_{K_Ũ}`, so `D_Ũ` is the defect sum along the field ray from `w_0` to `w_r`, which is `T - B_a ≥ 0`;
`|B_a| ≤ T` gives `D_Ũ ≤ 2 T`; the covariance of the crossing orbit gives `ω_j = θ_{z_j} ω`,
`z_1(S^j χ) = z_{j+1} - z_j`, and `T_{θ_z ω}(x - z, y - z) = T_ω(x, y)` turns the three terms into the passage
times along `w_0 → 0 → z_r → w_r`. -/
theorem recordDefect_bounds_route_of_recordStep (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {Gm Ga Gb : Config → Vertex → Ray}
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {u : Plane} (σ : Bool)
    (R₀ : ℕ)
    (h181 : ∀ᵐ ξ ∂(sigmaMeasure D G P Gm Ga Gb Ω u σ), ξ ∈ recordSet D G Gm Ga Gb Ω u σ R₀ →
      1 ≤ recordIndex D G Gm Ga Gb Ω u σ R₀ ξ ∧
      inducedMap (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀) ξ = (inducedMap (crossStep D) (crossSection D G Gm Ga Gb Ω u σ R₀))^[recordIndex D G Gm Ga Gb Ω u σ R₀ ξ] ξ ∧
      ((returnTime (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀) ξ : ℕ) : ℤ) = returnIndex (crossStep D) (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀) ξ (recordIndex D G Gm Ga Gb Ω u σ R₀ ξ : ℕ) ∧
      1 ≤ recordStep D G Gm Ga Gb Ω u σ R₀ ξ ∧
      wPos D G σ ξ (returnTime (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀) ξ : ℕ) = lineVertex D G σ ξ (recordStep D G Gm Ga Gb Ω u σ R₀ ξ).toNat) :
    ∀ᵐ ξ ∂(sigmaMeasure D G P Gm Ga Gb Ω u σ), ξ ∈ recordSet D G Gm Ga Gb Ω u σ R₀ →
      0 ≤ recordDefect D G Gm Ga Gb Ω u σ R₀ ξ ∧
      recordDefect D G Gm Ga Gb Ω u σ R₀ ξ = (passageTime ξ.ω (wPos D G σ ξ 0) (wPos D G σ ξ (returnTime (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀) ξ : ℕ)) : ℝ) -
        D.b ξ.ω 0 (wPos D G σ ξ 0) (wPos D G σ ξ (returnTime (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀) ξ : ℕ)) ∧
      recordDefect D G Gm Ga Gb Ω u σ R₀ ξ ≤ 2 * (passageTime ξ.ω (wPos D G σ ξ 0) (wPos D G σ ξ (returnTime (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀) ξ : ℕ)) : ℝ) ∧
      (passageTime ξ.ω (wPos D G σ ξ 0) (wPos D G σ ξ (returnTime (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀) ξ : ℕ)) : ℝ) ≤
        (passageTime ξ.ω 0 (y0 D G σ ξ) : ℝ) +
          (∑ j ∈ Finset.range (returnTime (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀) ξ),
            (passageTime ((crossStep D)^[j] ξ).ω 0 (zPos D ((crossStep D)^[j] ξ) 1) : ℝ)) +
          (passageTime ((crossStep D)^[returnTime (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀) ξ] ξ).ω 0
            (y0 D G σ ((crossStep D)^[returnTime (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀) ξ] ξ)) : ℝ) := by
  have hac1 : sigmaMeasure D G P Gm Ga Gb Ω u σ ≪ plusMeasure P D Ω u :=
    ProbabilityTheory.cond_absolutelyContinuous
  have hac2 : plusMeasure P D Ω u ≪ crossMeasure P D Ω := ProbabilityTheory.cond_absolutelyContinuous
  have hcov := (hac1.trans hac2).ae_le (ae_crossIter_covariant_route P hP hD hΩ)
  filter_upwards [h181, hcov] with ξ h1 hc hU
  have hξ : ξ.ω ∈ Ω := hU.1.1.1.1.2.1
  exact recBound_pointwise hΩ σ hξ (fun j => ⟨(hc j).1, fun n => ((hc j).2 n).1⟩)
    (returnTime (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀) ξ)
    (recordStep D G Gm Ga Gb Ω u σ R₀ ξ).toNat (h1 hU).2.2.2.2 _ rfl

/-! ### Integrability -/

/-- Integrability for the restricted measure gives integrability for the conditional measure. -/
private theorem recBound_integrable_cond {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {s : Set Y}
    {f : Y → ℝ} (h : Integrable f (μ.restrict s)) : Integrable f (μ[|s]) := by
  unfold ProbabilityTheory.cond
  by_cases h0 : μ s = 0
  · rw [Measure.restrict_eq_zero.2 h0, smul_zero]
    exact integrable_zero_measure
  · exact h.smul_measure (ENNReal.inv_ne_top.2 h0)

/-- The box `[-N, N]²` of vertices. -/
private def recBound_box (N : ℕ) : Finset Vertex :=
  Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(N : ℤ)) N

/-- `h_N(χ) = ∑_{x ∈ [-N, N]²} T_ω(0, x)`. -/
private noncomputable def recBound_h {D : VarData} (N : ℕ) (ξ : CrossState D) : ℝ :=
  ∑ x ∈ recBound_box N, (passageTime ξ.ω 0 x : ℝ)

private theorem recBound_le_h {D : VarData} {N : ℕ} {ξ : CrossState D} {x : Vertex}
    (hx : x ∈ recBound_box N) : (passageTime ξ.ω 0 x : ℝ) ≤ recBound_h N ξ :=
  Finset.single_le_sum (f := fun x => (passageTime ξ.ω 0 x : ℝ)) (fun _ _ => NNReal.coe_nonneg _) hx

/-- `z_1 ∈ [-1, 1]²` (the crossing moves to an adjacent cell). -/
private theorem recBound_zPos_mem_box {D : VarData} (ξ : CrossState D) :
    zPos D ξ 1 ∈ recBound_box 1 := by
  have h := crossFlux_norm_zPos_one_le ξ
  have h2 : ‖toPlane (zPos D ξ 1)‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (toPlane (zPos D ξ 1))]
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h2
  simp only [toPlane] at h2
  simp at h2
  have h1 : ((zPos D ξ 1).1 : ℝ) ^ 2 ≤ 1 := by nlinarith [sq_nonneg ((zPos D ξ 1).2 : ℝ)]
  have h3 : ((zPos D ξ 1).2 : ℝ) ^ 2 ≤ 1 := by nlinarith [sq_nonneg ((zPos D ξ 1).1 : ℝ)]
  have e1 : |((zPos D ξ 1).1 : ℝ)| ≤ 1 := (sq_le_one_iff_abs_le_one _).1 h1
  have e2 : |((zPos D ξ 1).2 : ℝ)| ≤ 1 := (sq_le_one_iff_abs_le_one _).1 h3
  have f1 : |(zPos D ξ 1).1| ≤ 1 := by exact_mod_cast e1
  have f2 : |(zPos D ξ 1).2| ≤ 1 := by exact_mod_cast e2
  simp only [recBound_box, Finset.mem_product, Finset.mem_Icc]
  have g1 := abs_le.1 f1
  have g2 := abs_le.1 f2
  push_cast
  exact ⟨⟨g1.1, g1.2⟩, ⟨g2.1, g2.2⟩⟩

/-- On `Ũ ⊆ U ⊆ {‖y_0‖₁ ≤ R_0}`, `y_0 ∈ [-R_0, R_0]²`. -/
private theorem recBound_y0_mem_box {D : VarData} {G : ContourField} {Gm Ga Gb : Config → Vertex → Ray}
    {Ω : Set Config} {u : Plane} {σ : Bool} {R₀ : ℕ} {ξ : CrossState D}
    (hξ : ξ ∈ recordSet D G Gm Ga Gb Ω u σ R₀) : y0 D G σ ξ ∈ recBound_box R₀ := by
  have h : (y0 D G σ ξ).1.natAbs + (y0 D G σ ξ).2.natAbs ≤ R₀ := hξ.1.1.2
  simp only [recBound_box, Finset.mem_product, Finset.mem_Icc]
  omega

/-- The generic integrability argument: a function bounded a.e. on `U` by
`2 (h₀ + ∑_{j<r_U} h₁ ∘ T^j + h₀ ∘ T_U)` with `h₀, h₁ ∈ L¹(μ)` is integrable for `μ(· | U)`. The first and
third terms are integrable by the invariance of `μ(· | U)` under the first-return map `T_U`; the middle term is the
weighted Kac inequality for the first return to `U` of the measurable equivalence that agrees with `T` almost
surely (`aeInvEquiv`). -/
private theorem recBound_integrable_of_bound {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {T R : X → X} (hT : MeasurePreserving T μ μ)
    (hR : MeasurePreserving R μ μ) (hinv : ∀ᵐ x ∂μ, R (T x) = x ∧ T (R x) = x) {U : Set X}
    (hU : MeasurableSet U) (hmp : MeasurePreserving (inducedMap T U) (μ[|U]) (μ[|U]))
    {h₀ h₁ : X → ℝ} (hh₀ : Integrable h₀ μ) (hh₁ : Integrable h₁ μ) {F : X → ℝ}
    (hFm : AEStronglyMeasurable F (μ[|U]))
    (hb : ∀ᵐ x ∂μ, x ∈ U → ‖F x‖ ≤
      2 * (h₀ x + ∑ j ∈ Finset.range (returnTime T U x), h₁ (T^[j] x) + h₀ (inducedMap T U x))) :
    Integrable F (μ[|U]) := by
  have hTe := measurePreserving_aeInvEquiv hT hR hinv
  have hae := ae_mem_aeInvSet hT hR hinv
  have hF2 : Integrable (fun x => birkhoffSum (aeInvEquiv hT hR) h₁
      (firstReturnTime (aeInvEquiv hT hR) U x) x) (μ.restrict U) :=
    integrable_birkhoffSum_firstReturnTime hTe hU hh₁
  have hI0 : Integrable h₀ (μ[|U]) := recBound_integrable_cond (hh₀.mono_measure Measure.restrict_le_self)
  have hI2 : Integrable (fun x => birkhoffSum (aeInvEquiv hT hR) h₁
      (firstReturnTime (aeInvEquiv hT hR) U x) x) (μ[|U]) := recBound_integrable_cond hF2
  have hI3 : Integrable (fun x => h₀ (inducedMap T U x)) (μ[|U]) :=
    hmp.integrable_comp_of_integrable hI0
  have hbd : Integrable (fun x => 2 * (h₀ x + birkhoffSum (aeInvEquiv hT hR) h₁
      (firstReturnTime (aeInvEquiv hT hR) U x) x + h₀ (inducedMap T U x))) (μ[|U]) :=
    ((hI0.add hI2).add hI3).const_mul 2
  refine hbd.mono' hFm ?_
  have h1 : ∀ᵐ x ∂μ, x ∈ U → ‖F x‖ ≤ 2 * (h₀ x + birkhoffSum (aeInvEquiv hT hR) h₁
      (firstReturnTime (aeInvEquiv hT hR) U x) x + h₀ (inducedMap T U x)) := by
    filter_upwards [hb, hae] with x hx hxa hxU
    have e1 : birkhoffSum (aeInvEquiv hT hR) h₁ (firstReturnTime (aeInvEquiv hT hR) U x) x =
        ∑ j ∈ Finset.range (returnTime T U x), h₁ (T^[j] x) := by
      rw [← returnTime_aeInvEquiv_of_mem hT hR hxa U]
      unfold birkhoffSum
      exact Finset.sum_congr rfl fun j _ => by rw [iterate_aeInvEquiv_of_mem hT hR hxa j]
    rw [e1]
    exact hx hxU
  have h2 := (ae_restrict_iff' hU).2 h1
  unfold ProbabilityTheory.cond
  exact Measure.ae_smul_measure h2 _

/-- `h_N ∈ L¹(P_σ)` for every `N`: each `T(0, x)` is `P_+`-integrable and `P_σ = P_+(· | Σ_σ)`. -/
private theorem recBound_integrable_h (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {Gm Ga Gb : Config → Vertex → Ray} {D : VarData}
    (hD : IsVarParam P Ga Gb D) {G : ContourField} {Ω : Set Config} {u : Plane} (σ : Bool) (N : ℕ) : Integrable (recBound_h (D := D) N) (sigmaMeasure D G P Gm Ga Gb Ω u σ) := by
  unfold recBound_h
  refine integrable_finsetSum _ fun x _ => ?_
  exact recBound_integrable_cond
    ((integrable_passageTime_plusMeasure_route P hP hD x).mono_measure
      Measure.restrict_le_self)

/-! ### Measurability of the defect -/

private theorem recBound_measurable_crossIter (D : VarData) (hS : Measurable (crossStep D))
    (hR : Measurable (crossBack D)) (n : ℤ) : Measurable (crossIter D n) := by
  by_cases hn : 0 ≤ n
  · have h : crossIter D n = (crossStep D)^[n.toNat] := funext (crossIter_of_nonneg hn)
    rw [h]
    exact hS.iterate _
  · have h : crossIter D n = (crossBack D)^[(-n).toNat] :=
      funext (crossIter_of_neg (not_le.1 hn))
    rw [h]
    exact hR.iterate _

/-- `ξ ↦ w_{n(ξ)}(ξ)` is Borel for a Borel `ℤ`-valued `n`. -/
private theorem recBound_measurable_wPos_comp (P : Measure Config) {Ga Gb : Config → Vertex → Ray}
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    (hG : IsContourGraph P Ga Gb D G) (σ : Bool) (hS : Measurable (crossStep D))
    (hR : Measurable (crossBack D)) {n : CrossState D → ℤ} (hn : Measurable n) :
    Measurable fun ξ : CrossState D => wPos D G σ ξ (n ξ) := by
  have hF : Measurable fun p : CrossState D × ℤ => wPos D G σ p.1 p.2 :=
    measurable_from_prod_countable_left fun k =>
      recordY0_measurable_wPos P hD hG σ k (recBound_measurable_crossIter D hS hR k)
  exact (hF.comp (measurable_id.prodMk hn) :)

/-- `ξ ↦ T_ω(x(ξ), y(ξ))` is Borel for Borel vertex-valued `x`, `y`. -/
private theorem recBound_measurable_passageTime {D : VarData} {x y : CrossState D → Vertex}
    (hx : Measurable x) (hy : Measurable y) :
    Measurable fun ξ : CrossState D => (passageTime ξ.ω (x ξ) (y ξ) : ℝ) := by
  have hF : Measurable fun p : CrossState D × (Vertex × Vertex) =>
      (passageTime p.1.ω p.2.1 p.2.2 : ℝ) :=
    measurable_from_prod_countable_left fun q =>
      (Shape.measurable_passageTime_real q.1 q.2).comp (crossMeas_measurable_ω D)
  exact (hF.comp (measurable_id.prodMk (hx.prodMk hy)) :)

/-- `ξ ↦ b_0^ω(x(ξ), y(ξ))` is Borel for Borel vertex-valued `x`, `y`. -/
private theorem recBound_measurable_b {P : Measure Config} {Ga Gb : Config → Vertex → Ray}
    {D : VarData} (hD : IsVarParam P Ga Gb D) {x y : CrossState D → Vertex}
    (hx : Measurable x) (hy : Measurable y) :
    Measurable fun ξ : CrossState D => D.b ξ.ω 0 (x ξ) (y ξ) := by
  have hF : Measurable fun p : CrossState D × (Vertex × Vertex) => D.b p.1.ω 0 p.2.1 p.2.2 :=
    measurable_from_prod_countable_left fun q =>
      (hD.family.left_measurable q.1 q.2).comp (crossMeas_measurable_ω D)
  exact (hF.comp (measurable_id.prodMk (hx.prodMk hy)) :)

/-- **Integrability of the defect:** `D_Ũ ∈ L¹(P_Ũ)`, i.e. `∫_Ũ D_Ũ dP_σ < ∞`. The record step is the hypothesis `h181` (the conclusion of
`recordStep_spec`), used through the pointwise bounds: `0 ≤ D_Ũ ≤ 2 T_ω(w_0, w_r)` and `T_ω(w_0, w_r) ≤ T_ω(0, y_0(χ)) +
∑_{j<r_Ũ(χ)} T_{ω_j}(0, z_1(S^j χ)) + T_{ω_r}(0, y_0(S_Ũ χ))`, where `T(0, y_0) ≤ h_{R_0}` on `Ũ ⊆ U` and
`T(0, z_1) ≤ h_1` (`z_1 ∈ [-1, 1]²`) for `h_N = ∑_{x ∈ [-N, N]²} T(0, x)`, which is `P_σ`-integrable by the integrability of passage times and
`P_σ ≤ P_+ / P_+(Σ_σ)`. The first and third terms have the same integral for `P_Ũ` (invariance under `S_Ũ`); the
middle term is integrable by the weighted Kac inequality for the first return to `Ũ` (the excursion towers of `Ũ` are
disjoint in `Σ_σ`), applied to the measurable equivalence that agrees with `S` almost surely. -/
theorem integrable_recordDefect_route_of_recordStep (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (hGm : IsCanonicalFamily P Gm (-a)) (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    (hG : IsContourGraph P Ga Gb D G) {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {u : Plane} (hu : IsGapDirection μ a b u) (σ : Bool)
    (hpos : 0 < plusMeasure P D Ω u (sigmaSet D G Gm Ga Gb Ω u σ))
    (R₀ : ℕ)
    (h181 : ∀ᵐ ξ ∂(sigmaMeasure D G P Gm Ga Gb Ω u σ), ξ ∈ recordSet D G Gm Ga Gb Ω u σ R₀ →
      1 ≤ recordIndex D G Gm Ga Gb Ω u σ R₀ ξ ∧
      inducedMap (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀) ξ = (inducedMap (crossStep D) (crossSection D G Gm Ga Gb Ω u σ R₀))^[recordIndex D G Gm Ga Gb Ω u σ R₀ ξ] ξ ∧
      ((returnTime (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀) ξ : ℕ) : ℤ) = returnIndex (crossStep D) (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀) ξ (recordIndex D G Gm Ga Gb Ω u σ R₀ ξ : ℕ) ∧
      1 ≤ recordStep D G Gm Ga Gb Ω u σ R₀ ξ ∧
      wPos D G σ ξ (returnTime (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀) ξ : ℕ) = lineVertex D G σ ξ (recordStep D G Gm Ga Gb Ω u σ R₀ ξ).toNat) :
    Integrable (recordDefect D G Gm Ga Gb Ω u σ R₀) ((sigmaMeasure D G P Gm Ga Gb Ω u σ)[|recordSet D G Gm Ga Gb Ω u σ R₀]) := by
  obtain ⟨hprob, -, hS, hR, hinv, -⟩ :=
    sigmaMeasure_invariant_route P hP hab hGm hGa hGb hD hG hΩ hμ hu σ hpos
  have := hprob
  have hUm : MeasurableSet (recordSet D G Gm Ga Gb Ω u σ R₀) :=
    (measurable_stepCocycle_route P hP hab hGm hGa hGb hD hG hΩ hμ hu σ R₀).2.2
  obtain ⟨hmp, hfirst, -, -⟩ := inducedMap_recordSet_measurePreserving_route_of_measurableSet P hP hab hGm
    hGa hGb hD hG hΩ hμ hu σ hpos R₀ hUm
  obtain ⟨hrmeas, -, -, -, -, -, -, -⟩ := inducedMap_spec_of_aeInv hS hR hinv hUm
  have hbd := recordDefect_bounds_route_of_recordStep P hP hD hΩ σ R₀ h181
  have hh₀ := recBound_integrable_h (G := G) (Gm := Gm) (Ω := Ω) (u := u) P hP hD σ R₀
  have hh₁ := recBound_integrable_h (G := G) (Gm := Gm) (Ω := Ω) (u := u) P hP hD σ 1
  -- the measurability of the defect, from its expression `T - B_a`
  have hw0 : Measurable fun ξ : CrossState D => wPos D G σ ξ 0 :=
    recBound_measurable_wPos_comp P hD hG σ hS.measurable hR.measurable (n := fun _ => 0) measurable_const
  have hwr : Measurable fun ξ : CrossState D => wPos D G σ ξ
      ((returnTime (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀) ξ : ℕ) : ℤ) :=
    recBound_measurable_wPos_comp P hD hG σ hS.measurable hR.measurable
      (n := fun ξ => ((returnTime (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀) ξ : ℕ) : ℤ))
      ((measurable_of_countable (fun n : ℕ => (n : ℤ))).comp hrmeas)
  have hFm : Measurable fun ξ : CrossState D =>
      (passageTime ξ.ω (wPos D G σ ξ 0) (wPos D G σ ξ
        ((returnTime (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀) ξ : ℕ) : ℤ)) : ℝ) -
      D.b ξ.ω 0 (wPos D G σ ξ 0) (wPos D G σ ξ
        ((returnTime (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀) ξ : ℕ) : ℤ)) :=
    (recBound_measurable_passageTime hw0 hwr).sub (recBound_measurable_b hD hw0 hwr)
  have hFae : ∀ᵐ ξ ∂((sigmaMeasure D G P Gm Ga Gb Ω u σ)[|recordSet D G Gm Ga Gb Ω u σ R₀]),
      (passageTime ξ.ω (wPos D G σ ξ 0) (wPos D G σ ξ
        ((returnTime (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀) ξ : ℕ) : ℤ)) : ℝ) -
      D.b ξ.ω 0 (wPos D G σ ξ 0) (wPos D G σ ξ
        ((returnTime (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀) ξ : ℕ) : ℤ)) =
      recordDefect D G Gm Ga Gb Ω u σ R₀ ξ := by
    have h1 : ∀ᵐ ξ ∂(sigmaMeasure D G P Gm Ga Gb Ω u σ), ξ ∈ recordSet D G Gm Ga Gb Ω u σ R₀ →
        (passageTime ξ.ω (wPos D G σ ξ 0) (wPos D G σ ξ
          ((returnTime (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀) ξ : ℕ) : ℤ)) : ℝ) -
        D.b ξ.ω 0 (wPos D G σ ξ 0) (wPos D G σ ξ
          ((returnTime (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀) ξ : ℕ) : ℤ)) =
        recordDefect D G Gm Ga Gb Ω u σ R₀ ξ := by
      filter_upwards [hbd] with ξ hb hU
      exact (hb hU).2.1.symm
    have h2 := (ae_restrict_iff' hUm).2 h1
    unfold ProbabilityTheory.cond
    exact Measure.ae_smul_measure h2 _
  refine recBound_integrable_of_bound hS hR hinv hUm hmp hh₀ hh₁
    (hFm.aestronglyMeasurable.congr hFae) ?_
  filter_upwards [hbd, hfirst] with ξ hb hf hU
  obtain ⟨hnn, -, hle, htri⟩ := hb hU
  have hfU : inducedMap (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀) ξ ∈
      recordSet D G Gm Ga Gb Ω u σ R₀ := (hf hU).1.2.1
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  have ha : (passageTime ξ.ω 0 (y0 D G σ ξ) : ℝ) ≤ recBound_h R₀ ξ :=
    recBound_le_h (recBound_y0_mem_box hU)
  have hs : ∑ j ∈ Finset.range (returnTime (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀) ξ),
      (passageTime ((crossStep D)^[j] ξ).ω 0 (zPos D ((crossStep D)^[j] ξ) 1) : ℝ) ≤
      ∑ j ∈ Finset.range (returnTime (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀) ξ),
        recBound_h 1 ((crossStep D)^[j] ξ) :=
    Finset.sum_le_sum fun j _ => recBound_le_h (recBound_zPos_mem_box _)
  have hc : (passageTime ((crossStep D)^[returnTime (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀) ξ] ξ).ω 0
      (y0 D G σ ((crossStep D)^[returnTime (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀) ξ] ξ)) : ℝ) ≤
      recBound_h R₀ (inducedMap (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀) ξ) :=
    recBound_le_h (recBound_y0_mem_box hfU)
  linarith

end AhlbergHoffman.A2.PartE
