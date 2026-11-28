/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartE.Core
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily
public import AhlbergHoffman.A2.Surface.SlopeSet
public import AhlbergHoffman.A2.Surface.IsGap
public import AhlbergHoffman.A2.Surface.EndsCCW
public import AhlbergHoffman.A2.PartE.Route.CrossIterCov
public import AhlbergHoffman.A2.PartE.Route.HitCovariant
public import AhlbergHoffman.A2.PartE.Route.HitLineUnique
public import AhlbergHoffman.A2.PartE.Route.LineCore
public import AhlbergHoffman.A2.PartE.Route.RecordLeaves
public import AhlbergHoffman.A2.PartE.Route.RecordWrappers
public import AhlbergHoffman.A2.PartE.Route.RecordY0
public import AhlbergHoffman.A2.PartE.Route.SigmaMeasure

/-!
# The record step and the telescoping of the record returns

Facts for the last step of the gap-emptiness theorem.

`S_U` is the first-return map of `S = crossStep D` to the cross-section `U`, `Ũ ⊆ U` is the record set and `S_Ũ` the
first-return map of `S` to `Ũ`. All almost sure statements are for `P_σ`; the covariances of the line and of the
crossing sequence hold along the whole `S`-orbit of `P_σ`-almost every state (they are stated for all `n : ℤ`), and the
facts at the iterates `S_Ũ^q χ` come from the invariance of `P_σ(· | Ũ)` under `S_Ũ`.

* `recordStep_spec_route`: the orbit times of `χ ∈ U` in `U` are the `n_m(χ)` and `Ũ ⊆ U`, so the
  first return time to `Ũ` is `n_{m_Ũ(χ)}(χ)` with `m_Ũ(χ)` the least `m ≥ 1` with `S_U^m χ ∈ Ũ` (it exists by the record returns);
  `K_Ũ(χ) = K_U^{(m_Ũ(χ))}(χ) ≥ 1` since `χ ∈ Ũ`, and `w_{n_m}` is reached from `w_0` after `K_U^{(m)}` steps along the
  line (`stepDist_lineField_eq_route`, `exists_line_of_mem_sigmaSet_route`).
* `lineVertex_iterate_inducedMap_route`: induction on `q` along `S_Ũ^q χ = S^{ñ_q(χ)} χ`.
* `sum_recordDefect_iterate_route`: the blocks of the previous item concatenate, `Δ_a` is covariant (`b_0` is, by the
  covariance of `b` at `t = 0`), and the sum is `T_ω - B_a` by the defect along a tight trajectory.
-/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal NNReal

namespace AhlbergHoffman.A2.PartE

open PartB.CornerFlux PartB.CornerFlux.Contour PartD

/-- The least visit of `V ⊆ U` by the induced map `S_U` is the first return of `S` to `V`: for `ξ` whose
`S`-orbit times in `U` are the strictly increasing `n_m(ξ)`, with `S_U^m ξ = S^{n_m} ξ`, and `S_U^m ξ ∈ V` for some
`m ≥ 1`, the first return time of `S` to `V` is `n_{m_V}` with `m_V` the least such `m`. -/
private theorem recSteps_returnTime_eq (D : VarData) {U V : Set (CrossState D)} (hVU : V ⊆ U)
    {ξ : CrossState D}
    (hmono : StrictMono (returnIndex (crossStep D) (crossBack D) U ξ))
    (hbd : ∀ m : ℕ, (m : ℤ) ≤ returnIndex (crossStep D) (crossBack D) U ξ m)
    (hiff : ∀ n : ℤ, crossIter D n ξ ∈ U ↔
      ∃ m : ℤ, returnIndex (crossStep D) (crossBack D) U ξ m = n)
    (hiter : ∀ m : ℕ, (inducedMap (crossStep D) U)^[m] ξ =
      crossIter D (returnIndex (crossStep D) (crossBack D) U ξ m) ξ)
    (hex : ∃ k : ℕ, 1 ≤ k ∧ (inducedMap (crossStep D) U)^[k] ξ ∈ V) :
    1 ≤ returnTime (inducedMap (crossStep D) U) V ξ ∧
      ((returnTime (crossStep D) V ξ : ℕ) : ℤ) = returnIndex (crossStep D) (crossBack D) U ξ
        (returnTime (inducedMap (crossStep D) U) V ξ : ℕ) ∧
      inducedMap (crossStep D) V ξ =
        (inducedMap (crossStep D) U)^[returnTime (inducedMap (crossStep D) U) V ξ] ξ := by
  obtain ⟨hm1, hmV⟩ := returnTime_spec hex
  generalize hm : returnTime (inducedMap (crossStep D) U) V ξ = m at hm1 hmV ⊢
  have hN1 : (1 : ℤ) ≤ returnIndex (crossStep D) (crossBack D) U ξ m :=
    le_trans (by exact_mod_cast hm1) (hbd m)
  generalize hN : returnIndex (crossStep D) (crossBack D) U ξ m = N at hN1 ⊢
  have hNV : (crossStep D)^[N.toNat] ξ ∈ V := by
    rw [← crossIter_of_nonneg (by omega : 0 ≤ N), ← hN, ← hiter m]
    exact hmV
  have hex2 : ∃ k : ℕ, 1 ≤ k ∧ (crossStep D)^[k] ξ ∈ V := ⟨N.toNat, by omega, hNV⟩
  obtain ⟨hr1, hrV⟩ := returnTime_spec hex2
  have hle : returnTime (crossStep D) V ξ ≤ N.toNat := returnTime_le (by omega) hNV
  have hind : inducedMap (crossStep D) V ξ = (crossStep D)^[returnTime (crossStep D) V ξ] ξ := rfl
  generalize hr : returnTime (crossStep D) V ξ = r at hr1 hrV hle hind ⊢
  have hrU : crossIter D (r : ℤ) ξ ∈ U := by
    rw [crossIter_of_nonneg (by omega : (0 : ℤ) ≤ r), Int.toNat_natCast]
    exact hVU hrV
  obtain ⟨m', hm'⟩ := (hiff _).1 hrU
  have hm'pos : 0 < m' := by
    by_contra hneg
    have h1 := hmono.monotone (not_lt.1 hneg)
    rw [hm', (returnIndex_zero : returnIndex (crossStep D) (crossBack D) U ξ 0 = 0)] at h1
    omega
  obtain ⟨k, hk⟩ : ∃ k : ℕ, m' = (k : ℤ) := ⟨m'.toNat, by omega⟩
  subst hk
  have hkV : (inducedMap (crossStep D) U)^[k] ξ ∈ V := by
    rw [hiter k, hm', crossIter_of_nonneg (by omega : (0 : ℤ) ≤ r), Int.toNat_natCast]
    exact hrV
  have hmk : m ≤ k := by
    have h := returnTime_le (T := inducedMap (crossStep D) U) (U := V) (x := ξ) (k := k)
      (by omega) hkV
    rwa [hm] at h
  have hNr : N ≤ (r : ℤ) := by
    rw [← hN, ← hm']
    exact hmono.monotone (by exact_mod_cast hmk)
  have hrN : (r : ℤ) = N := by omega
  have hrnat : r = N.toNat := by omega
  refine ⟨hm1, hrN, ?_⟩
  rw [hind, hiter m, hN, crossIter_of_nonneg (by omega : 0 ≤ N), hrnat]

/-- The vertices `ℓ_j` of the line lie in the hit set when `w_0` does. -/
private theorem recSteps_lineVertex_mem (D : VarData) (G : ContourField) (σ : Bool) (ξ : CrossState D)
    (h0 : wPos D G σ ξ 0 ∈ hitSet D G ξ σ) (j : ℕ) : lineVertex D G σ ξ j ∈ hitSet D G ξ σ := by
  rw [wPos_zero] at h0
  rw [lineVertex_eq_iterate]
  induction j with
  | zero => exact h0
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact (lineSucc_mem_hitSet_segment_route D G ξ σ).1 _ ih

/-- One step of the line: `ℓ_{k+1} = ℓ_k + (arrow at ℓ_k)`. -/
private theorem recSteps_lineVertex_succ (D : VarData) (G : ContourField) (σ : Bool) (ξ : CrossState D)
    (k : ℕ) : lineVertex D G σ ξ (k + 1) =
      lineVertex D G σ ξ k + lineField D G σ ξ (lineVertex D G σ ξ k) := by
  rw [lineVertex_eq_iterate, Function.iterate_succ_apply', ← lineVertex_eq_iterate,
    lineSucc_eq_add_lineField]

/-- If the line of `ξ'` starts at `ℓ_K(ξ) - z` and its arrows are the translated arrows of `ξ` along the hit set of
`ξ`, then all its vertices are the translated vertices `ℓ_{K+k}(ξ) - z`. -/
private theorem recSteps_lineVertex_shift (D : VarData) (G : ContourField) (σ : Bool)
    (ξ ξ' : CrossState D) (z : Vertex) (K : ℕ)
    (hmem : ∀ j : ℕ, lineVertex D G σ ξ j ∈ hitSet D G ξ σ)
    (hcov : ∀ v ∈ hitSet D G ξ σ, lineField D G σ ξ' (v - z) = lineField D G σ ξ v)
    (h0 : lineVertex D G σ ξ' 0 + z = lineVertex D G σ ξ K) (k : ℕ) :
    lineVertex D G σ ξ' k + z = lineVertex D G σ ξ (K + k) := by
  induction k with
  | zero => simpa using h0
  | succ k ih =>
    have hv : lineVertex D G σ ξ' k = lineVertex D G σ ξ (K + k) - z := eq_sub_of_add_eq ih
    rw [recSteps_lineVertex_succ D G σ ξ' k, ← add_assoc K k 1,
      recSteps_lineVertex_succ D G σ ξ (K + k), hv, hcov _ (hmem (K + k))]
    abel

/-- The vertex `w_n(ξ)` at the end of a step distance `K ≥ 1` along the line of `ξ` is `ℓ_K(ξ)`. -/
private theorem recSteps_wPos_eq_lineVertex (D : VarData) (G : ContourField) (σ : Bool)
    (ξ : CrossState D) {ℓ : ℤ → Vertex} (hinj : Function.Injective ℓ)
    (hs : ∀ k : ℤ, ℓ (k + 1) = lineSucc D G ξ σ (ℓ k)) (hrange : Set.range ℓ = hitSet D G ξ σ)
    (hw : ∀ n : ℤ, wPos D G σ ξ n ∈ hitSet D G ξ σ) (n : ℤ)
    (h1 : 1 ≤ stepDist (lineField D G σ ξ) (wPos D G σ ξ 0) (wPos D G σ ξ n)) :
    wPos D G σ ξ n =
      lineVertex D G σ ξ (stepDist (lineField D G σ ξ) (wPos D G σ ξ 0) (wPos D G σ ξ n)).toNat := by
  obtain ⟨a, ha⟩ : wPos D G σ ξ 0 ∈ Set.range ℓ := hrange ▸ hw 0
  obtain ⟨c, hc⟩ : wPos D G σ ξ n ∈ Set.range ℓ := hrange ▸ hw n
  have hd : stepDist (lineField D G σ ξ) (wPos D G σ ξ 0) (wPos D G σ ξ n) = c - a := by
    rw [← ha, ← hc]
    exact stepDist_lineField_eq_route D G σ ξ hinj hs a c
  have key : ∀ k : ℕ, lineVertex D G σ ξ k = ℓ (a + k) := fun k =>
    lineVertex_eq_line D G hs (by rw [← wPos_zero]; exact ha) k
  rw [hd] at h1 ⊢
  rw [key, ← hc]
  congr 1
  omega

/-- The facts of almost every `χ ∈ Ũ` that hold at `P_σ`-almost every point of `Ũ` hold at every iterate
`S_Ũ^q χ` of almost every `χ ∈ Ũ`: `S_Ũ` preserves `P_σ(· | Ũ)` and `P_σ(· | Ũ) ≪ P_σ`. -/
private theorem recSteps_ae_iterates (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (hGm : IsCanonicalFamily P Gm (-a)) (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    (hG : IsContourGraph P Ga Gb D G) {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {u : Plane} (hu : IsGapDirection μ a b u) (σ : Bool)
    (hpos : 0 < plusMeasure P D Ω u (sigmaSet D G Gm Ga Gb Ω u σ))
    (R₀ : ℕ) {Q : CrossState D → Prop}
    (hE : ∀ᵐ ξ ∂(sigmaMeasure D G P Gm Ga Gb Ω u σ), ξ ∈ recordSet D G Gm Ga Gb Ω u σ R₀ → Q ξ) :
    ∀ᵐ ξ ∂(sigmaMeasure D G P Gm Ga Gb Ω u σ), ξ ∈ recordSet D G Gm Ga Gb Ω u σ R₀ →
      ∀ q : ℕ, Q ((inducedMap (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀))^[q] ξ) := by
  have hprob := sigmaMeasure_invariant_route P hP hab hGm hGa hGb hD hG hΩ hμ hu σ hpos
  have := hprob.1
  have hmeas : MeasurableSet (recordSet D G Gm Ga Gb Ω u σ R₀) :=
    (measurable_stepCocycle_route P hP hab hGm hGa hGb hD hG hΩ hμ hu σ R₀).2.2
  have hmp := (inducedMap_recordSet_measurePreserving_route P hP hab hGm hGa hGb hD hG hΩ hμ hu σ hpos
    R₀).1
  have hcond : ∀ᵐ ξ ∂((sigmaMeasure D G P Gm Ga Gb Ω u σ)[|recordSet D G Gm Ga Gb Ω u σ R₀]), Q ξ := by
    filter_upwards [ProbabilityTheory.cond_absolutelyContinuous.ae_le hE,
      ProbabilityTheory.ae_cond_mem hmeas] with ξ h hmem using h hmem
  have hall : ∀ᵐ ξ ∂((sigmaMeasure D G P Gm Ga Gb Ω u σ)[|recordSet D G Gm Ga Gb Ω u σ R₀]),
      ∀ q : ℕ, Q ((inducedMap (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀))^[q] ξ) :=
    ae_all_iff.2 fun q => (hmp.iterate q).quasiMeasurePreserving.ae hcond
  have hrestr : (sigmaMeasure D G P Gm Ga Gb Ω u σ).restrict (recordSet D G Gm Ga Gb Ω u σ R₀) ≪
      (sigmaMeasure D G P Gm Ga Gb Ω u σ)[|recordSet D G Gm Ga Gb Ω u σ R₀] :=
    Measure.absolutelyContinuous_smul (ENNReal.inv_ne_zero.2 (measure_ne_top _ _))
  exact (ae_restrict_iff' hmeas).1 (hrestr.ae_le hall)

/-- The covariance of the defect `Δ_a` under the lattice shift: `Δ_a(x' , y'; θ_z ω) = Δ_a(x' + z, y' + z; ω)` for
`ω ∈ Ω`, since `b_0` is covariant (`cocycle_covariant` at `t = 0`, `r_z(0) = 0`). -/
private theorem recSteps_edgeDefect_shift {P : Measure Config} {Gm Ga Gb : Config → Vertex → Ray}
    {D : VarData} {G : ContourField} {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {ω ω' : Config} (hω : ω ∈ Ω) (z : Vertex) (hω' : ω' = latticeShift z ω)
    {x y x' y' : Vertex} (hx : x' + z = x) (hy : y' + z = y) (h' : grid.Adj x' y') (h : grid.Adj x y) :
    edgeDefect D ω' x' y' h' = edgeDefect D ω x y h := by
  subst hω' hx hy
  unfold edgeDefect
  have h0Icc : (0 : ℝ) ∈ Icc 0 (D.L ω) := ⟨le_rfl, (hΩ.path ω hω).length_pos.le⟩
  have hb := hΩ.cocycle_covariant ω hω z 0 h0Icc x' y'
  rw [hΩ.param_zero ω hω z] at hb
  have he : latticeShift z ω ⟨s(x', y'), h'⟩ = ω ⟨s(x' + z, y' + z), h⟩ := by
    show ω (edgeTranslate z ⟨s(x', y'), h'⟩) = _
    congr 1
  rw [he, hb]

theorem recordStep_spec_route (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (hGm : IsCanonicalFamily P Gm (-a)) (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    (hG : IsContourGraph P Ga Gb D G) {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {u : Plane} (hu : IsGapDirection μ a b u) (σ : Bool)
    (hpos : 0 < plusMeasure P D Ω u (sigmaSet D G Gm Ga Gb Ω u σ))
    (R₀ : ℕ) (hR₀ : 0 < sigmaMeasure D G P Gm Ga Gb Ω u σ (baseSet D G Gm Ga Gb Ω u σ R₀)) :
    ∀ᵐ ξ ∂(sigmaMeasure D G P Gm Ga Gb Ω u σ), ξ ∈ recordSet D G Gm Ga Gb Ω u σ R₀ →
      1 ≤ recordIndex D G Gm Ga Gb Ω u σ R₀ ξ ∧
      inducedMap (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀) ξ = (inducedMap (crossStep D) (crossSection D G Gm Ga Gb Ω u σ R₀))^[recordIndex D G Gm Ga Gb Ω u σ R₀ ξ] ξ ∧
      ((returnTime (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀) ξ : ℕ) : ℤ) = returnIndex (crossStep D) (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀) ξ (recordIndex D G Gm Ga Gb Ω u σ R₀ ξ : ℕ) ∧
      1 ≤ recordStep D G Gm Ga Gb Ω u σ R₀ ξ ∧
      wPos D G σ ξ (returnTime (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀) ξ : ℕ) = lineVertex D G σ ξ (recordStep D G Gm Ga Gb Ω u σ R₀ ξ).toNat := by
  have hprob := sigmaMeasure_invariant_route P hP hab hGm hGa hGb hD hG hΩ hμ hu σ hpos
  have hac : sigmaMeasure D G P Gm Ga Gb Ω u σ ≪ plusMeasure P D Ω u :=
    ProbabilityTheory.cond_absolutelyContinuous
  have hsig : ∀ᵐ ξ ∂(sigmaMeasure D G P Gm Ga Gb Ω u σ), ξ ∈ sigmaSet D G Gm Ga Gb Ω u σ :=
    (measure_eq_zero_iff_ae_notMem.1 hprob.2.1).mono fun ξ h => by simpa using h
  obtain ⟨-, -, h169⟩ := measurable_y0_wPos_route P hP hab hGa hGb hD hG hΩ hμ hu σ
  have h172 := returnIndex_crossSection_route P hP hab hGm hGa hGb hD hG hΩ hμ hu σ hpos R₀
  have h179 := (recordSet_recurrent_route P hP hab hGm hGa hGb hD hG hΩ hμ hu σ hpos R₀ hR₀).1
  filter_upwards [hsig, hac.ae_le h169, h172, h179] with ξ hξ h1 h2 h3 hŨ
  have hU : ξ ∈ crossSection D G Gm Ga Gb Ω u σ R₀ := hŨ.1
  obtain ⟨-, hmono, hbd, hiff, hiter, -⟩ := h2 hU
  obtain ⟨hex, -⟩ := h3 hU
  obtain ⟨k, hk, hk1⟩ := (hex.and_eventually (eventually_ge_atTop 1)).exists
  obtain ⟨hm1, hr, hind⟩ := recSteps_returnTime_eq D (U := crossSection D G Gm Ga Gb Ω u σ R₀)
    (V := recordSet D G Gm Ga Gb Ω u σ R₀) (fun x hx => hx.1) hmono (fun m => (hbd m).1) hiff hiter
    ⟨k, hk1, hk⟩
  have hK1 : 1 ≤ recordStep D G Gm Ga Gb Ω u σ R₀ ξ := hŨ.2 _ hm1
  refine ⟨hm1, hind, hr, hK1, ?_⟩
  obtain ⟨ℓ, hinj, hs, hrange⟩ :=
    exists_line_of_mem_sigmaSet_route P hΩ hu σ hξ
  rw [hr]
  exact recSteps_wPos_eq_lineVertex D G σ ξ hinj hs hrange (fun n => (h1 hξ n 0).1) _ hK1

theorem lineVertex_iterate_inducedMap_route (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (hGm : IsCanonicalFamily P Gm (-a)) (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    (hG : IsContourGraph P Ga Gb D G) {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {u : Plane} (hu : IsGapDirection μ a b u) (σ : Bool)
    (hpos : 0 < plusMeasure P D Ω u (sigmaSet D G Gm Ga Gb Ω u σ))
    (R₀ : ℕ) (hR₀ : 0 < sigmaMeasure D G P Gm Ga Gb Ω u σ (baseSet D G Gm Ga Gb Ω u σ R₀)) :
    ∀ᵐ ξ ∂(sigmaMeasure D G P Gm Ga Gb Ω u σ), ξ ∈ recordSet D G Gm Ga Gb Ω u σ R₀ → ∀ q : ℕ,
      (q : ℤ) ≤ (∑ i ∈ Finset.range q, recordStep D G Gm Ga Gb Ω u σ R₀ ((inducedMap (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀))^[i] ξ)) ∧
        ∀ k : ℕ, lineVertex D G σ ((inducedMap (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀))^[q] ξ) k + zPos D ξ (returnIndex (crossStep D) (crossBack D) (recordSet D G Gm Ga Gb Ω u σ R₀) ξ q) =
          lineVertex D G σ ξ ((∑ i ∈ Finset.range q, recordStep D G Gm Ga Gb Ω u σ R₀ ((inducedMap (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀))^[i] ξ)).toNat + k) := by
  have hprob := sigmaMeasure_invariant_route P hP hab hGm hGa hGb hD hG hΩ hμ hu σ hpos
  have := hprob.1
  have hacP : sigmaMeasure D G P Gm Ga Gb Ω u σ ≪ plusMeasure P D Ω u :=
    ProbabilityTheory.cond_absolutelyContinuous
  have hsig : ∀ᵐ ξ ∂(sigmaMeasure D G P Gm Ga Gb Ω u σ), ξ ∈ sigmaSet D G Gm Ga Gb Ω u σ :=
    (measure_eq_zero_iff_ae_notMem.1 hprob.2.1).mono fun ξ h => by simpa using h
  obtain ⟨-, -, h169⟩ := measurable_y0_wPos_route P hP hab hGa hGb hD hG hΩ hμ hu σ
  have hL := lineField_crossIter_route P hP hD hΩ u σ
  have h172r := returnIndex_recordSet_route P hP hab hGm hGa hGb hD hG hΩ hμ hu σ hpos R₀
  have hE181 := recordStep_spec_route P hP hab hGm hGa hGb hD hG hΩ hμ hu σ hpos R₀ hR₀
  -- the record step facts hold at every iterate `S_Ũ^q χ` for almost every `χ ∈ Ũ`
  obtain ⟨Q, hQ⟩ : ∃ Q : CrossState D → Prop, ∀ ξ, Q ξ ↔
      (1 ≤ recordStep D G Gm Ga Gb Ω u σ R₀ ξ ∧
        wPos D G σ ξ (returnTime (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀) ξ : ℕ) =
          lineVertex D G σ ξ (recordStep D G Gm Ga Gb Ω u σ R₀ ξ).toNat) :=
    ⟨_, fun _ => Iff.rfl⟩
  have hE : ∀ᵐ ξ ∂(sigmaMeasure D G P Gm Ga Gb Ω u σ), ξ ∈ recordSet D G Gm Ga Gb Ω u σ R₀ → Q ξ :=
    hE181.mono fun ξ h hŨ => (hQ ξ).2 ⟨(h hŨ).2.2.2.1, (h hŨ).2.2.2.2⟩
  have hall' := recSteps_ae_iterates P hP hab hGm hGa hGb hD hG hΩ hμ hu σ hpos R₀ hE
  filter_upwards [hsig, hacP.ae_le h169, hacP.ae_le hL, h172r, hall'] with ξ hξ h1 h3 h5 hall hŨ q
  obtain ⟨-, -, -, -, hiter, -⟩ := h5 hŨ
  have hmemLV := recSteps_lineVertex_mem D G σ ξ (h1 hξ 0 0).1
  -- the return times: `ñ_{q+1} = ñ_q + r_Ũ(S_Ũ^q χ)`
  have hN : ∀ q : ℕ, returnIndex (crossStep D) (crossBack D) (recordSet D G Gm Ga Gb Ω u σ R₀) ξ ((q + 1 : ℕ) : ℤ) =
      returnIndex (crossStep D) (crossBack D) (recordSet D G Gm Ga Gb Ω u σ R₀) ξ (q : ℤ) +
        (returnTime (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀)
          ((inducedMap (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀))^[q] ξ) : ℤ) := by
    intro q
    show ∑ i ∈ Finset.range (q + 1), _ = (∑ i ∈ Finset.range q, _) + _
    rw [Finset.sum_range_succ]
  induction q with
  | zero =>
    refine ⟨by simp, fun k => ?_⟩
    simp
  | succ q ih =>
    obtain ⟨ihK, ihV⟩ := ih
    obtain ⟨hK1, hW⟩ := (hQ _).1 (hall hŨ q)
    have hxq := (hiter q).symm
    have hx1 := (hiter (q + 1)).symm
    have e1 := (h1 hξ (returnIndex (crossStep D) (crossBack D) (recordSet D G Gm Ga Gb Ω u σ R₀) ξ (q : ℤ))
      (returnTime (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀)
        ((inducedMap (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀))^[q] ξ) : ℤ)).2
    rw [hxq, hW] at e1
    have e2 := ihV (recordStep D G Gm Ga Gb Ω u σ R₀
      ((inducedMap (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀))^[q] ξ)).toNat
    have hsum : ∑ i ∈ Finset.range (q + 1), recordStep D G Gm Ga Gb Ω u σ R₀
        ((inducedMap (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀))^[i] ξ) =
        (∑ i ∈ Finset.range q, recordStep D G Gm Ga Gb Ω u σ R₀
          ((inducedMap (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀))^[i] ξ)) +
        recordStep D G Gm Ga Gb Ω u σ R₀ ((inducedMap (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀))^[q] ξ) :=
      Finset.sum_range_succ _ _
    have htoNat : (∑ i ∈ Finset.range (q + 1), recordStep D G Gm Ga Gb Ω u σ R₀
        ((inducedMap (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀))^[i] ξ)).toNat =
        (∑ i ∈ Finset.range q, recordStep D G Gm Ga Gb Ω u σ R₀
          ((inducedMap (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀))^[i] ξ)).toNat +
        (recordStep D G Gm Ga Gb Ω u σ R₀
          ((inducedMap (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀))^[q] ξ)).toNat := by
      rw [hsum]
      exact Int.toNat_add (by omega) (by omega)
    have e3 : wPos D G σ ξ (returnIndex (crossStep D) (crossBack D) (recordSet D G Gm Ga Gb Ω u σ R₀) ξ ((q + 1 : ℕ) : ℤ)) =
        lineVertex D G σ ξ (∑ i ∈ Finset.range (q + 1), recordStep D G Gm Ga Gb Ω u σ R₀
          ((inducedMap (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀))^[i] ξ)).toNat := by
      rw [hN q, e1, htoNat, ← e2]
      abel
    have e4 := (h1 hξ (returnIndex (crossStep D) (crossBack D) (recordSet D G Gm Ga Gb Ω u σ R₀) ξ ((q + 1 : ℕ) : ℤ)) 0).2
    rw [add_zero, hx1] at e4
    have h0 : lineVertex D G σ ((inducedMap (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀))^[q + 1] ξ) 0 +
        zPos D ξ (returnIndex (crossStep D) (crossBack D) (recordSet D G Gm Ga Gb Ω u σ R₀) ξ ((q + 1 : ℕ) : ℤ)) =
        lineVertex D G σ ξ (∑ i ∈ Finset.range (q + 1), recordStep D G Gm Ga Gb Ω u σ R₀
          ((inducedMap (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀))^[i] ξ)).toNat := by
      rw [← e3, e4, add_comm]
      rfl
    have hcov : ∀ v ∈ hitSet D G ξ σ,
        lineField D G σ ((inducedMap (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀))^[q + 1] ξ)
          (v - zPos D ξ (returnIndex (crossStep D) (crossBack D) (recordSet D G Gm Ga Gb Ω u σ R₀) ξ ((q + 1 : ℕ) : ℤ))) =
          lineField D G σ ξ v := by
      intro v hv
      have := h3 (returnIndex (crossStep D) (crossBack D) (recordSet D G Gm Ga Gb Ω u σ R₀) ξ ((q + 1 : ℕ) : ℤ)) v hv
      rwa [hx1] at this
    refine ⟨?_, fun k => ?_⟩
    · rw [hsum]
      push_cast
      omega
    · exact recSteps_lineVertex_shift D G σ ξ _ _ _ hmemLV hcov h0 k

theorem sum_recordDefect_iterate_route (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (hGm : IsCanonicalFamily P Gm (-a)) (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    (hG : IsContourGraph P Ga Gb D G) {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {u : Plane} (hu : IsGapDirection μ a b u) (σ : Bool)
    (hpos : 0 < plusMeasure P D Ω u (sigmaSet D G Gm Ga Gb Ω u σ))
    (R₀ : ℕ) (hR₀ : 0 < sigmaMeasure D G P Gm Ga Gb Ω u σ (baseSet D G Gm Ga Gb Ω u σ R₀)) :
    ∀ᵐ ξ ∂(sigmaMeasure D G P Gm Ga Gb Ω u σ), ξ ∈ recordSet D G Gm Ga Gb Ω u σ R₀ → ∀ q : ℕ,
      (∑ i ∈ Finset.range q, recordDefect D G Gm Ga Gb Ω u σ R₀ ((inducedMap (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀))^[i] ξ)) =
        (∑ k ∈ Finset.range (∑ i ∈ Finset.range q, recordStep D G Gm Ga Gb Ω u σ R₀ ((inducedMap (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀))^[i] ξ)).toNat,
          edgeDefect D ξ.ω (lineVertex D G σ ξ k) (lineVertex D G σ ξ (k + 1))
            (fieldRay_adj G ξ.ω (sideTime D ξ σ) (wPos D G σ ξ 0) k)) ∧
      (∑ i ∈ Finset.range q, recordDefect D G Gm Ga Gb Ω u σ R₀ ((inducedMap (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀))^[i] ξ)) =
        (passageTime ξ.ω (wPos D G σ ξ 0) (wPos D G σ ξ (returnIndex (crossStep D) (crossBack D) (recordSet D G Gm Ga Gb Ω u σ R₀) ξ q)) : ℝ) -
          D.b ξ.ω 0 (wPos D G σ ξ 0) (wPos D G σ ξ (returnIndex (crossStep D) (crossBack D) (recordSet D G Gm Ga Gb Ω u σ R₀) ξ q)) := by
  have hprob := sigmaMeasure_invariant_route P hP hab hGm hGa hGb hD hG hΩ hμ hu σ hpos
  have := hprob.1
  have hacP : sigmaMeasure D G P Gm Ga Gb Ω u σ ≪ plusMeasure P D Ω u :=
    ProbabilityTheory.cond_absolutelyContinuous
  have hacC : plusMeasure P D Ω u ≪ crossMeasure P D Ω := ProbabilityTheory.cond_absolutelyContinuous
  have hsig : ∀ᵐ ξ ∂(sigmaMeasure D G P Gm Ga Gb Ω u σ), ξ ∈ sigmaSet D G Gm Ga Gb Ω u σ :=
    (measure_eq_zero_iff_ae_notMem.1 hprob.2.1).mono fun ξ h => by simpa using h
  obtain ⟨-, -, h169⟩ := measurable_y0_wPos_route P hP hab hGa hGb hD hG hΩ hμ hu σ
  have hcovZ := ae_crossIter_covariant_route P hP hD hΩ
  have h172r := returnIndex_recordSet_route P hP hab hGm hGa hGb hD hG hΩ hμ hu σ hpos R₀
  have h187 := lineVertex_iterate_inducedMap_route P hP hab hGm hGa hGb hD hG hΩ hμ hu σ hpos R₀ hR₀
  have hE181 := recordStep_spec_route P hP hab hGm hGa hGb hD hG hΩ hμ hu σ hpos R₀ hR₀
  obtain ⟨Q, hQ⟩ : ∃ Q : CrossState D → Prop, ∀ ξ, Q ξ ↔
      (1 ≤ recordStep D G Gm Ga Gb Ω u σ R₀ ξ) := ⟨_, fun _ => Iff.rfl⟩
  have hE : ∀ᵐ ξ ∂(sigmaMeasure D G P Gm Ga Gb Ω u σ), ξ ∈ recordSet D G Gm Ga Gb Ω u σ R₀ → Q ξ :=
    hE181.mono fun ξ h hŨ => (hQ ξ).2 (h hŨ).2.2.2.1
  have hall' := recSteps_ae_iterates P hP hab hGm hGa hGb hD hG hΩ hμ hu σ hpos R₀ hE
  filter_upwards [hsig, hacP.ae_le (hacC.ae_le hcovZ), hacP.ae_le h169, h172r, h187, hall'] with
    ξ hξ hcz h1 h5 h187 hall hŨ q
  have hΩω : ξ.ω ∈ Ω := hξ.1.2.1
  obtain ⟨-, -, -, -, hiter, -⟩ := h5 hŨ
  have h187' := h187 hŨ
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℝ, ∀ j : ℕ, f j = edgeDefect D ξ.ω (lineVertex D G σ ξ j)
      (lineVertex D G σ ξ (j + 1)) (fieldRay_adj G ξ.ω (sideTime D ξ σ) (wPos D G σ ξ 0) j) :=
    ⟨_, fun _ => rfl⟩
  -- the sum of the defects of the blocks is the sum along the line
  have hA : ∀ q : ℕ, (∑ i ∈ Finset.range q, recordDefect D G Gm Ga Gb Ω u σ R₀
      ((inducedMap (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀))^[i] ξ)) =
      ∑ k ∈ Finset.range (∑ i ∈ Finset.range q, recordStep D G Gm Ga Gb Ω u σ R₀
        ((inducedMap (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀))^[i] ξ)).toNat, f k := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      have hK1 := (hQ _).1 (hall hŨ q)
      have hq0 := (h187' q).1
      have hsum : ∑ i ∈ Finset.range (q + 1), recordStep D G Gm Ga Gb Ω u σ R₀
          ((inducedMap (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀))^[i] ξ) =
          (∑ i ∈ Finset.range q, recordStep D G Gm Ga Gb Ω u σ R₀
            ((inducedMap (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀))^[i] ξ)) +
          recordStep D G Gm Ga Gb Ω u σ R₀ ((inducedMap (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀))^[q] ξ) :=
        Finset.sum_range_succ _ _
      have htoNat : (∑ i ∈ Finset.range (q + 1), recordStep D G Gm Ga Gb Ω u σ R₀
          ((inducedMap (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀))^[i] ξ)).toNat =
          (∑ i ∈ Finset.range q, recordStep D G Gm Ga Gb Ω u σ R₀
            ((inducedMap (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀))^[i] ξ)).toNat +
          (recordStep D G Gm Ga Gb Ω u σ R₀
            ((inducedMap (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀))^[q] ξ)).toNat := by
        rw [hsum]
        exact Int.toNat_add (by omega) (by omega)
      have hωq : ((inducedMap (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀))^[q] ξ).ω =
          latticeShift (zPos D ξ (returnIndex (crossStep D) (crossBack D)
            (recordSet D G Gm Ga Gb Ω u σ R₀) ξ (q : ℤ))) ξ.ω := by
        rw [hiter q]
        exact (hcz _).1
      have hblock : recordDefect D G Gm Ga Gb Ω u σ R₀
          ((inducedMap (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀))^[q] ξ) =
          ∑ k ∈ Finset.range (recordStep D G Gm Ga Gb Ω u σ R₀
            ((inducedMap (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀))^[q] ξ)).toNat,
          f ((∑ i ∈ Finset.range q, recordStep D G Gm Ga Gb Ω u σ R₀
              ((inducedMap (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀))^[i] ξ)).toNat + k) := by
        unfold recordDefect
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hf]
        exact recSteps_edgeDefect_shift hΩ hΩω _ hωq ((h187' q).2 k) ((h187' q).2 (k + 1)) _ _
      rw [Finset.sum_range_succ, ih, hblock, htoNat, Finset.sum_range_add]
  -- `w_{ñ_q} = ℓ_{K̃_q}`
  have hW : wPos D G σ ξ (returnIndex (crossStep D) (crossBack D) (recordSet D G Gm Ga Gb Ω u σ R₀) ξ (q : ℤ)) =
      lineVertex D G σ ξ (∑ i ∈ Finset.range q, recordStep D G Gm Ga Gb Ω u σ R₀
        ((inducedMap (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀))^[i] ξ)).toNat := by
    have e4 := (h1 hξ (returnIndex (crossStep D) (crossBack D) (recordSet D G Gm Ga Gb Ω u σ R₀) ξ (q : ℤ)) 0).2
    rw [add_zero, ← hiter q] at e4
    rw [e4, add_comm]
    exact (h187' q).2 0
  have hE182 := (edgeDefect_sum_fieldRay_route P hΩ σ hΩω (wPos D G σ ξ 0)
    (∑ i ∈ Finset.range q, recordStep D G Gm Ga Gb Ω u σ R₀
      ((inducedMap (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀))^[i] ξ)).toNat).2
  have hAq := hA q
  simp only [hf] at hAq
  refine ⟨hAq, hAq.trans ?_⟩
  rw [hW]
  exact hE182

end AhlbergHoffman.A2.PartE
