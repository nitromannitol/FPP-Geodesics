/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartE.Core
public import AhlbergHoffman.A2.PartE.Route.CrossMeasurable
public import AhlbergHoffman.A2.PartE.Route.SideRayMeasurable
public import AhlbergHoffman.A2.PartB.TransferAux.Resample.Events
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily
public import AhlbergHoffman.A2.Surface.SlopeSet
public import AhlbergHoffman.A2.Surface.IsGap
public import AhlbergHoffman.A2.Surface.EndsCCW

/-!
# `Σ_good^+` is Borel

`goodSet` is the intersection of `Σ_cross^+`, the event `ω ∈ Ω_**`, the velocity clause (four limits with a common
`c > 0`), the coalescence of all left rays and of all right rays, two conditions `EndsCCW` and three conditions
`EndsLT`. Each is Borel: `Σ_cross^+` and the corners `x̃_n^∓` by `CrossMeasurable`, the rays of the graph by
`SideRayMeasurable`, and the end order by the countable description of `Coalesce` and `EndsCCW`
(`PartB.Transfer.measurableSet_coalesce`, `measurableSet_endsCCW`) composed with the Borel rays and the Borel root
rays `ξ ↦ G_• ξ.ω 0`. The velocity clause is `Cv ∩ {V = ⟪V, u⟫ u, 0 < ⟪V, u⟫}` for the Borel limit `V` of the first
sequence, using `‖u‖ = 1`.
-/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology

namespace AhlbergHoffman.A2.PartE

open PartB.CornerFlux PartB.CornerFlux.Contour PartD

/-- The gap direction is a unit vector (the same computation as `endsOrder_gapDirection_norm`). -/
private theorem goodMeas_norm_gapDirection {μ : PlaneNorm} {a b : Plane →L[ℝ] ℝ} {u : Plane}
    (hu : IsGapDirection μ a b u) : ‖u‖ = 1 := by
  obtain ⟨p, hp1, -, rfl⟩ := hu
  have hp : p ≠ 0 := by
    rintro rfl
    rw [map_zero] at hp1
    exact zero_ne_one hp1
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hp)]

/-- The rescaled corner `n⁻¹ • toPlane (x̃_k)` is Borel in the state. -/
private theorem goodMeas_measurable_scaled {D : VarData} {f : CrossState D → Vertex} (hf : Measurable f)
    (n : ℕ) : Measurable (fun ξ : CrossState D => ((n : ℝ)⁻¹) • toPlane (f ξ)) :=
  ((measurable_of_countable toPlane).comp hf).const_smul ((n : ℝ)⁻¹)

/-- The velocity clause of `goodSet` is Borel. -/
theorem goodMeas_measurableSet_velocity {P : Measure Config} {Ga Gb : Config → Vertex → Ray}
    {D : VarData} (hD : IsVarParam P Ga Gb D) {u : Plane} (hu : ‖u‖ = 1) :
    MeasurableSet {ξ : CrossState D | ∃ c : ℝ, 0 < c ∧
      Tendsto (fun n : ℕ => ((n : ℝ)⁻¹) • toPlane (xMinus D ξ n)) atTop (𝓝 (c • u)) ∧
      Tendsto (fun n : ℕ => ((n : ℝ)⁻¹) • toPlane (xMinus D ξ (-(n : ℤ)))) atTop (𝓝 (-(c • u))) ∧
      Tendsto (fun n : ℕ => ((n : ℝ)⁻¹) • toPlane (xPlus D ξ n)) atTop (𝓝 (c • u)) ∧
      Tendsto (fun n : ℕ => ((n : ℝ)⁻¹) • toPlane (xPlus D ξ (-(n : ℤ)))) atTop (𝓝 (-(c • u)))} := by
  have h1 : ∀ n : ℕ, Measurable (fun ξ : CrossState D => ((n : ℝ)⁻¹) • toPlane (xMinus D ξ n)) :=
    fun n => goodMeas_measurable_scaled (crossMeas_measurable_xMinus hD n) n
  have h2 : ∀ n : ℕ,
      Measurable (fun ξ : CrossState D => ((n : ℝ)⁻¹) • toPlane (xMinus D ξ (-(n : ℤ)))) :=
    fun n => goodMeas_measurable_scaled (crossMeas_measurable_xMinus hD (-(n : ℤ))) n
  have h3 : ∀ n : ℕ, Measurable (fun ξ : CrossState D => ((n : ℝ)⁻¹) • toPlane (xPlus D ξ n)) :=
    fun n => goodMeas_measurable_scaled (crossMeas_measurable_xPlus hD n) n
  have h4 : ∀ n : ℕ,
      Measurable (fun ξ : CrossState D => ((n : ℝ)⁻¹) • toPlane (xPlus D ξ (-(n : ℤ)))) :=
    fun n => goodMeas_measurable_scaled (crossMeas_measurable_xPlus hD (-(n : ℤ))) n
  set V : CrossState D → Plane := fun ξ =>
    limUnder atTop (fun n : ℕ => ((n : ℝ)⁻¹) • toPlane (xMinus D ξ n)) with hV
  have hVm : Measurable V :=
    (StronglyMeasurable.limUnder (l := atTop) (fun n => (h1 n).stronglyMeasurable)).measurable
  have hc : Measurable (fun ξ : CrossState D => inner ℝ (V ξ) u) :=
    (continuous_id.inner continuous_const).measurable.comp hVm
  have m1 := measurableSet_tendsto_fun (l := atTop) h1 hVm
  have m2 := measurableSet_tendsto_fun (l := atTop) h2 hVm.neg
  have m3 := measurableSet_tendsto_fun (l := atTop) h3 hVm
  have m4 := measurableSet_tendsto_fun (l := atTop) h4 hVm.neg
  have m5 : MeasurableSet {ξ : CrossState D | 0 < inner ℝ (V ξ) u} :=
    measurableSet_lt measurable_const hc
  have m6 : MeasurableSet {ξ : CrossState D | V ξ = inner ℝ (V ξ) u • u} :=
    measurableSet_eq_fun hVm (hc.smul measurable_const)
  have key : {ξ : CrossState D | ∃ c : ℝ, 0 < c ∧
      Tendsto (fun n : ℕ => ((n : ℝ)⁻¹) • toPlane (xMinus D ξ n)) atTop (𝓝 (c • u)) ∧
      Tendsto (fun n : ℕ => ((n : ℝ)⁻¹) • toPlane (xMinus D ξ (-(n : ℤ)))) atTop (𝓝 (-(c • u))) ∧
      Tendsto (fun n : ℕ => ((n : ℝ)⁻¹) • toPlane (xPlus D ξ n)) atTop (𝓝 (c • u)) ∧
      Tendsto (fun n : ℕ => ((n : ℝ)⁻¹) • toPlane (xPlus D ξ (-(n : ℤ)))) atTop (𝓝 (-(c • u)))} =
      {ξ | Tendsto (fun n : ℕ => ((n : ℝ)⁻¹) • toPlane (xMinus D ξ n)) atTop (𝓝 (V ξ))} ∩
      ({ξ | Tendsto (fun n : ℕ => ((n : ℝ)⁻¹) • toPlane (xMinus D ξ (-(n : ℤ)))) atTop (𝓝 (-V ξ))} ∩
      ({ξ | Tendsto (fun n : ℕ => ((n : ℝ)⁻¹) • toPlane (xPlus D ξ n)) atTop (𝓝 (V ξ))} ∩
      ({ξ | Tendsto (fun n : ℕ => ((n : ℝ)⁻¹) • toPlane (xPlus D ξ (-(n : ℤ)))) atTop (𝓝 (-V ξ))} ∩
      ({ξ | 0 < inner ℝ (V ξ) u} ∩ {ξ | V ξ = inner ℝ (V ξ) u • u})))) := by
    ext ξ
    constructor
    · rintro ⟨c, hc0, ha, hb, hc', hd⟩
      have hv : V ξ = c • u := ha.limUnder_eq
      have hin : inner ℝ (c • u) u = c := by
        rw [inner_smul_left, real_inner_self_eq_norm_sq, hu]; simp
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · show Tendsto _ atTop (𝓝 (V ξ))
        rw [hv]; exact ha
      · show Tendsto _ atTop (𝓝 (-V ξ))
        rw [hv]; exact hb
      · show Tendsto _ atTop (𝓝 (V ξ))
        rw [hv]; exact hc'
      · show Tendsto _ atTop (𝓝 (-V ξ))
        rw [hv]; exact hd
      · show 0 < inner ℝ (V ξ) u
        rw [hv, hin]; exact hc0
      · show V ξ = inner ℝ (V ξ) u • u
        rw [hv, hin]
    · rintro ⟨ha, hb, hc', hd, hpos, hdir⟩
      have hpos' : 0 < inner ℝ (V ξ) u := hpos
      have hdir' : V ξ = inner ℝ (V ξ) u • u := hdir
      refine ⟨inner ℝ (V ξ) u, hpos', ?_, ?_, ?_, ?_⟩
      · rw [← hdir']; exact ha
      · rw [← hdir']; exact hb
      · rw [← hdir']; exact hc'
      · rw [← hdir']; exact hd
  rw [key]
  exact m1.inter (m2.inter (m3.inter (m4.inter (m5.inter m6))))

/-- `{ξ | ∀ m n : ℤ, p m n ξ}` is Borel when every `{ξ | p m n ξ}` is. -/
private theorem goodMeas_measurableSet_forall₂ {X : Type*} [MeasurableSpace X] {p : ℤ → ℤ → X → Prop}
    (h : ∀ m n, MeasurableSet {x | p m n x}) : MeasurableSet {x | ∀ m n, p m n x} := by
  have : {x | ∀ m n, p m n x} = ⋂ m : ℤ, ⋂ n : ℤ, {x | p m n x} := by
    ext x; simp
  rw [this]
  exact MeasurableSet.iInter fun m => MeasurableSet.iInter fun n => h m n

/-- `end(g) ≺ end(h)` is a Borel condition on rays depending measurably on the state. -/
theorem goodMeas_measurableSet_endsLT {X : Type*} [MeasurableSpace X] {E g h : X → ℕ → ℤ × ℤ}
    (hE : Measurable E) (hg : Measurable g) (hh : Measurable h) :
    MeasurableSet {x | EndsLT (E x) (g x) (h x)} := by
  have : {x | EndsLT (E x) (g x) (h x)} =
      ({x | Coalesce (g x) (E x)} ∩ {x | Coalesce (h x) (E x)}ᶜ) ∪ {x | EndsCCW (E x) (g x) (h x)} := by
    ext x; simp [EndsLT]
  rw [this]
  exact ((PartB.Transfer.measurableSet_coalesce hg hE).inter
    (PartB.Transfer.measurableSet_coalesce hh hE).compl).union
    (PartB.Transfer.measurableSet_endsCCW hE hg hh)

/-- `Σ_good^+` is Borel (`measurableSet_goodSet`). -/
theorem measurableSet_goodSet_route (P : Measure Config) [IsProbabilityMeasure P]
    {a b : Plane →L[ℝ] ℝ} {Gm Ga Gb : Config → Vertex → Ray}
    (hGm : IsCanonicalFamily P Gm (-a)) (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    (hG : IsContourGraph P Ga Gb D G) {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} {u : Plane} (hu : IsGapDirection μ a b u) :
    MeasurableSet (goodSet D G Gm Ga Gb Ω u) := by
  have hGm0 : Measurable fun ξ : CrossState D => Gm ξ.ω 0 :=
    ((measurable_pi_apply 0).comp hGm.1.1).comp (crossMeas_measurable_ω D)
  have hGa0 : Measurable fun ξ : CrossState D => Ga ξ.ω 0 :=
    ((measurable_pi_apply 0).comp hGa.1.1).comp (crossMeas_measurable_ω D)
  have hGb0 : Measurable fun ξ : CrossState D => Gb ξ.ω 0 :=
    ((measurable_pi_apply 0).comp hGb.1.1).comp (crossMeas_measurable_ω D)
  have hL : ∀ n : ℤ, Measurable fun ξ : CrossState D => leftRay D G ξ n := fun n =>
    measurable_pi_iff.2 (sideMeas_measurable_sideRay hD hG false n)
  have hR : ∀ n : ℤ, Measurable fun ξ : CrossState D => rightRay D G ξ n := fun n =>
    measurable_pi_iff.2 (sideMeas_measurable_sideRay hD hG true n)
  have hplus : MeasurableSet (plusSet D Ω u) := crossMeas_measurableSet_plusSet hD hΩ u
  have hω : MeasurableSet {ξ : CrossState D | ξ.ω ∈ Ω} :=
    hΩ.measurableSet.preimage (crossMeas_measurable_ω D)
  have hvel := goodMeas_measurableSet_velocity hD (goodMeas_norm_gapDirection hu)
  have hcL := goodMeas_measurableSet_forall₂ (p := fun m n ξ =>
      Coalesce (leftRay D G ξ m) (leftRay D G ξ n)) fun m n =>
    PartB.Transfer.measurableSet_coalesce (hL m) (hL n)
  have hcR := goodMeas_measurableSet_forall₂ (p := fun m n ξ =>
      Coalesce (rightRay D G ξ m) (rightRay D G ξ n)) fun m n =>
    PartB.Transfer.measurableSet_coalesce (hR m) (hR n)
  exact hplus.inter (hω.inter (hvel.inter (hcL.inter (hcR.inter
    ((PartB.Transfer.measurableSet_endsCCW hGa0 (hL 0) hGb0).inter
    ((PartB.Transfer.measurableSet_endsCCW hGa0 (hR 0) hGb0).inter
    ((goodMeas_measurableSet_endsLT hGm0 hGa0 (hR 0)).inter
    ((goodMeas_measurableSet_endsLT hGm0 (hR 0) (hL 0)).inter
    (goodMeas_measurableSet_endsLT hGm0 (hL 0) hGb0)))))))))

end AhlbergHoffman.A2.PartE
