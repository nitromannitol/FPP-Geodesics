/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.Statements.Grid
public import AhlbergHoffman.Infra.Shape.Radial
public import AhlbergHoffman.A2.Core.Cocycle
public import AhlbergHoffman.A2.Faces.Obligations.Area.PerimeterWeights
public import AhlbergHoffman.A2.Prescribed.Obligations.Order.OrientationLimitAuxGeometry
public import AhlbergHoffman.A2.Prescribed.Obligations.Order.OrientationLimitAuxEstimate
public import AhlbergHoffman.A2.Prescribed.Obligations.Order.OrientationLimitAuxLimit

/-!
# Measurability and integrability for the orientation-limit argument

Helper for `det_nonneg_of_ae_endsCCW`: the Busemann function of a ray as an explicit limit, Busemann
functions are `T`-Lipschitz, the explicit Busemann function of a measurable family of rays is almost
everywhere measurable, finite maxima of almost everywhere measurable functions are almost everywhere
measurable, and the sum of the passage times of a list of unit steps is integrable with mean at most
the length times the uniform bound.
-/

@[expose] public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

/-- The Busemann function of `g` as an explicit limit (the junk value `0` when the limit does not
exist). -/
noncomputable def orientBusemann (ω : Config) (g : ℕ → ℤ × ℤ) (x y : ℤ × ℤ) : ℝ :=
  limUnder atTop fun k => (passageTime ω x (g k) : ℝ) - (passageTime ω y (g k) : ℝ)

theorem orientBusemann_eq {ω : Config} {g : ℕ → ℤ × ℤ} {B : ℤ × ℤ → ℤ × ℤ → ℝ}
    (h : IsBusemann ω g B) (x y : ℤ × ℤ) : orientBusemann ω g x y = B x y :=
  (h x y).limUnder_eq

theorem isBusemann_orientBusemann {ω : Config} {g : ℕ → ℤ × ℤ} {B : ℤ × ℤ → ℤ × ℤ → ℝ}
    (h : IsBusemann ω g B) : IsBusemann ω g (orientBusemann ω g) := fun x y => by
  rw [orientBusemann_eq h]
  exact h x y

/-- A Busemann function from the origin is `T`-Lipschitz. -/
theorem abs_busemann_zero_sub_le {ω : Config} {g : ℕ → ℤ × ℤ} {B : ℤ × ℤ → ℤ × ℤ → ℝ}
    (h : IsBusemann ω g B) (x y : ℤ × ℤ) : |B 0 x - B 0 y| ≤ (passageTime ω x y : ℝ) := by
  have hc := isCocycle_of_isBusemann h 0 x y
  have hd := isDominated_of_isBusemann h x y
  have : B 0 x - B 0 y = - B x y := by linarith
  rw [this, abs_neg]
  exact hd

/-- The passage time to a measurably varying vertex is measurable. -/
theorem measurable_passageTime_to {α : Type*} [MeasurableSpace α] {v : α → ℤ × ℤ} (hv : Measurable v)
    {ω : α → Config} (hω : Measurable ω) (x : ℤ × ℤ) :
    Measurable fun a => (passageTime (ω a) x (v a) : ℝ) := by
  have hm : Measurable fun p : Config × (ℤ × ℤ) => (passageTime p.1 x p.2 : ℝ) :=
    measurable_from_prod_countable_left fun y => Shape.measurable_passageTime_real x y
  exact hm.comp (hω.prodMk hv)

/-- The explicit Busemann function of a measurable family of rays is almost everywhere
measurable. -/
theorem aemeasurable_orientBusemann (P : Measure Config) {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hG : Measurable G) (hlim : ∀ᵐ ω ∂P, ∃ B, IsBusemann ω (G ω 0) B) (x y : ℤ × ℤ) :
    AEMeasurable (fun ω => orientBusemann ω (G ω 0) x y) P := by
  refine aemeasurable_of_tendsto_metrizable_ae'
    (f := fun k ω => (passageTime ω x (G ω 0 k) : ℝ) - (passageTime ω y (G ω 0 k) : ℝ)) ?_ ?_
  · intro k
    have hg : Measurable fun ω : Config => G ω 0 k :=
      (measurable_pi_apply k).comp ((measurable_pi_apply 0).comp hG)
    exact ((measurable_passageTime_to hg measurable_id x).sub
      (measurable_passageTime_to hg measurable_id y)).aemeasurable
  · filter_upwards [hlim] with ω ⟨B, hB⟩
    rw [orientBusemann_eq hB]
    exact hB x y

/-- A finite maximum of almost everywhere measurable functions is almost everywhere measurable. -/
theorem aemeasurable_sup' {α ι : Type*} [MeasurableSpace α] {μ : Measure α} {s : Finset ι}
    (hs : s.Nonempty) {f : ι → α → ℝ} (hf : ∀ i ∈ s, AEMeasurable (f i) μ) :
    AEMeasurable (fun a => s.sup' hs fun i => f i a) μ := by
  have : (fun a => s.sup' hs fun i => f i a) = s.sup' hs f := by
    funext a
    rw [Finset.sup'_apply]
  rw [this]
  exact Finset.sup'_induction hs f (p := fun g => AEMeasurable g μ)
    (fun _ h1 _ h2 => h1.sup h2) hf

/-- The sum of the passage times of a list of unit steps is integrable, with mean at most the
length times the uniform bound. -/
theorem integrable_sum_passageTime (P : Measure Config) [IsProbabilityMeasure P] {C : ℝ}
    (hC : ∀ x y : ℤ × ℤ, grid.Adj x y →
      Integrable (fun ω => (passageTime ω x y : ℝ)) P ∧ ∫ ω, (passageTime ω x y : ℝ) ∂P ≤ C)
    (L : List ((ℤ × ℤ) × (ℤ × ℤ))) (hL : ∀ p ∈ L, grid.Adj p.1 p.2) :
    Integrable (fun ω => (L.map fun p => (passageTime ω p.1 p.2 : ℝ)).sum) P ∧
      ∫ ω, (L.map fun p => (passageTime ω p.1 p.2 : ℝ)).sum ∂P ≤ L.length * C := by
  induction L with
  | nil => simp
  | cons p L ih =>
    obtain ⟨ih1, ih2⟩ := ih fun q hq => hL q (List.mem_cons_of_mem _ hq)
    obtain ⟨h1, h2⟩ := hC p.1 p.2 (hL p List.mem_cons_self)
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    refine ⟨h1.add ih1, ?_⟩
    rw [integral_add h1 ih1]
    push_cast
    linarith

end AhlbergHoffman.A2.Prescribed
