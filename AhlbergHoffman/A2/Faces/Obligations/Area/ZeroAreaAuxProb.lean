/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Faces.Core.Interpolation
public import AhlbergHoffman.A2.Faces.Core.EndLists
public import AhlbergHoffman.A2.Faces.Core.Column
public import AhlbergHoffman.A2.Faces.Obligations.Area.ZeroAreaAux
public import AhlbergHoffman.Infra.Shape.Radial

/-!
# The perimeter factors of the zero-area argument

Helper for `faceSup_eq_zero_of_strip` (Part II, Section 5.2). On the steps `xy` of the
perimeter of `Q_N` put `S_{xy} = T(x, y) + T(πx, πy)`. This file defines the sum `Σ S_{xy}` and the
maximum `max (R(πx, x) + 2 S_{xy})` as functions of the configuration, proves that they are measurable,
that the mean of the sum is at most `4 N · 2 C`, and that the maximum divided by `N` tends to zero
almost surely under the strip hypothesis and the smallness of unit-step passage times.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace AhlbergHoffman.A2.Faces

/-- A nonnegative sequence which is eventually below `g n + δ` for every `δ > 0`, with `g → 0`,
tends to zero. -/
theorem zeroAreaAux_tendsto_zero_of_le_add {f g : ℕ → ENNReal} (hg : Tendsto g atTop (𝓝 0))
    (h : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, f n ≤ g n + ENNReal.ofReal δ) :
    Tendsto f atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨r, hr0, hr1, hr2⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
  have hrpos : 0 < r := by
    rcases hr0.eq_or_lt with h0 | h0
    · simp [← h0] at hr1
    · exact h0
  have hhalf : (0 : ENNReal) < ENNReal.ofReal (r / 2) := ENNReal.ofReal_pos.mpr (by positivity)
  filter_upwards [(ENNReal.tendsto_nhds_zero.mp hg) _ hhalf, h (r / 2) (by positivity)] with n h1 h2
  calc f n ≤ g n + ENNReal.ofReal (r / 2) := h2
    _ ≤ ENNReal.ofReal (r / 2) + ENNReal.ofReal (r / 2) := add_le_add_left h1 _
    _ = ENNReal.ofReal r := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring
    _ ≤ ε := hr2.le

/-- The steps `(x, y)` of the counterclockwise perimeter of `Q_N`, including the closing step. -/
noncomputable def zeroAreaAuxSteps (a : ℤ × ℤ) (N : ℕ) : List ((ℤ × ℤ) × (ℤ × ℤ)) :=
  (squarePerimeter a N).zip ((squarePerimeter a N).rotate 1)

/-- The weight `S_{xy} = T(x, y) + T(πx, πy)` of a step, as an extended nonnegative number. -/
noncomputable def zeroAreaAuxWeight (a : ℤ × ℤ) (β : ℝ) (ω : Config)
    (p : (ℤ × ℤ) × (ℤ × ℤ)) : ENNReal :=
  ENNReal.ofReal ((passageTime ω p.1 p.2 : ℝ) +
    (passageTime ω (columnProj a β p.1) (columnProj a β p.2) : ℝ))

/-- The sum `Σ S_{xy}` over the steps of the perimeter of `Q_N`. -/
noncomputable def zeroAreaAuxSum (a : ℤ × ℤ) (β : ℝ) (ω : Config) (N : ℕ) : ENNReal :=
  ((zeroAreaAuxSteps a N).map (zeroAreaAuxWeight a β ω)).sum

/-- The maximum `max (R(πx, x) + 2 S_{xy})` over the steps of the perimeter of `Q_N`. -/
noncomputable def zeroAreaAuxMax (a : ℤ × ℤ) (β : ℝ) (B : ℕ → Config → ℤ × ℤ → ℤ × ℤ → ℝ)
    (ω : Config) (N : ℕ) : ENNReal :=
  ⨆ p ∈ zeroAreaAuxSteps a N,
    (busemannRange (fun i => B i ω) (columnProj a β p.1) p.1 + 2 * zeroAreaAuxWeight a β ω p)

/-- A step is a pair of consecutive sites of the perimeter. -/
theorem zeroAreaAux_steps_length (a : ℤ × ℤ) (N : ℕ) : (zeroAreaAuxSteps a N).length = 4 * N := by
  simp [zeroAreaAuxSteps]

/-- The weight of a step is measurable in the environment. -/
theorem zeroAreaAux_measurable_weight (a : ℤ × ℤ) (β : ℝ) (p : (ℤ × ℤ) × (ℤ × ℤ)) :
    Measurable fun ω => zeroAreaAuxWeight a β ω p :=
  ENNReal.measurable_ofReal.comp
    ((Shape.measurable_passageTime_real _ _).add (Shape.measurable_passageTime_real _ _))

/-- A list sum of measurable `ENNReal`-valued functions is measurable. -/
theorem zeroAreaAux_measurable_list_sum {α ι : Type*} [MeasurableSpace α] (F : ι → α → ENNReal)
    (hF : ∀ i, Measurable (F i)) (l : List ι) :
    Measurable fun a => (l.map fun i => F i a).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (hF i).add ih

/-- The perimeter sum is measurable in the environment. -/
theorem zeroAreaAux_measurable_sum (a : ℤ × ℤ) (β : ℝ) (N : ℕ) :
    Measurable fun ω => zeroAreaAuxSum a β ω N :=
  zeroAreaAux_measurable_list_sum (fun p ω => zeroAreaAuxWeight a β ω p)
    (zeroAreaAux_measurable_weight a β) _

/-- The range of the Busemann increments of a measurable collection is measurable. -/
theorem zeroAreaAux_measurable_busemannRange (B : ℕ → Config → ℤ × ℤ → ℤ × ℤ → ℝ)
    (hBm : ∀ i x y, Measurable fun ω => B i ω x y) (x y : ℤ × ℤ) :
    Measurable fun ω => busemannRange (fun i => B i ω) x y :=
  Measurable.iSup fun i => Measurable.iSup fun j =>
    ENNReal.measurable_ofReal.comp ((hBm i x y).sub (hBm j x y))

/-- The perimeter maximum is measurable in the environment. -/
theorem zeroAreaAux_measurable_max (a : ℤ × ℤ) (β : ℝ) (B : ℕ → Config → ℤ × ℤ → ℤ × ℤ → ℝ)
    (hBm : ∀ i x y, Measurable fun ω => B i ω x y) (N : ℕ) :
    Measurable fun ω => zeroAreaAuxMax a β B ω N :=
  Measurable.iSup fun p => Measurable.iSup_Prop _
    ((zeroAreaAux_measurable_busemannRange B hBm _ _).add
      ((zeroAreaAux_measurable_weight a β p).const_mul 2))

/-- The mean of the lower integral of the passage time of a stay or of a unit step. -/
theorem zeroAreaAux_lintegral_passageTime_le {P : Measure Config} [IsProbabilityMeasure P] {C : ℝ}
    (hC : ∀ x y : ℤ × ℤ, grid.Adj x y →
      Integrable (fun ω => (passageTime ω x y : ℝ)) P ∧ ∫ ω, (passageTime ω x y : ℝ) ∂P ≤ C)
    {x y : ℤ × ℤ} (h : x = y ∨ grid.Adj x y) :
    ∫⁻ ω, ENNReal.ofReal (passageTime ω x y : ℝ) ∂P ≤ ENNReal.ofReal C := by
  rcases h with rfl | h
  · simp [passageTime_self_eq_zero]
  · obtain ⟨hi, hle⟩ := hC x y h
    rw [← ofReal_integral_eq_lintegral_ofReal hi
      (Filter.Eventually.of_forall fun ω => NNReal.coe_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hle

/-- The mean of the weight of a step is at most `2 ofReal C`. -/
theorem zeroAreaAux_lintegral_weight_le {P : Measure Config} [IsProbabilityMeasure P] {C : ℝ}
    (hC : ∀ x y : ℤ × ℤ, grid.Adj x y →
      Integrable (fun ω => (passageTime ω x y : ℝ)) P ∧ ∫ ω, (passageTime ω x y : ℝ) ∂P ≤ C)
    (a : ℤ × ℤ) (β : ℝ) {p : (ℤ × ℤ) × (ℤ × ℤ)} (h1 : grid.Adj p.1 p.2)
    (h2 : columnProj a β p.1 = columnProj a β p.2 ∨
      grid.Adj (columnProj a β p.1) (columnProj a β p.2)) :
    ∫⁻ ω, zeroAreaAuxWeight a β ω p ∂P ≤ 2 * ENNReal.ofReal C := by
  calc ∫⁻ ω, zeroAreaAuxWeight a β ω p ∂P
      ≤ ∫⁻ ω, (ENNReal.ofReal (passageTime ω p.1 p.2 : ℝ) +
          ENNReal.ofReal (passageTime ω (columnProj a β p.1) (columnProj a β p.2) : ℝ)) ∂P :=
        lintegral_mono fun ω => ENNReal.ofReal_add_le
    _ = ∫⁻ ω, ENNReal.ofReal (passageTime ω p.1 p.2 : ℝ) ∂P +
          ∫⁻ ω, ENNReal.ofReal
            (passageTime ω (columnProj a β p.1) (columnProj a β p.2) : ℝ) ∂P :=
        lintegral_add_left
          (ENNReal.measurable_ofReal.comp (Shape.measurable_passageTime_real _ _)) _
    _ ≤ ENNReal.ofReal C + ENNReal.ofReal C :=
        add_le_add (zeroAreaAux_lintegral_passageTime_le hC (Or.inr h1))
          (zeroAreaAux_lintegral_passageTime_le hC h2)
    _ = 2 * ENNReal.ofReal C := (two_mul _).symm

/-- A list sum of functions with means at most `c` has mean at most `length * c`. -/
theorem zeroAreaAux_lintegral_list_sum_le {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (F : ι → α → ENNReal) (hF : ∀ i, Measurable (F i)) (c : ENNReal) (l : List ι)
    (hc : ∀ i ∈ l, ∫⁻ a, F i a ∂μ ≤ c) :
    ∫⁻ a, (l.map fun i => F i a).sum ∂μ ≤ l.length * c := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [lintegral_add_left (hF i)]
    have h1 := hc i (List.mem_cons_self ..)
    have h2 := ih fun j hj => hc j (List.mem_cons_of_mem _ hj)
    calc ∫⁻ a, F i a ∂μ + ∫⁻ a, (l.map fun j => F j a).sum ∂μ ≤ c + l.length * c :=
          add_le_add h1 h2
      _ = ((l.length + 1 : ℕ) : ENNReal) * c := by push_cast; ring

/-- The mean of the perimeter sum of `Q_N` is at most `4 N · 2 ofReal C`. -/
theorem zeroAreaAux_lintegral_sum_le {P : Measure Config} [IsProbabilityMeasure P] {C : ℝ}
    (hC : ∀ x y : ℤ × ℤ, grid.Adj x y →
      Integrable (fun ω => (passageTime ω x y : ℝ)) P ∧ ∫ ω, (passageTime ω x y : ℝ) ∂P ≤ C)
    {a : ℤ × ℤ} (ha : a = (1, 0) ∨ a = (-1, 0) ∨ a = (0, 1) ∨ a = (0, -1)) {β : ℝ}
    (hβ : |β| ≤ 1) {N : ℕ} (hN : 0 < N) :
    ∫⁻ ω, zeroAreaAuxSum a β ω N ∂P ≤ (4 * N : ℕ) * (2 * ENNReal.ofReal C) := by
  have h := zeroAreaAux_lintegral_list_sum_le P (fun p ω => zeroAreaAuxWeight a β ω p)
    (zeroAreaAux_measurable_weight a β) (2 * ENNReal.ofReal C) (zeroAreaAuxSteps a N)
    (fun p hp => by
      obtain ⟨h1, -, -, h2, -, -⟩ := zeroAreaAux_perimeter_step ha hβ hN hp
      exact zeroAreaAux_lintegral_weight_le hC a β h1 h2)
  rw [zeroAreaAux_steps_length] at h
  exact h

/-- The weight of every perimeter step is at most `2 ε N` when the unit steps in `K_{3N}` have
passage time at most `ε N`. -/
theorem zeroAreaAux_weight_le {ω : Config} {a : ℤ × ℤ}
    (ha : a = (1, 0) ∨ a = (-1, 0) ∨ a = (0, 1) ∨ a = (0, -1)) {β : ℝ} (hβ : |β| ≤ 1)
    {N : ℕ} (hN : 0 < N) {ε : ℝ}
    (hT : ∀ x y : ℤ × ℤ, grid.Adj x y → max |x.1| |x.2| ≤ ((3 * N : ℕ) : ℤ) →
      max |y.1| |y.2| ≤ ((3 * N : ℕ) : ℤ) → (passageTime ω x y : ℝ) ≤ ε * N)
    {p : (ℤ × ℤ) × (ℤ × ℤ)} (hp : p ∈ zeroAreaAuxSteps a N) :
    zeroAreaAuxWeight a β ω p ≤ ENNReal.ofReal (2 * ε * N) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := zeroAreaAux_perimeter_step ha hβ hN hp
  have e1 := hT _ _ h1 h2 h3
  have e2 : (passageTime ω (columnProj a β p.1) (columnProj a β p.2) : ℝ) ≤ ε * N := by
    rcases h4 with h4 | h4
    · rw [h4, passageTime_self_eq_zero]
      have := e1
      have h0 : (0 : ℝ) ≤ (passageTime ω p.1 p.2 : ℝ) := NNReal.coe_nonneg _
      simp only [NNReal.coe_zero]
      linarith
    · exact hT _ _ h4 h5 h6
  unfold zeroAreaAuxWeight
  refine ENNReal.ofReal_le_ofReal ?_
  linarith

/-- The perimeter maximum is at most the range maximum plus twice the bound on the weights. -/
theorem zeroAreaAux_max_le {ω : Config} {a : ℤ × ℤ}
    (ha : a = (1, 0) ∨ a = (-1, 0) ∨ a = (0, 1) ∨ a = (0, -1)) {β : ℝ} (hβ : |β| ≤ 1)
    (B : ℕ → Config → ℤ × ℤ → ℤ × ℤ → ℝ) {N : ℕ} (hN : 0 < N) {ε : ℝ}
    (hT : ∀ x y : ℤ × ℤ, grid.Adj x y → max |x.1| |x.2| ≤ ((3 * N : ℕ) : ℤ) →
      max |y.1| |y.2| ≤ ((3 * N : ℕ) : ℤ) → (passageTime ω x y : ℝ) ≤ ε * N) :
    zeroAreaAuxMax a β B ω N ≤
      (⨆ x ∈ squarePerimeter a N, busemannRange (fun i => B i ω) (columnProj a β x) x) +
        2 * ENNReal.ofReal (2 * ε * N) := by
  refine iSup₂_le fun p hp => ?_
  refine add_le_add ?_ (mul_le_mul_right (zeroAreaAux_weight_le ha hβ hN hT hp) _)
  exact le_iSup₂ (f := fun x (_ : x ∈ squarePerimeter a N) =>
    busemannRange (fun i => B i ω) (columnProj a β x) x) p.1 (List.of_mem_zip hp).1

/-- Under the strip hypothesis and the smallness of unit-step passage times, the perimeter maximum
divided by `N` tends to zero. -/
theorem zeroAreaAux_tendsto_max {ω : Config} {a : ℤ × ℤ}
    (ha : a = (1, 0) ∨ a = (-1, 0) ∨ a = (0, 1) ∨ a = (0, -1)) {β : ℝ} (hβ : |β| ≤ 1)
    (B : ℕ → Config → ℤ × ℤ → ℤ × ℤ → ℝ)
    (hstrip : Tendsto (fun N : ℕ => (⨆ x ∈ squarePerimeter a N,
      busemannRange (fun i => B i ω) (columnProj a β x) x) / (N : ENNReal)) atTop (𝓝 0))
    (hT : ∀ (A : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ x y : ℤ × ℤ, grid.Adj x y →
      max |x.1| |x.2| ≤ ((A * N : ℕ) : ℤ) → max |y.1| |y.2| ≤ ((A * N : ℕ) : ℤ) →
        (passageTime ω x y : ℝ) ≤ ε * N) :
    Tendsto (fun n : ℕ => 4 * zeroAreaAuxMax a β B ω (n + 1) / ((n + 1 : ℕ) : ENNReal)) atTop
      (𝓝 0) := by
  have hg : Tendsto (fun n : ℕ => 4 * ((⨆ x ∈ squarePerimeter a (n + 1),
      busemannRange (fun i => B i ω) (columnProj a β x) x) / ((n + 1 : ℕ) : ENNReal))) atTop
      (𝓝 0) := by
    have h := ENNReal.Tendsto.const_mul (hstrip.comp (tendsto_add_atTop_nat 1))
      (Or.inr (ENNReal.ofNat_ne_top (n := 4)))
    simpa using h
  refine zeroAreaAux_tendsto_zero_of_le_add hg fun δ hδ => ?_
  have hε : 0 < δ / 16 := by positivity
  filter_upwards [(tendsto_add_atTop_nat 1).eventually (hT 3 (δ / 16) hε)] with n hn
  set N : ℕ := n + 1 with hNdef
  have hN : 0 < N := Nat.succ_pos n
  have hmax := zeroAreaAux_max_le ha hβ B hN hn
  set r := (⨆ x ∈ squarePerimeter a N,
      busemannRange (fun i => B i ω) (columnProj a β x) x) with hr
  set c : ENNReal := ENNReal.ofReal (2 * (δ / 16)) with hc
  have hN0 : (N : ENNReal) ≠ 0 := by exact_mod_cast hN.ne'
  have hNt : (N : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top N
  have hinv : (N : ENNReal) * (N : ENNReal)⁻¹ = 1 := ENNReal.mul_inv_cancel hN0 hNt
  have hcN : ENNReal.ofReal (2 * (δ / 16) * N) = c * N := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
  have h8 : 8 * c = ENNReal.ofReal δ := by
    rw [hc, ← ENNReal.ofReal_ofNat 8, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  calc 4 * zeroAreaAuxMax a β B ω N / (N : ENNReal)
      ≤ 4 * (r + 2 * (c * N)) / (N : ENNReal) := by
        rw [hcN] at hmax
        exact ENNReal.div_le_div_right (mul_le_mul_right hmax _) _
    _ = 4 * (r / (N : ENNReal)) + 8 * c * ((N : ENNReal) * (N : ENNReal)⁻¹) := by
        rw [div_eq_mul_inv, div_eq_mul_inv]; ring
    _ = 4 * (r / (N : ENNReal)) + ENNReal.ofReal δ := by rw [hinv, mul_one, h8]

end AhlbergHoffman.A2.Faces
