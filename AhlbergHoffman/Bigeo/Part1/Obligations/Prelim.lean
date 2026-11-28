/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Core
public import AhlbergHoffman.Bigeo.Part1.FiniteModAux
public import AhlbergHoffman.Bigeo.Part1.FiniteModLabelAux
public import AhlbergHoffman.Bigeo.Part1.KonigAux
public import AhlbergHoffman.Bigeo.Part1.KonigDenseAux
public import AhlbergHoffman.Bigeo.Part1.KonigProjAux
public import AhlbergHoffman.Bigeo.Part1.RaiseAux
public import AhlbergHoffman.Bigeo.Part1.ShapeSymmAux
public import AhlbergHoffman.Bigeo.Part1.ShiftAux
public import AhlbergHoffman.Statements.AssumptionA1
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.ToPlane
public import AhlbergHoffman.Bigeo.Part1.TwoEndAux
public import AhlbergHoffman.Bigeo.Part1.PeierlsTailAux
public import AhlbergHoffman.Bigeo.Part1.UsableAux
public import AhlbergHoffman.Bigeo.Part1.UsableBoxAux
public import Mathlib.Topology.Constructions
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Preliminary tools for bigeodesics

The shift identity for bigeodesics and Busemann functions, the calibration defect and the finite
modifications, the lattice symmetry of `μ`, the two-end shape bound,
König's Borel projection and selection, and the usable-edge count.

Helper lemmas live in `Bigeo/Part1/*Aux.lean` or deeper modules, not in this file.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology NNReal

namespace AhlbergHoffman.Bigeo.Part1

/-- **P1-01** (display (2.1) `eq:shift-metric`, lines 185–189; reuse map "(2.1) transport of
bigeodesics", WRAPPER): `π` is a bigeodesic of `θ_v ω` if and only if `π + v` is a bigeodesic of `ω`. -/
theorem isBigeodesic_envAct_iff (ω : Config) (v : ℤ × ℤ) (g : ℤ → ℤ × ℤ) :
    IsBigeodesic (R418.envAct v ω) g ↔ IsBigeodesic ω (fun n => g n + v) :=
  isBigeodesic_envAct_iff_aux ω v g

/-- **Busemann functions under a lattice shift**: the Busemann function of `π` in `θ_v ω` is that of
`π + v` in `ω`, translated: `B^{θ_v ω}_π(a, b) = B^ω_{π+v}(a + v, b + v)`. -/
theorem isBusemann_envAct_iff (ω : Config) (v : ℤ × ℤ) (g : ℕ → ℤ × ℤ)
    (B : ℤ × ℤ → ℤ × ℤ → ℝ) :
    IsBusemann (R418.envAct v ω) g B ↔
      IsBusemann ω (fun n => g n + v) (fun a b => B (a - v) (b - v)) := by
  constructor
  · intro h a b
    have := h (a - v) (b - v)
    simp only [R418.passageTime_envAct, sub_add_cancel] at this
    exact this
  · intro h x y
    have := h (x + v) (y + v)
    simp only [add_sub_cancel_right] at this
    simpa only [R418.passageTime_envAct] using this

/-- **Linearity under a lattice shift**: a path has Busemann function linear to `ρ` in `θ_v ω` if and
only if its translate by `v` has one in `ω`. -/
theorem busemannLinearTo_envAct_iff (ω : Config) (v : ℤ × ℤ) (g : ℕ → ℤ × ℤ)
    (ρ : Plane →L[ℝ] ℝ) :
    BusemannLinearTo (R418.envAct v ω) g ρ ↔ BusemannLinearTo ω (fun n => g n + v) ρ := by
  constructor
  · intro h
    exact R418.busemannLinearTo_of_envAct (x := v) (g := fun n => g n + v)
      (by simpa only [add_sub_cancel_right] using h)
  · intro h
    have e : R418.envAct (-v) (R418.envAct v ω) = ω := by
      show Shape.shift (-v) (Shape.shift v ω) = ω
      rw [Shape.shift_shift, add_neg_cancel, Shape.shift_zero]
    refine R418.busemannLinearTo_of_envAct (x := -v) (g := g) ?_
    rw [e]
    simpa only [sub_neg_eq_add] using h

/-- **The calibration defect tends to zero**: along a ray `g` with Busemann function `B`, for every `x`,
`0 ≤ T(x, g_j) - B(x, g_j) → 0` as `j → ∞`. -/
theorem calibration_defect (ω : Config) (g : ℕ → ℤ × ℤ) (hg : IsRay ω g)
    (B : ℤ × ℤ → ℤ × ℤ → ℝ) (hB : IsBusemann ω g B) (x : ℤ × ℤ) :
    (∀ j, B x (g j) ≤ passageTime ω x (g j)) ∧
      Tendsto (fun j => (passageTime ω x (g j) : ℝ) - B x (g j)) atTop (𝓝 0) := by
  refine ⟨fun j => (le_abs_self _).trans (R418.isBusemann_abs_le hB x (g j)), ?_⟩
  have h2 := (hB x (g 0)).sub_const (B x (g 0))
  rw [sub_self] at h2
  refine h2.congr fun j => ?_
  have e1 := R418.isBusemann_add hB x (g 0) (g j)
  have e2 := R418.isBusemann_calibration hB hg (Nat.zero_le j)
  rw [e1, e2]
  ring

/-- **Finitely many changed weights**: if `ω, ω'`
differ only on a finite edge set `F`, then `|T'(x, y) - T(x, y)| ≤ K = ∑_{e ∈ F} |t'_e - t_e|`. -/
theorem abs_passageTime_sub_le_of_finite (ω ω' : Config) (F : Finset Edge)
    (hF : ∀ e ∉ F, ω' e = ω e) (x y : ℤ × ℤ) :
    |(passageTime ω' x y : ℝ) - passageTime ω x y| ≤ ∑ e ∈ F, |(ω' e : ℝ) - ω e| := by
  have h1 := passageTime_le_add_of_finite ω ω' F hF x y
  have h2 := passageTime_le_add_of_finite ω' ω F (fun e he => (hF e he).symm) x y
  have h3 : ∑ e ∈ F, |(ω e : ℝ) - ω' e| = ∑ e ∈ F, |(ω' e : ℝ) - ω e| :=
    Finset.sum_congr rfl fun e _ => abs_sub_comm _ _
  rw [h3] at h2
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

/-- **Finitely many changed weights preserve the label**: if `ω, ω'` differ
only on a finite edge set and a path is a ray in both, with Busemann functions linear to `ρ` in `ω` and to
`ρ'` in `ω'`, then `ρ = ρ'`. -/
theorem eq_of_busemannLinearTo_of_finite (ω ω' : Config) (F : Finset Edge)
    (hF : ∀ e ∉ F, ω' e = ω e) (g : ℕ → ℤ × ℤ) (_hg : IsRay ω g) (_hg' : IsRay ω' g)
    (ρ ρ' : Plane →L[ℝ] ℝ) (hρ : BusemannLinearTo ω g ρ) (hρ' : BusemannLinearTo ω' g ρ') :
    ρ = ρ' := by
  obtain ⟨B, hB, hBl⟩ := hρ
  obtain ⟨B', hB', hBl'⟩ := hρ'
  have hK := abs_passageTime_sub_le_of_finite ω ω' F hF
  refine eq_of_asymp_diff (B 0) (B' 0) ρ ρ' (2 * ∑ e ∈ F, |(ω' e : ℝ) - ω e|) hBl hBl' fun y => ?_
  have ht := (hB' 0 y).sub (hB 0 y)
  refine le_of_tendsto' ht.abs fun k => ?_
  have h1 := hK 0 (g k)
  have h2 := hK y (g k)
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- **Raising weights off a geodesic**: if `t'_e ≥ t_e`
for all edges, a finite geodesic, a ray or a bigeodesic of `ω` that uses only edges with `t'_e = t_e` remains
one in `ω'`. -/
theorem isGeodesic_of_le_of_eq_on (ω ω' : Config) (hle : ∀ e, ω e ≤ ω' e) :
    (∀ (u v : ℤ × ℤ) (p : grid.Walk u v), IsGeodesic ω p →
        (∀ d ∈ p.darts, ω' ⟨d.edge, d.edge_mem⟩ = ω ⟨d.edge, d.edge_mem⟩) → IsGeodesic ω' p) ∧
      (∀ g : ℕ → ℤ × ℤ, IsRay ω g →
        (∀ (n : ℕ) (e : Edge), (e : Sym2 (ℤ × ℤ)) = s(g n, g (n + 1)) → ω' e = ω e) →
          IsRay ω' g) ∧
      ∀ g : ℤ → ℤ × ℤ, IsBigeodesic ω g →
        (∀ (n : ℤ) (e : Edge), (e : Sym2 (ℤ × ℤ)) = s(g n, g (n + 1)) → ω' e = ω e) →
          IsBigeodesic ω' g := by
  refine ⟨fun u v p hp hd => isGeodesic_raise hle p hp ?_, fun g hg h => isRay_raise hle hg h,
    fun g hg h i => isRay_raise hle (hg i) fun n e he => h (i + n) e ?_⟩
  · unfold walkCost
    rw [List.map_congr_left hd]
  · rw [he]; push_cast; rw [add_assoc]

/-- **Symmetries of the shape norm**: the shape norm is invariant under the reflections in the
coordinate axes and the exchange of coordinates. -/
theorem shapeNorm_symm (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA1 P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (a b : ℝ) :
    μ.1 !₂[-a, b] = μ.1 !₂[a, b] ∧ μ.1 !₂[a, -b] = μ.1 !₂[a, b] ∧ μ.1 !₂[b, a] = μ.1 !₂[a, b] := by
  exact shapeNorm_symm_aux P hP μ hμ a b

/-- **The shape theorem with two moving ends**: almost surely `|T(x, y) - μ(y - x)| / (|x| + |y|) → 0`
as `|x| + |y| → ∞`. -/
theorem ae_tendsto_twoEnd (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA1 P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) :
    ∀ᵐ ω ∂P, Tendsto (fun p : (ℤ × ℤ) × (ℤ × ℤ) =>
      |(passageTime ω p.1 p.2 : ℝ) - μ.1 (toPlane (p.2 - p.1))| / (‖toPlane p.1‖ + ‖toPlane p.2‖))
      cofinite (𝓝 0) := by
  exact ae_tendsto_twoEnd_of_A1 P hP μ hμ

/-- **`𝓕`-closed families**: each set of an `𝓕`-closed
family is closed in `Σ^ℕ₀`, and finite unions and countable intersections of `𝓕`-closed families are
`𝓕`-closed (`Σ` a finite nonempty alphabet). -/
theorem isFClosed_closed_union_iInter {X A : Type*} [MeasurableSpace X] [TopologicalSpace A]
    [DiscreteTopology A] [Finite A] [Nonempty A] {F F' : X → Set (ℕ → A)} (hF : IsFClosed F) (hF' : IsFClosed F')
    {G : ℕ → X → Set (ℕ → A)} (hG : ∀ m, IsFClosed (G m)) :
    (∀ x, IsClosed (F x)) ∧ IsFClosed (fun x => F x ∪ F' x) ∧ IsFClosed (fun x => ⋂ m, G m x) :=
  ⟨fun x => isClosed_of_isFClosed hF x, isFClosed_union hF hF', isFClosed_iInter hG⟩

/-- **König's Borel projection**:
`{x : F(x) ≠ ∅}` is measurable for an `𝓕`-closed family over a finite alphabet. -/
theorem measurableSet_nonempty_of_isFClosed {X A : Type*} [MeasurableSpace X] [Finite A]
    [Nonempty A] {F : X → Set (ℕ → A)} (hF : IsFClosed F) : MeasurableSet {x | (F x).Nonempty} := by
  obtain ⟨E, hE, hFE⟩ := hF
  have : {x | (F x).Nonempty} = {x : X | ({ξ : ℕ → A | ∀ k : ℕ, x ∈ E k (fun i => ξ i)}).Nonempty} := by
    ext x
    simp only [Set.mem_ofPred_eq, hFE]
  rw [this]
  exact measurableSet_nonempty_aux hE

/-- **Measurable selection from an `𝓕`-closed family**: for an `𝓕`-closed family over a finite totally
ordered alphabet, the lexicographically least element of `F(x)` (where `F(x) ≠ ∅`) is chosen by a measurable
map, and countably many measurable maps choose a dense subset of every nonempty `F(x)`. -/
theorem exists_measurable_lexLeast {X A : Type*} [MeasurableSpace X] [Finite A] [Nonempty A]
    [LinearOrder A]
    [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    {F : X → Set (ℕ → A)} (hF : IsFClosed F) :
    (∃ ξ : X → ℕ → A, (∀ n, Measurable fun x => ξ x n) ∧
        ∀ x, (F x).Nonempty → ξ x ∈ F x ∧ ∀ η ∈ F x, ¬ LexLT η (ξ x)) ∧
      ∃ r : ℕ → X → ℕ → A, (∀ i n, Measurable fun x => r i x n) ∧
        ∀ x, (F x).Nonempty → (∀ i, r i x ∈ F x) ∧ F x ⊆ closure (range fun i => r i x) :=
  ⟨exists_measurable_lexLeast_sel hF, exists_measurable_dense_sel hF⟩

/-- **Usable thresholds**: under (A1) there are thresholds `a₀ < b₀` with `ν([0, a₀]) > 0` and
`ν([0, b₀)) < 1/64`. -/
theorem exists_usableThresholds (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA1 P) :
    ∃ a₀ b₀ : ℝ≥0, IsUsableThresholds (edgeLaw P) a₀ b₀ := by
  obtain ⟨F, hFp, hiid, hat, -⟩ := hP
  have hlaw : edgeLaw P = F := (hiid.2 (hEdge 0)).map_eq
  rw [hlaw]
  exact exists_isUsableThresholds_of_atomless F hat

/-- **The Peierls bound for usable edges**: for usable thresholds, `ϑ = 8 √q < 1` with `q = ν([0, b₀))`,
and for every `x` and `n₀ ≥ 1`
the probability that some simple path from `x` of length `j ≥ n₀` has fewer than `j/2` weight-usable edges
is at most `ϑ^{n₀} / (1 - ϑ)`; that event is Borel. -/
theorem measure_usableFrom_compl_le (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA1 P)
    (a₀ b₀ : ℝ≥0) (hab : IsUsableThresholds (edgeLaw P) a₀ b₀) (x : ℤ × ℤ) (n₀ : ℕ) (_hn₀ : 1 ≤ n₀) :
    8 * Real.sqrt (edgeLaw P (Iio b₀)).toReal < 1 ∧ MeasurableSet (usableFrom b₀ n₀ x) ∧
      (P (usableFrom b₀ n₀ x)ᶜ).toReal ≤
        (8 * Real.sqrt (edgeLaw P (Iio b₀)).toReal) ^ n₀ /
          (1 - 8 * Real.sqrt (edgeLaw P (Iio b₀)).toReal) := by
  obtain ⟨F, hF, hiid, -, -⟩ := hP
  have hlaw : edgeLaw P = F := (hiid.2 (hEdge 0)).map_eq
  have hq : F (Iio b₀) < 1 / 64 := hlaw ▸ hab.2.2
  rw [hlaw]
  exact usableFrom_compl_tail hiid b₀ hq x n₀

/-- **The tail of `U_n^edge`**: `U_n^edge` is Borel and
`P((U_n^edge)^c) ≤ (6n + 1)² ϑ^{⌈n/2⌉} / (1 - ϑ) → 0`. -/
theorem measure_usableBox_compl_le (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA1 P)
    (a₀ b₀ : ℝ≥0) (hab : IsUsableThresholds (edgeLaw P) a₀ b₀) :
    (∀ n : ℕ, MeasurableSet (usableBox b₀ n) ∧
      (P (usableBox b₀ n)ᶜ).toReal ≤
        (6 * n + 1) ^ 2 * (8 * Real.sqrt (edgeLaw P (Iio b₀)).toReal) ^ ⌈(n : ℝ) / 2⌉₊ /
          (1 - 8 * Real.sqrt (edgeLaw P (Iio b₀)).toReal)) ∧
      Tendsto (fun n : ℕ => P (usableBox b₀ n)ᶜ) atTop (𝓝 0) := by
  set c := 8 * Real.sqrt (edgeLaw P (Iio b₀)).toReal with hc
  have hc0 : 0 ≤ c := by positivity
  have hc1 : c < 1 := (measure_usableFrom_compl_le P hP a₀ b₀ hab 0 1 le_rfl).1
  have h1c : 0 < 1 - c := by linarith
  have hmeas : ∀ n : ℕ, MeasurableSet (usableBox b₀ n) := by
    intro n
    rw [usableBox_eq_iInter]
    refine Finset.measurableSet_biInter _ fun x _ => ?_
    rw [← usableFrom_max_one]
    exact (measure_usableFrom_compl_le P hP a₀ b₀ hab x _ (le_max_right _ _)).2.1
  have hbd : ∀ n : ℕ, (P (usableBox b₀ n)ᶜ).toReal ≤
      (6 * n + 1) ^ 2 * c ^ ⌈(n : ℝ) / 2⌉₊ / (1 - c) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have : (P (usableBox b₀ 0)ᶜ).toReal ≤ 1 := by
        have := prob_le_one (μ := P) (s := (usableBox b₀ 0)ᶜ)
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using this)
      refine this.trans ?_
      simp only [Nat.cast_zero, mul_zero, zero_add, one_pow, zero_div, Nat.ceil_zero, pow_zero,
        mul_one]
      rw [le_div_iff₀ h1c]
      linarith [hc0]
    · have hn₀ : 1 ≤ ⌈(n : ℝ) / 2⌉₊ := Nat.one_le_iff_ne_zero.2 (by
        rw [Ne, Nat.ceil_eq_zero]; have : (0 : ℝ) < n := by exact_mod_cast hn
        intro h; linarith)
      have hsub : (usableBox b₀ n)ᶜ ⊆ ⋃ x ∈ usableVertices n, (usableFrom b₀ ⌈(n : ℝ) / 2⌉₊ x)ᶜ := by
        rw [usableBox_eq_iInter]; simp
      have hterm : ∀ x ∈ usableVertices n, P (usableFrom b₀ ⌈(n : ℝ) / 2⌉₊ x)ᶜ ≤
          ENNReal.ofReal (c ^ ⌈(n : ℝ) / 2⌉₊ / (1 - c)) := by
        intro x _
        have := (measure_usableFrom_compl_le P hP a₀ b₀ hab x _ hn₀).2.2
        rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
        exact ENNReal.ofReal_le_ofReal this
      have hsum : P (usableBox b₀ n)ᶜ ≤
          ENNReal.ofReal (((6 * n + 1) ^ 2 : ℕ) * (c ^ ⌈(n : ℝ) / 2⌉₊ / (1 - c))) := by
        refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
        refine (Finset.sum_le_card_nsmul _ _ _ hterm).trans ?_
        rw [card_usableVertices, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_natCast]
      have hpos : 0 ≤ (((6 * n + 1) ^ 2 : ℕ) : ℝ) * (c ^ ⌈(n : ℝ) / 2⌉₊ / (1 - c)) := by positivity
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsum
      rw [ENNReal.toReal_ofReal hpos] at this
      push_cast at this
      calc _ ≤ _ := this
        _ = _ := by ring
  refine ⟨fun n => ⟨hmeas n, hbd n⟩, ?_⟩
  have hlim := ENNReal.tendsto_ofReal (tendsto_polyGeom c hc0 hc1)
  rw [ENNReal.ofReal_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun n => zero_le) fun n => ?_
  rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
  exact ENNReal.ofReal_le_ofReal (hbd n)

end AhlbergHoffman.Bigeo.Part1
