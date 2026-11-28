/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Core
public import AhlbergHoffman.Statements.AssumptionA1
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Bigeo.Part1.Obligations.Busemann
public import AhlbergHoffman.Bigeo.Part2.LabelBudgetAux3
public import AhlbergHoffman.Bigeo.Part2.LabelBudgetAux5
public import AhlbergHoffman.Bigeo.Part2.ForkMeasAux
public import AhlbergHoffman.Bigeo.Part2.EdgeMultMeasAux
public import AhlbergHoffman.Bigeo.Part1.Obligations.Charts
public import AhlbergHoffman.Bigeo.Part1.Obligations.Prelim
public import AhlbergHoffman.Bigeo.Part2.GainBoundAux5
public import AhlbergHoffman.Bigeo.Part1.Obligations.Exceptional
public import AhlbergHoffman.Bigeo.Part2.CommonBusemannAux
public import AhlbergHoffman.Bigeo.Part2.NoForkAux2
public import AhlbergHoffman.Bigeo.Part2.NoForkAux8
public import AhlbergHoffman.Bigeo.Part2.EdgeMultBoundAux3

/-!
# Label budget, edge–label multiplicity, forks

The comparison after a finite weight increase, the horizontal label budget, the measurability and the
expectation of the edge–label multiplicities `N_e(H)`, the measurability of the fork events, the absence of
forks and common Busemann pairs at a common label.

The comparison lemma is stated for any two random environments whose laws are absolutely continuous with
respect to `P` (as in all its applications: a one-edge resampling, the expected edge–label multiplicity, and
the perturbed environments of the final argument), almost surely, rather than for two environments in `Ω₀`.
`N_e(H)` and the fork events use `Ω₀` and `R̃_e(H)` of the data `S` (`Core/Omega`, `Core/Cone`,
`Core/Labels`).
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.Bigeo.Part2

/-- **Comparison after a finite weight increase**: let `X, Y` be random environments
with laws absolutely continuous with respect to `P`, and `α, β ∈ J` with `r(α) < r(β)`. Almost surely: if
`Y ≥ X` edgewise, `Y = X` on every edge not contained in the box `{z : ‖z - k‖_∞ ≤ R}` (`R ≥ 1`), `k₂ = y₂`,
`k₁ < y₁`, (i) `Y` has a bigeodesic `p` through `k` with upper label in the bin `(α, β)_J`, arms in
`Q^±(k, H_p)`, and initial segments of its two arms inside the box carrying a total gain at least `b > 0`, (ii)
in `X` the rays from `y` of labels `α` and `-β` lie in `Q⁺(y, H_c)` and `Q⁻(y, H_c)`, and
`y₁ - k₁ > S(s_J, R, H_p, H_c) = max(R + (R + H_c)/s_J, (H_p + H_c)/s_J)`, then
`b ≤ B_α(y, k) + B_{-β}(y, k)` in `X`. -/
theorem gainBound_of_increase (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA1 P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (D₀ : Set (Plane →L[ℝ] ℝ)) (J : Chart μ D₀)
    (α β : Plane →L[ℝ] ℝ) (hα : α ∈ J.arc) (hβ : β ∈ J.arc) (_hαβ : J.r α < J.r β)
    {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') (X Y : Ω' → Config) (_hX : Measurable X)
    (hY : Measurable Y) (_hXl : P'.map X ≪ P) (hYl : P'.map Y ≪ P) :
    ∀ᵐ ω' ∂P', ∀ (k y : ℤ × ℤ) (R : ℕ) (Hp Hc b : ℝ), 1 ≤ R → 0 < b → J.x2 k = J.x2 y →
      J.x1 k < J.x1 y → (∀ e, X ω' e ≤ Y ω' e) →
      (∀ e : Edge, (∃ w ∈ (e : Sym2 (ℤ × ℤ)), (R : ℝ) < ‖w - k‖) → Y ω' e = X ω' e) →
      (∃ p : ℤ → ℤ × ℤ, Function.Injective p ∧ IsBigeodesic (Y ω') p ∧ p 0 = k ∧
        (∃ ρ ∈ J.openBin α β, BusemannLinearTo (Y ω') (upperArm p) ρ) ∧
        (∀ n : ℕ, toPlane (upperArm p n) ∈ upperCone J k Hp) ∧
        (∀ n : ℕ, toPlane (lowerArm p n) ∈ lowerCone J k Hp) ∧
        ∃ i j : ℕ, (∀ n ≤ i, ‖upperArm p n - k‖ ≤ R) ∧ (∀ n ≤ j, ‖lowerArm p n - k‖ ≤ R) ∧
          b ≤ ∑ᶠ e ∈ segEdges (upperArm p) i ∪ segEdges (lowerArm p) j, ((Y ω' e : ℝ) - X ω' e)) →
      (∀ g ∈ rays (X ω') y, BusemannLinearTo (X ω') g α → ∀ n, toPlane (g n) ∈ upperCone J y Hc) →
      (∀ g ∈ rays (X ω') y, BusemannLinearTo (X ω') g (-β) → ∀ n, toPlane (g n) ∈ lowerCone J y Hc) →
      max ((R : ℝ) + (R + Hc) / J.s) ((Hp + Hc) / J.s) < J.x1 y - J.x1 k →
      GainBound (X ω') α β y k b := by
  have h05 : ∀ (ω ω' : Config) (F : Finset Edge), (∀ e ∉ F, ω' e = ω e) → ∀ x y : ℤ × ℤ,
      |(passageTime ω' x y : ℝ) - passageTime ω x y| ≤ ∑ e ∈ F, |(ω' e : ℝ) - ω e| :=
    fun ω ω' F hF x y => Part1.abs_passageTime_sub_le_of_finite ω ω' F hF x y
  have h07 : ∀ (ω ω' : Config), (∀ e, ω e ≤ ω' e) → ∀ g : ℕ → ℤ × ℤ, IsRay ω g →
      (∀ (n : ℕ) (e : Edge), (e : Sym2 (ℤ × ℤ)) = s(g n, g (n + 1)) → ω' e = ω e) → IsRay ω' g :=
    fun ω ω' hle g hg hE => (Part1.isGeodesic_of_le_of_eq_on ω ω' hle).2.1 g hg hE
  have a1 := ae_of_ae_map hY.aemeasurable (hYl.ae_le (Part1.separated_crossing P hP μ hμ D₀ J))
  have a2 := ae_of_ae_map hY.aemeasurable (hYl.ae_le (Part1.ae_bigeodesic_labels P hP μ hμ))
  filter_upwards [a1, a2] with ω' hc hl k y R Hp Hc b _ _ hk hxy hle hYX hp hup hlow hd
  exact gainBound_det h05 h07 J α β hα hβ (X ω') (Y ω') hc hl k y R Hp Hc b hk hxy hle hYX
    hp hup hlow hd

/-- **The horizontal label budget**: fix a bin `(α, β)_J`, a spacing
`l ≥ 1` and `b > 0`. On any probability space carrying an environment `X` with law absolutely continuous with
respect to `P`, mark sites `k_m = (m l, 0)` with equal marginal probabilities `q` such that almost surely
`b ≤ B_α(y, k) + B_{-β}(y, k)` for all consecutive marked sites `k < y`. Then `(b / l) q ≤ r(β) - r(α)`. -/
theorem label_budget (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA1 P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (D₀ : Set (Plane →L[ℝ] ℝ)) (J : Chart μ D₀)
    (α β : Plane →L[ℝ] ℝ) (hα : α ∈ J.arc) (hβ : β ∈ J.arc) (hαβ : J.r α < J.r β) (l : ℕ)
    (hl : 1 ≤ l) (b : ℝ) (hb : 0 < b) {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω')
    [IsProbabilityMeasure P'] (X : Ω' → Config) (hX : Measurable X) (hXl : P'.map X ≪ P)
    (mark : ℤ → Set Ω') (hmark : ∀ m, NullMeasurableSet (mark m) P') (q : ℝ)
    (hq : ∀ m, (P' (mark m)).toReal = q)
    (hcons : ∀ᵐ ω' ∂P', ∀ m m' : ℤ, m < m' → ω' ∈ mark m → ω' ∈ mark m' →
      (∀ i : ℤ, m < i → i < m' → ω' ∉ mark i) →
        GainBound (X ω') α β (J.site (m' * l)) (J.site (m * l)) b) :
    b / l * q ≤ J.r β - J.r α := by
  obtain ⟨Ωa, Ga, hmA, h1A, -, -, -, hGA⟩ :=
    Part1.canonical_family P hP μ hμ α (J.isSupporting_of_mem_arc hα)
  obtain ⟨Ωb, Gb, hmB, h1B, -, -, -, hGB⟩ :=
    Part1.canonical_family P hP μ hμ (-β) (isSupporting_neg (J.isSupporting_of_mem_arc hβ))
  have hPa : ∀ᵐ ω ∂P, ω ∈ Ωa := (mem_ae_iff.2 ((prob_compl_eq_zero_iff hmA).2 h1A))
  have hPb : ∀ᵐ ω ∂P, ω ∈ Ωb := (mem_ae_iff.2 ((prob_compl_eq_zero_iff hmB).2 h1B))
  have hP' : ∀ᵐ ω' ∂P', X ω' ∈ Ωa ∧ X ω' ∈ Ωb :=
    ae_of_ae_map hX.aemeasurable (hXl.ae_le (hPa.and hPb))
  refine LabelBudget.fatou_step P' mark hmark q hq b (J.r β - J.r α) l hl hb
    (sub_pos.2 hαβ).le ?_
  filter_upwards [hP', hcons] with ω' hω' hc ε hε
  exact LabelBudget.pathwise_count_bound J α β hαβ (X ω') (Ga (X ω')) (Gb (X ω'))
    (fun x => ⟨((hGA _ hω'.1).1 x).1, ((hGA _ hω'.1).1 x).2.1⟩)
    (fun x => ⟨((hGB _ hω'.2).1 x).1, ((hGB _ hω'.2).1 x).2.1⟩)
    (hGA _ hω'.1).2.1 (hGB _ hω'.2).2.1 l hl b hb (fun m => ω' ∈ mark m) hc ε hε

/-- **Measurability of the edge–label multiplicity**: for the canonical data `S` and a chart `J` of its family, the
edge–label multiplicity `N_e(H)` (`edgeMult S J b₀ H`: `0` off `Ω₀ ∩ R̃_e(H)` or when `t_e < b₀`, otherwise the
number of distinct labels in `J` of bigeodesics through `e`) is measurable for the completion of `P`. -/
theorem aemeasurable_edgeMult (P : Measure Config) [IsProbabilityMeasure P] (_hP : AssumptionA1 P)
    (μ : PlaneNorm) (_hμ : IsShapeNorm P μ) (D₀ : Set (Plane →L[ℝ] ℝ)) (S : CanonicalData μ D₀)
    (hS : IsCanonicalData P μ D₀ S) (J : Chart μ D₀) (_hJ : J ∈ S.C) (b₀ : ℝ≥0) (H : ℝ) (e : Edge) :
    AEMeasurable (fun ω => edgeMult S J b₀ H ω e) P := by
  have hC : MeasurableSet {ω | ω ∈ S.Ω₀ ∧ (∀ w ∈ (e : Sym2 (ℤ × ℤ)), ω ∈ S.tildeR J w H) ∧ b₀ ≤ ω e} := by
    have h2 : MeasurableSet {ω : Config | ∀ w ∈ (e : Sym2 (ℤ × ℤ)), ω ∈ S.tildeR J w H} := by
      have : {ω : Config | ∀ w ∈ (e : Sym2 (ℤ × ℤ)), ω ∈ S.tildeR J w H} =
          ⋂ w ∈ {w | w ∈ (e : Sym2 (ℤ × ℤ))}, S.tildeR J w H := by
        ext ω; simp
      rw [this]
      refine MeasurableSet.biInter ?_ fun w _ => hS.measurableSet_tildeR J w H
      exact Set.to_countable _
    have h3 : MeasurableSet {ω : Config | b₀ ≤ ω e} :=
      measurableSet_le measurable_const (measurable_pi_apply e)
    simp only [ofPred_and]
    exact hS.measurableSet_Ω₀.inter (h2.inter h3)
  refine aemeasurable_edgeMult_of J e P _ hC _ (fun ω hω => ?_) (fun ω hω => ?_)
  · exact ite_eq_left hω
  · exact ite_eq_right hω

/-- **The expected edge–label multiplicity**: for usable thresholds `a₀ < b₀`, there is a
constant `C_J`, depending only on the chart and `ν`, with `E[N_e(H)] ≤ C_J (H + 1)` for all edges `e` and
integers `H ≥ 1` (`N_e(H)` of the canonical data `S`, in a chart `J` of its family). -/
theorem lintegral_edgeMult_le (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA1 P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (D₀ : Set (Plane →L[ℝ] ℝ)) (S : CanonicalData μ D₀)
    (hS : IsCanonicalData P μ D₀ S) (J : Chart μ D₀) (hJ : J ∈ S.C) (a₀ b₀ : ℝ≥0)
    (hab : IsUsableThresholds (edgeLaw P) a₀ b₀) :
    ∃ C : ℝ≥0, ∀ (e : Edge) (H : ℕ), 1 ≤ H →
      ∫⁻ ω, (edgeMult S J b₀ H ω e : ℝ≥0∞) ∂P ≤ C * ((H : ℝ≥0∞) + 1) := by
  refine lintegral_edgeMult_le_of Part1.isBigeodesic_envAct_iff Part1.busemannLinearTo_envAct_iff
    Part1.abs_passageTime_sub_le_of_finite
    (fun ω ω' hle g hg hE => (Part1.isGeodesic_of_le_of_eq_on ω ω' hle).2.1 g hg hE)
    P hP μ D₀ S hS J hJ (Part1.existsUnique_isSupporting P hP μ hμ) (Part1.injOn_r_upperDual μ)
    (Part1.ae_bigeodesic_labels P hP μ hμ) (Part1.ae_mem_tildeR_iff_confined P hP μ hμ D₀ S hS J)
    a₀ b₀ hab ?_ ?_
  · intro α β hα hβ hαβ P' X Y hX hY hXl hYl
    exact gainBound_of_increase P hP μ hμ D₀ J α β hα hβ hαβ P' X Y hX hY hXl hYl
  · intro α β hα hβ hαβ l hl b hb P' _ X hX hXl mark hm q hq hc
    exact label_budget P hP μ hμ D₀ J α β hα hβ hαβ l hl b hb P' X hX hXl mark hm q hq hc

/-- **Measurability of the fork events**: the events `{ω ∈ Ω₀ : x is an upper fork}` and
`{ω ∈ Ω₀ : x is a lower fork}` (for the canonical data `S` and a chart `J` of its family) are measurable for the
completion of `P`. -/
theorem nullMeasurableSet_fork (P : Measure Config) [IsProbabilityMeasure P] (_hP : AssumptionA1 P)
    (μ : PlaneNorm) (_hμ : IsShapeNorm P μ) (D₀ : Set (Plane →L[ℝ] ℝ)) (S : CanonicalData μ D₀)
    (hS : IsCanonicalData P μ D₀ S) (J : Chart μ D₀) (_hJ : J ∈ S.C) (x : ℤ × ℤ) :
    NullMeasurableSet {ω | ω ∈ S.Ω₀ ∧ IsUpperFork J ω x} P ∧
      NullMeasurableSet {ω | ω ∈ S.Ω₀ ∧ IsLowerFork J ω x} P :=
  ⟨hS.measurableSet_Ω₀.nullMeasurableSet.inter (nullMeasurableSet_isUpperFork J x P),
    hS.measurableSet_Ω₀.nullMeasurableSet.inter (nullMeasurableSet_isLowerFork J x P)⟩

/-- **Absence of forks**: almost surely there is no upper and no lower fork in
the chart. -/
theorem ae_no_forks (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA1 P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (D₀ : Set (Plane →L[ℝ] ℝ)) (hD₀ : IsChartBase μ D₀)
    (J : Chart μ D₀) :
    ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, ¬ IsUpperFork J ω x ∧ ¬ IsLowerFork J ω x := by
  have hD : ∀ ρ ∈ D₀, -ρ ∈ D₀ := hD₀.2.2.1
  have key : ∀ J' : Chart μ D₀, ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, ¬ IsUpperFork J' ω x := by
    intro J'
    obtain ⟨S, hS, hJ'⟩ := exists_data_with_chart (Part1.exists_canonicalData P hP μ hμ D₀ hD₀)
      (fun ρ hρ => Part1.canonical_family P hP μ hμ ρ hρ) J'
    obtain ⟨a₀, b₀, hab⟩ := Part1.exists_usableThresholds P hP
    obtain ⟨C, hC⟩ := lintegral_edgeMult_le P hP μ hμ D₀ S hS J' hJ' a₀ b₀ hab
    refine ae_no_upper_fork hP hS J' (Part1.isBigeodesic_envAct_iff)
      (Part1.busemannLinearTo_envAct_iff) b₀ C hC ?_ ?_
      (Part1.measure_usableBox_compl_le P hP a₀ b₀ hab).2 ?_ ?_ ?_ ?_
    · intro e H
      exact (Measurable.of_discrete (f := ((↑) : ℕ∞ → ℝ≥0∞))).comp_aemeasurable
        (aemeasurable_edgeMult P hP μ hμ D₀ S hS J' hJ' b₀ H e)
    · intro x
      exact (nullMeasurableSet_fork P hP μ hμ D₀ S hS J' hJ' x).1
    · exact (Part1.ae_opposite_coalescence P hP μ hμ D₀ hD₀ J').mono fun ω h => h.1
    · exact (Part1.ae_bigeodesic_labels P hP μ hμ).mono fun ω h g hi hb => by
        obtain ⟨ρ, -, h1, h2⟩ := h g hi hb
        exact ⟨ρ, h1, h2⟩
    · exact (Part1.ae_confined_sublinear P hP μ hμ D₀ J').mono fun ω h => h.2
    · exact Part1.ae_mem_tildeR_iff_confined P hP μ hμ D₀ S hS J'
  filter_upwards [key J, key (J.flip hD)] with ω h1 h2 x
  exact ⟨h1 x, fun hl => h2 x (isUpperFork_flip_of_isLowerFork J hD hl)⟩

/-- **Common Busemann functions at a common label**: almost surely, any two bigeodesics with a common upper
label in `J` have the same upper and the same lower Busemann functions. -/
theorem ae_common_busemann (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA1 P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (D₀ : Set (Plane →L[ℝ] ℝ)) (hD₀ : IsChartBase μ D₀)
    (J : Chart μ D₀) :
    ∀ᵐ ω ∂P, ∀ p q : ℤ → ℤ × ℤ, Function.Injective p → IsBigeodesic ω p → Function.Injective q →
      IsBigeodesic ω q → ∀ ρ ∈ J.arc, BusemannLinearTo ω (upperArm p) ρ →
        BusemannLinearTo ω (upperArm q) ρ →
        (∀ B B' : ℤ × ℤ → ℤ × ℤ → ℝ, IsBusemann ω (upperArm p) B → IsBusemann ω (upperArm q) B' →
          B = B') ∧
        ∀ B B' : ℤ × ℤ → ℤ × ℤ → ℝ, IsBusemann ω (lowerArm p) B → IsBusemann ω (lowerArm q) B' →
          B = B' := by
  filter_upwards [ae_no_forks P hP μ hμ D₀ hD₀ J, Part1.ae_opposite_coalescence P hP μ hμ D₀ hD₀ J,
    Part1.ae_bigeodesic_labels P hP μ hμ] with ω hF hco hlab
  have h22 : H22 ω := fun g hg => (Part1.label_neg_and_basepoint ω g hg).2
  intro p q hpi hpb hqi hqb ρ hρ hpρ hqρ
  exact ⟨fun B B' hB hB' => upper_busemann_eq h22 hco hlab (fun x => (hF x).1) hpi hpb hqi hqb hρ hpρ hqρ hB hB',
    fun B B' hB hB' => lower_busemann_eq h22 hco hlab (fun x => (hF x).2) hpi hpb hqi hqb hρ hpρ hqρ hB hB'⟩

end AhlbergHoffman.Bigeo.Part2
