/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Defs.BaseAccess
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J3.O006
public import AhlbergHoffman.Strict.R415.Closure.Defs.MomentReduction
public import AhlbergHoffman.Strict.R415.Closure.Tools.StatementType
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess.RawEnvelope
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess.CenteredGauge
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess.TemplateIdentities
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess.ReferenceIncrement
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess.TemplateCentering
public import AhlbergHoffman.Strict.R415.Closure.Proofs.Design2.MarkedGaugeAssembly
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J1.O076
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J1.O077

/-! # The split of the gauge envelope mean bound

`gauge_envelope_sublinear_mean` bounds the mean of the local gauge envelope `V_c` by `C n^γ`.
`V_c` has two summands (`RealizedAccess.gaugeEnvelope`): the window suprema of the absolute
centered gauges and of the absolute raw signed costs. Every reusable lemma of the route is stated
in the library for the access world and for MI at the run's own `p`; the bound needs the template
worlds `o`, the phased gauges of the actual marked labels, and MI at `min p 2`. The split:

* `raw_cost_envelope_mean`: the raw window costs have mean `≤ C (β + n^α)` for
  every `α ∈ (χ(min p 2), 1)`. Here `K_n` is the vertex deficit
  (`allPairsLowerDeficit` of the template environment, law `P`, MI at `min p 2`); every forward
  subinterval has `Q_n ≥ −K_n`, and a window cost is at most its complete periods plus `4 K_n`.
* `marked_gauge_envelope_mean`: the centered marked gauges at the marks of the window
  have mean `≤ C (β + n^α)`. Proved assembly of three leaves: `template_gauge_identities`, the
  template mean identity and the `L¹` contraction of the gauge formula; `reference_increment_mean`,
  the potential increments to the phased references by bounded signed trips, with
  `raw_cost_envelope_mean` for the raw costs of the trip intervals; `template_centering_mean`, the
  centering through the phase-free comparison roads and the lattice covariance.
* `centered_gauge_envelope_mean`: the window suprema of the absolute centered
  gauges have mean `≤ C (β + n^α)`. Deterministic interpolation
  (`P2.interpolatedGauge`, `gaugeInPeriod`): at `k = ⌊clock u⌋`,
  `g(u) − m = (g_k − m) + Q(cut_k, u) − (clock u − k)(Q(cut_k, cut_{k+1}) − g_{k+1} + g_k)`,
  so the supremum is at most three times the marked supremum and twice the raw supremum on the
  window enlarged by `2`; then `marked_gauge_envelope_mean` and `raw_cost_envelope_mean` applied to
  `{D with window := D.window + 2}`.

The bound itself is proved from `local_V_agrees`, `raw_cost_envelope_mean` and
`centered_gauge_envelope_mean`.
-/

@[expose] public noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Classical
namespace AhlbergHoffman.Strict.R415.Closure

/-- **Raw cost envelope mean** (`raw_cost_envelope_mean`). Version of the raw window estimates of
the access world (the almost-sure raw window bound, from the generic `raw_window_bound_of_box`, and
the moments of the raw blocks and deficits) for `RealizedAccess.road I o`, with MI at `min p 2`
(`miAllPairsLower_min_two`). -/
theorem raw_cost_envelope_mean_obligation
    (hMI : closure_statement% @AhlbergHoffman.Strict.R415.Closure.miAllPairsLower_min_two) :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P]
  {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} (_hPF : AhlbergHoffman.IsIIDWeights P F) (_hp : (1 : ℝ) < p)
  (_hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (_hAtom : (F : (a : Set NNReal) → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal))
  (_hμ : AhlbergHoffman.IsShapeNorm P μ) (D : AhlbergHoffman.Strict.R415.Recipes.Access.AccessDesign)
  (H : ℕ) (Cnet : ℝ) (_hH : (66 : ℕ) ≤ H) (_hC : (100 : ℝ) ≤ Cnet) {α : ℝ}
  (_hα : AhlbergHoffman.Strict.chi (min p 2) < α) (_hα1 : α < 1),
  ∃ (C : ℝ), (0 : ℝ) < C ∧
    ∃ (N : (f : AhlbergHoffman.Strict.FlatFace μ) → AhlbergHoffman.Strict.R415.Integrator.Plan f → ℝ → ℕ),
      ∀ (S : AhlbergHoffman.Strict.R415.Integrator.Schedule μ) (I : AhlbergHoffman.Strict.R415.Integrator.Run P p S),
        I.plan.H = H → I.plan.Cnet = Cnet →
        (2 ≤ (I.plan.links : ℕ) ∧ I.plan.g.s = I.request.s ∧
          AhlbergHoffman.Strict.R415.Recipes.Primary.phaseDivisor I.plan ∣ (I.n : ℕ) ∧
          (64 ≤ I.plan.H ∧ 100 ≤ I.plan.Cnet ∧
            AhlbergHoffman.Strict.R415.Integrator.PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ) ∧
            AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison.scaleThreshold I.plan ≤ I.n) ∧
          ‖I.plan.g.frame.toContinuousLinearMap‖/(I.n : ℝ) ≤ (I.plan.g.s : ℝ)/1000 ∧
          ∃ q : ℤ, (I.plan.g.s : ℚ)*((I.plan.phaseSize : ℕ) : ℚ)=128*q) →
        AhlbergHoffman.Strict.R415.Integrator.PhaseArithmetic.phaseDivisor I.plan ∣ (↑I.n : ℕ) →
        N I.f I.plan I.C ≤ (↑I.n : ℕ) →
        (100 : ℝ) * ((1 : ℝ) + ‖(↑I.plan.g.frame : AhlbergHoffman.Plane →L[ℝ] Fin (2 : ℕ) → ℝ)‖) ≤
          (↑(↑I.n : ℕ) : ℝ) →
        ∀ (o : Fin (2 : ℕ)) (c : ℤ × ℤ)
          (π : AhlbergHoffman.Strict.R415.WorldKey × ℤ × ℤ → Fin (↑I.plan.phaseSize : ℕ)),
          ∫⁻ (ω : I.Ω), (∑ ℓ ∈ AhlbergHoffman.Strict.R415.Recipes.Access.nearLabels D.labelRadius c, ⨆ (u : ℝ) (t : ℝ)
            (_ : AhlbergHoffman.Strict.R415.Closure.RealizedAccess.InWindow I o D.window ℓ c
                (AhlbergHoffman.Strict.R415.Recipes.Access.withPhases I π ω) u ∧
              AhlbergHoffman.Strict.R415.Closure.RealizedAccess.InWindow I o D.window ℓ c
                (AhlbergHoffman.Strict.R415.Recipes.Access.withPhases I π ω) t),
            ENNReal.ofReal |AhlbergHoffman.Strict.R415.P2.rawOccurrenceCost I.f.h
              (AhlbergHoffman.Strict.R415.Closure.RealizedAccess.environment I o
                (AhlbergHoffman.Strict.R415.Recipes.Access.withPhases I π ω))
              (AhlbergHoffman.Strict.R415.Closure.RealizedAccess.road I o ℓ
                (AhlbergHoffman.Strict.R415.Recipes.Access.withPhases I π ω)) u t|) ∂I.Q F ≤
            ENNReal.ofReal (C * (I.β + (↑(↑I.n : ℕ) : ℝ) ^ α))) := by
  intro P _ F _ p μ hPF hp hMoment hAtom hμ D H Cnet hH hC α hα hα1
  obtain ⟨C, hC0, N, hN⟩ := Proofs.PilotAccess.raw_cost_envelope (p := p) hPF
    (lt_min hp (by norm_num)) (hMI hPF hp hMoment hAtom hμ) D hα hα1
  exact ⟨C, hC0, N, fun S I _ _ _ _ hn _ o c π => hN S I hn o c π⟩

/-- Discharge the listed source lemmas. -/
theorem raw_cost_envelope_mean :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P]
  {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} (_hPF : AhlbergHoffman.IsIIDWeights P F) (_hp : (1 : ℝ) < p)
  (_hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (_hAtom : (F : (a : Set NNReal) → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal))
  (_hμ : AhlbergHoffman.IsShapeNorm P μ) (D : AhlbergHoffman.Strict.R415.Recipes.Access.AccessDesign)
  (H : ℕ) (Cnet : ℝ) (_hH : (66 : ℕ) ≤ H) (_hC : (100 : ℝ) ≤ Cnet) {α : ℝ}
  (_hα : AhlbergHoffman.Strict.chi (min p 2) < α) (_hα1 : α < 1),
  ∃ (C : ℝ), (0 : ℝ) < C ∧
    ∃ (N : (f : AhlbergHoffman.Strict.FlatFace μ) → AhlbergHoffman.Strict.R415.Integrator.Plan f → ℝ → ℕ),
      ∀ (S : AhlbergHoffman.Strict.R415.Integrator.Schedule μ) (I : AhlbergHoffman.Strict.R415.Integrator.Run P p S),
        I.plan.H = H → I.plan.Cnet = Cnet →
        (2 ≤ (I.plan.links : ℕ) ∧ I.plan.g.s = I.request.s ∧
          AhlbergHoffman.Strict.R415.Recipes.Primary.phaseDivisor I.plan ∣ (I.n : ℕ) ∧
          (64 ≤ I.plan.H ∧ 100 ≤ I.plan.Cnet ∧
            AhlbergHoffman.Strict.R415.Integrator.PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ) ∧
            AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison.scaleThreshold I.plan ≤ I.n) ∧
          ‖I.plan.g.frame.toContinuousLinearMap‖/(I.n : ℝ) ≤ (I.plan.g.s : ℝ)/1000 ∧
          ∃ q : ℤ, (I.plan.g.s : ℚ)*((I.plan.phaseSize : ℕ) : ℚ)=128*q) →
        AhlbergHoffman.Strict.R415.Integrator.PhaseArithmetic.phaseDivisor I.plan ∣ (↑I.n : ℕ) →
        N I.f I.plan I.C ≤ (↑I.n : ℕ) →
        (100 : ℝ) * ((1 : ℝ) + ‖(↑I.plan.g.frame : AhlbergHoffman.Plane →L[ℝ] Fin (2 : ℕ) → ℝ)‖) ≤
          (↑(↑I.n : ℕ) : ℝ) →
        ∀ (o : Fin (2 : ℕ)) (c : ℤ × ℤ)
          (π : AhlbergHoffman.Strict.R415.WorldKey × ℤ × ℤ → Fin (↑I.plan.phaseSize : ℕ)),
          ∫⁻ (ω : I.Ω), (∑ ℓ ∈ AhlbergHoffman.Strict.R415.Recipes.Access.nearLabels D.labelRadius c, ⨆ (u : ℝ) (t : ℝ)
            (_ : AhlbergHoffman.Strict.R415.Closure.RealizedAccess.InWindow I o D.window ℓ c
                (AhlbergHoffman.Strict.R415.Recipes.Access.withPhases I π ω) u ∧
              AhlbergHoffman.Strict.R415.Closure.RealizedAccess.InWindow I o D.window ℓ c
                (AhlbergHoffman.Strict.R415.Recipes.Access.withPhases I π ω) t),
            ENNReal.ofReal |AhlbergHoffman.Strict.R415.P2.rawOccurrenceCost I.f.h
              (AhlbergHoffman.Strict.R415.Closure.RealizedAccess.environment I o
                (AhlbergHoffman.Strict.R415.Recipes.Access.withPhases I π ω))
              (AhlbergHoffman.Strict.R415.Closure.RealizedAccess.road I o ℓ
                (AhlbergHoffman.Strict.R415.Recipes.Access.withPhases I π ω)) u t|) ∂I.Q F ≤
            ENNReal.ofReal (C * (I.β + (↑(↑I.n : ℕ) : ℝ) ^ α))) :=
  raw_cost_envelope_mean_obligation @AhlbergHoffman.Strict.R415.Closure.miAllPairsLower_min_two

/-- **Template identities of the phased gauge.** At a phase template `π` the phased gauge of a
label is the mesh average of
`E_π V_l + K_a(V_l − V_ref_a) − E_π(V_l − V_ref_a)` (`PilotAccess.phasedGauge_withPhases_eq`), with
`K_a` the template conditional expectation onto the window cells of mesh `a` and `ref_a` the phased
reference at the phased registration plus `q_H = (4R, 4R)`, `R = phasedRadius`. Hence its template
mean is that of the potential, and, `K_a` being an `L¹` contraction of centered variables, its `L¹`
distance to that mean is at most `2/m Σ_a E_π|V_l − V_ref_a|`. (This uses the product-measure
identity for the gauge formula; phases are parameters.) -/
theorem template_gauge_identities_obligation :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P]
  {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {S : AhlbergHoffman.Strict.R415.Integrator.Schedule μ}
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p)
  (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (hμ : AhlbergHoffman.IsShapeNorm P μ) (I : AhlbergHoffman.Strict.R415.Integrator.Run P p S)
  (π : AhlbergHoffman.Strict.R415.WorldKey × ℤ × ℤ → Fin (↑I.plan.phaseSize : ℕ)) (l : I.Λ),
  MeasureTheory.Integrable (fun (ω : I.Ω) => AhlbergHoffman.Strict.R415.Closure.Improvement.phasedGauge hPF hp hMoment hμ I l
      (AhlbergHoffman.Strict.R415.Recipes.Access.withPhases I π ω)) (I.Q F) ∧
  ∫ (ω : I.Ω), AhlbergHoffman.Strict.R415.Closure.Improvement.phasedGauge hPF hp hMoment hμ I l
      (AhlbergHoffman.Strict.R415.Recipes.Access.withPhases I π ω) ∂I.Q F =
    ∫ (ω : I.Ω), AhlbergHoffman.Strict.R415.Recipes.Gauges.potential hPF hp hMoment hμ I l
      (AhlbergHoffman.Strict.R415.Recipes.Access.withPhases I π ω) ∂I.Q F ∧
  ∫ (ω : I.Ω), |AhlbergHoffman.Strict.R415.Closure.Improvement.phasedGauge hPF hp hMoment hμ I l
        (AhlbergHoffman.Strict.R415.Recipes.Access.withPhases I π ω) -
      ∫ (x : I.Ω), AhlbergHoffman.Strict.R415.Recipes.Gauges.potential hPF hp hMoment hμ I l
        (AhlbergHoffman.Strict.R415.Recipes.Access.withPhases I π x) ∂I.Q F| ∂I.Q F ≤
    2 * (∑ a : Fin (↑I.plan.phaseSize : ℕ), ∫ (ω : I.Ω),
        |AhlbergHoffman.Strict.R415.Recipes.Gauges.potential hPF hp hMoment hμ I l
            (AhlbergHoffman.Strict.R415.Recipes.Access.withPhases I π ω) -
          AhlbergHoffman.Strict.R415.Recipes.Gauges.potential hPF hp hMoment hμ I
            (AhlbergHoffman.Strict.R415.Closure.Improvement.phasedReference I
              (AhlbergHoffman.Strict.R415.labelWorld l) a
              (AhlbergHoffman.Strict.R415.Closure.Improvement.phasedRegistration I a l
                  (AhlbergHoffman.Strict.R415.Recipes.Access.withPhases I π ω) +
                (4 * ((AhlbergHoffman.Strict.R415.Closure.Improvement.phasedRadius I : ℕ) : ℤ),
                  4 * ((AhlbergHoffman.Strict.R415.Closure.Improvement.phasedRadius I : ℕ) : ℤ)))
              (AhlbergHoffman.Strict.R415.Recipes.Access.withPhases I π ω))
            (AhlbergHoffman.Strict.R415.Recipes.Access.withPhases I π ω)| ∂I.Q F) /
      ((↑I.plan.phaseSize : ℕ) : ℝ)) := by
  intro P _ F _ p μ S hPF hp hMoment hμ I π l
  exact Proofs.PilotAccess.template_gauge_identities' hPF hp hMoment hμ I π l

/-- Discharge (no source premises). -/
theorem template_gauge_identities :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P]
  {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {S : AhlbergHoffman.Strict.R415.Integrator.Schedule μ}
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p)
  (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (hμ : AhlbergHoffman.IsShapeNorm P μ) (I : AhlbergHoffman.Strict.R415.Integrator.Run P p S)
  (π : AhlbergHoffman.Strict.R415.WorldKey × ℤ × ℤ → Fin (↑I.plan.phaseSize : ℕ)) (l : I.Λ),
  MeasureTheory.Integrable (fun (ω : I.Ω) => AhlbergHoffman.Strict.R415.Closure.Improvement.phasedGauge hPF hp hMoment hμ I l
      (AhlbergHoffman.Strict.R415.Recipes.Access.withPhases I π ω)) (I.Q F) ∧
  ∫ (ω : I.Ω), AhlbergHoffman.Strict.R415.Closure.Improvement.phasedGauge hPF hp hMoment hμ I l
      (AhlbergHoffman.Strict.R415.Recipes.Access.withPhases I π ω) ∂I.Q F =
    ∫ (ω : I.Ω), AhlbergHoffman.Strict.R415.Recipes.Gauges.potential hPF hp hMoment hμ I l
      (AhlbergHoffman.Strict.R415.Recipes.Access.withPhases I π ω) ∂I.Q F ∧
  ∫ (ω : I.Ω), |AhlbergHoffman.Strict.R415.Closure.Improvement.phasedGauge hPF hp hMoment hμ I l
        (AhlbergHoffman.Strict.R415.Recipes.Access.withPhases I π ω) -
      ∫ (x : I.Ω), AhlbergHoffman.Strict.R415.Recipes.Gauges.potential hPF hp hMoment hμ I l
        (AhlbergHoffman.Strict.R415.Recipes.Access.withPhases I π x) ∂I.Q F| ∂I.Q F ≤
    2 * (∑ a : Fin (↑I.plan.phaseSize : ℕ), ∫ (ω : I.Ω),
        |AhlbergHoffman.Strict.R415.Recipes.Gauges.potential hPF hp hMoment hμ I l
            (AhlbergHoffman.Strict.R415.Recipes.Access.withPhases I π ω) -
          AhlbergHoffman.Strict.R415.Recipes.Gauges.potential hPF hp hMoment hμ I
            (AhlbergHoffman.Strict.R415.Closure.Improvement.phasedReference I
              (AhlbergHoffman.Strict.R415.labelWorld l) a
              (AhlbergHoffman.Strict.R415.Closure.Improvement.phasedRegistration I a l
                  (AhlbergHoffman.Strict.R415.Recipes.Access.withPhases I π ω) +
                (4 * ((AhlbergHoffman.Strict.R415.Closure.Improvement.phasedRadius I : ℕ) : ℤ),
                  4 * ((AhlbergHoffman.Strict.R415.Closure.Improvement.phasedRadius I : ℕ) : ℤ)))
              (AhlbergHoffman.Strict.R415.Recipes.Access.withPhases I π ω))
            (AhlbergHoffman.Strict.R415.Recipes.Access.withPhases I π ω)| ∂I.Q F) /
      ((↑I.plan.phaseSize : ℕ) : ℝ)) :=
  template_gauge_identities_obligation

/-- **Reference increments by bounded signed trips.** For
every label `(ℓ, k)` of the template world `o` and every mesh `a`, the potential difference to its
phased reference (at `q_H = (4R, 4R)` from its registration) has mean absolute value at most
`C (β + n^α)`, uniformly in the template. Route: a comparison road (`A`-road) and
a wall (`B`-road) of the template world cross inside their marked windows on the tracking event; the
potential difference is the signed sum of the raw costs of the forward road intervals of a bounded
network trip between the two anchors, up to their defects `D ≥ 0`, each of mean at most `β` per
marked period (`PilotAccess.templatePeriod_moments`); the raw costs of the trip's intervals lie in the
raw window envelope of a design with label radius and window of order `R`, bounded by
`raw_cost_envelope_mean`. Each
interval's error is its defect whatever its sign, so the comparison is two-sided in `L¹` and needs
no separate mean comparison of potentials. -/
theorem reference_increment_mean_obligation
    (_hO012a : closure_statement% @AhlbergHoffman.Strict.R415.Closure.raw_cost_envelope_mean) :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P]
  {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p)
  (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (_hAtom : (F : (a : Set NNReal) → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal))
  (hμ : AhlbergHoffman.IsShapeNorm P μ)
  (H : ℕ) (Cnet : ℝ) (_hH : (66 : ℕ) ≤ H) (_hC : (100 : ℝ) ≤ Cnet) {α : ℝ}
  (_hα : AhlbergHoffman.Strict.chi (min p 2) < α) (_hα1 : α < 1),
  ∃ (C : ℝ), (0 : ℝ) < C ∧
    ∃ (N : (f : AhlbergHoffman.Strict.FlatFace μ) → AhlbergHoffman.Strict.R415.Integrator.Plan f → ℝ → ℕ),
      ∀ (S : AhlbergHoffman.Strict.R415.Integrator.Schedule μ) (I : AhlbergHoffman.Strict.R415.Integrator.Run P p S),
        I.plan.H = H → I.plan.Cnet = Cnet →
        (2 ≤ (I.plan.links : ℕ) ∧ I.plan.g.s = I.request.s ∧
          AhlbergHoffman.Strict.R415.Recipes.Primary.phaseDivisor I.plan ∣ (I.n : ℕ) ∧
          (64 ≤ I.plan.H ∧ 100 ≤ I.plan.Cnet ∧
            AhlbergHoffman.Strict.R415.Integrator.PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ) ∧
            AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison.scaleThreshold I.plan ≤ I.n) ∧
          ‖I.plan.g.frame.toContinuousLinearMap‖/(I.n : ℝ) ≤ (I.plan.g.s : ℝ)/1000 ∧
          ∃ q : ℤ, (I.plan.g.s : ℚ)*((I.plan.phaseSize : ℕ) : ℚ)=128*q) →
        AhlbergHoffman.Strict.R415.Integrator.PhaseArithmetic.phaseDivisor I.plan ∣ (↑I.n : ℕ) →
        N I.f I.plan I.C ≤ (↑I.n : ℕ) →
        (100 : ℝ) * ((1 : ℝ) + ‖(↑I.plan.g.frame : AhlbergHoffman.Plane →L[ℝ] Fin (2 : ℕ) → ℝ)‖) ≤
          (↑(↑I.n : ℕ) : ℝ) →
        ∀ (o : Fin (2 : ℕ))
          (π : AhlbergHoffman.Strict.R415.WorldKey × ℤ × ℤ → Fin (↑I.plan.phaseSize : ℕ))
          (ℓ : AhlbergHoffman.Strict.R415.Recipes.Access.RoadLabel) (k : ℤ)
          (a : Fin (↑I.plan.phaseSize : ℕ)),
          MeasureTheory.Integrable (fun (ω : I.Ω) =>
              AhlbergHoffman.Strict.R415.Recipes.Gauges.potential hPF hp hMoment hμ I
                (AhlbergHoffman.Strict.R415.Closure.RealizedAccess.label I o ℓ k)
                (AhlbergHoffman.Strict.R415.Recipes.Access.withPhases I π ω) -
              AhlbergHoffman.Strict.R415.Recipes.Gauges.potential hPF hp hMoment hμ I
                (AhlbergHoffman.Strict.R415.Closure.Improvement.phasedReference I
                  (AhlbergHoffman.Strict.R415.Closure.RealizedAccess.world o) a
                  (AhlbergHoffman.Strict.R415.Closure.Improvement.phasedRegistration I a
                      (AhlbergHoffman.Strict.R415.Closure.RealizedAccess.label I o ℓ k)
                      (AhlbergHoffman.Strict.R415.Recipes.Access.withPhases I π ω) +
                    (4 * ((AhlbergHoffman.Strict.R415.Closure.Improvement.phasedRadius I : ℕ) : ℤ),
                      4 * ((AhlbergHoffman.Strict.R415.Closure.Improvement.phasedRadius I : ℕ) : ℤ)))
                  (AhlbergHoffman.Strict.R415.Recipes.Access.withPhases I π ω))
                (AhlbergHoffman.Strict.R415.Recipes.Access.withPhases I π ω)) (I.Q F) ∧
          ∫ (ω : I.Ω), |AhlbergHoffman.Strict.R415.Recipes.Gauges.potential hPF hp hMoment hμ I
                (AhlbergHoffman.Strict.R415.Closure.RealizedAccess.label I o ℓ k)
                (AhlbergHoffman.Strict.R415.Recipes.Access.withPhases I π ω) -
              AhlbergHoffman.Strict.R415.Recipes.Gauges.potential hPF hp hMoment hμ I
                (AhlbergHoffman.Strict.R415.Closure.Improvement.phasedReference I
                  (AhlbergHoffman.Strict.R415.Closure.RealizedAccess.world o) a
                  (AhlbergHoffman.Strict.R415.Closure.Improvement.phasedRegistration I a
                      (AhlbergHoffman.Strict.R415.Closure.RealizedAccess.label I o ℓ k)
                      (AhlbergHoffman.Strict.R415.Recipes.Access.withPhases I π ω) +
                    (4 * ((AhlbergHoffman.Strict.R415.Closure.Improvement.phasedRadius I : ℕ) : ℤ),
                      4 * ((AhlbergHoffman.Strict.R415.Closure.Improvement.phasedRadius I : ℕ) : ℤ)))
                  (AhlbergHoffman.Strict.R415.Recipes.Access.withPhases I π ω))
                (AhlbergHoffman.Strict.R415.Recipes.Access.withPhases I π ω)| ∂I.Q F ≤
            C * (I.β + (↑(↑I.n : ℕ) : ℝ) ^ α)) := by
  intro P _ F _ p μ hPF hp hMoment hAtom hμ H Cnet hH hC α hα hα1
  obtain ⟨C, hC0, N, hN⟩ := Proofs.PilotAccess.reference_increment_mean' (p := p) hPF hp hMoment hμ
    (lt_min hp (by norm_num)) (miAllPairsLower_min_two hPF hp hMoment hAtom hμ) H hα hα1
  exact ⟨C, hC0, N, fun S I hHI _ _ hdiv hn _ o π ℓ k a => hN S I hHI hdiv hn o π ℓ k a⟩

/-- Discharge the listed source lemmas. -/
theorem reference_increment_mean :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P]
  {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p)
  (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (_hAtom : (F : (a : Set NNReal) → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal))
  (hμ : AhlbergHoffman.IsShapeNorm P μ)
  (H : ℕ) (Cnet : ℝ) (_hH : (66 : ℕ) ≤ H) (_hC : (100 : ℝ) ≤ Cnet) {α : ℝ}
  (_hα : AhlbergHoffman.Strict.chi (min p 2) < α) (_hα1 : α < 1),
  ∃ (C : ℝ), (0 : ℝ) < C ∧
    ∃ (N : (f : AhlbergHoffman.Strict.FlatFace μ) → AhlbergHoffman.Strict.R415.Integrator.Plan f → ℝ → ℕ),
      ∀ (S : AhlbergHoffman.Strict.R415.Integrator.Schedule μ) (I : AhlbergHoffman.Strict.R415.Integrator.Run P p S),
        I.plan.H = H → I.plan.Cnet = Cnet →
        (2 ≤ (I.plan.links : ℕ) ∧ I.plan.g.s = I.request.s ∧
          AhlbergHoffman.Strict.R415.Recipes.Primary.phaseDivisor I.plan ∣ (I.n : ℕ) ∧
          (64 ≤ I.plan.H ∧ 100 ≤ I.plan.Cnet ∧
            AhlbergHoffman.Strict.R415.Integrator.PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ) ∧
            AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison.scaleThreshold I.plan ≤ I.n) ∧
          ‖I.plan.g.frame.toContinuousLinearMap‖/(I.n : ℝ) ≤ (I.plan.g.s : ℝ)/1000 ∧
          ∃ q : ℤ, (I.plan.g.s : ℚ)*((I.plan.phaseSize : ℕ) : ℚ)=128*q) →
        AhlbergHoffman.Strict.R415.Integrator.PhaseArithmetic.phaseDivisor I.plan ∣ (↑I.n : ℕ) →
        N I.f I.plan I.C ≤ (↑I.n : ℕ) →
        (100 : ℝ) * ((1 : ℝ) + ‖(↑I.plan.g.frame : AhlbergHoffman.Plane →L[ℝ] Fin (2 : ℕ) → ℝ)‖) ≤
          (↑(↑I.n : ℕ) : ℝ) →
        ∀ (o : Fin (2 : ℕ))
          (π : AhlbergHoffman.Strict.R415.WorldKey × ℤ × ℤ → Fin (↑I.plan.phaseSize : ℕ))
          (ℓ : AhlbergHoffman.Strict.R415.Recipes.Access.RoadLabel) (k : ℤ)
          (a : Fin (↑I.plan.phaseSize : ℕ)),
          MeasureTheory.Integrable (fun (ω : I.Ω) =>
              AhlbergHoffman.Strict.R415.Recipes.Gauges.potential hPF hp hMoment hμ I
                (AhlbergHoffman.Strict.R415.Closure.RealizedAccess.label I o ℓ k)
                (AhlbergHoffman.Strict.R415.Recipes.Access.withPhases I π ω) -
              AhlbergHoffman.Strict.R415.Recipes.Gauges.potential hPF hp hMoment hμ I
                (AhlbergHoffman.Strict.R415.Closure.Improvement.phasedReference I
                  (AhlbergHoffman.Strict.R415.Closure.RealizedAccess.world o) a
                  (AhlbergHoffman.Strict.R415.Closure.Improvement.phasedRegistration I a
                      (AhlbergHoffman.Strict.R415.Closure.RealizedAccess.label I o ℓ k)
                      (AhlbergHoffman.Strict.R415.Recipes.Access.withPhases I π ω) +
                    (4 * ((AhlbergHoffman.Strict.R415.Closure.Improvement.phasedRadius I : ℕ) : ℤ),
                      4 * ((AhlbergHoffman.Strict.R415.Closure.Improvement.phasedRadius I : ℕ) : ℤ)))
                  (AhlbergHoffman.Strict.R415.Recipes.Access.withPhases I π ω))
                (AhlbergHoffman.Strict.R415.Recipes.Access.withPhases I π ω)) (I.Q F) ∧
          ∫ (ω : I.Ω), |AhlbergHoffman.Strict.R415.Recipes.Gauges.potential hPF hp hMoment hμ I
                (AhlbergHoffman.Strict.R415.Closure.RealizedAccess.label I o ℓ k)
                (AhlbergHoffman.Strict.R415.Recipes.Access.withPhases I π ω) -
              AhlbergHoffman.Strict.R415.Recipes.Gauges.potential hPF hp hMoment hμ I
                (AhlbergHoffman.Strict.R415.Closure.Improvement.phasedReference I
                  (AhlbergHoffman.Strict.R415.Closure.RealizedAccess.world o) a
                  (AhlbergHoffman.Strict.R415.Closure.Improvement.phasedRegistration I a
                      (AhlbergHoffman.Strict.R415.Closure.RealizedAccess.label I o ℓ k)
                      (AhlbergHoffman.Strict.R415.Recipes.Access.withPhases I π ω) +
                    (4 * ((AhlbergHoffman.Strict.R415.Closure.Improvement.phasedRadius I : ℕ) : ℤ),
                      4 * ((AhlbergHoffman.Strict.R415.Closure.Improvement.phasedRadius I : ℕ) : ℤ)))
                  (AhlbergHoffman.Strict.R415.Recipes.Access.withPhases I π ω))
                (AhlbergHoffman.Strict.R415.Recipes.Access.withPhases I π ω)| ∂I.Q F ≤
            C * (I.β + (↑(↑I.n : ℕ) : ℝ) ^ α)) :=
  reference_increment_mean_obligation @AhlbergHoffman.Strict.R415.Closure.raw_cost_envelope_mean

/-- **The centering.** For every label `(ℓ, k)` of the
template world `o` and every phase template, the template mean of its potential is within
`C (β + n^α)` of `gaugeCentering I o`, the mean over random phases of the phased gauge of the
mesh-`0` reference at `(0, 0)`. Route: comparison roads have phase `0`, so the means of their
anchors do not depend on the template, and by the centered cocycle identity under the completed
lattice shifts they do not depend on the site; wall labels are phased references of comparison
labels, so `reference_increment_mean` compares every template mean, and each reference mean
averaged in `gaugeCentering` (through the mean identity of `template_gauge_identities`), with that
common value. -/
theorem template_centering_mean_obligation
    (_hO012c1 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.template_gauge_identities)
    (_hO012c2 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.reference_increment_mean)
    (hO076 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.measurePreserving_completedLatticeShift)
    (hO077 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.environment_completedLatticeShift) :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P]
  {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p)
  (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (_hAtom : (F : (a : Set NNReal) → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal))
  (hμ : AhlbergHoffman.IsShapeNorm P μ)
  (H : ℕ) (Cnet : ℝ) (_hH : (66 : ℕ) ≤ H) (_hC : (100 : ℝ) ≤ Cnet) {α : ℝ}
  (_hα : AhlbergHoffman.Strict.chi (min p 2) < α) (_hα1 : α < 1),
  ∃ (C : ℝ), (0 : ℝ) < C ∧
    ∃ (N : (f : AhlbergHoffman.Strict.FlatFace μ) → AhlbergHoffman.Strict.R415.Integrator.Plan f → ℝ → ℕ),
      ∀ (S : AhlbergHoffman.Strict.R415.Integrator.Schedule μ) (I : AhlbergHoffman.Strict.R415.Integrator.Run P p S),
        I.plan.H = H → I.plan.Cnet = Cnet →
        (2 ≤ (I.plan.links : ℕ) ∧ I.plan.g.s = I.request.s ∧
          AhlbergHoffman.Strict.R415.Recipes.Primary.phaseDivisor I.plan ∣ (I.n : ℕ) ∧
          (64 ≤ I.plan.H ∧ 100 ≤ I.plan.Cnet ∧
            AhlbergHoffman.Strict.R415.Integrator.PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ) ∧
            AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison.scaleThreshold I.plan ≤ I.n) ∧
          ‖I.plan.g.frame.toContinuousLinearMap‖/(I.n : ℝ) ≤ (I.plan.g.s : ℝ)/1000 ∧
          ∃ q : ℤ, (I.plan.g.s : ℚ)*((I.plan.phaseSize : ℕ) : ℚ)=128*q) →
        AhlbergHoffman.Strict.R415.Integrator.PhaseArithmetic.phaseDivisor I.plan ∣ (↑I.n : ℕ) →
        N I.f I.plan I.C ≤ (↑I.n : ℕ) →
        (100 : ℝ) * ((1 : ℝ) + ‖(↑I.plan.g.frame : AhlbergHoffman.Plane →L[ℝ] Fin (2 : ℕ) → ℝ)‖) ≤
          (↑(↑I.n : ℕ) : ℝ) →
        ∀ (o : Fin (2 : ℕ))
          (π : AhlbergHoffman.Strict.R415.WorldKey × ℤ × ℤ → Fin (↑I.plan.phaseSize : ℕ))
          (ℓ : AhlbergHoffman.Strict.R415.Recipes.Access.RoadLabel) (k : ℤ),
          |(∫ (ω : I.Ω), AhlbergHoffman.Strict.R415.Recipes.Gauges.potential hPF hp hMoment hμ I
              (AhlbergHoffman.Strict.R415.Closure.RealizedAccess.label I o ℓ k)
              (AhlbergHoffman.Strict.R415.Recipes.Access.withPhases I π ω) ∂I.Q F) -
            AhlbergHoffman.Strict.R415.Closure.RealizedAccess.gaugeCentering hPF hp hMoment hμ I o| ≤
          C * (I.β + (↑(↑I.n : ℕ) : ℝ) ^ α)) := by
  intro P _ F _ p μ hPF hp hMoment hAtom hμ H Cnet hH hC α hα hα1
  obtain ⟨C, hC0, N, hN⟩ := Proofs.PilotAccess.template_centering_mean' (p := p) hPF hp hMoment hμ
    (lt_min hp (by norm_num)) (miAllPairsLower_min_two hPF hp hMoment hAtom hμ) H hα hα1
  exact ⟨C, hC0, N, fun S I hHI _ _ hdiv hn _ o π ℓ k => hN S I hHI hdiv hn
    (fun w z => hO076 hPF I w z) (fun w z ω => hO077 hPF I w z ω) o π ℓ k⟩

/-- Discharge the listed source lemmas. -/
theorem template_centering_mean :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P]
  {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p)
  (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (_hAtom : (F : (a : Set NNReal) → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal))
  (hμ : AhlbergHoffman.IsShapeNorm P μ)
  (H : ℕ) (Cnet : ℝ) (_hH : (66 : ℕ) ≤ H) (_hC : (100 : ℝ) ≤ Cnet) {α : ℝ}
  (_hα : AhlbergHoffman.Strict.chi (min p 2) < α) (_hα1 : α < 1),
  ∃ (C : ℝ), (0 : ℝ) < C ∧
    ∃ (N : (f : AhlbergHoffman.Strict.FlatFace μ) → AhlbergHoffman.Strict.R415.Integrator.Plan f → ℝ → ℕ),
      ∀ (S : AhlbergHoffman.Strict.R415.Integrator.Schedule μ) (I : AhlbergHoffman.Strict.R415.Integrator.Run P p S),
        I.plan.H = H → I.plan.Cnet = Cnet →
        (2 ≤ (I.plan.links : ℕ) ∧ I.plan.g.s = I.request.s ∧
          AhlbergHoffman.Strict.R415.Recipes.Primary.phaseDivisor I.plan ∣ (I.n : ℕ) ∧
          (64 ≤ I.plan.H ∧ 100 ≤ I.plan.Cnet ∧
            AhlbergHoffman.Strict.R415.Integrator.PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ) ∧
            AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison.scaleThreshold I.plan ≤ I.n) ∧
          ‖I.plan.g.frame.toContinuousLinearMap‖/(I.n : ℝ) ≤ (I.plan.g.s : ℝ)/1000 ∧
          ∃ q : ℤ, (I.plan.g.s : ℚ)*((I.plan.phaseSize : ℕ) : ℚ)=128*q) →
        AhlbergHoffman.Strict.R415.Integrator.PhaseArithmetic.phaseDivisor I.plan ∣ (↑I.n : ℕ) →
        N I.f I.plan I.C ≤ (↑I.n : ℕ) →
        (100 : ℝ) * ((1 : ℝ) + ‖(↑I.plan.g.frame : AhlbergHoffman.Plane →L[ℝ] Fin (2 : ℕ) → ℝ)‖) ≤
          (↑(↑I.n : ℕ) : ℝ) →
        ∀ (o : Fin (2 : ℕ))
          (π : AhlbergHoffman.Strict.R415.WorldKey × ℤ × ℤ → Fin (↑I.plan.phaseSize : ℕ))
          (ℓ : AhlbergHoffman.Strict.R415.Recipes.Access.RoadLabel) (k : ℤ),
          |(∫ (ω : I.Ω), AhlbergHoffman.Strict.R415.Recipes.Gauges.potential hPF hp hMoment hμ I
              (AhlbergHoffman.Strict.R415.Closure.RealizedAccess.label I o ℓ k)
              (AhlbergHoffman.Strict.R415.Recipes.Access.withPhases I π ω) ∂I.Q F) -
            AhlbergHoffman.Strict.R415.Closure.RealizedAccess.gaugeCentering hPF hp hMoment hμ I o| ≤
          C * (I.β + (↑(↑I.n : ℕ) : ℝ) ^ α)) :=
  template_centering_mean_obligation @AhlbergHoffman.Strict.R415.Closure.template_gauge_identities
    @AhlbergHoffman.Strict.R415.Closure.reference_increment_mean
    @AhlbergHoffman.Strict.R415.Closure.measurePreserving_completedLatticeShift
    @AhlbergHoffman.Strict.R415.Closure.environment_completedLatticeShift

/-- **Marked gauge envelope mean** (`marked_gauge_envelope_mean`). The centered marked gauges at
the marks of the window. **Proved assembly.** For one mark, `|g − m| ≤ |g − E_π V| + |E_π V − m|`,
bounded by `template_gauge_identities` with `reference_increment_mean` and by
`template_centering_mean`; at a template the window of marks is one fixed finite set, so the
sum over the near labels of the window suprema has mean at most
`#labels · (2W + 1) · (2 C₂ + C₃)(β + n^α)` (`Proofs.Design2.MarkedGaugeAssembly`). -/
theorem marked_gauge_envelope_mean_obligation
    (hO012c1 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.template_gauge_identities)
    (hO012c2 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.reference_increment_mean)
    (hO012c3 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.template_centering_mean) :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P]
  {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p)
  (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (_hAtom : (F : (a : Set NNReal) → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal))
  (hμ : AhlbergHoffman.IsShapeNorm P μ) (D : AhlbergHoffman.Strict.R415.Recipes.Access.AccessDesign)
  (H : ℕ) (Cnet : ℝ) (_hH : (66 : ℕ) ≤ H) (_hC : (100 : ℝ) ≤ Cnet) {α : ℝ}
  (_hα : AhlbergHoffman.Strict.chi (min p 2) < α) (_hα1 : α < 1),
  ∃ (C : ℝ), (0 : ℝ) < C ∧
    ∃ (N : (f : AhlbergHoffman.Strict.FlatFace μ) → AhlbergHoffman.Strict.R415.Integrator.Plan f → ℝ → ℕ),
      ∀ (S : AhlbergHoffman.Strict.R415.Integrator.Schedule μ) (I : AhlbergHoffman.Strict.R415.Integrator.Run P p S),
        I.plan.H = H → I.plan.Cnet = Cnet →
        (2 ≤ (I.plan.links : ℕ) ∧ I.plan.g.s = I.request.s ∧
          AhlbergHoffman.Strict.R415.Recipes.Primary.phaseDivisor I.plan ∣ (I.n : ℕ) ∧
          (64 ≤ I.plan.H ∧ 100 ≤ I.plan.Cnet ∧
            AhlbergHoffman.Strict.R415.Integrator.PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ) ∧
            AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison.scaleThreshold I.plan ≤ I.n) ∧
          ‖I.plan.g.frame.toContinuousLinearMap‖/(I.n : ℝ) ≤ (I.plan.g.s : ℝ)/1000 ∧
          ∃ q : ℤ, (I.plan.g.s : ℚ)*((I.plan.phaseSize : ℕ) : ℚ)=128*q) →
        AhlbergHoffman.Strict.R415.Integrator.PhaseArithmetic.phaseDivisor I.plan ∣ (↑I.n : ℕ) →
        N I.f I.plan I.C ≤ (↑I.n : ℕ) →
        (100 : ℝ) * ((1 : ℝ) + ‖(↑I.plan.g.frame : AhlbergHoffman.Plane →L[ℝ] Fin (2 : ℕ) → ℝ)‖) ≤
          (↑(↑I.n : ℕ) : ℝ) →
        ∀ (o : Fin (2 : ℕ)) (c : ℤ × ℤ)
          (π : AhlbergHoffman.Strict.R415.WorldKey × ℤ × ℤ → Fin (↑I.plan.phaseSize : ℕ)),
          ∫⁻ (ω : I.Ω), (∑ ℓ ∈ AhlbergHoffman.Strict.R415.Recipes.Access.nearLabels D.labelRadius c, ⨆ (k : ℤ)
            (_ : (k : ℝ) ∈ Set.Icc
              (AhlbergHoffman.Strict.R415.Closure.RealizedAccess.centerLevel I o ℓ c
                (AhlbergHoffman.Strict.R415.Recipes.Access.withPhases I π ω) - D.window)
              (AhlbergHoffman.Strict.R415.Closure.RealizedAccess.centerLevel I o ℓ c
                (AhlbergHoffman.Strict.R415.Recipes.Access.withPhases I π ω) + D.window)),
            ENNReal.ofReal |AhlbergHoffman.Strict.R415.Closure.RealizedAccess.markedGauge hPF hp hMoment hμ
                I o ℓ (AhlbergHoffman.Strict.R415.Recipes.Access.withPhases I π ω) k -
              AhlbergHoffman.Strict.R415.Closure.RealizedAccess.gaugeCentering hPF hp hMoment hμ I o|) ∂I.Q F ≤
            ENNReal.ofReal (C * (I.β + (↑(↑I.n : ℕ) : ℝ) ^ α))) := by
  intro P _ F _ p μ hPF hp hMoment hAtom hμ D H Cnet hH hC α hα hα1
  obtain ⟨C₂, hC₂, N₂, hN₂⟩ := hO012c2 hPF hp hMoment hAtom hμ H Cnet hH hC hα hα1
  obtain ⟨C₃, hC₃, N₃, hN₃⟩ := hO012c3 hPF hp hMoment hAtom hμ H Cnet hH hC hα hα1
  refine ⟨((2 * (2 * D.labelRadius + 1) : ℕ) : ℝ) * ((2 * D.window + 1 : ℕ) : ℝ) * (2 * C₂ + C₃),
    by positivity, fun f b C => max (N₂ f b C) (N₃ f b C), ?_⟩
  intro S I hHI hCI hRun hdiv hN hfine o c π
  have hN₂' : N₂ I.f I.plan I.C ≤ (I.n : ℕ) := le_trans (le_max_left _ _) hN
  have hN₃' : N₃ I.f I.plan I.C ≤ (I.n : ℕ) := le_trans (le_max_right _ _) hN
  have hX0 : 0 ≤ I.β + ((I.n : ℕ) : ℝ) ^ α :=
    add_nonneg I.β_pos.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hint : ∀ (ℓ : AhlbergHoffman.Strict.R415.Recipes.Access.RoadLabel) (k : ℤ),
      MeasureTheory.Integrable (fun ω =>
        AhlbergHoffman.Strict.R415.Closure.RealizedAccess.markedGauge hPF hp hMoment hμ I o ℓ
            (AhlbergHoffman.Strict.R415.Recipes.Access.withPhases I π ω) k -
          AhlbergHoffman.Strict.R415.Closure.RealizedAccess.gaugeCentering hPF hp hMoment hμ I o)
        (I.Q F) := fun ℓ k =>
    (hO012c1 hPF hp hMoment hμ I π
      (AhlbergHoffman.Strict.R415.Closure.RealizedAccess.label I o ℓ k)).1.sub (integrable_const _)
  have hmark : ∀ (ℓ : AhlbergHoffman.Strict.R415.Recipes.Access.RoadLabel) (k : ℤ),
      ∫ ω, |AhlbergHoffman.Strict.R415.Closure.RealizedAccess.markedGauge hPF hp hMoment hμ I o ℓ
            (AhlbergHoffman.Strict.R415.Recipes.Access.withPhases I π ω) k -
          AhlbergHoffman.Strict.R415.Closure.RealizedAccess.gaugeCentering hPF hp hMoment hμ I o|
        ∂I.Q F ≤ (2 * C₂ + C₃) * (I.β + ((I.n : ℕ) : ℝ) ^ α) := fun ℓ k =>
    Proofs.Design2.mean_bound_of_parts
      (hO012c1 hPF hp hMoment hμ I π (AhlbergHoffman.Strict.R415.Closure.RealizedAccess.label I o ℓ k)).1
      I.plan.phaseSize.pos _
      (hO012c1 hPF hp hMoment hμ I π
        (AhlbergHoffman.Strict.R415.Closure.RealizedAccess.label I o ℓ k)).2.2
      (fun a => (hN₂ S I hHI hCI hRun hdiv hN₂' hfine o π ℓ k a).2)
      (hN₃ S I hHI hCI hRun hdiv hN₃' hfine o π ℓ k)
  refine le_trans (Proofs.Design2.window_sum_lintegral_le (I.Q F)
    (AhlbergHoffman.Strict.R415.Recipes.Access.nearLabels D.labelRadius c)
    (fun ℓ ω => AhlbergHoffman.Strict.R415.Closure.RealizedAccess.centerLevel I o ℓ c
      (AhlbergHoffman.Strict.R415.Recipes.Access.withPhases I π ω))
    (fun ℓ ω ω' => Proofs.Design2.centerLevel_withPhases I o ℓ c π ω ω') D.window
    (fun ℓ k ω => AhlbergHoffman.Strict.R415.Closure.RealizedAccess.markedGauge hPF hp hMoment hμ I o ℓ
        (AhlbergHoffman.Strict.R415.Recipes.Access.withPhases I π ω) k -
      AhlbergHoffman.Strict.R415.Closure.RealizedAccess.gaugeCentering hPF hp hMoment hμ I o)
    hint hmark) ?_
  refine ENNReal.ofReal_le_ofReal ?_
  have hcard : ((AhlbergHoffman.Strict.R415.Recipes.Access.nearLabels D.labelRadius c).card : ℝ) ≤
      ((2 * (2 * D.labelRadius + 1) : ℕ) : ℝ) := by
    exact_mod_cast Proofs.PilotAccess.card_nearLabels_le D.labelRadius c
  have hrest : 0 ≤ ((2 * D.window + 1 : ℕ) : ℝ) * ((2 * C₂ + C₃) * (I.β + ((I.n : ℕ) : ℝ) ^ α)) :=
    mul_nonneg (by positivity) (mul_nonneg (by positivity) hX0)
  calc ((AhlbergHoffman.Strict.R415.Recipes.Access.nearLabels D.labelRadius c).card : ℝ) *
        ((2 * D.window + 1 : ℕ) : ℝ) * ((2 * C₂ + C₃) * (I.β + ((I.n : ℕ) : ℝ) ^ α))
      = ((AhlbergHoffman.Strict.R415.Recipes.Access.nearLabels D.labelRadius c).card : ℝ) *
        (((2 * D.window + 1 : ℕ) : ℝ) * ((2 * C₂ + C₃) * (I.β + ((I.n : ℕ) : ℝ) ^ α))) := by ring
    _ ≤ ((2 * (2 * D.labelRadius + 1) : ℕ) : ℝ) *
        (((2 * D.window + 1 : ℕ) : ℝ) * ((2 * C₂ + C₃) * (I.β + ((I.n : ℕ) : ℝ) ^ α))) :=
        mul_le_mul_of_nonneg_right hcard hrest
    _ = _ := by ring

/-- Discharge the listed source lemmas. -/
theorem marked_gauge_envelope_mean :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P]
  {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p)
  (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (_hAtom : (F : (a : Set NNReal) → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal))
  (hμ : AhlbergHoffman.IsShapeNorm P μ) (D : AhlbergHoffman.Strict.R415.Recipes.Access.AccessDesign)
  (H : ℕ) (Cnet : ℝ) (_hH : (66 : ℕ) ≤ H) (_hC : (100 : ℝ) ≤ Cnet) {α : ℝ}
  (_hα : AhlbergHoffman.Strict.chi (min p 2) < α) (_hα1 : α < 1),
  ∃ (C : ℝ), (0 : ℝ) < C ∧
    ∃ (N : (f : AhlbergHoffman.Strict.FlatFace μ) → AhlbergHoffman.Strict.R415.Integrator.Plan f → ℝ → ℕ),
      ∀ (S : AhlbergHoffman.Strict.R415.Integrator.Schedule μ) (I : AhlbergHoffman.Strict.R415.Integrator.Run P p S),
        I.plan.H = H → I.plan.Cnet = Cnet →
        (2 ≤ (I.plan.links : ℕ) ∧ I.plan.g.s = I.request.s ∧
          AhlbergHoffman.Strict.R415.Recipes.Primary.phaseDivisor I.plan ∣ (I.n : ℕ) ∧
          (64 ≤ I.plan.H ∧ 100 ≤ I.plan.Cnet ∧
            AhlbergHoffman.Strict.R415.Integrator.PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ) ∧
            AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison.scaleThreshold I.plan ≤ I.n) ∧
          ‖I.plan.g.frame.toContinuousLinearMap‖/(I.n : ℝ) ≤ (I.plan.g.s : ℝ)/1000 ∧
          ∃ q : ℤ, (I.plan.g.s : ℚ)*((I.plan.phaseSize : ℕ) : ℚ)=128*q) →
        AhlbergHoffman.Strict.R415.Integrator.PhaseArithmetic.phaseDivisor I.plan ∣ (↑I.n : ℕ) →
        N I.f I.plan I.C ≤ (↑I.n : ℕ) →
        (100 : ℝ) * ((1 : ℝ) + ‖(↑I.plan.g.frame : AhlbergHoffman.Plane →L[ℝ] Fin (2 : ℕ) → ℝ)‖) ≤
          (↑(↑I.n : ℕ) : ℝ) →
        ∀ (o : Fin (2 : ℕ)) (c : ℤ × ℤ)
          (π : AhlbergHoffman.Strict.R415.WorldKey × ℤ × ℤ → Fin (↑I.plan.phaseSize : ℕ)),
          ∫⁻ (ω : I.Ω), (∑ ℓ ∈ AhlbergHoffman.Strict.R415.Recipes.Access.nearLabels D.labelRadius c, ⨆ (k : ℤ)
            (_ : (k : ℝ) ∈ Set.Icc
              (AhlbergHoffman.Strict.R415.Closure.RealizedAccess.centerLevel I o ℓ c
                (AhlbergHoffman.Strict.R415.Recipes.Access.withPhases I π ω) - D.window)
              (AhlbergHoffman.Strict.R415.Closure.RealizedAccess.centerLevel I o ℓ c
                (AhlbergHoffman.Strict.R415.Recipes.Access.withPhases I π ω) + D.window)),
            ENNReal.ofReal |AhlbergHoffman.Strict.R415.Closure.RealizedAccess.markedGauge hPF hp hMoment hμ
                I o ℓ (AhlbergHoffman.Strict.R415.Recipes.Access.withPhases I π ω) k -
              AhlbergHoffman.Strict.R415.Closure.RealizedAccess.gaugeCentering hPF hp hMoment hμ I o|) ∂I.Q F ≤
            ENNReal.ofReal (C * (I.β + (↑(↑I.n : ℕ) : ℝ) ^ α))) :=
  marked_gauge_envelope_mean_obligation @AhlbergHoffman.Strict.R415.Closure.template_gauge_identities
    @AhlbergHoffman.Strict.R415.Closure.reference_increment_mean
    @AhlbergHoffman.Strict.R415.Closure.template_centering_mean

/-- **Centered gauge envelope mean** (`centered_gauge_envelope_mean`). The window suprema of the
absolute centered gauges, by interpolation from `marked_gauge_envelope_mean` and
`raw_cost_envelope_mean` on the window enlarged by `2`. -/
theorem centered_gauge_envelope_mean_obligation
    (hO012a : closure_statement% @AhlbergHoffman.Strict.R415.Closure.raw_cost_envelope_mean)
    (hO012c : closure_statement% @AhlbergHoffman.Strict.R415.Closure.marked_gauge_envelope_mean) :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P]
  {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p)
  (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (_hAtom : (F : (a : Set NNReal) → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal))
  (hμ : AhlbergHoffman.IsShapeNorm P μ) (D : AhlbergHoffman.Strict.R415.Recipes.Access.AccessDesign)
  (H : ℕ) (Cnet : ℝ) (_hH : (66 : ℕ) ≤ H) (_hC : (100 : ℝ) ≤ Cnet) {α : ℝ}
  (_hα : AhlbergHoffman.Strict.chi (min p 2) < α) (_hα1 : α < 1),
  ∃ (C : ℝ), (0 : ℝ) < C ∧
    ∃ (N : (f : AhlbergHoffman.Strict.FlatFace μ) → AhlbergHoffman.Strict.R415.Integrator.Plan f → ℝ → ℕ),
      ∀ (S : AhlbergHoffman.Strict.R415.Integrator.Schedule μ) (I : AhlbergHoffman.Strict.R415.Integrator.Run P p S),
        I.plan.H = H → I.plan.Cnet = Cnet →
        (2 ≤ (I.plan.links : ℕ) ∧ I.plan.g.s = I.request.s ∧
          AhlbergHoffman.Strict.R415.Recipes.Primary.phaseDivisor I.plan ∣ (I.n : ℕ) ∧
          (64 ≤ I.plan.H ∧ 100 ≤ I.plan.Cnet ∧
            AhlbergHoffman.Strict.R415.Integrator.PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ) ∧
            AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison.scaleThreshold I.plan ≤ I.n) ∧
          ‖I.plan.g.frame.toContinuousLinearMap‖/(I.n : ℝ) ≤ (I.plan.g.s : ℝ)/1000 ∧
          ∃ q : ℤ, (I.plan.g.s : ℚ)*((I.plan.phaseSize : ℕ) : ℚ)=128*q) →
        AhlbergHoffman.Strict.R415.Integrator.PhaseArithmetic.phaseDivisor I.plan ∣ (↑I.n : ℕ) →
        N I.f I.plan I.C ≤ (↑I.n : ℕ) →
        (100 : ℝ) * ((1 : ℝ) + ‖(↑I.plan.g.frame : AhlbergHoffman.Plane →L[ℝ] Fin (2 : ℕ) → ℝ)‖) ≤
          (↑(↑I.n : ℕ) : ℝ) →
        ∀ (o : Fin (2 : ℕ)) (c : ℤ × ℤ)
          (π : AhlbergHoffman.Strict.R415.WorldKey × ℤ × ℤ → Fin (↑I.plan.phaseSize : ℕ)),
          ∫⁻ (ω : I.Ω), (∑ ℓ ∈ AhlbergHoffman.Strict.R415.Recipes.Access.nearLabels D.labelRadius c, ⨆ (u : ℝ)
            (_ : AhlbergHoffman.Strict.R415.Closure.RealizedAccess.InWindow I o D.window ℓ c
              (AhlbergHoffman.Strict.R415.Recipes.Access.withPhases I π ω) u),
            ENNReal.ofReal |AhlbergHoffman.Strict.R415.Closure.RealizedAccess.gauge hPF hp hMoment hμ I o ℓ
                (AhlbergHoffman.Strict.R415.Recipes.Access.withPhases I π ω) u -
              AhlbergHoffman.Strict.R415.Closure.RealizedAccess.gaugeCentering hPF hp hMoment hμ I o|) ∂I.Q F ≤
            ENNReal.ofReal (C * (I.β + (↑(↑I.n : ℕ) : ℝ) ^ α))) := by
  intro P _ F _ p μ hPF hp hMoment hAtom hμ D H Cnet hH hC α hα hα1
  obtain ⟨Ca, hCa, Na, hNa⟩ := hO012a hPF hp hMoment hAtom hμ { D with window := D.window + 2 } H
    Cnet hH hC hα hα1
  obtain ⟨Cc, hCc, Nc, hNc⟩ := hO012c hPF hp hMoment hAtom hμ { D with window := D.window + 2 } H
    Cnet hH hC hα hα1
  refine ⟨3 * Cc + 2 * Ca, by positivity, fun f b C' => max (Na f b C') (Nc f b C'), ?_⟩
  intro S I hHI hCI hRun hdiv hN hfine o c π
  have hX : 0 ≤ I.β + ((I.n : ℕ) : ℝ) ^ α :=
    add_nonneg I.β_pos.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  exact Proofs.PilotAccess.centered_gauge_envelope_of hPF hp hMoment hμ D I o c π hCa.le hCc.le hX
    (hNa S I hHI hCI hRun hdiv ((le_max_left _ _).trans hN) hfine o c π)
    (hNc S I hHI hCI hRun hdiv ((le_max_right _ _).trans hN) hfine o c π)

/-- Discharge the listed source lemmas. -/
theorem centered_gauge_envelope_mean :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P]
  {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p)
  (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (_hAtom : (F : (a : Set NNReal) → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal))
  (hμ : AhlbergHoffman.IsShapeNorm P μ) (D : AhlbergHoffman.Strict.R415.Recipes.Access.AccessDesign)
  (H : ℕ) (Cnet : ℝ) (_hH : (66 : ℕ) ≤ H) (_hC : (100 : ℝ) ≤ Cnet) {α : ℝ}
  (_hα : AhlbergHoffman.Strict.chi (min p 2) < α) (_hα1 : α < 1),
  ∃ (C : ℝ), (0 : ℝ) < C ∧
    ∃ (N : (f : AhlbergHoffman.Strict.FlatFace μ) → AhlbergHoffman.Strict.R415.Integrator.Plan f → ℝ → ℕ),
      ∀ (S : AhlbergHoffman.Strict.R415.Integrator.Schedule μ) (I : AhlbergHoffman.Strict.R415.Integrator.Run P p S),
        I.plan.H = H → I.plan.Cnet = Cnet →
        (2 ≤ (I.plan.links : ℕ) ∧ I.plan.g.s = I.request.s ∧
          AhlbergHoffman.Strict.R415.Recipes.Primary.phaseDivisor I.plan ∣ (I.n : ℕ) ∧
          (64 ≤ I.plan.H ∧ 100 ≤ I.plan.Cnet ∧
            AhlbergHoffman.Strict.R415.Integrator.PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ) ∧
            AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison.scaleThreshold I.plan ≤ I.n) ∧
          ‖I.plan.g.frame.toContinuousLinearMap‖/(I.n : ℝ) ≤ (I.plan.g.s : ℝ)/1000 ∧
          ∃ q : ℤ, (I.plan.g.s : ℚ)*((I.plan.phaseSize : ℕ) : ℚ)=128*q) →
        AhlbergHoffman.Strict.R415.Integrator.PhaseArithmetic.phaseDivisor I.plan ∣ (↑I.n : ℕ) →
        N I.f I.plan I.C ≤ (↑I.n : ℕ) →
        (100 : ℝ) * ((1 : ℝ) + ‖(↑I.plan.g.frame : AhlbergHoffman.Plane →L[ℝ] Fin (2 : ℕ) → ℝ)‖) ≤
          (↑(↑I.n : ℕ) : ℝ) →
        ∀ (o : Fin (2 : ℕ)) (c : ℤ × ℤ)
          (π : AhlbergHoffman.Strict.R415.WorldKey × ℤ × ℤ → Fin (↑I.plan.phaseSize : ℕ)),
          ∫⁻ (ω : I.Ω), (∑ ℓ ∈ AhlbergHoffman.Strict.R415.Recipes.Access.nearLabels D.labelRadius c, ⨆ (u : ℝ)
            (_ : AhlbergHoffman.Strict.R415.Closure.RealizedAccess.InWindow I o D.window ℓ c
              (AhlbergHoffman.Strict.R415.Recipes.Access.withPhases I π ω) u),
            ENNReal.ofReal |AhlbergHoffman.Strict.R415.Closure.RealizedAccess.gauge hPF hp hMoment hμ I o ℓ
                (AhlbergHoffman.Strict.R415.Recipes.Access.withPhases I π ω) u -
              AhlbergHoffman.Strict.R415.Closure.RealizedAccess.gaugeCentering hPF hp hMoment hμ I o|) ∂I.Q F ≤
            ENNReal.ofReal (C * (I.β + (↑(↑I.n : ℕ) : ℝ) ^ α))) :=
  centered_gauge_envelope_mean_obligation @AhlbergHoffman.Strict.R415.Closure.raw_cost_envelope_mean
    @AhlbergHoffman.Strict.R415.Closure.marked_gauge_envelope_mean

/-- `β ≤ n^γ` once `n^{γ − initializationExponent p} ≥ 2 C` (from the run's upper bound
`β ≤ 2 C n^{initializationExponent p}`). -/
theorem beta_le_rpow_of_threshold {P : MeasureTheory.Measure AhlbergHoffman.Config}
    [MeasureTheory.IsProbabilityMeasure P] {p : ℝ} {μ : AhlbergHoffman.PlaneNorm}
    {S : AhlbergHoffman.Strict.R415.Integrator.Schedule μ}
    (I : AhlbergHoffman.Strict.R415.Integrator.Run P p S) {γ : ℝ}
    (hγ : AhlbergHoffman.Strict.R415.P10.initializationExponent p < γ)
    (hn : ⌈(2 * I.C) ^ (1 / (γ - AhlbergHoffman.Strict.R415.P10.initializationExponent p))⌉₊ ≤ (I.n : ℕ)) :
    I.β ≤ ((I.n : ℕ) : ℝ) ^ γ := by
  set δ := γ - AhlbergHoffman.Strict.R415.P10.initializationExponent p with hδdef
  have hδ : 0 < δ := by rw [hδdef]; linarith
  have hC : 0 ≤ 2 * I.C := by linarith [I.hC]
  have hn0 : (0 : ℝ) < ((I.n : ℕ) : ℝ) := by exact_mod_cast I.n.pos
  have hx : (2 * I.C) ^ (1 / δ) ≤ ((I.n : ℕ) : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hn)
  have hpow : 2 * I.C ≤ ((I.n : ℕ) : ℝ) ^ δ := by
    have h := Real.rpow_le_rpow (Real.rpow_nonneg hC _) hx hδ.le
    rwa [← Real.rpow_mul hC, one_div_mul_cancel hδ.ne', Real.rpow_one] at h
  have hsplit : ((I.n : ℕ) : ℝ) ^ γ =
      ((I.n : ℕ) : ℝ) ^ AhlbergHoffman.Strict.R415.P10.initializationExponent p *
        ((I.n : ℕ) : ℝ) ^ δ := by
    rw [← Real.rpow_add hn0, hδdef, add_sub_cancel]
  have hup : I.β ≤ 2 * I.C * ((I.n : ℕ) : ℝ) ^ AhlbergHoffman.Strict.R415.P10.initializationExponent p :=
    I.upper
  rw [hsplit]
  calc I.β ≤ 2 * I.C * ((I.n : ℕ) : ℝ) ^ AhlbergHoffman.Strict.R415.P10.initializationExponent p := hup
    _ ≤ ((I.n : ℕ) : ℝ) ^ δ * ((I.n : ℕ) : ℝ) ^ AhlbergHoffman.Strict.R415.P10.initializationExponent p :=
        mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hn0.le _)
    _ = _ := mul_comm _ _

end AhlbergHoffman.Strict.R415.Closure
