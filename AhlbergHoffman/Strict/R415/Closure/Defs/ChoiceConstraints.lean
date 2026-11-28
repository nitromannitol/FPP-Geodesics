/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Defs.PhasedAnalysis

public import AhlbergHoffman.Strict.R415.Closure.Access.Cuts
public import AhlbergHoffman.Strict.R415.Closure.Access.Corridors
public import AhlbergHoffman.Strict.R415.Closure.Output.Accounting
public import AhlbergHoffman.Strict.R415.Closure.Output.Roads
public import AhlbergHoffman.Strict.R415.Closure.Improvement.Wiring
public import AhlbergHoffman.Strict.R415.Closure.Defs.CorridorBudgets

@[expose] public noncomputable section
open MeasureTheory Set
open scoped NNReal ENNReal Classical
namespace AhlbergHoffman.Strict.R415.Closure
open Integrator Recipes Recipes.Access Extraction

/-- The deterministic choices, with one diagram and fine cone per
orientation. All fields are data, without analytic hypotheses. -/
structure OrderedData (μ : PlaneNorm) where
  schedule : Schedule μ
  candidates : (f : FlatFace μ) → Request (schedule.constants f) → ℕ
  shape : (f : FlatFace μ) → Request (schedule.constants f) → Fin 2 → ThinShape
  fine : (f : FlatFace μ) → Request (schedule.constants f) → Fin 2 → Extraction.ExtractionChoices
  access : (f : FlatFace μ) → Request (schedule.constants f) → Fin 2 → Option AccessConstants
  radius : FlatFace μ → ℕ

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- The primary moment constant, chosen before every request. -/
def baselineBudget : Improvement.StructuralConstant μ :=
  Classical.choose (Improvement.linkMoments_aligned hPF hp hMoment hμ (F := F))

/-- The four structural constants for the primary and transition estimates. -/
def primaryBudgets : Improvement.StructuralConstant μ × Improvement.StructuralConstant μ ×
    Improvement.StructuralConstant μ × Improvement.StructuralConstant μ :=
  let h := Improvement.primaryEstimates_aligned hPF hp hMoment hμ (F := F)
  let a := Classical.choose h
  let b := Classical.choose (Classical.choose_spec h)
  let c := Classical.choose (Classical.choose_spec (Classical.choose_spec h))
  let d := Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h)))
  (a,b,c,d)

/-- Structural support and spare constant. -/
def replacementBudgets : Improvement.StructuralRadius × Improvement.StructuralConstant μ :=
  let h := Improvement.replacementInputs_aligned hPF hp hMoment hμ (F := F)
  (Classical.choose h, Classical.choose (Classical.choose_spec h))

/-- Structural tracking and output support constants. -/
def outputBudgets : Improvement.StructuralConstant μ × (ℕ → ℕ → ℝ) :=
  let h := Output.worldRoadInputs_aligned hPF hp hMoment hμ (F := F)
  (Classical.choose h, Classical.choose (Classical.choose_spec h))

/-- The deterministic rate, cone, fine-mesh and two-diagram
requirements, written as a conjunction of formulas (no analytic input).
The multiplicity clause uses h-progress. -/
def sourceGeometry {f : FlatFace μ} (b : Plan f) (o : Fin 2)
    (θ : ThinShape) (ch : Extraction.ExtractionChoices) : Prop :=
  let α := Geometry.extractionChi (min p 2)
  let Klen := Extraction.lengthConstant P F μ (min p 2)
  (2 ≤ b.lengthPower) ∧
  (0 ≤ α) ∧
  (α < 1) ∧
  (((b.lengthPower : ℝ) + 1) * α < b.lengthPower) ∧
  (0 ≤ Klen) ∧
  (0 < ch.K) ∧
  (0 < ch.c₁) ∧
  (0 < ch.θh) ∧
  (0 ≤ ch.lam) ∧
  (6 * ch.lam < min (ch.c₁ / 2) 1 * ch.θh) ∧
  (0 ≤ ch.B) ∧
  (∀ S : ℝ, 0 ≤ S → |μ.1 (toPlane (Geometry.nearestVertex (S • (orientEnd f o)))) -
f.h (toPlane (Geometry.nearestVertex (S • (orientEnd f o))))| ≤ ch.B) ∧
  (0 < ch.ϱ) ∧
  (0 < ch.σ) ∧
  (ch.σ / 2 < ch.bb) ∧
  (0 < ch.cμ) ∧
  (0 ≤ ch.εy) ∧
  (0 ≤ ch.εf) ∧
  (0 < ch.dmod) ∧
  (0 < ch.δ) ∧
  (0 < ch.η) ∧
  (0 ≤ ch.ε) ∧
  (0 ≤ ch.ρs) ∧
  (0 < b.e) ∧
  (0 ≤ (b.g.s : ℝ)) ∧
  (0 ≤ θ.H) ∧
  (0 ≤ θ.c) ∧
  (0 < (orientedFrame b.g o) (orientEnd f o) 0) ∧
  (variationRate (orientedFrame b.g o) ch.σ ch.bb ch.εy b.g.s ch.cμ ch.εf < ch.V') ∧
  (variationRate (orientedFrame b.g o) ch.σ ch.bb ch.εy b.g.s ch.cμ ch.εf +
3 * badFineRate (orientedFrame b.g o) ch.εf ch.cμ ch.ϱ < ch.A') ∧
  (rowSizeRate (orientedFrame b.g o) b.g.s ch.σ Klen (planeL1 (orientEnd f o)) < ch.R') ∧
  ((1 + ((⌈2 * ch.K⌉₊ + 1 : ℕ) : ℝ)) * ch.A' < b.a₀) ∧
  (((1 + b.q) * (⌈2 * ch.K⌉₊ + 1 : ℕ) : ℝ) * ch.A' < ch.η * (orientedFrame b.g o) (orientEnd f o) 0) ∧
  (ch.V' < ch.δ * (orientedFrame b.g o) (orientEnd f o) 0) ∧
  (b.c + ((1 + b.q) * (⌈2 * ch.K⌉₊ + 1 : ℕ) : ℝ) * ch.A' < (orientedFrame b.g o) (orientEnd f o) 0) ∧
  (eCoord θ.E 0 (orientedFrame b.g o (orientEnd f o)) < θ.c) ∧
  (eCoord θ.E 1 (orientedFrame b.g o (orientEnd f o)) < θ.δ) ∧
  (matAbsSum θ.E * (eCoord θ.E 0 (orientedFrame b.g o (orientEnd f o)) +
eCoord θ.E 1 (orientedFrame b.g o (orientEnd f o)) + 4 * θ.H *
(Geometry.frameStepBound (orientedFrame b.g o) * (Klen * (planeL1 (orientEnd f o) + 1)) / ch.K)) < θ.c) ∧
  ((orientedFrame b.g o) (orientEnd f o) 0 < b.C) ∧
  (ch.ε * (orientedFrame b.g o) (orientEnd f o) 0 < b.e) ∧
  (ch.ε * (orientedFrame b.g o) (orientEnd f o) 0 < b.C * b.ν) ∧
  (ch.H < ch.K / 10) ∧
  (∀ x, ch.K / 2 / ‖((orientedFrame b.g o) : Plane →L[ℝ] (Fin 2 → ℝ))‖ ≤ ‖x‖ →
‖x‖ ≤ ‖((orientedFrame b.g o).symm : (Fin 2 → ℝ) →L[ℝ] Plane)‖ * (2 * ch.K) → x ∉ ch.Ub →
ch.c₁ ≤ μ.1 x - f.h x) ∧
  (1 ≤ ch.C₀) ∧
  (4 * ‖((orientedFrame b.g o).symm : (Fin 2 → ℝ) →L[ℝ] Plane)‖ * ch.K ≤ ch.C₀) ∧
  (2 * ‖((orientedFrame b.g o).symm : (Fin 2 → ℝ) →L[ℝ] Plane)‖ *
(ch.ϱ + 2 * Geometry.frameStepBound (orientedFrame b.g o)) ≤ ch.C₀) ∧
  (⌈2 * ch.K⌉₊ + 1 ≤ b.q) ∧
  (ch.θh < 1) ∧
  (12 * ch.ϱ < ch.K / 2) ∧
  (2 ≤ ch.K) ∧
  (0 ≤ ch.κ) ∧
  (ch.κ ≤ 1 / 2) ∧
  (∀ x ∈ ch.Uf, 0 ≤ ((orientedFrame b.g o) x) 0 ∧ |((orientedFrame b.g o) x) 1| ≤ ch.κ * ((orientedFrame b.g o) x) 0) ∧
  (∀ x ∈ ch.Uf, |transverse (b.g.s : ℝ) ((orientedFrame b.g o) x)| ≤ ch.εy * μ.1 x) ∧
  (∀ {ι : Type} (s T : Finset ι) (z : ι → Plane) (t : ι → ℝ) (n N e excess : ℝ),
0 < n → 0 < N → T ⊆ s →
(∀ i ∈ T, (μ.1 (z i))⁻¹ • z i ∉ ch.Uf) →
‖(∑ i ∈ s, z i) - N • (orientEnd f o)‖ ≤ ch.dmod * N →
(1 - ch.dmod) * N ≤ μ.1 (∑ i ∈ s, z i) →
(∀ i ∈ s, n * μ.1 (z i) - e ≤ t i) → (∑ i ∈ s, t i) ≤ n * N + excess →
(excess + e * s.card) / n ≤ ch.dmod * N →
(∑ i ∈ T, μ.1 (z i)) ≤ ch.εf * N) ∧
  (∀ x, ch.cμ * ‖x‖ ≤ μ.1 x) ∧
  (θ.E * θ.E⁻¹ = 1) ∧
  (0 < ch.κ') ∧
  (∀ x ∈ ch.Ub, ∀ a, ch.κ' * ‖orientedFrame b.g o x‖ ≤ eCoord θ.E a ((orientedFrame b.g o) x)) ∧
  ((4 * matAbsSum θ.E⁻¹ + ch.κ') * ch.θh ≤ ch.κ' / 2) ∧
  (2 * matAbsSum θ.E⁻¹ * ch.ρs ≤ θ.H) ∧
  (matAbsSum θ.E⁻¹ * (3 * ch.K + ch.ρs) ≤ θ.H) ∧
  (0 ≤ b.T) ∧
  (∀ x ∈ ch.Ub, ‖orientedFrame b.g o x‖ / 4 ≤ f.h x) ∧
  (1 ≤ ch.ρs) ∧
  ((8*(|f.h (Recipes.Output.outputDirection b.g o)|+
    |f.h (Recipes.Output.outputDirection b.g (Gauges.transverse o))|)+1)*ch.θh ≤ 1/8) ∧
  (4+64*(|f.h (Recipes.Output.outputDirection b.g o)|+
    |f.h (Recipes.Output.outputDirection b.g (Gauges.transverse o))|)*(ch.ρs+1)/ch.K ≤ θ.m₀)

/-- Column count at a numeric scale, in the (A,B) frame. -/
def sourceColumns {f : FlatFace μ} (b : Plan f) (o : Fin 2) (n : ℕ) : ℕ :=
  (⌊orientedFrame b.g o ((1/(n : ℝ)) • toPlane (target b o n)) 0+1/2⌋).toNat

/-- The fixed objective mean budget, chosen from a proved bound.
It is a number, not a hypothesis in the joint numeric choice. -/
def objectiveBudget (hAtom : F {weightEssInf F} < (1/2 : ℝ≥0∞)) (D : AccessDesign) : ℝ :=
  if h : max (P10.initializationExponent p) (chi p) < D.gaugeExponent ∧ D.gaugeExponent < 1 then
    Classical.choose (cut_objective_mean hPF hp hMoment hAtom hμ D 66 100
      (by norm_num) (by norm_num) h.1 h.2) else 1

/-- The large-scale numeric inequalities in the (A,B) frame, with no
metric event, probability or record assertion. -/
def sourceScale {S : Schedule μ} (I : Run P p S) (o : Fin 2) (θ : ThinShape)
    (ch : ExtractionChoices) : Prop :=
  let b := I.plan
  let f := I.f
  let α := Geometry.extractionChi (min p 2)
  let Klen := lengthConstant P F μ (min p 2)
  let n := (I.n : ℕ)
  let β := I.β
  (|μ.1 (toPlane (target b o n)) - f.h (toPlane (target b o n))| ≤ ch.B) ∧
  (Klen * latticeL1 (target b o n) ≤ (n : ℝ) ^ ((b.lengthPower : ℝ) + 2)) ∧
  ((n : ℝ) ^ α + 2 * muMax μ ≤ ch.c₁ * (n : ℝ) / 2) ∧
  (3 * ((n : ℝ) ^ α + 2 * muMax μ) ≤ (n : ℝ)) ∧
  (3 * (((n : ℝ) ^ α + 2 * muMax μ) / (n : ℝ) + 2 * ch.lam) ≤ min (ch.c₁ / 2) 1 * ch.θh) ∧
  ((latticeL1 (target b o n) ^ α + ch.B + 2 * ((n : ℝ) ^ α + 2 * muMax μ) + 2 * ch.lam * (n :
ℝ)) / β ≤ b.e * scaleN b.lengthPower n) ∧
  (‖(1 / (n : ℝ)) • toPlane (target b o n) - (scaleN b.lengthPower n) • (orientEnd f o)‖ ≤ ch.dmod *
scaleN b.lengthPower n) ∧
  ((1 - ch.dmod) * scaleN b.lengthPower n ≤ μ.1 ((1 / (n : ℝ)) • toPlane (target b o n))) ∧
  (μ.1 (toPlane (target b o n)) + latticeL1 (target b o n) ^ α ≤ (n : ℝ) * scaleN b.lengthPower
n + (‖f.h‖ + ch.B + latticeL1 (target b o n) ^ α)) ∧
  (((‖f.h‖ + ch.B + latticeL1 (target b o n) ^ α) + fineSlack μ (orientedFrame b.g o) (n : ℝ) α *
fineCountBound (orientedFrame b.g o) (n : ℝ) Klen (latticeL1 (target b o n)) ch.ϱ) / (n : ℝ) ≤ ch.dmod *
scaleN b.lengthPower n) ∧
  (rowVariationBound (orientedFrame b.g o) ch.σ ch.bb ch.εy (fineLengthBound (scaleN b.lengthPower n) (‖f.h‖
+ ch.B + latticeL1 (target b o n) ^ α) (fineSlack μ (orientedFrame b.g o) (n : ℝ) α) (fineCountBound
(orientedFrame b.g o) (n : ℝ) Klen (latticeL1 (target b o n)) ch.ϱ) (n : ℝ)) (b.g.s : ℝ) ch.cμ ch.εf (scaleN
b.lengthPower n) + 3 * badFineBound (orientedFrame b.g o) ch.εf (scaleN b.lengthPower n) ch.cμ ch.ϱ ≤
ch.A' * scaleN b.lengthPower n) ∧
  (rowVariationBound (orientedFrame b.g o) ch.σ ch.bb ch.εy (fineLengthBound (scaleN b.lengthPower n) (‖f.h‖
+ ch.B + latticeL1 (target b o n) ^ α) (fineSlack μ (orientedFrame b.g o) (n : ℝ) α) (fineCountBound
(orientedFrame b.g o) (n : ℝ) Klen (latticeL1 (target b o n)) ch.ϱ) (n : ℝ)) (b.g.s : ℝ) ch.cμ ch.εf (scaleN
b.lengthPower n) ≤ ch.V' * scaleN b.lengthPower n) ∧
  (rowSizeBound (orientedFrame b.g o) (b.g.s : ℝ) ch.σ ch.bb (n : ℝ) Klen (latticeL1 (target b o n)) ≤ ch.R' *
scaleN b.lengthPower n) ∧
  (0 ≤ ⌊(orientedFrame b.g o) ((1 / (n : ℝ)) • toPlane (target b o n)) 0 + 1 / 2⌋) ∧
  (3 * badBudget μ (orientedFrame b.g o) (n : ℝ) α Klen (latticeL1 (target b o n)) ch.B ch.K ch.c₁ / ch.θh +
ch.A' * scaleN b.lengthPower n + (⌈2 * ch.K⌉₊ + 1 : ℕ) * (2 + ch.A' * scaleN b.lengthPower n +
3 * badBudget μ (orientedFrame b.g o) (n : ℝ) α Klen (latticeL1 (target b o n)) ch.B ch.K ch.c₁ / ch.θh) ≤
b.a₀ * scaleN b.lengthPower n) ∧
  (((1 + b.q) * (⌈2 * ch.K⌉₊ + 1 : ℕ) : ℝ) * (2 + ch.A' * scaleN b.lengthPower n + 3 *
badBudget μ (orientedFrame b.g o) (n : ℝ) α Klen (latticeL1 (target b o n)) ch.B ch.K ch.c₁ / ch.θh) ≤ ch.η
* sourceColumns b o n) ∧
  (ch.V' * scaleN b.lengthPower n ≤ ch.δ * sourceColumns b o n) ∧
  (ch.R' * scaleN b.lengthPower n ≤ (sourceColumns b o n : ℝ) ^ (2 : ℝ)) ∧
  (b.c * scaleN b.lengthPower n ≤ (sourceColumns b o n : ℝ) - ((1 + b.q) * (⌈2 * ch.K⌉₊ + 1 : ℕ) :
ℝ) * (2 + ch.A' * scaleN b.lengthPower n + 3 * badBudget μ (orientedFrame b.g o) (n : ℝ) α Klen (latticeL1
(target b o n)) ch.B ch.K ch.c₁ / ch.θh)) ∧
  (ch.ε * sourceColumns b o n ≤ b.e * scaleN b.lengthPower n) ∧
  ((sourceColumns b o n : ℝ) ≤ b.C * scaleN b.lengthPower n) ∧
  (ch.ε * sourceColumns b o n ≤ b.C * scaleN b.lengthPower n * b.ν) ∧
  (ch.N₀ ≤ sourceColumns b o n) ∧
  (ch.K ≤ ‖(orientedFrame b.g o) ((1 / (n : ℝ)) • toPlane (target b o n))‖) ∧
  (eCoord θ.E 0 (orientedFrame b.g o ((1 / (n : ℝ)) • toPlane (target b o n))) + matAbsSum
θ.E⁻¹ * (2 * ch.K + ch.ρs) ≤ θ.c * scaleN b.lengthPower n + θ.H) ∧
  (eCoord θ.E 1 (orientedFrame b.g o ((1 / (n : ℝ)) • toPlane (target b o n))) + matAbsSum
θ.E⁻¹ * (2 * ch.K + ch.ρs) ≤ θ.δ * scaleN b.lengthPower n + θ.H) ∧
  (matAbsSum θ.E * (eCoord θ.E 0 (orientedFrame b.g o ((1 / (n : ℝ)) • toPlane
(target b o n))) + eCoord θ.E 1 (orientedFrame b.g o ((1 / (n : ℝ)) • toPlane (target b o n))) + 2
* matAbsSum θ.E⁻¹ * (2 * ch.K + ch.ρs) + 4 * θ.H *
(Geometry.frameStepBound (orientedFrame b.g o) * (Klen * latticeL1 (target b o n)) / ((n : ℝ) * ch.K))) ≤
θ.c * (n ^ b.lengthPower + 1 : ℕ))

/-- A pure predicate on the joint numeric witness. It contains no stochastic
conclusion. In particular it does not assume any probabilistic hypothesis, locality, moments,
or record existence. Every conjunct is established in `Numeric/Ordered.lean`. -/
def OrderedNumeric (d : OrderedData μ) : Prop :=
  (∀ f, 0 ≤ (d.schedule.constants f).C₁) ∧
  (∀ f r, ParameterBounds (d.schedule.constants f) r (d.schedule.plan f r)) ∧
  (∀ f r, (d.schedule.plan f r).H = 66 ∧ (d.schedule.plan f r).Cnet = 100 ∧
    2 ≤ ((d.schedule.plan f r).links : ℕ)) ∧
  (∀ I : Run P p d.schedule, Improvement.Side I) ∧
  (∀ I : Run P p d.schedule,
    100*(1+‖(I.plan.g.frame : Plane →L[ℝ] (Fin 2 → ℝ))‖) ≤ (I.n : ℝ)) ∧
  (∀ I : Run P p d.schedule, ∀ o,
    sourceScale (F := F) I o (d.shape I.f I.request o) (d.fine I.f I.request o)) ∧
  (∀ f r, 4 ≤ d.candidates f r ∧
    2*(d.schedule.plan f r).lengthPower+10 <
      (d.candidates f r : ℝ)*(1-gaugeExponent p)) ∧
  (∀ f, 64 ≤ d.radius f ∧ 64+2*(replacementBudgets hPF hp hMoment hμ).1 66 < d.radius f) ∧
  (∀ f r o, let b := d.schedule.plan f r; let ch := d.fine f r o
    ch.K = 100*(candidateRadius 66 (d.candidates f r)+1) ∧
    ch.H = (candidateRadius 66 (d.candidates f r) : ℝ)/2 ∧
    0 < ch.ϱ ∧ 12*ch.ϱ < ch.H ∧ 0 < ch.σ ∧
    ch.bb+2*((b.g.s : ℝ)+1)*ch.ϱ ≤ (b.g.s : ℝ)/50 ∧
    0 < ch.θh ∧ ch.θh < 1 ∧ 0 < ch.lam ∧
    0 < ch.δ ∧ 0 < ch.η ∧ 0 < ch.ε) ∧
  (∀ f r o, (d.fine f r o).σ = 1/((d.schedule.plan f r).phaseSize : ℝ)) ∧
  (∀ f r o, (d.fine f r o).δ = (d.fine f r 0).δ ∧
    (d.fine f r o).η = (d.fine f r 0).η ∧ (d.fine f r o).ε = (d.fine f r 0).ε) ∧
  (∀ f r o, sourceGeometry (P := P) (F := F) (p := p)
    (d.schedule.plan f r) o (d.shape f r o) (d.fine f r o)) ∧
  (∀ f r o, ∃ κ, d.access f r o = some κ) ∧
  (∀ f r o κ, d.access f r o = some κ →
    let b := d.schedule.plan f r
    let D := sourceDesign p b.g o b.H (d.candidates f r)
    let RS := RealizedAccess.envelopeRadius D b.H + D.supportRadius + 2
    ShapeAdmissible κ (d.shape f r o) b.e ∧ κ.threshold b.e ≤ b.T ∧ 1 ≤ b.lengthPower ∧
    κ.τ = D.τ ∧ κ.S = corridorSpacing D b.H ∧ κ.r₀ = 1 ∧
    κ.r = Fintype.card (Fin (2*RealizedAccess.testRadius D b.H+1) → Fin (b.phaseSize : ℕ)) ∧
    κ.r' = Fintype.card (CutKeyIndex D (Fin (2*RS+1)) → Fin (b.phaseSize : ℕ)) ∧
    κ.q = cutColorCount D RS ∧
    10*corridorMeanBudget hPF hp hMoment hμ b.H b.Cnet (d.candidates f r) f D ≤ κ.C₀ ∧
    20*corridorMeanBudget hPF hp hMoment hμ b.H b.Cnet (d.candidates f r) f D +
      endpointMeanBudget hPF hp hMoment hμ b.H b.Cnet f ≤ κ.C₁ ∧
    (∀ hAtom : F {weightEssInf F} < (1/2 : ℝ≥0∞),
      cutTailConstant D (objectiveBudget hPF hp hMoment hμ hAtom D) ≤ κ.A)) ∧
  (∀ f r, let b := d.schedule.plan f r; let k := d.schedule.constants f
    baselineBudget hPF hp hMoment hμ f 66 100 ≤ k.C₀ ∧
    (primaryBudgets hPF hp hMoment hμ).1 f 66 100 ≤ k.C₁ ∧
    (primaryBudgets hPF hp hMoment hμ).2.1 f 66 100 ≤ k.C₀ ∧
    (replacementBudgets hPF hp hMoment hμ).2 f 66 100 ≤ k.CV ∧
    (outputBudgets hPF hp hMoment hμ).1 f 66 100 ≤ k.CTr ∧
    (outputBudgets hPF hp hMoment hμ).2 66 (d.radius f) ≤ k.ROut ∧
    (b.links : ℝ)*(phasedNegativeConstant 66) + 2*k.C₀ ≤ b.A ∧
    0 < b.δ ∧ b.ζ+(phasedNegativeConstant 66) ≤ (phasedNegativeConstant 66+1) ∧
    62*(248*(phasedNegativeConstant 66+1)/b.δ) +
      4*max ((primaryBudgets hPF hp hMoment hμ).2.2.1 f 66 100) 1 / b.δ ≤ b.Kδ ∧
    4*max ((primaryBudgets hPF hp hMoment hμ).2.2.2 f 66 100) 1 / b.δ ≤ b.Kδ ∧
    248*(phasedNegativeConstant 66+1)/b.δ ≤ b.M₀ ∧
    10*((d.radius f : ℝ)+1)+1 ≤ k.Hstar ∧
    4*((d.radius f : ℝ)+1) ≤ k.Gstar ∧ 8*((d.radius f : ℝ)+1) ≤ k.Lstar ∧ 0 ≤ b.Kδ)

end AhlbergHoffman.Strict.R415.Closure
