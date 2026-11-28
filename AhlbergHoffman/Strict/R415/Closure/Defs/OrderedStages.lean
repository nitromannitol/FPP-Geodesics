/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Defs.ChoiceConstraints
public import AhlbergHoffman.Strict.R415.Closure.Defs.UniformDesign
public import AhlbergHoffman.Strict.R415.Recipes.Extraction.Good
import Mathlib.Tactic

/-! # Explicit deterministic choices in order

Constants, candidate geometry, phase denominator, the finite slab maximum and
compact matrix arc precede all caps. The caps precede εy and the fine cone.
The FINAL rational frame is selected only after those tolerances. The remaining
cone margins and scale threshold are last. Epsilon is used only for individual
compactness, density and modulus choices, never for `OrderedNumeric` or an
`OrderedData` satisfying all the conditions at once. Each numerical property is
proved separately.
-/

@[expose] public noncomputable section
open MeasureTheory Set Finset
open scoped NNReal ENNReal Classical
namespace AhlbergHoffman.Strict.R415.Closure
open Integrator Recipes Recipes.Access Extraction
variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- Structural cluster radius, before every request. -/
def sourceRadius : ℕ := max 64 (⌈66 + 2 * (replacementBudgets hPF hp hMoment hμ).1 66⌉₊ + 1)

/-- Face-wise moment, tracking and support budgets. -/
def sourceConstants (f : FlatFace μ) : Constants :=
  let R := sourceRadius hPF hp hMoment hμ
  let a := primaryBudgets hPF hp hMoment hμ
  { CTr := max 1 ((outputBudgets hPF hp hMoment hμ).1 f 66 100)
    ROut := max 1 ((outputBudgets hPF hp hMoment hμ).2 66 R)
    C₁ := max 0 (a.1 f 66 100)
    C₀ := max 1 (max (baselineBudget hPF hp hMoment hμ f 66 100) (a.2.1 f 66 100))
    Hstar := 10*((R : ℝ)+1)+1, Gstar := 4*((R : ℝ)+1), Lstar := 8*((R : ℝ)+1)
    CV := max 0 ((replacementBudgets hPF hp hMoment hμ).2 f 66 100) }

/-- Large-scale power before candidate windows. -/
def sourcePower (p : ℝ) : ℕ := ⌈2 / (1 - Geometry.extractionChi (min p 2))⌉₊ + 2

/-- Weak-law candidate count, before the exit radius. -/
def sourceCandidates (p : ℝ) : ℕ :=
  max 4 (⌈(2*(sourcePower p : ℝ)+11)/(1-gaugeExponent p)⌉₊+1)

/-- A common face-dependent bound for nearby frames and their inverses. It is
fixed at the LIMITING face, before g. -/
def sourceFrameBudget (f : FlatFace μ) : ℝ :=
  let E : P4.PlaneMatrix := !![f.a 0, f.b 0; f.a 1, f.b 1]
  100 * (1 + ‖P4.matrixMap E‖ + ‖P4.matrixMap E⁻¹‖)

/-- Finite maximum of objective budgets over all possible rounded slab data.
The non-slab fields coincide with `sourceDesign`. This maximum has NO frame
argument. -/
def uniformObjectiveBudget (f : FlatFace μ) (m : ℕ) : ℝ :=
  let Q := 10000*(candidateRadius 66 m+1)
  let B := faceSlabBound f Q
  max 0 (if hAtom : F {weightEssInf F} < (1/2 : ℝ≥0∞) then
    (Finset.univ : Finset (SlabTable Q B)).sup' Finset.univ_nonempty fun t =>
      let D := slabDesign p 66 m B t
      max 0 (cutTailConstant D (objectiveBudget hPF hp hMoment hμ hAtom D))
  else 0)

/-- The corridor budget fixed before g: the maximum, over the finitely many
rounded slab tables, of the corridor first-moment budget chosen from the corridor mean bound.
The non-slab fields of the slab designs coincide with `sourceDesign`, which has the same corridor spacing. -/
def uniformCorridorBudget (f : FlatFace μ) (m : ℕ) : ℝ :=
  let Q := 10000*(candidateRadius 66 m+1)
  let B := faceSlabBound f Q
  max 0 ((Finset.univ : Finset (SlabTable Q B)).sup' Finset.univ_nonempty fun t =>
    corridorMeanBudget hPF hp hMoment hμ 66 100 m f (slabDesign p 66 m B t))

/-- The endpoint budget fixed before g: the constant chosen from the endpoint mean bound. -/
def uniformEndpointBudget (f : FlatFace μ) : ℝ :=
  max 0 (endpointMeanBudget hPF hp hMoment hμ 66 100 f)

/-- Access constants fixed before caps and before g, using a compact arc of
matrices and the finite slab maximum. -/
def uniformAccessConstants (f : FlatFace μ) (s : ℚ) (m : ℕ) (phaseSize : ℕ+) : AccessConstants :=
  let Q := 10000*(candidateRadius 66 m+1)
  let B := faceSlabBound f Q
  let z : SlabTable Q B := fun _ => (⟨0, by omega⟩, ⟨0, by omega⟩)
  let D := slabDesign p 66 m B z
  let RS := RealizedAccess.envelopeRadius D 66 + D.supportRadius + 2
  letI : Nonempty (Fin (phaseSize : ℕ)) := ⟨⟨0,phaseSize.pos⟩⟩
  let fb := sourceFrameBudget f
  let KL := max 0 (lengthConstant P F μ (min p 2))
  { g := uniformThinGeometry s
    τ := D.τ
    r := Fintype.card (Fin (2*RealizedAccess.testRadius D 66+1) → Fin (phaseSize : ℕ))
    r' := Fintype.card (CutKeyIndex D (Fin (2*RS+1)) → Fin (phaseSize : ℕ))
    S := corridorSpacing D 66, q := cutColorCount D RS
    H := 1000 * ((candidateRadius 66 m : ℝ)+1) * (fb+1)
    c := 1000000 * (fb+1)^4 * (KL+1) * (planeL1 f.a+planeL1 f.b+1)
    r₀ := 1
    C₀ := 10*uniformCorridorBudget hPF hp hMoment hμ f m
    C₁ := 20*uniformCorridorBudget hPF hp hMoment hμ f m+uniformEndpointBudget hPF hp hMoment hμ f
    A := uniformObjectiveBudget hPF hp hMoment hμ f m
    m₀ := ⌈1000000*(fb+1)^2⌉₊
    r_pos := Fintype.card_pos, r'_pos := Fintype.card_pos
    H_nonneg := by dsimp [fb, sourceFrameBudget]; positivity
    c_nonneg := by
      have ha : 0 ≤ planeL1 f.a := by unfold planeL1; positivity
      have hb : 0 ≤ planeL1 f.b := by unfold planeL1; positivity
      dsimp [fb, sourceFrameBudget, KL]; positivity
    r₀_nonneg := by norm_num
    A_nonneg := by
      change 0 ≤ max 0 _
      exact le_max_left _ _ }

/-- Extreme-point sum modulus; a local compactness choice before g. It is taken at
the actual endpoint, with no smoothness assumption. -/
def sourceExtremeMass (f : FlatFace μ) (o : Fin 2) (Uf : Set Plane) (εf d : ℝ) : Prop :=
  ∀ {ι : Type} (s T : Finset ι) (z : ι → Plane) (t : ι → ℝ) (n N e excess : ℝ),
    0 < n → 0 < N → T ⊆ s → (∀ i ∈ T, (μ.1 (z i))⁻¹ • z i ∉ Uf) →
    ‖(∑ i ∈ s, z i) - N • orientEnd f o‖ ≤ d*N →
    (1-d)*N ≤ μ.1 (∑ i ∈ s,z i) →
    (∀ i ∈ s,n*μ.1 (z i)-e ≤ t i) → (∑ i ∈ s,t i) ≤ n*N+excess →
    (excess+e*s.card)/n ≤ d*N → (∑ i ∈ T,μ.1 (z i)) ≤ εf*N

/-- The column residue period of the row law: columns `≡` modulo it and distinct are more than
`2 · linkColumnRadius = 2 (4 (8 (H+3) + 20) + 35)` apart, so their phased link columns are
independent. -/
def rowPeriod (H : ℕ) : ℕ+ := ⟨2 * (4 * (8 * (H + 3) + 20) + 35) + 1, by omega⟩

/-- **The row-law tolerances**: for the error `ε`, the menu `(M₀, J)`,
`r` templates and the column period `q`, the row and omission tolerances `δ, η` and the column
threshold of the row law `Recipes.Extraction.exists_rowBadSetAt_tolerances`, at failure level
`1/4` and row exponent `2`. The row and omission tolerances are chosen FROM the row lemma,
after `ε` and the menu bound. The total default `(1, 1, 0)` is used
only off the lemma's hypotheses `0 ≤ M₀`, `0 < r`, `0 < ε`. -/
def rowTolerances (M₀ : ℝ) (J : ℕ+) (r : ℕ) (q : ℕ+) (ε : ℝ) : ℝ × ℝ × ℕ :=
  if h : 0 ≤ M₀ ∧ 0 < r ∧ 0 < ε then
    let e := Recipes.Extraction.exists_rowBadSetAt_tolerances.{0} h.1 J r h.2.1 q h.2.2
      (by norm_num : (0 : ℝ) < 1 / 4) 2
    (Classical.choose e, Classical.choose (Classical.choose_spec e),
      Classical.choose (Classical.choose_spec (Classical.choose_spec e)))
  else (1, 1, 0)

/-- The row-law tolerances are positive and satisfy the row law at failure level `1/4`. -/
theorem rowTolerances_spec {M₀ : ℝ} (hM₀ : 0 ≤ M₀) (J : ℕ+) {r : ℕ} (hr : 0 < r) (q : ℕ+)
    {ε : ℝ} (hε : 0 < ε) :
    0 < (rowTolerances M₀ J r q ε).1 ∧ 0 < (rowTolerances M₀ J r q ε).2.1 ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
        (W : Fin r → ℕ → ℤ → Ω → ℝ),
        (∀ a i k, Measurable (W a i k)) →
        (∀ a (j : ℕ → ℤ) (s : Fin (q : ℕ)),
          ProbabilityTheory.iIndepFun (fun i : {i : ℕ // i % (q : ℕ) = (s : ℕ)} => W a i (j i)) Q) →
        ∀ N : Fin r → ℕ, (∀ a, (rowTolerances M₀ J r q ε).2.2 ≤ N a) →
          Q (Recipes.Extraction.rowBadSetAt Q M₀ J W N (rowTolerances M₀ J r q ε).1
            (rowTolerances M₀ J r q ε).2.1 ε 2) ≤ ENNReal.ofReal (1 / 4) := by
  have h : 0 ≤ M₀ ∧ 0 < r ∧ 0 < ε := ⟨hM₀, hr, hε⟩
  simp only [rowTolerances, dite_eq_left h]
  exact Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (Recipes.Extraction.exists_rowBadSetAt_tolerances.{0} h.1 J r h.2.1 q h.2.2
      (by norm_num : (0 : ℝ) < 1 / 4) 2)))

/-- The row event is monotone in the row and omission tolerances. -/
theorem rowBadSetAt_mono {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) (M₀ : ℝ) (J : ℕ+)
    {r : ℕ} (W : Fin r → ℕ → ℤ → Ω → ℝ) (N : Fin r → ℕ) {δ δ' η η' : ℝ} (ε d : ℝ)
    (hδ : δ' ≤ δ) (hη : η' ≤ η) :
    Recipes.Extraction.rowBadSetAt Q M₀ J W N δ' η' ε d ⊆
      Recipes.Extraction.rowBadSetAt Q M₀ J W N δ η ε d := by
  intro ω hω
  obtain ⟨t, j, O, hO, h0, hv, hc, hs⟩ := Set.mem_iUnion.mp hω
  refine Set.mem_iUnion.mpr ⟨t, j, O, hO, h0, ?_, ?_, hs⟩
  · exact hv.trans (mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg _))
  · exact hc.trans (mul_le_mul_of_nonneg_right hη (Nat.cast_nonneg _))

/-- The final tolerance after e, T and εy, before the rational frame.
The let-chain is the same as in `sourceRequestData`. -/
def sourceFramePrecision (f : FlatFace μ)
    (r : Request (sourceConstants hPF hp hMoment hμ f)) : ℝ :=
  let k := sourceConstants hPF hp hMoment hμ f
  let m := sourceCandidates p
  let R := candidateRadius 66 m
  let K : ℝ := 100*((R : ℝ)+1)
  let q := ⌈2*K⌉₊+2
  let L := sourcePower p
  let phaseSize : ℕ+ := ⟨128*r.s.den*(⌈10000/(r.s : ℝ)⌉₊+1), by
    have := r.s.den_pos
    positivity⟩
  let σ : ℝ := 1/(phaseSize : ℝ)
  let ϱ : ℝ := min ((r.s : ℝ)/100000) (σ/1000)
  let bb : ℝ := σ
  let fb := sourceFrameBudget f
  let κ := uniformAccessConstants hPF hp hMoment hμ f r.s m phaseSize
  -- δ, Kδ, ζ, e, T, M₀, J, a₀, ν: NO g is read in these formulas.
  let δ := min 1 (r.ε/(100*(k.Lstar+1)*k.C₀))
  let CX := phasedNegativeConstant 66+1
  let pr := primaryBudgets hPF hp hMoment hμ
  let Kδ := max 0 (max (62*(248*CX/δ)+4*max (pr.2.2.1 f 66 100) 1/δ)
    (4*max (pr.2.2.2 f 66 100) 1/δ))
  let coeff := 2*k.Gstar*k.C₀+k.Hstar*k.CV+2*Kδ
  let ζ := min 1 (r.ε/(100*(k.Hstar+1)))
  let c : ℝ := 1/4
  let C : ℝ := 4
  let e := min ζ (c*ζ/(100*(C*((q : ℝ)+2)+3)))
  let T := max 0 (κ.threshold e)
  let A := 2*phasedNegativeConstant 66+2*k.C₀
  let M₀ := max 1 (max T (max (248*CX/δ) (100*coeff*k.C₀/r.ε)))
  let J : ℕ+ := ⟨⌈2*max A 0/e⌉₊+1, by omega⟩
  let W := (q : ℝ)*P7.dyadicMenuMax M₀ J+2*T
  let a₀ := min (1/2) (e/(10*(|W|+1)))
  let ν := min 1 (e/(10*C*(|W|+1)))
  -- Shared row tolerances and positive rate slack are also BEFORE g. The row and omission
  -- tolerances come from the row law at the error `εch`.
  let εch := min (e/100) (ν/100)
  let rowTol := rowTolerances M₀ J 2 (rowPeriod 66) εch
  let δch := min rowTol.1 (ν/100)
  let ηch := min rowTol.2.1 (min (ν/100) (c/100))
  let Am := min (a₀/(100*((⌈2*K⌉₊ : ℝ)+2)))
    (min (ηch/(100*((q : ℝ)+1)*((⌈2*K⌉₊ : ℝ)+2))) (c/100))
  let Vm := min (Am/2) (δch/100)
  let cμ : ℝ := Classical.epsilon fun d => 0 < d ∧ ∀ x, d*‖x‖ ≤ μ.1 x
  let εy := σ*Vm/(100*(1+σ/(bb-σ/2)))
  let εf := min (1/100) (min
    (σ*Vm*cμ/(1000*(1+σ/(bb-σ/2))*(fb+1)))
    (Am*cμ*ϱ/(1000*(fb+1))))
  let angle := min (1/(100*(fb+1))) (εy/(100*(fb+1)))
  let Uf := fun o => {x : Plane | 0 < μ.1 x ∧
    ‖(μ.1 x)⁻¹ • x-orientEnd f o‖ < angle}
  let dmod := fun o => Classical.epsilon fun d : ℝ =>
    0 < d ∧ d < 1 ∧ sourceExtremeMass f o (Uf o) εf d
  let tilt := min (1/100) (κ.thinWidth e/(1000*(fb+1)))
  let precision := min (min εy tilt) (min r.η 1)/(10000*(fb+1)^6)
  precision

/-- The exact density predicate used for the final rational frame.  It includes both orientations and bounded inverses. -/
def sourceFramePredicate (f : FlatFace μ) (s : ℚ) (precision : ℝ)
    (g : RoadGeometry f) : Prop :=
  g.s=s ∧ ‖g.frame.symm (Pi.single 0 1)-f.a‖ < precision ∧
  ‖g.frame.symm (Pi.single 1 1)-f.b‖ < precision ∧
  (∀ o, |g.frame (orientEnd f o) (Gauges.transverse o)| < precision) ∧
  (∀ o, ‖(orientedFrame g o : Plane →L[ℝ] (Fin 2 → ℝ))‖ ≤ sourceFrameBudget f ∧
    ‖((orientedFrame g o).symm : (Fin 2 → ℝ) →L[ℝ] Plane)‖ ≤ sourceFrameBudget f)

/-- The selected rational frame, after the stated tolerance; the existence
of the density is established separately. -/
def sourceChosenFrame (f : FlatFace μ)
    (r : Request (sourceConstants hPF hp hMoment hμ f)) : RoadGeometry f :=
  letI : Nonempty (RoadGeometry f) := ⟨Classical.choose
    (exists_nearby_geometry f (1/100) (by norm_num) (by norm_num) 1 (by norm_num))⟩
  Classical.epsilon (sourceFramePredicate f r.s (sourceFramePrecision hPF hp hMoment hμ f r))

/-- The compact annular cone-margin predicate of the actual fine choices.
 No family theorem is assumed. -/
def sourceConeMarginPredicate (f : FlatFace μ) (g : RoadGeometry f)
    (E : P4.PlaneMatrix) (K : ℝ) (o : Fin 2) (pair : ℝ × ℝ) : Prop :=
  let φ := orientedFrame g o
  0 < pair.1 ∧ 0 < pair.2 ∧ ∀ x,
    K/2/‖(φ : Plane →L[ℝ] (Fin 2 → ℝ))‖ ≤ ‖x‖ →
    ‖x‖ ≤ ‖(φ.symm : (Fin 2 → ℝ) →L[ℝ] Plane)‖*(2*K) →
    μ.1 x-f.h x < pair.1 →
    (∀ a, pair.2*‖φ x‖ ≤ eCoord E a (φ x)) ∧ ‖φ x‖/4 ≤ f.h x

/-- The two positive margins selected after the rational frame. Their existence is a separate statement. -/
def sourceConeMargin (f : FlatFace μ) (g : RoadGeometry f)
    (E : P4.PlaneMatrix) (K : ℝ) (o : Fin 2) : ℝ × ℝ :=
  Classical.epsilon (sourceConeMarginPredicate f g E K o)

/-- Deterministic per-request objects, assembled in order. All
local epsilon choices state only the named density/compactness modulus at that
step; none contains `OrderedNumeric`. -/
def sourceRequestData (f : FlatFace μ) (r : Request (sourceConstants hPF hp hMoment hμ f)) :
    Plan f × (Fin 2 → ThinShape) × (Fin 2 → ExtractionChoices) × (Fin 2 → Option AccessConstants) :=
  let k := sourceConstants hPF hp hMoment hμ f
  let m := sourceCandidates p
  let R := candidateRadius 66 m
  let K : ℝ := 100*((R : ℝ)+1)
  let q := ⌈2*K⌉₊+2
  let L := sourcePower p
  let phaseSize : ℕ+ := ⟨128*r.s.den*(⌈10000/(r.s : ℝ)⌉₊+1), by
    have := r.s.den_pos
    positivity⟩
  let σ : ℝ := 1/(phaseSize : ℝ)
  let ϱ : ℝ := min ((r.s : ℝ)/100000) (σ/1000)
  let bb : ℝ := σ
  let fb := sourceFrameBudget f
  let κ := uniformAccessConstants hPF hp hMoment hμ f r.s m phaseSize
  -- δ, Kδ, ζ, e, T, M₀, J, a₀, ν: NO g is read in these formulas.
  let δ := min 1 (r.ε/(100*(k.Lstar+1)*k.C₀))
  let CX := phasedNegativeConstant 66+1
  let pr := primaryBudgets hPF hp hMoment hμ
  let Kδ := max 0 (max (62*(248*CX/δ)+4*max (pr.2.2.1 f 66 100) 1/δ)
    (4*max (pr.2.2.2 f 66 100) 1/δ))
  let coeff := 2*k.Gstar*k.C₀+k.Hstar*k.CV+2*Kδ
  let ζ := min 1 (r.ε/(100*(k.Hstar+1)))
  let c : ℝ := 1/4
  let C : ℝ := 4
  let e := min ζ (c*ζ/(100*(C*((q : ℝ)+2)+3)))
  let T := max 0 (κ.threshold e)
  let A := 2*phasedNegativeConstant 66+2*k.C₀
  let M₀ := max 1 (max T (max (248*CX/δ) (100*coeff*k.C₀/r.ε)))
  let J : ℕ+ := ⟨⌈2*max A 0/e⌉₊+1, by omega⟩
  let W := (q : ℝ)*P7.dyadicMenuMax M₀ J+2*T
  let a₀ := min (1/2) (e/(10*(|W|+1)))
  let ν := min 1 (e/(10*C*(|W|+1)))
  -- Shared row tolerances and positive rate slack are also BEFORE g. The row and omission
  -- tolerances come from the row law at the error `εch`.
  let εch := min (e/100) (ν/100)
  let rowTol := rowTolerances M₀ J 2 (rowPeriod 66) εch
  let δch := min rowTol.1 (ν/100)
  let ηch := min rowTol.2.1 (min (ν/100) (c/100))
  let Am := min (a₀/(100*((⌈2*K⌉₊ : ℝ)+2)))
    (min (ηch/(100*((q : ℝ)+1)*((⌈2*K⌉₊ : ℝ)+2))) (c/100))
  let Vm := min (Am/2) (δch/100)
  let cμ : ℝ := Classical.epsilon fun d => 0 < d ∧ ∀ x, d*‖x‖ ≤ μ.1 x
  let εy := σ*Vm/(100*(1+σ/(bb-σ/2)))
  let εf := min (1/100) (min
    (σ*Vm*cμ/(1000*(1+σ/(bb-σ/2))*(fb+1)))
    (Am*cμ*ϱ/(1000*(fb+1))))
  let angle := min (1/(100*(fb+1))) (εy/(100*(fb+1)))
  let Uf := fun o => {x : Plane | 0 < μ.1 x ∧
    ‖(μ.1 x)⁻¹ • x-orientEnd f o‖ < angle}
  let dmod := fun o => Classical.epsilon fun d : ℝ =>
    0 < d ∧ d < 1 ∧ sourceExtremeMass f o (Uf o) εf d
  let tilt := min (1/100) (κ.thinWidth e/(1000*(fb+1)))
  let precision := min (min εy tilt) (min r.η 1)/(10000*(fb+1)^6)
  -- The final frame is selected only after e,T,εy and the fine cone modulus.
  let g := sourceChosenFrame hPF hp hMoment hμ f r
  let E := tiltedMatrix (r.s : ℝ) tilt
  let θ : ThinShape := ⟨E,κ.H,κ.c,κ.thinWidth e,κ.m₀⟩
  let fine := fun o =>
    let φ := orientedFrame g o
    let ρs := 1+2*Geometry.frameStepBound φ
    let margin := sourceConeMargin f g E K o
    let Ub := {x : Plane | K/2/‖(φ : Plane →L[ℝ] (Fin 2 → ℝ))‖ ≤ ‖x‖ ∧
      ‖x‖ ≤ ‖(φ.symm : (Fin 2 → ℝ) →L[ℝ] Plane)‖*(2*K) ∧ μ.1 x-f.h x < margin.1}
    let θh := min (1/2) (min (margin.2/(100*(4*matAbsSum E⁻¹+margin.2+1)))
      (1/(100*(8*(|f.h (Output.outputDirection g o)|+
        |f.h (Output.outputDirection g (Gauges.transverse o))|)+1))))
    { K := K, H := (R : ℝ)/2, Ub := Ub, c₁ := margin.1
      C₀ := max 1 (10*(1+‖(φ.symm : (Fin 2 → ℝ) →L[ℝ] Plane)‖)*(K+ϱ+Geometry.frameStepBound φ+1))
      B := 100*(muMax μ+‖f.h‖+1), θh := θh
      lam := min (margin.1/2) 1*θh/100
      δ := δch, η := ηch, ε := εch, N₀ := rowTol.2.2
      Uf := Uf o, ϱ := ϱ, κ := 1/4, σ := σ, bb := bb, εf := εf
      dmod := dmod o, cμ := cμ, εy := εy, κ' := margin.2, ρs := ρs
      A' := Am, V' := Vm
      R' := 10*(fb+1)*(max 0 (lengthConstant P F μ (min p 2))+1)*
        (planeL1 f.a+planeL1 f.b+1)/σ+1 : ExtractionChoices }
  let b : Plan f :=
    { g := g, thinShape := θ, phaseSize := phaseSize, links := 2,
      M₀ := M₀, J := J, ζ := ζ, δ := δ, Kδ := Kδ, A := A, c := c, e := e, T := T,
      C := C, a₀ := a₀, ν := ν, q := q, lengthPower := L, H := 66, Cnet := 100 }
  (b, fun _ => θ, fine, fun _ => some κ)

/-- One explicit threshold-existence target for all the already fixed scale
clauses, including both orientations. No simultaneous epsilon
feasibility is silently assumed. -/
def sourceThresholdPredicate (f : FlatFace μ)
    (r : Request (sourceConstants hPF hp hMoment hμ f)) (C c₀ : ℝ) (N : ℕ) : Prop :=
  let d := sourceRequestData hPF hp hMoment hμ f r
  let b := d.1
  let div := Primary.phaseDivisor b * PhaseArithmetic.phaseDivisor b
  0 < N ∧
    ∀ (S : Schedule μ) (I : Run P p S), I.f=f → HEq I.plan b →
      I.C=C → I.c₀=c₀ → N ≤ (I.n : ℕ) → (div : ℕ) ∣ (I.n : ℕ) →
      100*(1+‖(I.plan.g.frame : Plane →L[ℝ] (Fin 2 → ℝ))‖) ≤ (I.n : ℝ) ∧
      ‖(I.plan.g.frame : Plane →L[ℝ] (Fin 2 → ℝ))‖/(I.n : ℝ) ≤ (I.plan.g.s : ℝ)/1000 ∧
      (Recipes.Integrator.LocalComparison.scaleThreshold I.plan : ℕ) ≤ (I.n : ℕ) ∧
      ∀ o, sourceScale (F := F) I o (d.2.1 o) (d.2.2.1 o)

/-- Last step: a divisibility progression and one uniform large-scale threshold.
This local epsilon concerns ONLY scale inequalities for already fixed objects;
it does not select any earlier datum or contain `OrderedNumeric`. -/
def sourceInitialThreshold (f : FlatFace μ) (r : Request (sourceConstants hPF hp hMoment hμ f))
    (C c₀ : ℝ) (_hC : 0 < C) (_hc₀ : 0 < c₀) : ℕ+ × ℕ+ :=
  let d := sourceRequestData hPF hp hMoment hμ f r
  let b := d.1
  let div : ℕ+ := ⟨Primary.phaseDivisor b*PhaseArithmetic.phaseDivisor b,
    Nat.mul_pos (Integrator.phaseDivisor_pos b) (Recipes.Integrator.LocalComparison.phaseDivisor_pos b)⟩
  let bound := Classical.epsilon (sourceThresholdPredicate hPF hp hMoment hμ f r C c₀)
  (div, ⟨max 1 bound, by omega⟩)

/-- The explicit joint witness; its components are fixed in order.
No global feasibility predicate is used to select this value. -/
def sourceOrderedData : OrderedData μ where
  schedule :=
    { constants := sourceConstants hPF hp hMoment hμ
      plan := fun f r => (sourceRequestData hPF hp hMoment hμ f r).1
      threshold := sourceInitialThreshold hPF hp hMoment hμ }
  candidates := fun _ _ => sourceCandidates p
  shape := fun f r => (sourceRequestData hPF hp hMoment hμ f r).2.1
  fine := fun f r => (sourceRequestData hPF hp hMoment hμ f r).2.2.1
  access := fun f r => (sourceRequestData hPF hp hMoment hμ f r).2.2.2
  radius := fun _ => sourceRadius hPF hp hMoment hμ

end AhlbergHoffman.Strict.R415.Closure
