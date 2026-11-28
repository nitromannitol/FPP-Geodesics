/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Integrator.Data
import Mathlib.Tactic

/-! # Eight explicit hypotheses on the common world imply hlocal

The statements `H1`–`H8` enter the theorems below as hypotheses. The theorems prove their
composition, not their joint existence. `Construction`
is shared witness data; it is never universally asserted to satisfy these
properties. This avoids false claims about arbitrary choices of anchors,
gauges, links or output rules.

The fixed gauge formula
has one countable label class. The extraction and its capped-mean consumer
use exactly `I.Q F` on `I.Ω`. No road's own product is used for extraction.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Integrator

open P10

variable {P : Measure Config} [IsProbabilityMeasure P]
  {F : Measure ℝ≥0} [IsProbabilityMeasure F] {p : ℝ} {μ : PlaneNorm}

local instance outputSampleMeasurable (U : PrivateField) : MeasurableSpace U.Sample := U.sampleMeasurable

/-- Deterministic inequalities required by the two retained numerical
consumers. No division by the primary moment bound C₀ is used. -/
structure ParameterBounds {f : FlatFace μ} (k : Constants) (r : Request k) (b : Plan f) : Prop where
  geometry_s : b.g.s = r.s
  near_a : ‖b.g.frame.symm (Pi.single 0 1) - f.a‖ < r.η
  near_b : ‖b.g.frame.symm (Pi.single 1 1) - f.b‖ < r.η
  M₀_pos : 0 < b.M₀
  ζ_pos : 0 < b.ζ
  c_pos : 0 < b.c
  e_pos : 0 < b.e
  e_le_ζ : b.e ≤ b.ζ
  small : 4 * ((b.C * ((b.q : ℝ) + 2) + 3) * b.e) < b.c * b.ζ
  T_nonneg : 0 ≤ b.T
  C_nonneg : 0 ≤ b.C
  a₀_nonneg : 0 ≤ b.a₀
  ν_nonneg : 0 ≤ b.ν
  T_le_M₀ : b.T ≤ b.M₀
  menu_length : 2 * b.A / (b.J : ℝ) ≤ b.e
  irregular : ((b.q : ℝ) * P7.dyadicMenuMax b.M₀ b.J + 2 * b.T) * b.a₀ ≤ b.e
  row_error : b.C * ((b.q : ℝ) * P7.dyadicMenuMax b.M₀ b.J + 2 * b.T) * b.ν ≤ b.e
  H_nonneg : 0 ≤ k.Hstar
  coefficient_nonneg : 0 ≤ 2 * k.Gstar * k.C₀ + k.Hstar * k.CV + 2 * b.Kδ
  failed_test_budget : 2 * (k.Lstar + 1) * k.C₀ * b.δ ≤ r.ε / 3
  lower_cap_budget : (2 * k.Gstar * k.C₀ + k.Hstar * k.CV + 2 * b.Kδ) *
    (k.C₀ / b.M₀) ≤ r.ε / 3
  cap_error_budget : (k.Hstar + 1) * b.ζ ≤ r.ε / 3

/-- `H1`: the uniform choice order, including the eventual geometry.
The schedule fixes its menu before C,c₀,n and the input road. -/
def H1 (S : Construction P p μ) : Prop :=
  (∀ f, 0 ≤ (S.schedule.constants f).C₁) ∧
  ∀ f r, ParameterBounds (S.schedule.constants f) r (S.schedule.plan f r)

/-- The local comparison for one label class, with phases held fixed. The spatial input
is local; the wall phases are parameters. Only anchors in the same or neighboring cells
of the same comparison world are compared, with one H and Cnet. -/
def LabelComparisons {S : Schedule μ} {I : Run P p S} (v : Fields I) : Prop :=
  (∀ l, Integrable (v.potential l) (I.Q F)) ∧
  ∀ (a : Fin (I.plan.phaseSize : ℕ)) (l l' : I.Λ),
    labelWorld l = labelWorld l' →
    |(v.registration a l).1 - (v.registration a l').1| +
      |(v.registration a l).2 - (v.registration a l').2| ≤ 1 →
    ∃ e : I.Ω → ℝ, Measurable[v.cells (labelWorld l) a I.plan.H (v.registration a l) ⊔
      Fields.phaseSigma (I := I)] e ∧
      Integrable e (I.Q F) ∧
      (∫ ω, |e ω - (v.potential l' ω - v.potential l ω)| ∂I.Q F) ≤ I.plan.Cnet * I.β

/-- H2's link/moment projection, on the same space as the gauges and slots.
The auxiliary variables are the actual TWO primary positive parts. -/
structure LinkMoments {S : Schedule μ} {I : Run P p S} (v : Fields I) : Prop where
  measurable_X : ∀ a, Measurable (v.X a 0)
  integrable_negative : ∀ a, Integrable (fun ω => max (-(v.X a 0 ω / I.β)) 0) (I.Q F)
  measurable_primary : ∀ o, Measurable (v.positivePrimary o)
  integrable_primary : ∀ o, Integrable (v.positivePrimary o) (I.Q F)
  total_mean : (∑ a, ∫ ω, max (-(v.X a 0 ω / I.β)) 0 ∂I.Q F) +
    (∑ o, ∫ ω, v.positivePrimary o ω ∂I.Q F) ≤ I.plan.A

/-- H2: all-label local comparisons and the normalized link/primary moments. -/
def H2 (S : Construction P p μ) : Prop :=
  ∀ I, LabelComparisons (F := F) (S.fields I) ∧ LinkMoments (F := F) (S.fields I)

/-- H3: the weakest access/collection output used by the matched-cap proof.
The proof must derive these losses from actual tunnel collection and
selected-cut tails; a first moment of an arbitrary tunnel field is insufficient. -/
def H3 (S : Construction P p μ) : Prop :=
  ∀ I a, (∫⁻ ω, (S.fields I).tail a ω ∂I.Q F) ≤ ENNReal.ofReal (I.plan.e * I.N)

/-- H4: extraction INCLUDING the row comparison on the common world.
This is exactly the geometric consumer of `matched_cap_of_row_extractions`;
the moment and thin-tail clauses remain in H2 and H3. -/
def H4 (S : Construction P p μ) : Prop :=
  ∀ I, MeasurableSet (S.fields I).good ∧
    ENNReal.ofReal (1 / 2 : ℝ) ≤ I.Q F (S.fields I).good ∧
    ∀ M ∈ P7.dyadicMenu I.plan.M₀ I.plan.J, ∀ a, ∀ ω ∈ (S.fields I).good,
      ∃ l, ∃ D : P7.PieceData l,
        D.Valid I.plan.q ∧ I.plan.c * I.N ≤ D.linkCount ∧
        D.totalCost ≤ I.plan.e * I.N ∧
        (D.linkCount : ℝ) * (∫ ω, P7.clip M M ((S.fields I).X a 0 ω / I.β) ∂I.Q F) -
          I.plan.e * I.N ≤ D.cappedSum M M ∧
        ((P7.exceptionalPieces D.regular D.links M).card : ℝ) ≤ I.plan.a₀ * I.N +
          I.plan.C * I.N *
            ((∑ a, (I.Q F {ω | M < max (-((S.fields I).X a 0 ω / I.β)) 0}).toReal) + I.plan.ν) ∧
        ENNReal.ofReal (∑ i, (P7.tailCharge I.plan.T (D.tunnel i) +
          P7.tailCharge I.plan.T (D.cutError i))) ≤ (S.fields I).tail a ω

/-- Primary and transition estimates before selecting a matched cap. -/
structure PrimaryEstimates {S : Schedule μ} {I : Run P p S} (v : Fields I) : Prop where
  measurable_baseline : ∀ o, AEStronglyMeasurable (v.baseline o 0) (I.Q F)
  integrable_error : ∀ o, Integrable (v.error o 0) (I.Q F)
  error_mean : ∀ o, (∫ ω, |v.error o 0 ω| ∂I.Q F) ≤ I.constants.C₁ * (I.request.s : ℝ)
  integrable_Z : ∀ o i, Integrable (v.Z o i) (I.Q F)
  positive_mean : ∀ o, (∫ ω, v.positivePrimary o ω ∂I.Q F) ≤ I.constants.C₀
  absolute_mean : ∀ o, (∫ ω, |v.Z o 0 ω| ∂I.Q F) ≤ I.constants.C₀
  failed_tests : ∀ o side i, I.Q F (v.test o side i)ᶜ ≤ ENNReal.ofReal I.plan.δ

/-- H5: primary short-arm/seam estimates and transition tests. Its gauge
input is H2's actual label-class comparison, not a gauge on another space. -/
def H5 (S : Construction P p μ) : Prop :=
  ∀ I, LabelComparisons (F := F) (S.fields I) → PrimaryEstimates (F := F) (S.fields I)

/-- The literal normalized replacement inequality and stationarity of means. -/
structure ReplacementEstimates {S : Schedule μ} {I : Run P p S} (v : Fields I) (M : ℝ) : Prop where
  integrable_charge : ∀ o i, Integrable (v.charge M o i) (I.Q F)
  stationary_mean : ∀ o i, (∫ ω, v.charge M o i ω ∂I.Q F) =
    ∫ ω, v.charge M o 0 ω ∂I.Q F
  replacement : ∀ o, (∫ ω, v.charge M o 0 ω ∂I.Q F) ≤
    (∫ ω, v.W M o 0 ω ∂I.Q F) +
    I.constants.Hstar * M * v.flagProbability F M o +
    I.constants.C₀ * (2 * I.constants.Gstar * v.flagProbability F M o +
      2 * (I.constants.Lstar + 1) * I.plan.δ) +
    (I.constants.Hstar * I.constants.CV + 2 * I.plan.Kδ) * v.flagProbability F M o

/-- H6: replacement from the primary/transition estimates and actual cap.
Its proof owns the independence, accepted clusters, physical concatenation
and successful-transition accounting; none is inferred from a scalar bound. -/
def H6 (S : Construction P p μ) : Prop :=
  ∀ I, PrimaryEstimates (F := F) (S.fields I) →
    ∀ M ∈ P7.dyadicMenu I.plan.M₀ I.plan.J,
      (∀ o, P8.PrimaryBounds (I.Q F) ((S.fields I).Z o) ((S.fields I).W M o)
        I.constants.C₀ I.constants.C₁ I.request.s I.plan.ζ M) →
      ReplacementEstimates (F := F) (S.fields I) M

/-- H7: realize the same world output on the physical input.
This is an encoding of the one world, not an independently built network.
All locality, tracking, covariance and finite-period fields are retained. -/
def H7 (S : Construction P p μ) : Prop :=
  ∀ I, ∀ M ∈ P7.dyadicMenu I.plan.M₀ I.plan.J, ∃ U : PrivateField,
    letI := U.sampleMeasurable
    ∃ ρ : Config × (U.Index → U.Sample) → I.Ω,
      MeasurePreserving ρ (P.prod (Measure.infinitePi U.law)) (I.Q F) ∧
      (∀ᵐ q ∂P.prod (Measure.infinitePi U.law), World.weights (ρ q) = q.1) ∧
      ∃ RA : RoadWithInputRadius P I.n I.plan.g.frame (Roads.directionA I.plan.g)
        (I.constants.CTr * (I.plan.g.s : ℝ)) I.constants.ROut U,
      ∃ RB : RoadWithInputRadius P I.n I.plan.g.frame (Roads.directionB I.plan.g)
        (I.constants.CTr * (I.plan.g.s : ℝ)) I.constants.ROut U,
        RA.rule = (fun q => (S.fields I).output M 0 (ρ q)) ∧
        RB.rule = (fun q => (S.fields I).output M 1 (ρ q))

/-- H8: exact actual-cut accounting in original physical cost units,
including no replacement and endpoint remainders. No inequality replaces
this equality, and no calibration from different worlds is identified. -/
def H8 (S : Construction P p μ) : Prop :=
  ∀ I, ∀ M ∈ P7.dyadicMenu I.plan.M₀ I.plan.J, ∀ o i,
    Integrable ((S.fields I).signedOutput M o i) (I.Q F) ∧
      (∫ ω, (S.fields I).signedOutput M o i ω ∂I.Q F) =
        I.β * (∫ ω, (S.fields I).charge M o i ω ∂I.Q F)

/-- Proved: H2–H4 feed the retained matched-cap theorem on this exact world. -/
theorem matchedCap_of_parts (S : Construction P p μ)
    (h1 : H1 S) (h2 : H2 (F := F) S) (h3 : H3 (F := F) S) (h4 : H4 (F := F) S)
    (I : Run P p S.schedule) :
    P7.MatchedCap (I.Q F) (fun a => (S.fields I).X a 0) (S.fields I).positivePrimary I.β I.plan.ζ
      (P7.dyadicMenu I.plan.M₀ I.plan.J) := by
  have b := h1.2 I.f I.request
  have h := (h2 I).2
  exact P7.matched_cap_of_row_extractions (I.Q F) _ _ I.β I.plan.M₀ I.plan.A I.plan.J
    b.M₀_pos h.measurable_X h.integrable_negative h.measurable_primary h.integrable_primary
    (fun _ _ => le_max_right _ _) h.total_mean (S.fields I).good (h4 I).1 (h4 I).2.1
    (S.fields I).tail I.N I.plan.q I.N_pos b.c_pos b.ζ_pos b.e_pos b.e_le_ζ b.small
    b.T_nonneg b.C_nonneg b.a₀_nonneg b.ν_nonneg b.T_le_M₀ b.menu_length b.irregular
    b.row_error (h3 I) (h4 I).2.2

/-- Proved: one common cap controls BOTH primary directions and both flags. -/
theorem primaryBounds_of_parts (S : Construction P p μ)
    (h1 : H1 S) (h2 : H2 (F := F) S) (h3 : H3 (F := F) S) (h4 : H4 (F := F) S)
    (h5 : H5 (F := F) S) (I : Run P p S.schedule) :
    ∃ M ∈ P7.dyadicMenu I.plan.M₀ I.plan.J,
      ∀ o, P8.PrimaryBounds (I.Q F) ((S.fields I).Z o) ((S.fields I).W M o)
        I.constants.C₀ I.constants.C₁ I.request.s I.plan.ζ M := by
  have b := h1.2 I.f I.request
  have h := h5 I (h2 I).1
  obtain ⟨M, hM, hmean, htail⟩ := matchedCap_of_parts S h1 h2 h3 h4 I
  have hM0 : 0 ≤ M := b.M₀_pos.le.trans (P7.lower_bound_dyadicMenu b.M₀_pos.le hM)
  refine ⟨M, hM, fun o => ?_⟩
  refine ⟨(fun i => ⟨h.integrable_Z o i,
    P8.integrable_clip (h.integrable_Z o i).aestronglyMeasurable hM0⟩),
    h.positive_mean o, h.absolute_mean o, ?_, ?_⟩
  · have hm := P8.integral_clip_min_le (I.Q F) (h.measurable_baseline o)
      (((h2 I).2.measurable_X ((S.fields I).primaryLink o)).div_const I.β).aestronglyMeasurable
      (h.integrable_error o) hM0
    have hx : (∫ ω, P8.clip M M ((S.fields I).X ((S.fields I).primaryLink o) 0 ω / I.β)
        ∂I.Q F) ≤ I.plan.ζ := hmean ((S.fields I).primaryLink o)
    exact hm.trans ((add_le_add hx (h.error_mean o)).trans_eq (add_comm _ _))
  · have hsum : (S.fields I).flagProbability F M o ≤
        (∑ a, (I.Q F {ω | M < max (-((S.fields I).X a 0 ω / I.β)) 0}).toReal) +
        ∑ o, (I.Q F {ω | M < (S.fields I).positivePrimary o ω}).toReal := by
      have hs : (S.fields I).flagProbability F M o ≤
          ∑ j : Fin 2, (I.Q F {ω | M < (S.fields I).positivePrimary j ω}).toReal :=
        by
          unfold Fields.flagProbability
          exact Finset.single_le_sum (f := fun j : Fin 2 =>
            (I.Q F {ω | M < (S.fields I).positivePrimary j ω}).toReal)
            (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ o)
      exact hs.trans (le_add_of_nonneg_left
        (Finset.sum_nonneg (fun _ _ => ENNReal.toReal_nonneg)))
    exact (mul_le_mul_of_nonneg_left hsum hM0).trans htail

/-- Proved Markov bound; the lower cap is uniform, the chosen cap is per law. -/
theorem flag_probability_le {S : Schedule μ} {I : Run P p S} (v : Fields I) (o : Fin 2)
    (h : PrimaryEstimates (F := F) v) {M : ℝ} (hM : I.plan.M₀ ≤ M)
    (hM₀ : 0 < I.plan.M₀) : v.flagProbability F M o ≤ I.constants.C₀ / I.plan.M₀ := by
  have hint : Integrable (v.positivePrimary o) (I.Q F) :=
    (h.integrable_Z o 0).sup (integrable_const 0)
  have hm := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall (fun ω => le_max_right (v.Z o 0 ω) 0)) hint I.plan.M₀
  have hs : (I.Q F {ω | M < v.positivePrimary o ω}).toReal ≤
      (I.Q F {ω | I.plan.M₀ ≤ v.positivePrimary o ω}).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (fun _ hω => hM.trans hω.le))
  apply (le_div_iff₀ hM₀).mpr
  have hh := (mul_le_mul_of_nonneg_left hs hM₀.le).trans (hm.trans (h.positive_mean o))
  simpa only [Fields.flagProbability, mul_comm] using hh

omit [IsProbabilityMeasure F] in
/-- Transfer from a representation of the output input to its world. -/
theorem signed_mean_eq_world {S : Schedule μ} {I : Run P p S} (v : Fields I)
    (U : PrivateField) (M : ℝ) (o : Fin 2) (i : ℤ)
    (ρ : Config × (U.Index → U.Sample) → I.Ω)
    (hρ : letI := U.sampleMeasurable
      MeasurePreserving ρ (P.prod (Measure.infinitePi U.law)) (I.Q F))
    (henv : letI := U.sampleMeasurable
      ∀ᵐ q ∂P.prod (Measure.infinitePi U.law), World.weights (ρ q) = q.1)
    (hi : Integrable (v.signedOutput M o i) (I.Q F)) :
    letI := U.sampleMeasurable
    (∫ q, ruleSignedPeriod I.f.h q.1 (v.output M o (ρ q)) i ∂P.prod (Measure.infinitePi U.law)) =
      ∫ ω, v.signedOutput M o i ω ∂I.Q F := by
  let := U.sampleMeasurable
  calc
    _ = ∫ q, v.signedOutput M o i (ρ q) ∂P.prod (Measure.infinitePi U.law) := by
      apply integral_congr_ae
      filter_upwards [henv] with q hq
      exact congrArg (fun env => ruleSignedPeriod I.f.h env (v.output M o (ρ q)) i) hq.symm
    _ = _ := by
      have hm : AEStronglyMeasurable (v.signedOutput M o i)
          ((P.prod (Measure.infinitePi U.law)).map ρ) := by
        rw [hρ.map_eq]
        exact hi.aestronglyMeasurable
      have he := integral_map hρ.measurable.aemeasurable hm
      rw [hρ.map_eq] at he
      exact he.symm

/-- Proved conditional composition: the exact expanded hlocal of OrderedAssembly. -/
theorem hlocal_of_parts (S : Construction P p μ)
    (h1 : H1 S) (h2 : H2 (F := F) S) (h3 : H3 (F := F) S) (h4 : H4 (F := F) S)
    (h5 : H5 (F := F) S) (h6 : H6 (F := F) S) (h7 : H7 (F := F) S) (h8 : H8 (F := F) S) :
    ∀ f : FlatFace μ, ∃ CTr ROut C₁ : ℝ, 0 ≤ C₁ ∧
      ∀ D : ℕ+, 1000*CTr ≤ (D : ℝ) → ROut ≤ 10*(D : ℝ) →
      ∀ η : ℝ, 0 < η → ∀ s : ℚ, 0 < s → (s : ℝ) < min η (1/10) →
      ∀ ε : ℝ, 0 < ε → (D : ℝ)*C₁*s < 1/4 → (D : ℝ)*ε < 1/4 →
      ∃ g : RoadGeometry f, g.s = s ∧
        ‖g.frame.symm (Pi.single 0 1)-f.a‖ < η ∧
        ‖g.frame.symm (Pi.single 1 1)-f.b‖ < η ∧
      ∀ C : ℝ, 0 < C → ∀ c₀ : ℝ, 0 < c₀ → ∃ q N : ℕ+,
      ∀ n : ℕ+, (q : ℕ) ∣ (n : ℕ) → N ≤ n →
      ∀ r : RoadPair P f g n, c₀ ≤ pairMean P f g n r →
        pairMean P f g n r ≤ 2*C*(n : ℝ)^initializationExponent p →
      ∃ U : PrivateField,
      ∃ RA : RoadWithInputRadius P n g.frame (Roads.directionA g) (CTr*(g.s : ℝ)) ROut U,
      ∃ RB : RoadWithInputRadius P n g.frame (Roads.directionB g) (CTr*(g.s : ℝ)) ROut U,
        (∀ i : ℤ, (∫ q, ruleSignedPeriod f.h q.1 (RA.rule q) i
          ∂P.prod (Measure.infinitePi U.law)) ≤ (C₁*(s : ℝ)+ε)*pairMean P f g n r) ∧
        (∀ i : ℤ, (∫ q, ruleSignedPeriod f.h q.1 (RB.rule q) i
          ∂P.prod (Measure.infinitePi U.law)) ≤ (C₁*(s : ℝ)+ε)*pairMean P f g n r) := by
  intro f
  let k := S.schedule.constants f
  refine ⟨k.CTr, k.ROut, k.C₁, h1.1 f, ?_⟩
  intro D hD hL η hη s hs hsη ε hε hsD hεD
  let t : Request k := ⟨D, hD, hL, η, hη, s, hs, hsη, ε, hε, hsD, hεD⟩
  let b := S.schedule.plan f t
  have hb := h1.2 f t
  refine ⟨b.g, hb.geometry_s, hb.near_a, hb.near_b, ?_⟩
  intro C hC c₀ hc₀
  refine ⟨(S.schedule.threshold f t C c₀ hC hc₀).1,
    (S.schedule.threshold f t C c₀ hC hc₀).2, ?_⟩
  intro n hn hnN r hrlo hrhi
  let I : Run P p S.schedule := ⟨f, t, C, c₀, hC, hc₀, n, hn, hnN, r, hrlo, hrhi⟩
  let v := S.fields I
  have hprimary := h5 I (h2 I).1
  obtain ⟨M, hM, hbounds⟩ := primaryBounds_of_parts S h1 h2 h3 h4 h5 I
  have hreplace := h6 I hprimary M hM hbounds
  have hcharge (o : Fin 2) (i : ℤ) : (∫ ω, v.charge M o i ω ∂I.Q F) ≤ k.C₁*s+ε := by
    rw [hreplace.stationary_mean o i]
    exact P10.replacement_integral_le (I.Q F) (v.Z o) (v.W M o) (v.charge M o)
      k.C₀ k.C₁ s b.ζ M k.Hstar k.Gstar k.Lstar b.δ k.CV b.Kδ b.M₀ ε
      (hbounds o) (flag_probability_le v o hprimary (P7.lower_bound_dyadicMenu hb.M₀_pos.le hM) hb.M₀_pos)
      hb.H_nonneg hb.coefficient_nonneg hb.failed_test_budget hb.lower_cap_budget hb.cap_error_budget
      (hreplace.replacement o)
  obtain ⟨U, ρ, hρ, henv, RA, RB, hRA, hRB⟩ := h7 I M hM
  let := U.sampleMeasurable
  refine ⟨U, RA, RB, ?_, ?_⟩
  · intro i
    rw [hRA, signed_mean_eq_world v U M 0 i ρ hρ henv (h8 I M hM 0 i).1,
      (h8 I M hM 0 i).2]
    exact (mul_le_mul_of_nonneg_left (hcharge 0 i) I.β_pos.le).trans_eq (mul_comm _ _)
  · intro i
    rw [hRB, signed_mean_eq_world v U M 1 i ρ hρ henv (h8 I M hM 1 i).1,
      (h8 I M hM 1 i).2]
    exact (mul_le_mul_of_nonneg_left (hcharge 1 i) I.β_pos.le).trans_eq (mul_comm _ _)

/-- CONDITIONAL contraction with exactly H1–H8 as extra mathematical
hypotheses about the displayed shared construction witnesses. -/
theorem contraction_property_of_parts
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hPF : IsIIDWeights P F)
    (p : ℝ) (hp : 1 < p) (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1/2 : ℝ≥0∞)) (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (S : Construction P p μ)
    (h1 : H1 S) (h2 : H2 (F := F) S) (h3 : H3 (F := F) S) (h4 : H4 (F := F) S)
    (h5 : H5 (F := F) S) (h6 : H6 (F := F) S) (h7 : H7 (F := F) S) (h8 : H8 (F := F) S) :
    ContractionProperty P μ :=
  P10.contractionProperty_of_uniform_local_construction P F hPF p hp hMoment hAtom μ hμ
    (hlocal_of_parts S h1 h2 h3 h4 h5 h6 h7 h8)

end AhlbergHoffman.Strict.R415.Integrator
