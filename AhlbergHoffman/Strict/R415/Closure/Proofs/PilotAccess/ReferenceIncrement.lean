/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess.RawEnvelope
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess.PeriodDefect
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess.MarkedErrors
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCorridors.CorridorGrid
import Mathlib.Tactic

/-! # Potential increments to the phased references

The network lemma at a phase template. Along a road the calibration defect has a primitive `Φ`
(`intervalDefect_eq_defectPrim`), nondecreasing on the calibration's event; so on a window of eleven
marked periods the centered potential oscillates by at most the raw window bound plus the eleven
period defects (`centeredPotential_osc`, `ae_osc`). Every comparison road meets every wall within `4`
of the nominal intersection on the tracking event (`ae_meet`, the corridor grid's argument), where
both centered potentials are that of the common vertex (`centeredPotential_meet`). So consecutive
marks of a road, and the comparison road of row `i` at mark `j` with the wall of column `j` at mark
`i`, have potential increments of mean at most `2(22β + 8n^α + 8μ_max)` (`potStep_mark`,
`potStep_cross`). A label and its phased reference are joined by at most `8R + 5` such steps
(`reference_increment_le`).
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess

open AhlbergHoffman.Strict.R415.Integrator AhlbergHoffman.Strict.R415.Recipes
  AhlbergHoffman.Strict.R415.Recipes.Access AhlbergHoffman.Strict.R415.Closure
  AhlbergHoffman.Strict.R415.Recipes.Integrator.Envelope AhlbergHoffman.Strict.Roads

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ} {F : Measure ℝ≥0} [IsProbabilityMeasure F]

/-! ### The defect primitive and the oscillation on a window -/

/-- The primitive of the calibration defect along a road. -/
def defectPrim (h : Plane →L[ℝ] ℝ) (B : Config → (ℤ × ℤ) → (ℤ × ℤ) → ℝ) (env : Config)
    (R : ParametrizedWalk) (t : ℝ) : ℝ :=
  P2.signedOccurrencePrimitive h env R t - centeredPotential h B env R t

theorem intervalDefect_eq_defectPrim (h : Plane →L[ℝ] ℝ) (B : Config → (ℤ × ℤ) → (ℤ × ℤ) → ℝ)
    (env : Config) (R : ParametrizedWalk) {u v : ℝ} (huv : u ≤ v) :
    intervalDefect B env R u v = defectPrim h B env R v - defectPrim h B env R u := by
  rw [← raw_sub_centeredPotential h B env R huv]
  simp only [P2.rawOccurrenceCost, defectPrim]
  ring

/-- **The oscillation of the centered potential on a window of marked periods.** -/
theorem centeredPotential_osc (h : Plane →L[ℝ] ℝ) (B : Config → (ℤ × ℤ) → (ℤ × ℤ) → ℝ)
    (env : Config) (R : ParametrizedWalk) (A : ℤ) (M : ℕ) (Bd : ℝ)
    (hraw : ∀ u v, R.1.2 u ∈ Icc (A : ℝ) ((A + M : ℤ) : ℝ) →
      R.1.2 v ∈ Icc (A : ℝ) ((A + M : ℤ) : ℝ) → |P2.rawOccurrenceCost h env R u v| ≤ Bd)
    (hD : ∀ u v, u ≤ v → 0 ≤ intervalDefect B env R u v) {x y : ℝ}
    (hx : R.1.2 x ∈ Icc (A : ℝ) ((A + M : ℤ) : ℝ)) (hy : R.1.2 y ∈ Icc (A : ℝ) ((A + M : ℤ) : ℝ)) :
    |centeredPotential h B env R x - centeredPotential h B env R y| ≤
      Bd + (defectPrim h B env R (cutParameter R ((A + M + 1 : ℤ) : ℝ)) -
        defectPrim h B env R (cutParameter R A)) := by
  have hc1 : ∀ z, R.1.2 z ∈ Icc (A : ℝ) ((A + M : ℤ) : ℝ) → cutParameter R A ≤ z :=
    fun z hz => (P1.cutParameter_le_iff R A z).mpr hz.1
  have hc2 : ∀ z, R.1.2 z ∈ Icc (A : ℝ) ((A + M : ℤ) : ℝ) →
      z ≤ cutParameter R ((A + M + 1 : ℤ) : ℝ) := by
    intro z hz
    refine le_of_lt ((P1.lt_cutParameter_iff R _ z).mpr ?_)
    have := hz.2
    push_cast at this ⊢
    linarith
  have key : ∀ x y, R.1.2 x ∈ Icc (A : ℝ) ((A + M : ℤ) : ℝ) →
      R.1.2 y ∈ Icc (A : ℝ) ((A + M : ℤ) : ℝ) → x ≤ y →
      |centeredPotential h B env R x - centeredPotential h B env R y| ≤
        Bd + (defectPrim h B env R (cutParameter R ((A + M + 1 : ℤ) : ℝ)) -
          defectPrim h B env R (cutParameter R A)) := by
    intro x y hx hy hxy
    have hQ := hraw x y hx hy
    have hraw_eq := raw_sub_centeredPotential h B env R hxy
    have hD1 := hD _ _ (hc1 x hx)
    have hD2 := hD _ _ (hc2 y hy)
    have hDxy := hD _ _ hxy
    rw [intervalDefect_eq_defectPrim h B env R (hc1 x hx)] at hD1
    rw [intervalDefect_eq_defectPrim h B env R (hc2 y hy)] at hD2
    rw [intervalDefect_eq_defectPrim h B env R hxy] at hDxy hraw_eq
    rw [abs_le] at hQ ⊢
    constructor <;> linarith [hQ.1, hQ.2]
  rcases le_total x y with hxy | hyx
  · exact key x y hx hy hxy
  · rw [abs_sub_comm]
    exact key y x hy hx hyx

theorem defectPrim_telescope (h : Plane →L[ℝ] ℝ) (B : Config → (ℤ × ℤ) → (ℤ × ℤ) → ℝ)
    (env : Config) (R : ParametrizedWalk) (A : ℤ) (M : ℕ) :
    defectPrim h B env R (cutParameter R ((A + M + 1 : ℤ) : ℝ)) -
        defectPrim h B env R (cutParameter R A) =
      ∑ k ∈ Finset.Icc A (A + M),
        intervalDefect B env R (cutParameter R k) (cutParameter R ((k + 1 : ℤ) : ℝ)) := by
  rw [← sum_Icc_telescope (fun k : ℤ => defectPrim h B env R (cutParameter R k)) (by omega)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [intervalDefect_eq_defectPrim h B env R
    (monotone_cutParameter R (by exact_mod_cast (show k ≤ k + 1 by omega)))]

/-- Two roads through a common vertex have the same centered potential there. -/
theorem centeredPotential_meet (h : Plane →L[ℝ] ℝ) (B : Config → (ℤ × ℤ) → (ℤ × ℤ) → ℝ)
    (env : Config) (R W : ParametrizedWalk) {a b : ℤ} (hab : R.1.1 a = W.1.1 b) :
    centeredPotential h B env R a = centeredPotential h B env W b := by
  unfold centeredPotential occurrencePotential
  rw [interpolateSequence_int, interpolateSequence_int, walkPoint_int, walkPoint_int, hab]

section Gauged

variable (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- The centered potential along a template road. -/
abbrev tPot (I : Run P p S) (o : Fin 2) (ℓ : RoadLabel) (σ : I.Ω) (t : ℝ) : ℝ :=
  centeredPotential I.f.h (Gauges.calibration hPF hp hMoment hμ I.f)
    (RealizedAccess.environment I o σ) (RealizedAccess.road I o ℓ σ) t

theorem potential_label_eq (I : Run P p S) (o : Fin 2) (ℓ : RoadLabel) (k : ℤ) (σ : I.Ω) :
    Gauges.potential hPF hp hMoment hμ I (RealizedAccess.label I o ℓ k) σ =
      tPot hPF hp hMoment hμ I o ℓ σ (cutParameter (RealizedAccess.road I o ℓ σ) k) :=
  PilotPrimary.potential_cut hPF hp hMoment hμ I (RealizedAccess.world o)
    (RealizedAccess.copy I o ℓ) k σ

/-- The random bound of a window of eleven marked periods starting at `A`. -/
def windowBoundFun (I : Run P p S) (o : Fin 2) (ℓ : RoadLabel)
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (A : ℤ) (ω : I.Ω) : ℝ :=
  templateBound I o ℓ π A 10 ω +
    ∑ k ∈ Finset.Icc A (A + (10 : ℕ)),
      RealizedAccess.envelopePeriodDefect hPF hp hMoment hμ I o ℓ k (withPhases I π ω)

theorem ae_defect_nonneg (I : Run P p S) (o : Fin 2)
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) :
    ∀ᵐ ω ∂I.Q F, ∀ (R : ParametrizedWalk) (u v : ℝ), u ≤ v →
      0 ≤ intervalDefect (Gauges.calibration hPF hp hMoment hμ I.f)
        (RealizedAccess.environment I o (withPhases I π ω)) R u v := by
  have hmp := Recipes.Integrator.measurePreserving_environment hPF I (RealizedAccess.world o)
  filter_upwards [hmp.quasiMeasurePreserving.ae
    (ae_all_intervalDefect_nonneg (Gauges.calibration_spec hPF hp hMoment hμ I.f))] with ω hω
  intro R u v huv
  have henv : RealizedAccess.environment I o (withPhases I π ω) =
      Gauges.environment I (RealizedAccess.world o) ω := environment_withPhases I _ _ π ω
  rw [henv]
  exact hω R u v huv

/-- **Oscillation of a template road's potential on a window of eleven marked periods.** -/
theorem ae_osc (I : Run P p S) (o : Fin 2) (ℓ : RoadLabel)
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (A : ℤ)
    (hn : roadRadius I 10 ≤ (I.n : ℝ)) :
    ∀ᵐ ω ∂I.Q F, ∀ x y : ℝ,
      (RealizedAccess.road I o ℓ (withPhases I π ω)).1.2 x ∈ Icc (A : ℝ) ((A + (10 : ℕ) : ℤ) : ℝ) →
      (RealizedAccess.road I o ℓ (withPhases I π ω)).1.2 y ∈ Icc (A : ℝ) ((A + (10 : ℕ) : ℤ) : ℝ) →
      |tPot hPF hp hMoment hμ I o ℓ (withPhases I π ω) x -
        tPot hPF hp hMoment hμ I o ℓ (withPhases I π ω) y| ≤
        windowBoundFun hPF hp hMoment hμ I o ℓ π A ω := by
  filter_upwards [ae_template_window_bound hPF I o ℓ π A 10 hn,
    ae_defect_nonneg hPF hp hMoment hμ I o π] with ω h1 h2
  intro x y hx hy
  have h := centeredPotential_osc I.f.h (Gauges.calibration hPF hp hMoment hμ I.f)
    (RealizedAccess.environment I o (withPhases I π ω)) (RealizedAccess.road I o ℓ (withPhases I π ω))
    A 10 (templateBound I o ℓ π A 10 ω) (fun u v hu hv => h1 u v hu hv) (h2 _) hx hy
  rw [defectPrim_telescope] at h
  exact h

theorem windowBoundFun_moments {q : ℝ} (hMI : MIAllPairsLower P μ q) (I : Run P p S)
    (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ)) {α : ℝ} (hα : chi q < α)
    (hα1 : α < 1) (hn : metricThreshold hMI I.plan 10 hα hα1 ≤ (I.n : ℕ)) (o : Fin 2)
    (ℓ : RoadLabel) (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (A : ℤ) :
    Integrable (windowBoundFun hPF hp hMoment hμ I o ℓ π A) (I.Q F) ∧
      ∫ ω, windowBoundFun hPF hp hMoment hμ I o ℓ π A ω ∂I.Q F ≤
        22 * I.β + 8 * (I.n : ℝ) ^ α + 8 * muMax μ := by
  obtain ⟨hTi, hTm⟩ := templateBound_moments hPF hMI I 10 hα hα1 hn o ℓ π A
  have hDi : ∀ k, Integrable (fun ω => RealizedAccess.envelopePeriodDefect hPF hp hMoment hμ I o ℓ k
      (withPhases I π ω)) (I.Q F) :=
    fun k => (period_defect_template_moments hPF hp hMoment hμ I hdiv o ℓ k π).1
  have hsum : Integrable (fun ω => ∑ k ∈ Finset.Icc A (A + (10 : ℕ)),
      RealizedAccess.envelopePeriodDefect hPF hp hMoment hμ I o ℓ k (withPhases I π ω)) (I.Q F) :=
    integrable_finsetSum _ fun k _ => hDi k
  refine ⟨hTi.add hsum, ?_⟩
  unfold windowBoundFun
  rw [integral_add hTi hsum, integral_finsetSum _ fun k _ => hDi k]
  have hcard : (Finset.Icc A (A + (10 : ℕ))).card = 11 := by
    rw [Int.card_Icc]
    omega
  have hD : ∑ k ∈ Finset.Icc A (A + (10 : ℕ)), ∫ ω, RealizedAccess.envelopePeriodDefect hPF hp
      hMoment hμ I o ℓ k (withPhases I π ω) ∂I.Q F ≤ 11 * I.β := by
    calc _ ≤ ∑ _k ∈ Finset.Icc A (A + (10 : ℕ)), I.β :=
          Finset.sum_le_sum fun k _ => (period_defect_template_moments hPF hp hMoment hμ I hdiv o ℓ
            k π).2.2
      _ = 11 * I.β := by rw [Finset.sum_const, hcard, nsmul_eq_mul]; norm_num
  have hT : ∫ ω, templateBound I o ℓ π A 10 ω ∂I.Q F ≤
      11 * I.β + 8 * (I.n : ℝ) ^ α + 8 * muMax μ := by
    have := hTm
    push_cast at this
    linarith
  linarith

/-! ### Meetings of comparison roads and walls -/

/-- **Every comparison road meets every wall near the nominal intersection** (the corridor grid's
meeting argument, `PilotCorridors.corridorGrid_valid_of`). -/
theorem ae_meet (hPF : IsIIDWeights P F) (I : Run P p S)
    (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ))
    (o : Fin 2) (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) :
    ∀ᵐ ω ∂I.Q F, ∀ kA jB : ℤ, ∃ a b, P1.windowMeeting ((jB : ℝ) - 4) ((jB : ℝ) + 4)
      ((kA : ℝ) - PilotCorridors.wallFraction I o π jB - 4)
      ((kA : ℝ) - PilotCorridors.wallFraction I o π jB + 4)
      (RealizedAccess.road I o ⟨0, kA⟩ (withPhases I π ω),
        RealizedAccess.road I o ⟨1, jB⟩ (withPhases I π ω)) a b := by
  have h := Recipes.Primary.phaseExact_of_dvd I hdiv o
  have hn : (0 : ℝ) < (I.n : ℝ) := by exact_mod_cast I.n.pos
  have hs0 : 0 ≤ Recipes.Primary.slope I := Recipes.Primary.slope_nonneg I
  have hs1 : Recipes.Primary.slope I < 1 / 4 := Deterministic.Slots.geometry_s_lt_real I.plan.g
  have hδ : (1 + Recipes.Primary.slope I) * (8 * (Recipes.Primary.slope I / 1000)) ≤ 4 := by
    nlinarith
  filter_upwards [PilotCorridors.ae_comparison_tracking I hPF o π,
    PilotCorridors.ae_phasedWall_tracking I hPF o h π] with ω hA hW
  intro kA jB
  obtain ⟨a, b, hab⟩ := (Deterministic.Slots.spareMeetings_of_sourceTracking
    (Recipes.Primary.geometry I o) (RealizedAccess.road I o ⟨0, kA⟩ (withPhases I π ω))
    (fun j => PilotCorridors.phasedWall I o π j ω) (I.n : ℝ) (Recipes.Primary.slope I / 1000)
    (kA : ℝ) hn (fun j => (j : ℝ) * Recipes.Primary.slope I + PilotCorridors.wallFraction I o π j)
    (hA kA) hW).nonempty jB
  rw [Recipes.Primary.geometry_s_real, abs_of_nonneg hs0] at hab
  refine ⟨a, b, ?_⟩
  rw [PilotCorridors.road_wall_withPhases]
  exact PilotCorridors.windowMeeting_mono hab (by linarith) (by linarith) (by linarith)
    (by linarith)

theorem wallFraction_mem (I : Run P p S) (o : Fin 2)
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (j : ℤ) :
    0 ≤ PilotCorridors.wallFraction I o π j ∧ PilotCorridors.wallFraction I o π j < 1 :=
  phaseFraction_mem I _

/-! ### Chains of potential increments -/

/-- At the template `π`, the potential increment from `l` to `l'` is integrable with mean absolute
value at most `n · K`. -/
def PotChain (I : Run P p S) (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (K : ℝ)
    (n : ℕ) (l l' : I.Λ) : Prop :=
  Integrable (fun ω => Gauges.potential hPF hp hMoment hμ I l' (withPhases I π ω) -
      Gauges.potential hPF hp hMoment hμ I l (withPhases I π ω)) (I.Q F) ∧
    (∫ ω, |Gauges.potential hPF hp hMoment hμ I l' (withPhases I π ω) -
      Gauges.potential hPF hp hMoment hμ I l (withPhases I π ω)| ∂I.Q F) ≤ n * K

variable (I : Run P p S) (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (K : ℝ)

theorem potChain_self (l : I.Λ) : PotChain hPF hp hMoment hμ I π K 0 l l := by
  refine ⟨by simp only [sub_self]; exact integrable_zero _ _ _, ?_⟩
  simp

theorem potChain_trans {n n' : ℕ} {l m l' : I.Λ} (h1 : PotChain hPF hp hMoment hμ I π K n l m)
    (h2 : PotChain hPF hp hMoment hμ I π K n' m l') :
    PotChain hPF hp hMoment hμ I π K (n + n') l l' := by
  have he : (fun ω => Gauges.potential hPF hp hMoment hμ I l' (withPhases I π ω) -
      Gauges.potential hPF hp hMoment hμ I l (withPhases I π ω)) =
      fun ω => (Gauges.potential hPF hp hMoment hμ I m (withPhases I π ω) -
        Gauges.potential hPF hp hMoment hμ I l (withPhases I π ω)) +
        (Gauges.potential hPF hp hMoment hμ I l' (withPhases I π ω) -
          Gauges.potential hPF hp hMoment hμ I m (withPhases I π ω)) := by
    funext ω
    ring
  have hi : Integrable (fun ω => Gauges.potential hPF hp hMoment hμ I l' (withPhases I π ω) -
      Gauges.potential hPF hp hMoment hμ I l (withPhases I π ω)) (I.Q F) := by
    rw [he]
    exact h1.1.add h2.1
  refine ⟨hi, ?_⟩
  calc (∫ ω, |Gauges.potential hPF hp hMoment hμ I l' (withPhases I π ω) -
        Gauges.potential hPF hp hMoment hμ I l (withPhases I π ω)| ∂I.Q F)
      ≤ ∫ ω, (|Gauges.potential hPF hp hMoment hμ I m (withPhases I π ω) -
          Gauges.potential hPF hp hMoment hμ I l (withPhases I π ω)| +
        |Gauges.potential hPF hp hMoment hμ I l' (withPhases I π ω) -
          Gauges.potential hPF hp hMoment hμ I m (withPhases I π ω)|) ∂I.Q F := by
        refine integral_mono hi.abs (h1.1.abs.add h2.1.abs) fun ω => ?_
        have := abs_add_le (Gauges.potential hPF hp hMoment hμ I m (withPhases I π ω) -
          Gauges.potential hPF hp hMoment hμ I l (withPhases I π ω))
          (Gauges.potential hPF hp hMoment hμ I l' (withPhases I π ω) -
            Gauges.potential hPF hp hMoment hμ I m (withPhases I π ω))
        simp only at this ⊢
        rw [show Gauges.potential hPF hp hMoment hμ I l' (withPhases I π ω) -
            Gauges.potential hPF hp hMoment hμ I l (withPhases I π ω) =
          (Gauges.potential hPF hp hMoment hμ I m (withPhases I π ω) -
            Gauges.potential hPF hp hMoment hμ I l (withPhases I π ω)) +
          (Gauges.potential hPF hp hMoment hμ I l' (withPhases I π ω) -
            Gauges.potential hPF hp hMoment hμ I m (withPhases I π ω)) by ring]
        exact this
    _ = _ := integral_add h1.1.abs h2.1.abs
    _ ≤ n * K + n' * K := add_le_add h1.2 h2.2
    _ = ((n + n' : ℕ) : ℝ) * K := by push_cast; ring

theorem potChain_symm {n : ℕ} {l l' : I.Λ} (h : PotChain hPF hp hMoment hμ I π K n l l') :
    PotChain hPF hp hMoment hμ I π K n l' l := by
  have he : (fun ω => Gauges.potential hPF hp hMoment hμ I l (withPhases I π ω) -
      Gauges.potential hPF hp hMoment hμ I l' (withPhases I π ω)) =
      fun ω => -(Gauges.potential hPF hp hMoment hμ I l' (withPhases I π ω) -
        Gauges.potential hPF hp hMoment hμ I l (withPhases I π ω)) := by
    funext ω
    ring
  have ha : (fun ω => |Gauges.potential hPF hp hMoment hμ I l (withPhases I π ω) -
      Gauges.potential hPF hp hMoment hμ I l' (withPhases I π ω)|) =
      fun ω => |Gauges.potential hPF hp hMoment hμ I l' (withPhases I π ω) -
        Gauges.potential hPF hp hMoment hμ I l (withPhases I π ω)| := by
    funext ω
    exact abs_sub_comm _ _
  refine ⟨by rw [he]; exact h.1.neg, ?_⟩
  rw [ha]
  exact h.2

theorem potChain_mono {n n' : ℕ} {l l' : I.Λ} (h : PotChain hPF hp hMoment hμ I π K n l l')
    (hn : n ≤ n') (hK : 0 ≤ K) : PotChain hPF hp hMoment hμ I π K n' l l' :=
  ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hK)⟩

theorem potChain_steps (f : ℤ → I.Λ) (hf : ∀ t, PotChain hPF hp hMoment hμ I π K 1 (f t) (f (t + 1)))
    (k k' : ℤ) : PotChain hPF hp hMoment hμ I π K (k' - k).natAbs (f k) (f k') := by
  have hup : ∀ (j : ℤ) (n : ℕ), PotChain hPF hp hMoment hμ I π K n (f j) (f (j + n)) := by
    intro j n
    induction n with
    | zero => simpa using potChain_self hPF hp hMoment hμ I π K (f j)
    | succ n ih =>
      have h := potChain_trans hPF hp hMoment hμ I π K ih (hf (j + n))
      rwa [Nat.cast_succ, ← add_assoc]
  rcases le_total k k' with hkk | hkk
  · have h := hup k (k' - k).toNat
    rw [show k + ((k' - k).toNat : ℤ) = k' by omega] at h
    rwa [show (k' - k).natAbs = (k' - k).toNat by omega]
  · have h := potChain_symm hPF hp hMoment hμ I π K (hup k' (k - k').toNat)
    rw [show k' + ((k - k').toNat : ℤ) = k by omega] at h
    rwa [show (k' - k).natAbs = (k - k').toNat by omega]

/-! ### The two kinds of steps -/

/-- The step budget. -/
def potStepK (α : ℝ) : ℝ := 2 * (22 * I.β + 8 * (I.n : ℝ) ^ α + 8 * muMax μ)

theorem potStepK_nonneg (α : ℝ) : 0 ≤ potStepK I α := by
  unfold potStepK
  have := I.β_pos.le
  have := AllPairs.muMax_nonneg μ
  have : 0 ≤ (I.n : ℝ) ^ α := Real.rpow_nonneg (Nat.cast_nonneg _) _
  positivity

variable {q : ℝ} (hMI : MIAllPairsLower P μ q)
  (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ)) {α : ℝ} (hα : chi q < α)
  (hα1 : α < 1) (hn1 : metricThreshold hMI I.plan 10 hα hα1 ≤ (I.n : ℕ))
  (hn2 : roadRadius I 10 ≤ (I.n : ℝ))

include hMI hdiv hn1 hn2 in
/-- **A step between consecutive marks of a road.** -/
theorem potStep_mark (o : Fin 2) (ℓ : RoadLabel) (t : ℤ) :
    PotChain hPF hp hMoment hμ I π (potStepK I α) 1 (RealizedAccess.label I o ℓ t)
      (RealizedAccess.label I o ℓ (t + 1)) := by
  obtain ⟨hWi, hWm⟩ := windowBoundFun_moments hPF hp hMoment hμ hMI I hdiv hα hα1 hn1 o ℓ π (t - 4)
  refine ⟨(integrable_potential_withPhases hPF hp hMoment hμ I π _).sub
    (integrable_potential_withPhases hPF hp hMoment hμ I π _), ?_⟩
  have hbd : ∀ᵐ ω ∂I.Q F, |Gauges.potential hPF hp hMoment hμ I (RealizedAccess.label I o ℓ (t + 1))
      (withPhases I π ω) - Gauges.potential hPF hp hMoment hμ I (RealizedAccess.label I o ℓ t)
        (withPhases I π ω)| ≤ windowBoundFun hPF hp hMoment hμ I o ℓ π (t - 4) ω := by
    filter_upwards [ae_osc hPF hp hMoment hμ I o ℓ π (t - 4) hn2] with ω hω
    rw [potential_label_eq, potential_label_eq]
    refine hω _ _ ?_ ?_
    · rw [P1.clock_cutParameter]
      constructor <;> push_cast <;> linarith
    · rw [P1.clock_cutParameter]
      constructor <;> push_cast <;> linarith
  calc _ ≤ ∫ ω, windowBoundFun hPF hp hMoment hμ I o ℓ π (t - 4) ω ∂I.Q F :=
        integral_mono_ae (((integrable_potential_withPhases hPF hp hMoment hμ I π _).sub
          (integrable_potential_withPhases hPF hp hMoment hμ I π _)).abs) hWi hbd
    _ ≤ 22 * I.β + 8 * (I.n : ℝ) ^ α + 8 * muMax μ := hWm
    _ ≤ ((1 : ℕ) : ℝ) * potStepK I α := by
        unfold potStepK
        have := I.β_pos.le
        have := AllPairs.muMax_nonneg μ
        have : 0 ≤ (I.n : ℝ) ^ α := Real.rpow_nonneg (Nat.cast_nonneg _) _
        push_cast
        linarith

include hMI hdiv hn1 hn2 in
/-- **The crossing step**: comparison road `i` at mark `j` and wall `j` at mark `i`. -/
theorem potStep_cross (o : Fin 2) (i j : ℤ) :
    PotChain hPF hp hMoment hμ I π (potStepK I α) 1 (RealizedAccess.label I o ⟨0, i⟩ j)
      (RealizedAccess.label I o ⟨1, j⟩ i) := by
  obtain ⟨hWi, hWm⟩ := windowBoundFun_moments hPF hp hMoment hμ hMI I hdiv hα hα1 hn1 o ⟨1, j⟩ π
    (i - 5)
  obtain ⟨hCi, hCm⟩ := windowBoundFun_moments hPF hp hMoment hμ hMI I hdiv hα hα1 hn1 o ⟨0, i⟩ π
    (j - 5)
  have hdi := (integrable_potential_withPhases hPF hp hMoment hμ I π
    (RealizedAccess.label I o ⟨1, j⟩ i)).sub
    (integrable_potential_withPhases hPF hp hMoment hμ I π (RealizedAccess.label I o ⟨0, i⟩ j))
  refine ⟨hdi, ?_⟩
  have hbd : ∀ᵐ ω ∂I.Q F, |Gauges.potential hPF hp hMoment hμ I (RealizedAccess.label I o ⟨1, j⟩ i)
      (withPhases I π ω) - Gauges.potential hPF hp hMoment hμ I (RealizedAccess.label I o ⟨0, i⟩ j)
        (withPhases I π ω)| ≤ windowBoundFun hPF hp hMoment hμ I o ⟨1, j⟩ π (i - 5) ω +
          windowBoundFun hPF hp hMoment hμ I o ⟨0, i⟩ π (j - 5) ω := by
    filter_upwards [ae_meet hPF I hdiv o π, ae_osc hPF hp hMoment hμ I o ⟨1, j⟩ π (i - 5) hn2,
      ae_osc hPF hp hMoment hμ I o ⟨0, i⟩ π (j - 5) hn2] with ω hm hW hC
    obtain ⟨a, b, ha1, ha2, hb1, hb2, hab⟩ := hm i j
    obtain ⟨hφ0, hφ1⟩ := wallFraction_mem I o π j
    rw [potential_label_eq, potential_label_eq]
    have hmeet := centeredPotential_meet I.f.h (Gauges.calibration hPF hp hMoment hμ I.f)
      (RealizedAccess.environment I o (withPhases I π ω))
      (RealizedAccess.road I o ⟨0, i⟩ (withPhases I π ω))
      (RealizedAccess.road I o ⟨1, j⟩ (withPhases I π ω)) hab
    have h1 := hW (cutParameter (RealizedAccess.road I o ⟨1, j⟩ (withPhases I π ω)) i) b
      (by rw [P1.clock_cutParameter]; constructor <;> push_cast <;> linarith)
      (by constructor <;> push_cast <;> linarith)
    have h2 := hC a (cutParameter (RealizedAccess.road I o ⟨0, i⟩ (withPhases I π ω)) j)
      (by constructor <;> push_cast <;> linarith)
      (by rw [P1.clock_cutParameter]; constructor <;> push_cast <;> linarith)
    have hsplit : tPot hPF hp hMoment hμ I o ⟨1, j⟩ (withPhases I π ω)
          (cutParameter (RealizedAccess.road I o ⟨1, j⟩ (withPhases I π ω)) i) -
        tPot hPF hp hMoment hμ I o ⟨0, i⟩ (withPhases I π ω)
          (cutParameter (RealizedAccess.road I o ⟨0, i⟩ (withPhases I π ω)) j) =
        (tPot hPF hp hMoment hμ I o ⟨1, j⟩ (withPhases I π ω)
            (cutParameter (RealizedAccess.road I o ⟨1, j⟩ (withPhases I π ω)) i) -
          tPot hPF hp hMoment hμ I o ⟨1, j⟩ (withPhases I π ω) b) +
        (tPot hPF hp hMoment hμ I o ⟨0, i⟩ (withPhases I π ω) a -
          tPot hPF hp hMoment hμ I o ⟨0, i⟩ (withPhases I π ω)
            (cutParameter (RealizedAccess.road I o ⟨0, i⟩ (withPhases I π ω)) j)) := by
      simp only [tPot] at hmeet ⊢
      rw [hmeet]
      ring
    rw [hsplit]
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  calc _ ≤ ∫ ω, (windowBoundFun hPF hp hMoment hμ I o ⟨1, j⟩ π (i - 5) ω +
          windowBoundFun hPF hp hMoment hμ I o ⟨0, i⟩ π (j - 5) ω) ∂I.Q F :=
        integral_mono_ae hdi.abs (hWi.add hCi) hbd
    _ = (∫ ω, windowBoundFun hPF hp hMoment hμ I o ⟨1, j⟩ π (i - 5) ω ∂I.Q F) +
          ∫ ω, windowBoundFun hPF hp hMoment hμ I o ⟨0, i⟩ π (j - 5) ω ∂I.Q F :=
        integral_add hWi hCi
    _ ≤ ((1 : ℕ) : ℝ) * potStepK I α := by
        unfold potStepK
        push_cast
        linarith

include hdiv in
/-- The phased reference at a template is a wall label. -/
theorem phasedReference_template (o : Fin 2) (a : Fin (I.plan.phaseSize : ℕ)) (y : ℤ × ℤ)
    (ω : I.Ω) :
    Improvement.phasedReference I (RealizedAccess.world o) a y (withPhases I π ω) =
      RealizedAccess.label I o ⟨1, y.1⟩
        ⌈(y.2 : ℝ) + Gauges.phaseFraction I a - PilotCorridors.wallFraction I o π y.1 - 1 / 2⌉ := by
  have hstart : Gauges.absoluteStartColumn I (RealizedAccess.world o) = 0 :=
    Gauges.absoluteStartColumn_worldKey_zero I _ o
  have hY : (Gauges.meshPoint I (RealizedAccess.world o) (toPlane (Gauges.displacement I
      (Gauges.wallCopy I (RealizedAccess.world o) y.1) (withPhases I π ω)))).2 =
      PilotCorridors.wallFraction I o π y.1 := by
    rw [meshPoint_world]
    have hd : meshV I o (toPlane (Gauges.displacement I (Gauges.wallCopy I (RealizedAccess.world o) y.1)
        (withPhases I π ω))) = (y.1 : ℝ) • Pi.single 0 1 + Gauges.phaseFraction I
          (Gauges.phase I (Gauges.wallCopy I (RealizedAccess.world o) y.1) (withPhases I π ω)) •
            Pi.single 1 1 :=
      meshV_wallPhaseOrigin I hdiv o y.1 _
    simp only [hd, phase_withPhases, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ne_eq,
      one_ne_zero, not_false_eq_true, Pi.single_eq_of_ne, Pi.single_eq_same, mul_zero, mul_one,
      zero_add]
    rfl
  simp only [Improvement.phasedReference, hstart, add_zero, hY, RealizedAccess.label,
    copy_of_family_eq I o ⟨1, y.1⟩ rfl]

include hdiv in
theorem registration_label_wall (o : Fin 2) (a : Fin (I.plan.phaseSize : ℕ)) (j k : ℤ)
    (ω : I.Ω) :
    Improvement.phasedRegistration I a (RealizedAccess.label I o ⟨1, j⟩ k) (withPhases I π ω) =
      (j, ⌈PilotCorridors.wallFraction I o π j + (k : ℝ) - Gauges.phaseFraction I a - 1 / 2⌉) := by
  rw [label_wall I o ⟨1, j⟩ rfl k]
  refine (registration_wall I hdiv a o j k (withPhases I π ω)).trans ?_
  rw [phase_withPhases]
  rfl

theorem registration_label_comp (o : Fin 2) (a : Fin (I.plan.phaseSize : ℕ)) (i k : ℤ)
    (ω : I.Ω) :
    Improvement.phasedRegistration I a (RealizedAccess.label I o ⟨0, i⟩ k) (withPhases I π ω) =
      (k, ⌈(i : ℝ) - Gauges.phaseFraction I a - 1 / 2⌉) := by
  rw [label_comp I o ⟨0, i⟩ (show (0 : Fin 2) ≠ 1 by decide) k, registration_comp I a o i k _]

theorem ceil_bounds (r : ℝ) (x : ℤ) (h1 : (x : ℝ) - 3 / 2 < r) (h2 : r ≤ (x : ℝ) + 1) :
    x - 1 ≤ ⌈r⌉ ∧ ⌈r⌉ ≤ x + 1 := by
  constructor
  · exact Int.le_ceil_iff.mpr (by push_cast; linarith)
  · exact Int.ceil_le.mpr (by push_cast; linarith)

include hMI hdiv hn1 hn2 in
/-- **The chain from a label to its phased reference.** -/
theorem reference_increment_chain (o : Fin 2) (ℓ : RoadLabel) (k : ℤ)
    (a : Fin (I.plan.phaseSize : ℕ)) :
    ∃ y : ℤ × ℤ, ∃ kr : ℤ, (∀ ω, Improvement.phasedReference I (RealizedAccess.world o) a
        (Improvement.phasedRegistration I a (RealizedAccess.label I o ℓ k) (withPhases I π ω) +
          (4 * ((Improvement.phasedRadius I : ℕ) : ℤ), 4 * ((Improvement.phasedRadius I : ℕ) : ℤ)))
        (withPhases I π ω) = RealizedAccess.label I o ⟨1, y.1⟩ kr) ∧
      PotChain hPF hp hMoment hμ I π (potStepK I α) (8 * Improvement.phasedRadius I + 5)
        (RealizedAccess.label I o ℓ k) (RealizedAccess.label I o ⟨1, y.1⟩ kr) := by
  set R : ℕ := Improvement.phasedRadius I with hR
  have hφa := phaseFraction_mem I a
  have hK := potStepK_nonneg I α
  have mark := fun (ℓ' : RoadLabel) => potChain_steps hPF hp hMoment hμ I π (potStepK I α)
    (fun t => RealizedAccess.label I o ℓ' t)
    (fun t => potStep_mark hPF hp hMoment hμ I π hMI hdiv hα hα1 hn1 hn2 o ℓ' t)
  obtain ⟨f, i⟩ := ℓ
  by_cases hf : f = 1
  · subst hf
    set r2 := ⌈PilotCorridors.wallFraction I o π i + (k : ℝ) - Gauges.phaseFraction I a - 1 / 2⌉
      with hr2
    set kr := ⌈((r2 + 4 * (R : ℤ) : ℤ) : ℝ) + Gauges.phaseFraction I a -
      PilotCorridors.wallFraction I o π (i + 4 * (R : ℤ)) - 1 / 2⌉ with hkr
    refine ⟨(i + 4 * (R : ℤ), r2 + 4 * (R : ℤ)), kr, fun ω => ?_, ?_⟩
    · rw [registration_label_wall I π hdiv o a i k ω, phasedReference_template I π hdiv o a]
      rfl
    · obtain ⟨hw0, hw1⟩ := wallFraction_mem I o π i
      obtain ⟨hv0, hv1⟩ := wallFraction_mem I o π (i + 4 * (R : ℤ))
      have hb1 := ceil_bounds (PilotCorridors.wallFraction I o π i + (k : ℝ) -
        Gauges.phaseFraction I a - 1 / 2) k (by linarith [hφa.1, hφa.2])
        (by linarith [hφa.1, hφa.2])
      rw [← hr2] at hb1
      have hb2 := ceil_bounds (((r2 + 4 * (R : ℤ) : ℤ) : ℝ) + Gauges.phaseFraction I a -
        PilotCorridors.wallFraction I o π (i + 4 * (R : ℤ)) - 1 / 2) (r2 + 4 * (R : ℤ))
        (by linarith [hφa.1, hφa.2]) (by linarith [hφa.1, hφa.2])
      rw [← hkr] at hb2
      have c1 := mark ⟨1, i⟩ k kr
      have c2 := potChain_symm hPF hp hMoment hμ I π (potStepK I α)
        (potStep_cross hPF hp hMoment hμ I π hMI hdiv hα hα1 hn1 hn2 o kr i)
      have c3 := mark ⟨0, kr⟩ i (i + 4 * (R : ℤ))
      have c4 := potStep_cross hPF hp hMoment hμ I π hMI hdiv hα hα1 hn1 hn2 o kr
        (i + 4 * (R : ℤ))
      refine potChain_mono hPF hp hMoment hμ I π (potStepK I α)
        (potChain_trans hPF hp hMoment hμ I π (potStepK I α)
          (potChain_trans hPF hp hMoment hμ I π (potStepK I α)
            (potChain_trans hPF hp hMoment hμ I π (potStepK I α) c1 c2) c3) c4) ?_ hK
      have e3 : (i + 4 * (R : ℤ) - i).natAbs = 4 * R := by omega
      rw [e3]
      omega
  · have hf0 : f = 0 := fin_two_eq_zero_of_ne_one hf
    subst hf0
    set r2 := ⌈(i : ℝ) - Gauges.phaseFraction I a - 1 / 2⌉ with hr2
    set kr := ⌈((r2 + 4 * (R : ℤ) : ℤ) : ℝ) + Gauges.phaseFraction I a -
      PilotCorridors.wallFraction I o π (k + 4 * (R : ℤ)) - 1 / 2⌉ with hkr
    refine ⟨(k + 4 * (R : ℤ), r2 + 4 * (R : ℤ)), kr, fun ω => ?_, ?_⟩
    · rw [registration_label_comp I π o a i k ω, phasedReference_template I π hdiv o a]
      rfl
    · obtain ⟨hv0, hv1⟩ := wallFraction_mem I o π (k + 4 * (R : ℤ))
      have hb1 := ceil_bounds ((i : ℝ) - Gauges.phaseFraction I a - 1 / 2) i
        (by linarith [hφa.1, hφa.2]) (by linarith [hφa.1, hφa.2])
      rw [← hr2] at hb1
      have hb2 := ceil_bounds (((r2 + 4 * (R : ℤ) : ℤ) : ℝ) + Gauges.phaseFraction I a -
        PilotCorridors.wallFraction I o π (k + 4 * (R : ℤ)) - 1 / 2) (r2 + 4 * (R : ℤ))
        (by linarith [hφa.1, hφa.2]) (by linarith [hφa.1, hφa.2])
      rw [← hkr] at hb2
      have c1 := mark ⟨0, i⟩ k (k + 4 * (R : ℤ))
      have c2 := potStep_cross hPF hp hMoment hμ I π hMI hdiv hα hα1 hn1 hn2 o i
        (k + 4 * (R : ℤ))
      have c3 := mark ⟨1, k + 4 * (R : ℤ)⟩ i kr
      refine potChain_mono hPF hp hMoment hμ I π (potStepK I α)
        (potChain_trans hPF hp hMoment hμ I π (potStepK I α)
          (potChain_trans hPF hp hMoment hμ I π (potStepK I α) c1 c2) c3) ?_ hK
      have e1 : (k + 4 * (R : ℤ) - k).natAbs = 4 * R := by omega
      rw [e1]
      omega

include hMI hdiv hn1 hn2 in
/-- **O012c2 (helper), for one run.** -/
theorem reference_increment_le (o : Fin 2) (ℓ : RoadLabel) (k : ℤ)
    (a : Fin (I.plan.phaseSize : ℕ)) :
    Integrable (fun ω => Gauges.potential hPF hp hMoment hμ I (RealizedAccess.label I o ℓ k)
        (withPhases I π ω) - Gauges.potential hPF hp hMoment hμ I
          (Improvement.phasedReference I (RealizedAccess.world o) a
            (Improvement.phasedRegistration I a (RealizedAccess.label I o ℓ k) (withPhases I π ω) +
              (4 * ((Improvement.phasedRadius I : ℕ) : ℤ),
                4 * ((Improvement.phasedRadius I : ℕ) : ℤ)))
            (withPhases I π ω)) (withPhases I π ω)) (I.Q F) ∧
      ∫ ω, |Gauges.potential hPF hp hMoment hμ I (RealizedAccess.label I o ℓ k) (withPhases I π ω) -
          Gauges.potential hPF hp hMoment hμ I
            (Improvement.phasedReference I (RealizedAccess.world o) a
              (Improvement.phasedRegistration I a (RealizedAccess.label I o ℓ k) (withPhases I π ω) +
                (4 * ((Improvement.phasedRadius I : ℕ) : ℤ),
                  4 * ((Improvement.phasedRadius I : ℕ) : ℤ)))
              (withPhases I π ω)) (withPhases I π ω)| ∂I.Q F ≤
        (8 * (Improvement.phasedRadius I : ℝ) + 5) * potStepK I α := by
  obtain ⟨y, kr, hy, hc⟩ := reference_increment_chain hPF hp hMoment hμ I π hMI hdiv hα hα1 hn1 hn2
    o ℓ k a
  have hfun : (fun ω => Gauges.potential hPF hp hMoment hμ I (RealizedAccess.label I o ℓ k)
      (withPhases I π ω) - Gauges.potential hPF hp hMoment hμ I
        (Improvement.phasedReference I (RealizedAccess.world o) a
          (Improvement.phasedRegistration I a (RealizedAccess.label I o ℓ k) (withPhases I π ω) +
            (4 * ((Improvement.phasedRadius I : ℕ) : ℤ),
              4 * ((Improvement.phasedRadius I : ℕ) : ℤ)))
          (withPhases I π ω)) (withPhases I π ω)) =
      fun ω => -(Gauges.potential hPF hp hMoment hμ I (RealizedAccess.label I o ⟨1, y.1⟩ kr)
        (withPhases I π ω) - Gauges.potential hPF hp hMoment hμ I (RealizedAccess.label I o ℓ k)
          (withPhases I π ω)) := by
    funext ω
    rw [hy ω]
    ring
  have habs : (fun ω => |Gauges.potential hPF hp hMoment hμ I (RealizedAccess.label I o ℓ k)
      (withPhases I π ω) - Gauges.potential hPF hp hMoment hμ I
        (Improvement.phasedReference I (RealizedAccess.world o) a
          (Improvement.phasedRegistration I a (RealizedAccess.label I o ℓ k) (withPhases I π ω) +
            (4 * ((Improvement.phasedRadius I : ℕ) : ℤ),
              4 * ((Improvement.phasedRadius I : ℕ) : ℤ)))
          (withPhases I π ω)) (withPhases I π ω)|) =
      fun ω => |Gauges.potential hPF hp hMoment hμ I (RealizedAccess.label I o ⟨1, y.1⟩ kr)
        (withPhases I π ω) - Gauges.potential hPF hp hMoment hμ I (RealizedAccess.label I o ℓ k)
          (withPhases I π ω)| := by
    funext ω
    rw [hy ω, abs_sub_comm]
  refine ⟨by rw [hfun]; exact hc.1.neg, ?_⟩
  rw [habs]
  have h := hc.2
  push_cast at h
  exact h

end Gauged

section Packaged

variable (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- **O012c2 (helper).** The potential increments to the phased references have mean at most
`C (β + n^α)`, past a threshold chosen from the plan, uniformly in the template, label and mesh. -/
theorem reference_increment_mean' {q : ℝ} (hq : 1 < q) (hMI : MIAllPairsLower P μ q) (H : ℕ)
    {α : ℝ} (hα : chi q < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : (f : FlatFace μ) → Plan f → ℝ → ℕ,
      ∀ (S' : Schedule μ) (I : Run P p S'), I.plan.H = H →
        PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ) → N I.f I.plan I.C ≤ (I.n : ℕ) →
        ∀ (o : Fin 2) (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (ℓ : RoadLabel) (k : ℤ)
          (a : Fin (I.plan.phaseSize : ℕ)),
          Integrable (fun ω => Gauges.potential hPF hp hMoment hμ I (RealizedAccess.label I o ℓ k)
              (withPhases I π ω) - Gauges.potential hPF hp hMoment hμ I
                (Improvement.phasedReference I (RealizedAccess.world o) a
                  (Improvement.phasedRegistration I a (RealizedAccess.label I o ℓ k)
                      (withPhases I π ω) +
                    (4 * ((Improvement.phasedRadius I : ℕ) : ℤ),
                      4 * ((Improvement.phasedRadius I : ℕ) : ℤ)))
                  (withPhases I π ω)) (withPhases I π ω)) (I.Q F) ∧
          ∫ ω, |Gauges.potential hPF hp hMoment hμ I (RealizedAccess.label I o ℓ k)
              (withPhases I π ω) - Gauges.potential hPF hp hMoment hμ I
                (Improvement.phasedReference I (RealizedAccess.world o) a
                  (Improvement.phasedRegistration I a (RealizedAccess.label I o ℓ k)
                      (withPhases I π ω) +
                    (4 * ((Improvement.phasedRadius I : ℕ) : ℤ),
                      4 * ((Improvement.phasedRadius I : ℕ) : ℤ)))
                  (withPhases I π ω)) (withPhases I π ω)| ∂I.Q F ≤
            C * (I.β + ((I.n : ℕ) : ℝ) ^ α) := by
  have hα0 : 0 < α := lt_trans (by unfold chi; exact div_pos (by norm_num) (by linarith)) hα
  have hmu := AllPairs.muMax_nonneg μ
  refine ⟨(8 * ((8 * (H + 3) + 20 : ℕ) : ℝ) + 5) * (2 * (30 + 8 * muMax μ)),
    mul_pos (by positivity) (by linarith),
    fun _ b _ => max (metricThreshold hMI b 10 hα hα1) ⌈planRadius b 10⌉₊, ?_⟩
  intro S' I hH hdiv hN o π ℓ k a
  obtain ⟨h1, h2⟩ := reference_increment_le hPF hp hMoment hμ I π hMI hdiv hα hα1
    ((le_max_left _ _).trans hN) (Nat.ceil_le.mp ((le_max_right _ _).trans hN)) o ℓ k a
  refine ⟨h1, h2.trans ?_⟩
  have hR : (Improvement.phasedRadius I : ℝ) = ((8 * (H + 3) + 20 : ℕ) : ℝ) := by
    simp [Improvement.phasedRadius, hH]
  have hn1 : (1 : ℝ) ≤ ((I.n : ℕ) : ℝ) := by exact_mod_cast I.n.pos
  have hpow : 1 ≤ ((I.n : ℕ) : ℝ) ^ α := Real.one_le_rpow hn1 hα0.le
  have hβ := I.β_pos.le
  have hRpos : (0 : ℝ) ≤ 8 * ((8 * (H + 3) + 20 : ℕ) : ℝ) + 5 := by positivity
  rw [hR, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hRpos
  unfold potStepK
  nlinarith [mul_le_mul_of_nonneg_left hpow hmu, mul_nonneg hmu hβ]

end Packaged

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess
