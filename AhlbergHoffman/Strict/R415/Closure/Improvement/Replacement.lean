/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Tools.StatementType

public import AhlbergHoffman.Strict.R415.Closure.Improvement.Wiring
public import AhlbergHoffman.Strict.R415.Closure.Improvement.Covariance
public import AhlbergHoffman.Strict.R415.Closure.Improvement.LocalBridge
public import AhlbergHoffman.Strict.R415.Recipes.Output.Foreign
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotReplacement.SpareGauge
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotReplacement.ZLocal
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotReplacement.TLocal

/-! # Supports, covariance and spare moments of the aligned replacement inputs

Statements on locality, covariance and spare moments, and the derivation of the replacement inputs
`Integrator.ReplacementInputs` and of the foreign inputs `ForeignLocality`,
`ForeignEstimates` for the record's LOCALIZED `Z = localPrimaryMinimum`, `localTransition` and
signed `localSpare` of `Localized.lean` (the current fields are local only up to null sets; the
localized ones exactly). Slot covariance (`slot_covariant`, for the current fields) is proved here
from the split covariance statements (`Covariance.lean`) and the meeting events; the localized
covariance follows from it and the almost-sure equality of the localized and current fields.

In the existing recipes, `recipeSpare` reads `(spareBaseline, 0)` in the orientation-0 encoding, so
at `o = 1` it shares actual weights with the primary field and is not covariant under the `o = 1`
slot shift. Here the spare baseline is generated in its oriented completion `spareKey o`, retained
in the band `|η − 10s| ≤ 4s/1000` of its own orientation, disjoint from the primary band; its
gauge `H_s` is its world gauge in that completion. The common-input gauge `commonGauge` is compared
with it in `commonGauge_bound`, which is how the transition seams use it. Equality of world gauges
is never asserted.

The support radius is a `StructuralRadius` (a function of `H` only), chosen before `s`, every cap,
the menu, `n` and the road law.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Improvement

open Integrator Recipes Recipes.Output

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- **Primary locality, for the localized fields.** Each localized
primary minimum `Z_j` is measurable for the primary-role world primitives within a structural
radius of slab `j`: the baseline completion, the primary world's actual band, exterior, seeds and
phases, its walls' records, the masked costs (slot, cut and link boxes) and the kernel gauges.
Exact by construction: every environment read is masked to a deterministic box, and window records
are functions of their tube inputs (`AdmissibleRoad.locality`, everywhere).
Uses `Access.signedKernel_dependsOn`, `Output.measurable_observation_of_agree`, and the dependence
of the gauges and of the phased gauges on finitely many phase keys and on a box. -/
theorem Z_local : ∃ ρ : StructuralRadius, ∀ (S : Schedule μ) (I : Run P p S), Side I →
    ∀ (o : Fin 2) (j : ℤ),
      Measurable[World.observation (slotSupport I o (ρ I.plan.H) Role.primary j)]
        (localPrimaryMinimum hPF hp hMoment hμ I o j) := by
  refine ⟨Proofs.PilotReplacement.slotRadius, fun S I hI o j => ?_⟩
  have hm := measurable_localFields hPF hp hMoment hμ S I o j
  have hmeas : Measurable (localPrimaryMinimum hPF hp hMoment hμ I o j) :=
    hm.1.min (((hm.2.2.2.2.2.2 (Links.primaryLink I o)).div_const _).add hm.2.1)
  exact measurable_observation_of_agree _ hmeas
    (Proofs.PilotReplacement.localPrimaryMinimum_agree hPF hp hMoment hμ I hI o j)

/-- **Transition locality, for the localized fields.** Each localized
transition cost `C_j^±` is measurable for the non-access world primitives within `64 + ρ` of slab
`j` (its transition box, both baseline completions, the primary world near `c_j`, the spare
completion near its spare cut).
Uses the same support lemmas as primary locality. -/
theorem transition_local : ∃ ρ : StructuralRadius, ∀ (S : Schedule μ) (I : Run P p S), Side I →
    ∀ (o side : Fin 2) (j : ℤ),
      Measurable[World.observation (transitionSupport I o (ρ I.plan.H) j)]
        (localTransition hPF hp hMoment hμ I o side j) := by
  exact ⟨Proofs.PilotReplacement.slotRadius, fun S I hI o side j =>
    measurable_observation_of_agree _
      ((measurable_localFields hPF hp hMoment hμ S I o j).2.2.2.2.1 side)
      (Proofs.PilotReplacement.localTransition_agree hPF hp hMoment hμ I hI o side j)⟩

/-- **Spare locality, for the localized fields.** Each localized spare
period is measurable for the spare-role primitives within a structural radius of its slab: the
spare completion's band, exterior, seeds and phases, read on the spare box. -/
theorem spare_local : ∃ ρ : StructuralRadius, ∀ (S : Schedule μ) (I : Run P p S), Side I →
    ∀ (o : Fin 2) (j : ℤ),
      Measurable[World.observation (slotSupport I o (ρ I.plan.H) Role.spare j)]
        (localSpare hPF hp hMoment hμ I o j) := by
  exact ⟨Proofs.PilotReplacement.spareRadius, fun S I hI o j =>
    measurable_observation_of_agree _ (measurable_localFields hPF hp hMoment hμ S I o j).2.2.2.1
      (Proofs.PilotReplacement.localSpare_agree hPF hp hMoment hμ I hI o j)⟩

/-- Compatibility name for the localized primary-locality statement. -/
theorem Z_localized : closure_statement% @Z_local := @Z_local

/-- Compatibility name for the localized transition-locality statement. -/
theorem transition_localized : closure_statement% @transition_local := @transition_local

/-- Compatibility name for the localized spare-locality statement. -/
theorem spare_localized : closure_statement% @spare_local := @spare_local

/-- **Joint covariance under the slot shift** (proved from the split
covariance statements and the meeting events). Almost surely, for every slot, the aligned
`Z`, both transition costs and the spare period are covariant under `Output.slotShift I o k`
(the world shift by `k` periods, translating only the per-slot transition starts): road copies
are classes modulo the period, walls are permuted, kernel gauges are covariant (the potentials
shift by one weight-measurable constant of mean zero, which cancels in every gauge term).
Uses `Output.measurePreserving_slotShift` and the behaviour of references and registrations at
the start of a period. -/
theorem slot_covariant (S : Schedule μ) (I : Run P p S) (hI : Side I) (o : Fin 2) (k : ℤ) :
    ∀ᵐ ω ∂I.Q F, ∀ j,
      primaryMinimum hPF hp hMoment hμ I o (j + k) ω =
          primaryMinimum hPF hp hMoment hμ I o j (slotShift I o k ω) ∧
        transition hPF hp hMoment hμ I o 0 (j + k) ω =
          transition hPF hp hMoment hμ I o 0 j (slotShift I o k ω) ∧
        transition hPF hp hMoment hμ I o 1 (j + k) ω =
          transition hPF hp hMoment hμ I o 1 j (slotShift I o k ω) ∧
        spare hPF hp hMoment hμ I o (j + k) ω = spare hPF hp hMoment hμ I o j (slotShift I o k ω) := by
  filter_upwards [ae_road_slotShift hPF S I o k,
    ae_phasedGauge_slotShift hPF hp hMoment hμ S I hI o k, ae_cutHit hPF S I hI o,
    ae_transitionHit hPF S I hI o] with ω hr hg hc ht j
  have hcut : CutHit I o (j + k) ω ∧ CutHit I o (j + k + 1) ω := ⟨hc _, hc _⟩
  exact ⟨primaryMinimum_slotShift hPF hp hMoment hμ I hI o k ω hr.1 hg.1 j hcut,
    transition_slotShift hPF hp hMoment hμ I hI o k ω hr.1 hr.2 hg.1 hg.2 0 j hcut (ht 0 _),
    transition_slotShift hPF hp hMoment hμ I hI o k ω hr.1 hr.2 hg.1 hg.2 1 j hcut (ht 1 _),
    spare_slotShift hPF hp hMoment hμ I o k ω hr.2 hg.2 j⟩

/-- **The localized fields are jointly covariant** under the slot shift: covariance for the
current fields, and the almost-sure equality of localized and current fields at `ω` and at the
shifted sample (the slot shift is measure preserving, `Output.measurePreserving_slotShift`). -/
theorem slot_covariant_local (S : Schedule μ) (I : Run P p S) (hI : Side I) (o : Fin 2) (k : ℤ) :
    ∀ᵐ ω ∂I.Q F, ∀ j,
      localPrimaryMinimum hPF hp hMoment hμ I o (j + k) ω =
          localPrimaryMinimum hPF hp hMoment hμ I o j (slotShift I o k ω) ∧
        localTransition hPF hp hMoment hμ I o 0 (j + k) ω =
          localTransition hPF hp hMoment hμ I o 0 j (slotShift I o k ω) ∧
        localTransition hPF hp hMoment hμ I o 1 (j + k) ω =
          localTransition hPF hp hMoment hμ I o 1 j (slotShift I o k ω) ∧
        localSpare hPF hp hMoment hμ I o (j + k) ω =
          localSpare hPF hp hMoment hμ I o j (slotShift I o k ω) := by
  have hθ := measurePreserving_slotShift hPF I o k
  have h1 := ae_local_eq hPF hp hMoment hμ S I hI o
  have h2 := hθ.quasiMeasurePreserving.ae h1
  filter_upwards [slot_covariant hPF hp hMoment hμ S I hI o k, h1, h2] with ω hc ha hb j
  obtain ⟨c1, c2, c3, c4⟩ := hc j
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [(ha (j + k) 0).1, c1, ← (hb j 0).1]
  · rw [(ha (j + k) 0).2.2.2.1, c2, ← (hb j 0).2.2.2.1]
  · rw [(ha (j + k) 1).2.2.2.1, c3, ← (hb j 1).2.2.2.1]
  · rw [(ha (j + k) 0).2.2.2.2.1, c4, ← (hb j 0).2.2.2.2.1]

/-! ### Wiring -/

/-- Observations are monotone in the observed set. -/
theorem observation_mono' {S : Schedule μ} (I : Run P p S) {M N : Set I.Coord} (h : M ⊆ N) :
    World.observation M ≤ World.observation N :=
  biSup_mono fun _ hi => h hi

theorem slotSupport_mono {S : Schedule μ} (I : Run P p S) (o : Fin 2) {ρ ρ' : ℝ} (h : ρ ≤ ρ')
    (rl : Role) (j : ℤ) : slotSupport I o ρ rl j ⊆ slotSupport I o ρ' rl j :=
  fun _ hq => ⟨hq.1, hq.2.trans h⟩

theorem transitionSupport_mono {S : Schedule μ} (I : Run P p S) (o : Fin 2) {ρ ρ' : ℝ}
    (h : ρ ≤ ρ') (j : ℤ) : transitionSupport I o ρ j ⊆ transitionSupport I o ρ' j :=
  fun _ hq => ⟨hq.1, hq.2.trans (by linarith)⟩

/-- The spare period is the corrected spare-label period, normalized. -/
theorem spare_eq_labelPeriodCost {S : Schedule μ} (I : Run P p S) (hI : Side I)
    (o : Fin 2) (j : ℤ) :
    spare hPF hp hMoment hμ I o j =
      fun ω => labelPeriodCost hPF hp hMoment hμ I (spareComparisonKey o) (spareCopy I o) j ω / I.β := by
  funext ω
  unfold spare labelPeriodCost spareEnvironment
  rw [Proofs.PilotPrimary.spare_comparison_reuse I hI o ω]
  rfl

/-- **`ForeignLocality` for the localized recipes**, with one structural radius: the maximum of
the three radii of the localized locality statements, and the localized covariance. Used by the derivation of the
replacement inputs below. -/
theorem foreignLocality_aligned : ∃ ρ : StructuralRadius, ∀ (S : Schedule μ) (I : Run P p S),
    Side I → ForeignLocality I F (fun o i => localPrimaryMinimum hPF hp hMoment hμ I o i)
      (localTransition hPF hp hMoment hμ I) (localSpare hPF hp hMoment hμ I) (ρ I.plan.H) := by
  obtain ⟨ρ₁, h₁⟩ := Z_local hPF hp hMoment hμ (F := F)
  obtain ⟨ρ₂, h₂⟩ := transition_local hPF hp hMoment hμ (F := F)
  obtain ⟨ρ₃, h₃⟩ := spare_local hPF hp hMoment hμ (F := F)
  refine ⟨fun H => max (ρ₁ H) (max (ρ₂ H) (ρ₃ H)), fun S I hI => ?_⟩
  refine ⟨fun o j => ?_, fun o side j => ?_, fun o j => ?_, fun o k => ?_⟩
  · exact (h₁ S I hI o j).mono
      (observation_mono' I (slotSupport_mono I o (le_max_left _ _) _ _)) le_rfl
  · exact (h₂ S I hI o side j).mono
      (observation_mono' I (transitionSupport_mono I o
        ((le_max_left _ _).trans (le_max_right _ _)) _)) le_rfl
  · exact (h₃ S I hI o j).mono
      (observation_mono' I (slotSupport_mono I o
        ((le_max_right _ _).trans (le_max_right _ _)) _ _)) le_rfl
  · exact slot_covariant_local hPF hp hMoment hμ S I hI o k

/-- **`ForeignEstimates` for the localized spare**: integrability
and `E|V_j| ≤ C_V` from the corrected-period bound at the spare label in its own
completion, transferred by the almost-sure equality of localized and current fields. -/
theorem foreignEstimates_aligned : ∃ CV : StructuralConstant μ, ∀ (S : Schedule μ)
    (I : Run P p S), Side I → CV.at I ≤ I.constants.CV →
      ForeignEstimates I F (localSpare hPF hp hMoment hμ I) := by
  obtain ⟨Cg, hCg⟩ := labelPeriod_bound hPF hp hMoment hμ (F := F)
  refine ⟨Cg, fun S I hI hCV => ⟨fun o j => ?_, fun o j => ?_⟩⟩
  · have hae : spare hPF hp hMoment hμ I o j =ᵐ[I.Q F] localSpare hPF hp hMoment hμ I o j :=
      (ae_local_eq hPF hp hMoment hμ S I hI o).mono fun ω h => (h j 0).2.2.2.2.1.symm
    refine Integrable.congr ?_ hae
    rw [spare_eq_labelPeriodCost hPF hp hMoment hμ I hI]
    exact (hCg S I hI (spareComparisonKey o) (spareCopy I o) j).1.div_const _
  · have hae : (fun ω => |localSpare hPF hp hMoment hμ I o j ω|) =ᵐ[I.Q F]
        fun ω => |spare hPF hp hMoment hμ I o j ω| :=
      (ae_local_eq hPF hp hMoment hμ S I hI o).mono fun ω h => by
        simp only [(h j 0).2.2.2.2.1]
    rw [integral_congr_ae hae, spare_eq_labelPeriodCost hPF hp hMoment hμ I hI]
    have hβ := I.β_pos
    have h := hCg S I hI (spareComparisonKey o) (spareCopy I o) j
    have heq : (∫ ω, |labelPeriodCost hPF hp hMoment hμ I (spareComparisonKey o) (spareCopy I o) j ω / I.β|
        ∂I.Q F) = (∫ ω, |labelPeriodCost hPF hp hMoment hμ I (spareComparisonKey o) (spareCopy I o) j ω|
          ∂I.Q F) / I.β := by
      simp_rw [abs_div, abs_of_pos hβ]
      exact integral_div _ _
    rw [heq, div_le_iff₀ hβ]
    exact h.2.trans (mul_le_mul_of_nonneg_right hCV hβ.le)

include hPF in
/-- **The replacement inputs from the foreign inputs**, for any `Z`, transitions and spare periods: the
independences follow from disjoint supports (`World.indep_of_disjoint`), stationarity from the
measure-preserving slot shift. The primary estimates are not needed: the replacement inputs do not
contain them. -/
theorem replacementInputs_of_foreign {S : Schedule μ} {I : Run P p S}
    {Z : Fin 2 → ℤ → I.Ω → ℝ} {T : Fin 2 → Fin 2 → ℤ → I.Ω → ℝ} {V : Fin 2 → ℤ → I.Ω → ℝ}
    {ρ : ℝ} {R : ℕ} (hR : 64 + 2 * ρ < R) (hloc : ForeignLocality I F Z T V ρ)
    (hest : ForeignEstimates I F V) :
    ReplacementInputs I F Z T V R := by
  have hfar (j : ℤ) (hj : (R : ℤ) < |j|) : 64 + 2 * ρ < |((0 - j : ℤ) : ℝ)| := by
    have h1 : ((R : ℤ) : ℝ) < |(j : ℝ)| := by exact_mod_cast hj
    rw [show ((0 - j : ℤ) : ℝ) = -(j : ℝ) by push_cast; ring, abs_neg]
    push_cast at h1
    linarith
  refine ⟨fun o side j => (hloc.transition_local o side j).mono (observation_le _) le_rfl,
    hest.integrable_spare, hest.spare_mean,
    fun o k => ⟨slotShift I o k, measurePreserving_slotShift hPF I o k, hloc.covariant o k⟩,
    fun o j hj => ?_, fun o side j hj => ?_, fun o j => ?_⟩
  · have hd := slotSupport_disjoint_of_far I o Role.primary Role.primary
      (lt_of_le_of_lt (by linarith) (hfar j hj) : 2 * ρ < |((0 - j : ℤ) : ℝ)|)
    exact indep_of_indep_of_le (World.indep_of_disjoint F hd) (hloc.Z_local o 0).comap_le
      (hloc.Z_local o j).comap_le
  · have hd := slotSupport_disjoint_transition I o (ρ := ρ) Role.primary (hfar j hj)
    exact indep_of_indep_of_le (World.indep_of_disjoint F hd) (hloc.Z_local o 0).comap_le
      (hloc.transition_local o side j).comap_le
  · have hd := slotSupport_disjoint_role I o ρ (rl := Role.spare) (rl' := Role.primary)
      (by decide) j 0
    exact indep_of_indep_of_le (World.indep_of_disjoint F hd) (hloc.spare_local o j).comap_le
      (hloc.Z_local o 0).comap_le

/-- **The replacement inputs (`Integrator.ReplacementInputs`) for the localized recipes.** Its
structural radius and spare constant are produced first; the radius `R ≥ 64 + 2ρ + 1` and
`CV` are then chosen per face before every request. -/
theorem replacementInputs_aligned : ∃ (ρ : StructuralRadius) (CV : StructuralConstant μ),
    ∀ (S : Schedule μ) (I : Run P p S), Side I → ∀ R : ℕ, 64 + 2 * ρ I.plan.H < R →
      CV.at I ≤ I.constants.CV →
      ReplacementInputs I F (fun o i => localPrimaryMinimum hPF hp hMoment hμ I o i)
        (localTransition hPF hp hMoment hμ I) (localSpare hPF hp hMoment hμ I) R := by
  obtain ⟨ρ, hρ⟩ := foreignLocality_aligned hPF hp hMoment hμ (F := F)
  obtain ⟨CV, hCV⟩ := foreignEstimates_aligned hPF hp hMoment hμ (F := F)
  exact ⟨ρ, CV, fun S I hI R hR hc =>
    replacementInputs_of_foreign hPF hR (hρ S I hI) (hCV S I hI hc)⟩

end AhlbergHoffman.Strict.R415.Closure.Improvement
