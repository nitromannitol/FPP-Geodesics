/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.Roads.ClockScale
public import AhlbergHoffman.Strict.R415.P1.Coding.Records
import Mathlib.Tactic

/-! # Exact local records after grouping a positive integer number of periods

Vertices and physical occurrence indices
are unchanged. Only each stored nominal map is divided by `D`, including
pauses and both boundary fractions of the complete closed record.
-/

@[expose] public noncomputable section

open MeasureTheory Set

namespace AhlbergHoffman.Strict.R415.P10

abbrev RoadRecord := (Plane × Plane) × List P1.RoadEntry

/-- Divide the stored nominal clock, leaving the physical data unchanged. -/
def rescaleEntry (D : ℕ+) (e : P1.RoadEntry) : P1.RoadEntry :=
  (e.1,e.2.1,⟨fun t => e.2.2 t/(D : ℝ),e.2.2.continuous.div_const _⟩)

def rescaleRecord (D : ℕ+) (r : RoadRecord) : RoadRecord := (r.1,r.2.map (rescaleEntry D))

theorem continuous_rescaleEntry (D : ℕ+) : Continuous (rescaleEntry D) := by
  have hclock : Continuous (fun e : P1.RoadEntry => (D : ℝ)⁻¹ • e.2.2) :=
    by simpa only [Pi.smul_def',Function.comp_def] using
      (continuous_const : Continuous (fun _ : P1.RoadEntry => (D : ℝ)⁻¹)).smul
        (continuous_snd.comp continuous_snd)
  have heq : rescaleEntry D = fun e : P1.RoadEntry => (e.1,e.2.1,(D : ℝ)⁻¹ • e.2.2) := by
    funext e
    have hc : (⟨fun t => e.2.2 t/(D : ℝ),e.2.2.continuous.div_const _⟩ : C(unitInterval,ℝ)) =
        (D : ℝ)⁻¹ • e.2.2 := by
      apply ContinuousMap.ext
      intro t
      exact div_eq_inv_mul _ _
    exact congrArg (fun c : C(unitInterval,ℝ) => (e.1,e.2.1,c)) hc
  rw [heq]
  exact continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk hclock)

theorem continuous_list_map {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (f : A → B) (hf : Continuous f) : Continuous (List.map f) := by
  apply continuous_iff_continuousAt.2
  intro l
  induction l with
  | nil => simp only [ContinuousAt,nhds_nil,List.map_nil]; exact Filter.tendsto_pure_pure _ _
  | cons a l ih =>
    rw [ContinuousAt,List.tendsto_cons_iff]
    exact (Filter.Tendsto.comp hf.continuousAt Filter.tendsto_fst).cons
      (Filter.Tendsto.comp ih Filter.tendsto_snd)

theorem measurable_rescaleRecord (D : ℕ+) : Measurable (rescaleRecord D) :=
  measurable_fst.prodMk (((continuous_list_map _ (continuous_rescaleEntry D)).measurable).comp measurable_snd)

theorem lastParameter_scaleClock (R : ParametrizedWalk) (D : ℕ+) (b : ℝ) :
    P1.lastParameter (Roads.scaleClock R D) b = P1.lastParameter R (b*(D : ℝ)) := by
  unfold P1.lastParameter
  congr 1
  ext u
  exact div_le_iff₀ (by positivity : (0 : ℝ) < D)

/-- Equality with the closed-window record, not just its image. -/
theorem roadRecord_scaleClock (R : ParametrizedWalk) (D : ℕ+) (a b : ℝ) (hab : a ≤ b) :
    roadRecord (Roads.scaleClock R D) a b hab =
      rescaleRecord D (roadRecord R (a*(D : ℝ)) (b*(D : ℝ))
        (mul_le_mul_of_nonneg_right hab (by positivity))) := by
  have hl := Roads.scaleClock_cutParameter R D a
  have hr := lastParameter_scaleClock R D b
  unfold P1.lastParameter at hr
  simp only [roadRecord,rescaleRecord,hl,hr]
  apply Prod.ext
  · rfl
  · rw [List.map_filterMap]
    apply List.filterMap_congr
    intro k _
    split_ifs
    · apply congrArg some
      apply Prod.ext
      · rfl
      · apply Prod.ext
        · rfl
        · apply ContinuousMap.ext
          intro t
          rfl
    · rfl

end AhlbergHoffman.Strict.R415.P10
