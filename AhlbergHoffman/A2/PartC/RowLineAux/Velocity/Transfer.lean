/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.RowLineAux.Velocity.Palm
public import AhlbergHoffman.A2.PartC.RowLineAux.Velocity.Transversal

/-! # Transfer of the velocity assertion from transversal roots -/

@[expose] public section

open MeasureTheory Filter Set Classical
open scoped Topology ENNReal

namespace AhlbergHoffman.A2.PartC.RowVelocity

theorem velocity_add_const {ℓ : ℤ → ℤ × ℤ} {V : Plane}
    (hf : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • toPlane (ℓ n)) atTop (𝓝 V))
    (hb : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • toPlane (ℓ (-(n : ℤ)))) atTop (𝓝 (-V)))
    (z : ℤ × ℤ) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • toPlane (ℓ n + z)) atTop (𝓝 V) ∧
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • toPlane (ℓ (-(n : ℤ)) + z)) atTop (𝓝 (-V)) := by
  have hi : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  constructor
  · simpa only [R418.toPlane_add, smul_add, zero_smul, add_zero] using hf.add (hi.smul_const (toPlane z))
  · simpa only [R418.toPlane_add, smul_add, zero_smul, add_zero] using hb.add (hi.smul_const (toPlane z))

theorem line_add_const {ω : Config} {z : ℤ × ℤ} {ℓ : ℤ → ℤ × ℤ}
    (hℓ : IsBigeodesic (R418.envAct z ω) ℓ) : IsBigeodesic ω (fun i => ℓ i + z) := by
  intro i
  have hr : (fun k : ℕ => ℓ (i + k)) ∈ rays (R418.envAct z ω) (ℓ i) :=
    ⟨by simp only [Nat.cast_zero, add_zero], hℓ i⟩
  exact ((R418.Trap.mem_rays_envAct_iff z ω _ _).1 hr).2

theorem ae_velocity_at_transversal (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {ν : Measure LineState} [IsProbabilityMeasure ν] {ξ ζ : ℤ × ℤ}
    (hξ : IsPrimitiveVec ξ) (hζ : dotZ ξ ζ = 1)
    (hν : MeasurePreserving (stateShift (rotZ ξ)) ν ν) (hac : ν.map Prod.fst ≪ P)
    {H : Set LineState} (hHm : MeasurableSet H) (hHg : H ⊆ goodState)
    (hHi : ∀ (j : ℤ) (s : LineState), stateShift (j • rotZ ξ) s ∈ H ↔ s ∈ H)
    (hmass : ∑' a : ℤ, ν {s | a • ζ ∈ occupied s} ≠ ∞) :
    ∀ᵐ s ∂ν, ∀ a : ℤ, s ∈ H → a • ζ ∈ occupied s →
      ∃ ℓ : ℤ → ℤ × ℤ, IsBigeodesic s.1 ℓ ∧ occupied s = range ℓ ∧
        ∃ c : ℝ, c ≠ 0 ∧
          Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • toPlane (ℓ n)) atTop (𝓝 (c • toPlane (rotZ ξ))) ∧
          Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • toPlane (ℓ (-(n : ℤ)))) atTop
            (𝓝 (-(c • toPlane (rotZ ξ)))) := by
  let Q := palmMeasure ν ζ H
  have : IsFiniteMeasure Q := palmMeasure_finite hHm hmass
  let S := successorEquiv hζ hHm hHg hHi
  have hEm := measurableSet_occupiedData ζ hHm
  have hgeo : ∀ᵐ d ∂Q, IsBigeodesic (rootEnv ζ d) (rootPath ζ H d) := by
    filter_upwards [ae_restrict_mem hEm] with d hd
    exact rootPath_geodesic hHg hd
  have hv := ae_parallel_velocity P hP hξ S (measurePreserving_successor hζ hν hHm hHg hHi)
    (rootEnv ζ) (measurable_rootEnv ζ) (rootEnv_absolutelyContinuous hP.ergodic.1 hac ζ)
    (rootPath ζ H) (measurable_rootPath ζ hHm) (rootPath_zero hHg) hgeo
    (rootPath_move hζ hHg hHi) (rootEnv_move hζ) (fun d => d.2.1) measurable_snd.fst
    (mark_move ξ ζ H)
  have ha := Measure.ae_ae_of_ae_prod ((ae_restrict_iff' hEm).1 hv)
  filter_upwards [ha] with s hs a hsH hx
  have hd : (s, a, true) ∈ occupiedData ζ H := ⟨hsH, hx⟩
  have hall := Measure.ae_count_iff.1 hs
  obtain ⟨c, hc, hf, hb⟩ := hall (a, true) hd
  obtain ⟨hf', hb'⟩ := velocity_add_const hf hb (a • ζ)
  have hsingle := single_of_occupiedData hHg hd
  refine ⟨path ζ (s, a, true), lineAt_geodesic hsingle _ _, (lineAt_range hsingle _ _).symm,
    c, hc, ?_, ?_⟩
  · apply hf'.congr
    intro n
    rw [rootPath, ite_eq_left hd, anchor, sub_add_cancel]
  · apply hb'.congr
    intro n
    rw [rootPath, ite_eq_left hd, anchor, sub_add_cancel]

theorem ae_velocity_coded (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {ν : Measure LineState} [IsProbabilityMeasure ν] {ξ ζ : ℤ × ℤ}
    (hξ : IsPrimitiveVec ξ) (hζ : dotZ ξ ζ = 1)
    (hν : MeasurePreserving (stateShift (rotZ ξ)) ν ν) (hac : ν.map Prod.fst ≪ P)
    (hg : ∀ᵐ s ∂ν, s ∈ goodState)
    (hmass : ∑' a : ℤ, ν {s | a • ζ ∈ occupied s} ≠ ∞) :
    ∀ᵐ s ∂ν, occupied s = ∅ ∨
      ∃ ℓ : ℤ → ℤ × ℤ, IsBigeodesic s.1 ℓ ∧ occupied s = range ℓ ∧
        ∃ c : ℝ, c ≠ 0 ∧
          Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • toPlane (ℓ n)) atTop (𝓝 (c • toPlane (rotZ ξ))) ∧
          Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • toPlane (ℓ (-(n : ℤ)))) atTop
            (𝓝 (-(c • toPlane (rotZ ξ)))) := by
  obtain ⟨H, hHm, hHfull, hHg, hHi⟩ := exists_invariant_good hν hg
  have ht := ae_velocity_at_transversal P hP hξ hζ hν hac hHm hHg hHi hmass
  have hall := ae_all_iff.2 fun j : ℤ =>
    (measurePreserving_stateShift_zsmul hν j).quasiMeasurePreserving.ae ht
  filter_upwards [hall, hHfull] with s hs hsH
  by_cases he : occupied s = ∅
  · exact Or.inl he
  apply Or.inr
  obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.2 he
  let a := dotZ ξ x
  let j := parallelCoord ζ x
  have hxdec : x = a • ζ + j • rotZ ξ := decompose hζ x
  have hx' : a • ζ ∈ occupied (stateShift (j • rotZ ξ) s) :=
    (occupied_stateShift _ _ _).2 (hxdec ▸ hx)
  obtain ⟨ℓ, hℓ, hset, c, hc, hf, hb⟩ := hs j a ((hHi j s).2 hsH) hx'
  obtain ⟨hf', hb'⟩ := velocity_add_const hf hb (j • rotZ ξ)
  refine ⟨fun i => ℓ i + j • rotZ ξ, line_add_const hℓ, ?_, c, hc, hf', hb'⟩
  ext y
  constructor
  · intro hy
    have hy' : y - j • rotZ ξ ∈ occupied (stateShift (j • rotZ ξ) s) := by
      apply (occupied_stateShift _ _ _).2
      rwa [sub_add_cancel]
    rw [hset] at hy'
    obtain ⟨i, hi⟩ := hy'
    exact ⟨i, by change ℓ i + j • rotZ ξ = y; rw [hi, sub_add_cancel]⟩
  · rintro ⟨i, rfl⟩
    exact (occupied_stateShift _ _ _).1 (hset.symm ▸ mem_range_self i)

end AhlbergHoffman.A2.PartC.RowVelocity
