/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.P4.Probability.SparseExhaustion
public import AhlbergHoffman.Strict.R415.P4.Probability.LatticeLists
import Mathlib.Tactic

/-! # Sparse selected lists on every fixed full-rank planar lattice -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set Module
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.R415.P4

universe u

def latticeAllListsMarkedMaximum {Ω : Type*} {Λ : Submodule ℤ Plane}
    (I : Λ → Ω → Bool) (R : ℝ) (ω : Ω) : ℝ≥0∞ :=
  ⨆ l : List Λ, if latticeVisitLength 0 l ≤ R then ((l.dedup.filter (fun z => I z ω)).length : ℝ≥0∞) else 0

theorem lattice_sparse_list_estimate
    (Λ : Submodule ℤ Plane) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (q : ℕ+) (c : ℝ) (hc : 0 ≤ c) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type u} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q],
      ∀ I : Λ → Ω → Bool, (∀ z, Measurable (I z)) →
      ∀ col : Λ → Fin (q : ℕ),
      (∀ r : Fin (q : ℕ), iIndepFun (fun z : {z : Λ // col z = r} => I z) Q) →
      ∀ (N : ℕ) (p : ℝ), 0 ≤ p → (∀ z, Q {ω | I z ω = true} ≤ ENNReal.ofReal p) →
      (∫⁻ ω, latticeAllListsMarkedMaximum I (c * (N + 1 : ℕ)) ω ∂Q) ≤
        ENNReal.ofReal (C * min ((N + 1 : ℕ) : ℝ)
          (min ((N + 1 : ℕ) * Real.sqrt p) (((N + 1 : ℕ) : ℝ) ^ 2 * p))) := by
  classical
  let b : Basis (Fin 2) ℤ Λ := Classical.choice (lattice_basis_two Λ)
  obtain ⟨B, hB1, hB⟩ := lattice_coordinate_norm_bound b
  have hB0 : 0 ≤ B := zero_le_one.trans hB1
  let K : ℝ := B * c + 2
  have hK : 1 ≤ K := by dsimp [K]; nlinarith only [mul_nonneg hB0 hc]
  let A : ℝ := (q : ℝ) * (12 * (3 * Real.exp 1) ^ 2)
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨A * K ^ 2, mul_pos hA (sq_pos_of_pos (zero_lt_one.trans_le hK)), ?_⟩
  intro Ω _ Q _ I hI col hind N p hp0 hp
  let e : Λ ≃ₗ[ℤ] GridSite := b.equivFun
  let J (z : GridSite) := I (e.symm z)
  let col' (z : GridSite) := col (e.symm z)
  have hJ z : Measurable (J z) := hI _
  have hind' (r : Fin (q : ℕ)) :
      iIndepFun (fun z : {z : GridSite // col' z = r} => J z) Q := by
    let g : {z : GridSite // col' z = r} → {z : Λ // col z = r} := fun z => ⟨e.symm z, z.property⟩
    have hg : Function.Injective g := by
      intro z w h
      apply Subtype.ext
      exact e.symm.injective (congrArg (fun u : {z : Λ // col z = r} => u.val) h)
    exact (hind r).precomp hg
  let R : ℝ := B * c * (N + 1 : ℕ)
  let L : ℕ := ⌈R⌉₊
  have hpoint (ω : Ω) : latticeAllListsMarkedMaximum I (c * (N + 1 : ℕ)) ω ≤ allListsMarkedMaximum J L ω := by
    apply iSup_le
    intro l
    by_cases hl : latticeVisitLength 0 l ≤ c * (N + 1 : ℕ)
    · rw [ite_eq_left hl]
      have hv := lattice_coordinate_visit_bound b hB 0 l
      simp only [map_zero] at hv
      have hreal : (siteVisitLength 0 (l.map e) : ℝ) ≤ R := by
        exact hv.trans (by simpa only [R, mul_assoc] using mul_le_mul_of_nonneg_left hl hB0)
      have hcap : siteVisitLength 0 (l.map e) ≤ L := Nat.cast_le.1 (hreal.trans (Nat.le_ceil R))
      have hb := (allListsMarkedMaximum_le_iff J L ω _).1 le_rfl (l.map e) hcap
      have heq : markedCount J (l.map e).dedup ω = (l.dedup.filter (fun z => I z ω)).length := by
        simp only [List.dedup_map_of_injective e.injective, markedCount, List.filter_map,
          List.length_map, J, Function.comp_def, e.symm_apply_apply]
      rwa [heq] at hb
    · rw [ite_eq_right hl]
      exact zero_le
  have hbase := lintegral_allListsMarkedMaximum_le Q J hJ q col' hind' L hp0 (fun z => hp (e.symm z))
  have hR0 : 0 ≤ R := mul_nonneg (mul_nonneg hB0 hc) (Nat.cast_nonneg _)
  have hcap : ((L + 1 : ℕ) : ℝ) ≤ K * (N + 1 : ℕ) := by
    have hl : (L : ℝ) < R + 1 := Nat.ceil_lt_add_one hR0
    have hN : (1 : ℝ) ≤ (N + 1 : ℕ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le N)
    dsimp [K]
    push_cast
    dsimp [R] at hl
    push_cast at hl hN
    nlinarith only [hl, hN]
  have hscale := sparse_scale_min (Nat.cast_nonneg (N + 1)) (Nat.cast_nonneg (L + 1)) hp0 hK hcap
  calc (∫⁻ ω, latticeAllListsMarkedMaximum I (c * (N + 1 : ℕ)) ω ∂Q)
      ≤ ∫⁻ ω, allListsMarkedMaximum J L ω ∂Q := lintegral_mono hpoint
    _ ≤ _ := hbase.trans (ENNReal.ofReal_le_ofReal (by
      have hs := mul_le_mul_of_nonneg_left hscale hA.le
      simpa only [A, mul_assoc] using hs))

end AhlbergHoffman.Strict.R415.P4
