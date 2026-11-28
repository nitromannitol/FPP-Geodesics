/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Part1.RayCodeAux
public import AhlbergHoffman.Bigeo.Part1.KonigSelAux
public import AhlbergHoffman.A2.PartF.Stmt.Qbi
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Finite codes and compact windows for two-sided paths

Helpers for the measurable selection of canonical bigeodesics. A letter in Fin 16 codes one step of each
arm. Finite windows determine a path in a compact family.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace NoExtremalAux
open Bigeo.Part1

/-- Decode a pair of step sequences, with the two arms sharing the origin. -/
def twoArmPath (ξ : ℕ → Fin 16) : ℤ → Vertex
  | Int.ofNat n => stepPath 0 (fun i => (finProdFinEquiv.symm (ξ i) : Fin 4 × Fin 4).1) n
  | Int.negSucc n => stepPath 0 (fun i => (finProdFinEquiv.symm (ξ i) : Fin 4 × Fin 4).2) (n + 1)

/-- Finite words are extended by a fixed default letter. -/
def extendStepWord (k : ℕ) (u : Fin (k + 1) → Fin 16) (n : ℕ) : Fin 16 :=
  if h : n < k + 1 then u ⟨n, h⟩ else 0

/-- The finite integer window visible in a word of length k+1. -/
def stepWindow (k : ℕ) : Finset ℤ := Finset.Icc (-(k + 1 : ℕ) : ℤ) (k + 1 : ℕ)

/-- Extension of a prefix preserves every vertex visible in that prefix. -/
theorem twoArmPath_extend (ξ : ℕ → Fin 16) (k : ℕ) {j : ℤ}
    (hj : j ∈ stepWindow k) :
    twoArmPath (extendStepWord k (fun i => ξ i)) j = twoArmPath ξ j := by
  have hbound := Finset.mem_Icc.mp hj
  cases j with
  | ofNat n =>
    apply stepPath_congr 0 (m := k + 1)
      (fun i hi => by simp only [extendStepWord, hi, dite_true]) n
    simp only [Int.ofNat_eq_natCast] at hbound
    omega
  | negSucc n =>
    apply stepPath_congr 0 (m := k + 1)
      (fun i hi => by simp only [extendStepWord, hi, dite_true]) (n + 1)
    have hl := hbound.1
    simp only [Int.negSucc_eq] at hl
    omega

/-- Every simple two-sided geodesic rooted at zero admits the pair-step coding. -/
theorem exists_twoArmPath {ω : Config} {q : ℤ → Vertex}
    (hq : IsBigeodesic ω q) (h0 : q 0 = 0) : ∃ ξ, twoArmPath ξ = q := by
  obtain ⟨α, hα⟩ := exists_stepPath_eq (g := fun n : ℕ => q (n : ℤ)) h0 (fun n => by simpa only [Nat.cast_add, Nat.cast_one, zero_add] using (hq 0).1 n)
  obtain ⟨β, hβ⟩ := exists_stepPath_eq (g := fun n : ℕ => q (-(n : ℤ)))
    (show (fun n : ℕ => q (-(n : ℤ))) 0 = 0 by simpa using h0)
    (fun n => by simpa [Bigeo.lowerArm, add_comm] using (Bigeo.isRay_lowerArm hq).1 n)
  refine ⟨fun n => finProdFinEquiv (α n, β n), ?_⟩
  funext j
  cases j with
  | ofNat n =>
    simpa only [twoArmPath, Equiv.symm_apply_apply, Int.ofNat_eq_natCast] using congrFun hα n
  | negSucc n =>
    simpa only [twoArmPath, Equiv.symm_apply_apply, Int.negSucc_eq, Nat.cast_add, Nat.cast_one] using congrFun hβ (n + 1)

/-- Each decoded coordinate is measurable when each letter is measurable. -/
theorem measurable_twoArmPath {Z : Type*} [MeasurableSpace Z] {ξ : Z → ℕ → Fin 16}
    (hξ : ∀ n, Measurable fun z => ξ z n) (j : ℤ) :
    Measurable fun z => twoArmPath (ξ z) j := by
  have hm (f : Fin 16 → Fin 4) : ∀ n,
      Measurable fun z => stepPath 0 (fun i => f (ξ z i)) n := by
    intro n
    induction n with
    | zero => exact measurable_const
    | succ n ih =>
      exact ih.add ((measurable_of_finite (fun a : Fin 16 => Planar.unitVec (f a))).comp (hξ n))
  cases j with
  | ofNat n => exact hm (fun a => (finProdFinEquiv.symm a : Fin 4 × Fin 4).1) n
  | negSucc n => exact hm (fun a => (finProdFinEquiv.symm a : Fin 4 × Fin 4).2) (n + 1)

/-- A compact family containing extensions of every window contains the decoded path. -/
theorem mem_compact_of_stepWindows {K : Set (ℤ → Vertex)} (hK : IsCompact K)
    (ξ : ℕ → Fin 16)
    (h : ∀ k, ∃ q ∈ K, ∀ j ∈ stepWindow k,
      q j = twoArmPath (extendStepWord k (fun i => ξ i)) j) : twoArmPath ξ ∈ K := by
  choose q hq he using h
  have ht : Tendsto q atTop (𝓝 (twoArmPath ξ)) := by
    apply tendsto_pi_nhds.mpr
    intro j
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop j.natAbs] with k hk
    have hj : j ∈ stepWindow k := by
      simp only [stepWindow, Finset.mem_Icc]
      have habs := Int.natCast_natAbs j
      constructor <;> omega
    exact ((he k j hj).trans (twoArmPath_extend ξ k hj)).symm
  exact hK.isClosed.mem_of_tendsto ht (Filter.Eventually.of_forall hq)

end NoExtremalAux
end AhlbergHoffman.A2.PartF
