/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.JumpFlux
public import AhlbergHoffman.A2.PartF.Stmt.OneSidedLimits
public import AhlbergHoffman.A2.PartF.Stmt.PalmSystem
public import AhlbergHoffman.A2.PartF.Route.JumpFlux.IntegrableMeasurable

/-!
# Birkhoff sums of the vertical flux telescope

First equality of the sum over `ρ`. Almost surely `ξ(θ_{j e₁} ω)`
is the `ρ`-sum of the jumps over the edge `(j e₁, (j+1) e₁)` (covariance and `𝒥'(θ_z ω) = 𝒥'(ω)`),
each such sum is absolutely summable (by the summability of the flux and its shifts), so the finite sum over `j < N` commutes with the
`ρ`-sum, and the jumps telescope by additivity of the cocycles `B_{ρ±}`.
-/

@[expose] public section

open MeasureTheory Filter Set

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux

namespace JumpFluxAux

/-- A cocycle telescopes along the horizontal axis. -/
theorem sum_edge_increments {b : Vertex → Vertex → ℝ} (hb : IsCocycle b) (N : ℕ) :
    ∑ j ∈ Finset.range N, b (((j : ℤ), (0 : ℤ)) : Vertex) ((((j + 1 : ℕ) : ℤ), (0 : ℤ)) : Vertex) =
      b 0 (((N : ℤ), (0 : ℤ)) : Vertex) := by
  have h0 : b 0 0 = 0 := by
    have := hb 0 0 0
    linarith
  induction N with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero]
    rw [show (((0 : ℤ), (0 : ℤ)) : Vertex) = 0 from rfl]
    exact h0.symm
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, hb 0 (((n : ℤ), (0 : ℤ)) : Vertex)
      ((((n + 1 : ℕ) : ℤ), (0 : ℤ)) : Vertex)]

/-- Summability over a set is invariant under equality of the sets. -/
theorem summable_congr_set {s t : Set Slope} (h : s = t) (f : Slope → ℝ) :
    Summable (fun ρ : ↥s => f ρ) ↔ Summable (fun ρ : ↥t => f ρ) := by
  subst h
  exact Iff.rfl

/-- Covariance of the jump of one edge: `(B_{ρ+} - B_{ρ-})^{θ_{j e₁} ω}(0, e₁)` is the jump over the
edge `(j e₁, (j+1) e₁)`. -/
theorem edge_cov {P : Measure Config} {μ : PlaneNorm} {J : Chart} {O : OneSided} {ω : Config}
    (hB : ∀ (x : Vertex), ∀ ρ ∈ slopeSet P ∩ J.int μ, ∀ y z : Vertex,
      O.Bp ρ (latticeShift x ω) y z = O.Bp ρ ω (y + x) (z + x) ∧
        O.Bm ρ (latticeShift x ω) y z = O.Bm ρ ω (y + x) (z + x))
    (j : ℕ) {ρ : Slope} (hρ : ρ ∈ slopeSet P ∩ J.int μ) :
    O.Bp ρ (latticeShift (((j : ℤ), (0 : ℤ)) : Vertex) ω) 0 ((1 : ℤ), (0 : ℤ)) -
        O.Bm ρ (latticeShift (((j : ℤ), (0 : ℤ)) : Vertex) ω) 0 ((1 : ℤ), (0 : ℤ)) =
      O.Bp ρ ω (((j : ℤ), (0 : ℤ)) : Vertex) ((((j + 1 : ℕ) : ℤ), (0 : ℤ)) : Vertex) -
        O.Bm ρ ω (((j : ℤ), (0 : ℤ)) : Vertex) ((((j + 1 : ℕ) : ℤ), (0 : ℤ)) : Vertex) := by
  obtain ⟨hp, hm⟩ := hB (((j : ℤ), (0 : ℤ)) : Vertex) ρ hρ 0 ((1 : ℤ), (0 : ℤ))
  rw [hp, hm]
  have e1 : (0 : Vertex) + (((j : ℤ), (0 : ℤ)) : Vertex) = (((j : ℤ), (0 : ℤ)) : Vertex) :=
    zero_add _
  have e2 : ((1 : ℤ), (0 : ℤ)) + (((j : ℤ), (0 : ℤ)) : Vertex) =
      ((((j + 1 : ℕ) : ℤ), (0 : ℤ)) : Vertex) := by
    ext <;> simp [add_comm]
  rw [e1, e2]

/-- Almost surely every edge jump sum over `𝒥'(ω)` along the horizontal axis is summable. -/
theorem ae_summable_edge_jumps {P : Measure Config} [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {μ : PlaneNorm} {J : Chart} {O : OneSided}
    {J' : Config → Set Slope} (hJ' : IsJumpSubfamily P μ J O J')
    (h502 : ∀ᵐ ω ∂P, ∀ (x : Vertex), ∀ ρ ∈ slopeSet P ∩ J.int μ, ∀ y z : Vertex,
      O.Bp ρ (latticeShift x ω) y z = O.Bp ρ ω (y + x) (z + x) ∧
        O.Bm ρ (latticeShift x ω) y z = O.Bm ρ ω (y + x) (z + x))
    (h535 : ∀ᵐ ω ∂P, Summable (fun ρ : ↥(J' ω) =>
      |O.Bp ρ ω 0 ((1 : ℤ), (0 : ℤ)) - O.Bm ρ ω 0 ((1 : ℤ), (0 : ℤ))|)) :
    ∀ᵐ ω ∂P, ∀ j : ℕ, Summable (fun ρ : ↥(J' ω) =>
      O.Bp ρ ω (((j : ℤ), (0 : ℤ)) : Vertex) ((((j + 1 : ℕ) : ℤ), (0 : ℤ)) : Vertex) -
        O.Bm ρ ω (((j : ℤ), (0 : ℤ)) : Vertex) ((((j + 1 : ℕ) : ℤ), (0 : ℤ)) : Vertex)) := by
  have hshift : ∀ᵐ ω ∂P, ∀ x : Vertex, Summable (fun ρ : ↥(J' (latticeShift x ω)) =>
      |O.Bp ρ (latticeShift x ω) 0 ((1 : ℤ), (0 : ℤ)) -
        O.Bm ρ (latticeShift x ω) 0 ((1 : ℤ), (0 : ℤ))|) :=
    ae_all_iff.2 fun x => (hP.ergodic.1 x).quasiMeasurePreserving.ae h535
  filter_upwards [h502, hshift] with ω h502 hsh j
  have h1 := hsh (((j : ℤ), (0 : ℤ)) : Vertex)
  rw [summable_congr_set (hJ'.2.1 (((j : ℤ), (0 : ℤ)) : Vertex) ω)
    (fun ρ => |O.Bp ρ (latticeShift (((j : ℤ), (0 : ℤ)) : Vertex) ω) 0 ((1 : ℤ), (0 : ℤ)) -
      O.Bm ρ (latticeShift (((j : ℤ), (0 : ℤ)) : Vertex) ω) 0 ((1 : ℤ), (0 : ℤ))|)] at h1
  refine (h1.congr fun ρ => ?_).of_abs
  rw [edge_cov h502 j (mem_slopeSet_inter_int_of_mem hJ' ρ.2)]

/-- The jumps over the edges `(j e₁, (j+1) e₁)`, `j < N`, telescope to the jump over `(0, N e₁)`. -/
theorem sum_edge_jumps_eq {b₁ b₂ : Vertex → Vertex → ℝ} (h₁ : IsCocycle b₁) (h₂ : IsCocycle b₂)
    (N : ℕ) : ∑ j ∈ Finset.range N,
      (b₁ (((j : ℤ), (0 : ℤ)) : Vertex) ((((j + 1 : ℕ) : ℤ), (0 : ℤ)) : Vertex) -
        b₂ (((j : ℤ), (0 : ℤ)) : Vertex) ((((j + 1 : ℕ) : ℤ), (0 : ℤ)) : Vertex)) =
      b₁ 0 (((N : ℤ), (0 : ℤ)) : Vertex) - b₂ 0 (((N : ℤ), (0 : ℤ)) : Vertex) := by
  rw [Finset.sum_sub_distrib, sum_edge_increments h₁ N, sum_edge_increments h₂ N]

/-- The jump over `(0, N e₁)` is summable over `𝒥'(ω)` when the jumps over the edges are. -/
theorem summable_horizontal_jump_sums {O : OneSided} {J' : Config → Set Slope} (ω : Config)
    (hcoc : ∀ ρ ∈ J' ω, IsCocycle (O.Bp ρ ω) ∧ IsCocycle (O.Bm ρ ω))
    (hedge : ∀ j : ℕ, Summable (fun ρ : ↥(J' ω) =>
      O.Bp ρ ω (((j : ℤ), (0 : ℤ)) : Vertex) ((((j + 1 : ℕ) : ℤ), (0 : ℤ)) : Vertex) -
        O.Bm ρ ω (((j : ℤ), (0 : ℤ)) : Vertex) ((((j + 1 : ℕ) : ℤ), (0 : ℤ)) : Vertex)))
    (N : ℕ) : Summable (fun ρ : ↥(J' ω) =>
      O.Bp ρ ω 0 (((N : ℤ), (0 : ℤ)) : Vertex) - O.Bm ρ ω 0 (((N : ℤ), (0 : ℤ)) : Vertex)) := by
  refine (summable_sum (s := Finset.range N) (fun j _ => hedge j)).congr fun ρ => ?_
  exact sum_edge_jumps_eq (hcoc ρ ρ.2).1 (hcoc ρ ρ.2).2 N

end JumpFluxAux

open JumpFluxAux in
/-- **Birkhoff sums of the flux telescope.** -/
theorem Route.F539 (hF219 : Stmt.F219) (hF502 : Stmt.F502) (hF535 : Stmt.F535) : Stmt.F539 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO J' hJ' ξ hξ
  have h535 := (hF535 P hP hμ hQ hC hJ hO hJ').1
  have hB : ∀ᵐ ω ∂P, ∀ (x : Vertex), ∀ ρ ∈ slopeSet P ∩ J.int μ, ∀ y z : Vertex,
      O.Bp ρ (latticeShift x ω) y z = O.Bp ρ ω (y + x) (z + x) ∧
        O.Bm ρ (latticeShift x ω) y z = O.Bm ρ ω (y + x) (z + x) := by
    filter_upwards [hF502 P hP hμ hQ hC hJ hO] with ω h x ρ hρ y z
    exact ⟨(h x ρ hρ y z).2.2.2.2.1, (h x ρ hρ y z).2.2.2.2.2.1⟩
  have hedge := ae_summable_edge_jumps hP hJ' hB (by filter_upwards [h535] with ω h using h.1)
  filter_upwards [hF219 P hP hμ hQ hC hJ hO, hB, hedge] with ω h219 hBω hsumj N
  have hmem : ∀ ρ ∈ J' ω, ρ ∈ slopeSet P ∩ J.int μ := fun ρ hρ =>
    mem_slopeSet_inter_int_of_mem hJ' hρ
  have hcoc : ∀ ρ ∈ J' ω, IsCocycle (O.Bp ρ ω) ∧ IsCocycle (O.Bm ρ ω) := fun ρ hρ =>
    ⟨(h219 ρ (hmem ρ hρ) (O.Gp ρ ω, O.Bp ρ ω) (by simp)).1,
      (h219 ρ (hmem ρ hρ) (O.Gm ρ ω, O.Bm ρ ω) (by simp)).1⟩
  have hξj : ∀ j : ℕ, ξ (latticeShift (((j : ℤ), (0 : ℤ)) : Vertex) ω) =
      ∑' ρ : ↥(J' ω), (O.Bp ρ ω (((j : ℤ), (0 : ℤ)) : Vertex) ((((j + 1 : ℕ) : ℤ), (0 : ℤ)) : Vertex) -
        O.Bm ρ ω (((j : ℤ), (0 : ℤ)) : Vertex) ((((j + 1 : ℕ) : ℤ), (0 : ℤ)) : Vertex)) := by
    intro j
    rw [hξ, tsum_congr_set_coe
      (fun ρ => O.Bp ρ (latticeShift (((j : ℤ), (0 : ℤ)) : Vertex) ω) 0 ((1 : ℤ), (0 : ℤ)) -
        O.Bm ρ (latticeShift (((j : ℤ), (0 : ℤ)) : Vertex) ω) 0 ((1 : ℤ), (0 : ℤ)))
      (hJ'.2.1 (((j : ℤ), (0 : ℤ)) : Vertex) ω)]
    exact tsum_congr fun ρ => edge_cov hBω j (hmem ρ ρ.2)
  simp_rw [hξj]
  rw [← Summable.tsum_finsetSum (fun j _ => hsumj j)]
  exact tsum_congr fun ρ => sum_edge_jumps_eq (hcoc ρ ρ.2).1 (hcoc ρ ρ.2).2 N

end AhlbergHoffman.A2.PartF
