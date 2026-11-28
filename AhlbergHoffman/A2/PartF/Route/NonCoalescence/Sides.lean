/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.NonCoalescence
public import AhlbergHoffman.A2.PartF.Stmt.OneSidedLimits
public import AhlbergHoffman.A2.PartD.Route.Psi.CutOrder
public import AhlbergHoffman.A2.PartB.GapSetAux.B08Ideal
public import AhlbergHoffman.A2.PartA.NonAlternationAuxOrder
public import AhlbergHoffman.R418.Basic.Geodesic
public import AhlbergHoffman.R418.Exist.Hitting

/-!
# The non-coalescence bound: the rays `g₁`, `g₂` and the defect chain

* `Route.F445`: `G_{ρ+}` is a compatible out-degree-one graph (by calibration), so a common vertex of `g₁` and `g₂` makes the two rays coalesce, which the strict cut order
  `end(g₂) ≺ end(g₁)` forbids; the suffix `g₁[k, ∞)` is `G_{ρ+}(g₁ k)` and has the end of `g₁`.
* `Route.F451`: `B_{ρ+}` is an additive cocycle dominated by `T`
  that is tight along `g₁`, hence calibrated by `T` there; the defect formula is additivity and antisymmetry of the
  two cocycles `B_{ρ+}`, `B₂`, and the bound is domination of both.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux

namespace NonCoalescenceAux

/-- The strict cut order is invariant under replacing its upper argument by a coalescing ray. -/
theorem cutLT_congr_right {C : Canon} {J : Chart} {ω : Config} {x : Vertex} {g h h' : Ray}
    (hc : Coalesce h h') (H : cutLT C J ω x g h) : cutLT C J ω x g h' := by
  rcases H with ⟨hg, hh⟩ | H
  · exact Or.inl ⟨hg, fun h'E => hh (PartA.coalesce_trans hc h'E)⟩
  · exact Or.inr ((PartB.GapSetAux.endsCCW_congr_coalesce_all (PartA.coalesce_symmetric
      (⟨0, 0, fun _ => rfl⟩ : Coalesce (C.G J.rStar ω x) (C.G J.rStar ω x)))
      (PartA.coalesce_symmetric (⟨0, 0, fun _ => rfl⟩ : Coalesce g g)) hc).1 H)

/-- Two coalescing rays are not strictly ordered in the cut order. -/
theorem not_coalesce_of_cutLT {C : Canon} {J : Chart} {ω : Config} {x : Vertex} {g h : Ray}
    (H : cutLT C J ω x g h) : ¬ Coalesce g h :=
  fun hc => PartD.EndsLT.not_endsLE H (Or.inl (PartA.coalesce_symmetric hc))

/-- The first coordinate of a cocycle on the diagonal vanishes. -/
theorem cocycle_self {b : Vertex → Vertex → ℝ} (hb : IsCocycle b) (x : Vertex) : b x x = 0 := by
  have h := hb x x x
  linarith

/-- A cocycle that is tight along a geodesic ray is the passage time between the root and any vertex of the ray. -/
theorem cocycle_eq_passageTime_of_tightFor {ω : Config} {b : Vertex → Vertex → ℝ} (hb : IsCocycle b)
    {g : Ray} (hg : TightFor ω b g) (k : ℕ) :
    b (g 0) (g k) = (passageTime ω (g 0) (g k) : ℝ) := by
  induction k with
  | zero => rw [cocycle_self hb, R418.Exist.passageTime_self]; simp
  | succ k ih =>
    rw [hb (g 0) (g k) (g (k + 1)), ih, hg.2 k]
    exact (R418.passageTime_ray_add hg.1 (Nat.zero_le k) (Nat.le_succ k)).symm

/-- A cocycle is antisymmetric. -/
theorem cocycle_antisymm {b : Vertex → Vertex → ℝ} (hb : IsCocycle b) (x y : Vertex) :
    b y x = -b x y := by
  have h := hb x y x
  rw [cocycle_self hb] at h
  linarith

end NonCoalescenceAux

/-- **Disjoint rays**: the rays `g₁`, `g₂` are disjoint and `G_{ρ+}` follows `g₁`. -/
theorem Route.F445 (hF219 : Stmt.F219) : Stmt.F445 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO
  filter_upwards [hF219 P hP hμ hQ hC hJ hO] with ω h219
  intro ρ hρ x₁ x₂ hlt
  have hcompat : ∀ x k n, O.Gp ρ ω (O.Gp ρ ω x k) n = O.Gp ρ ω x (k + n) :=
    (h219 ρ hρ (O.Gp ρ ω, O.Bp ρ ω) (Set.mem_insert _ _)).2.2.2.2
  refine ⟨Set.disjoint_left.2 ?_, fun k => ⟨funext fun n => hcompat x₁ k n, ?_⟩⟩
  · rintro v ⟨i, hi⟩ ⟨j, hj⟩
    refine NonCoalescenceAux.not_coalesce_of_cutLT hlt ⟨j, i, fun k => ?_⟩
    rw [← hcompat x₁ i k, ← hcompat x₂ j k, hi, hj]
  · refine NonCoalescenceAux.cutLT_congr_right (g := O.Gp ρ ω x₂) (h := O.Gp ρ ω x₁) ⟨k, 0, ?_⟩ hlt
    intro n
    rw [Nat.zero_add, hcompat x₁ k n]

/-- **The defect chain** of `B_{ρ+}` against `B₂`. -/
theorem Route.F451 (hF219 : Stmt.F219) : Stmt.F451 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO
  filter_upwards [hF219 P hP hμ hQ hC hJ hO] with ω h219
  intro ρ hρ x₁ x₂ _ B₂ hB₂ z hz
  obtain ⟨hcoc, hdom, hrays, htight, -⟩ := h219 ρ hρ (O.Gp ρ ω, O.Bp ρ ω) (Set.mem_insert _ _)
  dsimp only at hcoc hdom hrays htight
  have hcoc₂ : IsCocycle B₂ := isCocycle_of_isBusemann hB₂
  have hdom₂ : IsDominated ω B₂ := isDominated_of_isBusemann hB₂
  obtain ⟨k, rfl⟩ := hz
  have h0 : O.Gp ρ ω x₁ 0 = x₁ := (hrays x₁).1
  have hcal := NonCoalescenceAux.cocycle_eq_passageTime_of_tightFor hcoc (htight x₁) k
  rw [h0] at hcal
  have hs1 := hcoc x₁ x₂ (O.Gp ρ ω x₁ k)
  have hs2 := hcoc₂ x₁ x₂ (O.Gp ρ ω x₁ k)
  have ha1 := NonCoalescenceAux.cocycle_antisymm hcoc x₂ (O.Gp ρ ω x₁ k)
  have ha2 := NonCoalescenceAux.cocycle_antisymm hcoc₂ x₂ (O.Gp ρ ω x₁ k)
  refine ⟨?_, ?_⟩
  · unfold bDefect
    linarith
  · have h1 := hdom x₁ x₂
    have h2 := hdom₂ x₁ x₂
    have h3 := (abs_le.1 h1).2
    have h4 := (abs_le.1 h2).1
    linarith

end AhlbergHoffman.A2.PartF
