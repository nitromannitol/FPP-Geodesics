/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.NonCoalescence
public import AhlbergHoffman.A2.PartF.Stmt.OneSidedLimits
public import AhlbergHoffman.A2.PartF.Route.DetourCost.BasicNonneg
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.R418.Rayb.Supporting
public import AhlbergHoffman.Infra.RayGlue

/-!
# The non-coalescence bound: the detour bound

* `Route.F457`: fix `m > k₀`, `ε > 0`, the Busemann function `B₂` of `g₂` and
  `C_m = Σ_{k ≤ m} T(x₂, g_k) ≥ max_{k ≤ m} T(x₂, g_k)`. The choice of `z` gives `z ∈ V(g₁)`, the avoidance statement gives `R`, and the Busemann limit
  gives `r > max(m, R)` with `T(z, g_r) - T(x₂, g_r) < B₂(z, x₂) + ε`. The competitor construction, with `G_z` the geodesic from `z` to `g_r`
  and `V(g₁) ∩ V(g₂) = ∅`, gives a competitor `π`, which is admissible in `Δ_{m,k₀}(q)` with `r' = 0`, `s = r`.
  Hence `Δ_{m,k₀}(q) ≤ T(π) - T(x₂, g_r) < 4 T(x₁, x₂) + ε`, and `Δ_∞ = sup_{m > k₀} Δ_{m,k₀}`.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology NNReal

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux

namespace NonCoalescenceAux

/-- A competitor path `π` from `q 0` to `q r` (`r ≥ m`) that avoids the edges of `q⁺[k₀, m]` bounds `Δ_{m,k₀}(q; ω)` by
`T(π) - T(q 0, q r)` (the choice `r' = 0`, `s = r` in the infimum). -/
theorem detourCost_le_of_competitor {ω : Config} {q : ℤ → Vertex} (hq : IsBigeodesic ω q) {k₀ m : ℕ}
    (hm : k₀ < m) {r : ℕ} (hmr : m ≤ r) {a b : Vertex} (ha : a = q 0) (hb : b = q (r : ℤ))
    (π : grid.Walk a b) (hπ : π.IsPath)
    (hdisj : Disjoint {e | e ∈ π.edges} (segEdges (fun n : ℕ => q n) k₀ m)) :
    detourCost ω q hq k₀ m hm ≤ (((walkCost ω π : ℝ) - passageTime ω a b : ℝ) : EReal) := by
  subst ha hb
  have h0 : q 0 = q (-((0 : ℕ) : ℤ)) := by simp
  have hdisj' : Disjoint {e | e ∈ (π.copy h0 rfl).edges} (segEdges (fun n : ℕ => q n) k₀ m) := by
    simpa only [SimpleGraph.Walk.edges_copy] using hdisj
  unfold detourCost
  refine (iInf_le _ 0).trans ((iInf_le _ r).trans ((iInf_le _ hmr).trans ((iInf_le _ (π.copy h0 rfl)).trans
    ((iInf_le _ ((SimpleGraph.Walk.isPath_copy _ _ _).2 hπ)).trans ((iInf_le _ hdisj').trans ?_)))))
  rw [Glue.walkCost_copy, DetourCostAux.segmentTime_eq_passageTime]
  simp only [Nat.cast_zero, neg_zero, le_refl]

/-- An extended real that is at most `c + ε` for every `ε > 0` is at most `c`. -/
theorem ereal_le_coe_of_forall_pos {a : EReal} {c : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → a ≤ ((c + ε : ℝ) : EReal)) : a ≤ (c : EReal) := by
  induction a using EReal.rec with
  | bot => exact bot_le
  | top => exact absurd (h 1 one_pos) (not_le.2 (EReal.coe_lt_top _))
  | coe x => exact EReal.coe_le_coe_iff.2 (le_of_forall_pos_le_add fun ε hε => EReal.coe_le_coe_iff.1 (h ε hε))

/-- The Busemann function of a ray is antisymmetric. -/
theorem busemann_antisymm {ω : Config} {g : Ray} {B : Vertex → Vertex → ℝ} (hB : IsBusemann ω g B)
    (x y : Vertex) : B y x = -B x y := by
  have h0 : B x x = 0 := by
    have := R418.isBusemann_add hB x x x
    linarith
  have := R418.isBusemann_add hB x y x
  linarith

end NonCoalescenceAux

/-- **The detour bound**: `Δ_∞^{+,k₀}(q; ω) ≤ 4 T(x₁, x₂)`. -/
theorem Route.F457 (hF445 : Stmt.F445) (hF454 : Stmt.F454) (hF455 : Stmt.F455) (hF456 : Stmt.F456)
    (hF219 : Stmt.F219) : Stmt.F457 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO
  filter_upwards [hF445 P hP hμ hQ hC hJ hO, hF454 P hP hμ hQ hC hJ hO, hF219 P hP hμ hQ hC hJ hO,
    ae_isMetricConfig P hP] with ω h445 h454 h219 hω
  intro ρ hρ x₁ x₂ hlt G hGp hGg k₀ i hk₀ hi hiavoid q hq _ hq0 hqg
  have hrays : ∀ x, O.Gp ρ ω x ∈ rays ω x := fun x =>
    (h219 ρ hρ (O.Gp ρ ω, O.Bp ρ ω) (Set.mem_insert _ _)).2.2.1 x
  have hg₁ := hrays x₁
  have hg₂ := hrays x₂
  have hdisj := (h445 ρ hρ x₁ x₂ hlt).1
  obtain ⟨B₂, hB₂⟩ := R418.exists_isBusemann ω hg₂.2
  refine iSup₂_le fun m hm => NonCoalescenceAux.ereal_le_coe_of_forall_pos fun ε hε => ?_
  set Cm : ℝ := ∑ k ∈ Finset.range (m + 1), (passageTime ω x₂ (O.Gp ρ ω x₂ k) : ℝ)
  have hCm : ∀ k : ℕ, k ≤ m → (passageTime ω x₂ (O.Gp ρ ω x₂ k) : ℝ) ≤ Cm := fun k hk =>
    Finset.single_le_sum (f := fun k => (passageTime ω x₂ (O.Gp ρ ω x₂ k) : ℝ))
      (fun _ _ => NNReal.coe_nonneg _) (Finset.mem_range.2 (Nat.lt_succ_of_le hk))
  obtain ⟨z, hz, hz₁, hz₂⟩ := h454 ρ hρ x₁ x₂ hlt B₂ hB₂ m Cm hCm
  obtain ⟨R, hR⟩ := hF455 ω hg₂ hB₂ m Cm hCm x₁ z hz₁ hz₂
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((hB₂ z x₂).eventually (gt_mem_nhds (lt_add_of_pos_right (B₂ z x₂) hε)))
  have hr1 : m < max (m + 1) (max R N) := lt_of_lt_of_le (Nat.lt_succ_self m) (le_max_left _ _)
  have hr2 : R ≤ max (m + 1) (max R N) := (le_max_left R N).trans (le_max_right _ _)
  have hr3 : N ≤ max (m + 1) (max R N) := (le_max_right R N).trans (le_max_right _ _)
  set r := max (m + 1) (max R N)
  have hrN := hN r hr3
  obtain ⟨Gz, hGz, -⟩ := hω.2.2 z (O.Gp ρ ω x₂ r)
  have hGzp := Glue.isPath_of_isGeodesic hω.1 hGz
  obtain ⟨kz, rfl⟩ := hz
  obtain ⟨π, hπp, hπd, hπc⟩ := @hF456 ω x₁ x₂ (O.Gp ρ ω x₁) (O.Gp ρ ω x₂) hg₁ hg₂ hdisj k₀ m r kz
    (by omega) hm hr1 G ⟨hGp, hGg⟩ (fun j hj => hiavoid j (by omega)) Gz ⟨hGzp, hGz⟩
    (hR r hr2 Gz hGzp hGz)
  have hseg : segEdges (fun n : ℕ => q n) k₀ m = segEdges (O.Gp ρ ω x₂) k₀ m := by rw [hqg]
  have hdisj' : Disjoint {e | e ∈ π.edges} (segEdges (fun n : ℕ => q n) k₀ m) := by
    rw [hseg]; exact hπd
  refine (NonCoalescenceAux.detourCost_le_of_competitor hq hm hr1.le hq0.symm (congrFun hqg r).symm π hπp
    hdisj').trans (EReal.coe_le_coe_iff.2 ?_)
  have hswap := NonCoalescenceAux.busemann_antisymm hB₂ x₂ (O.Gp ρ ω x₁ kz)
  have hcomm := R418.passageTime_comm ω x₂ x₁
  linarith

end AhlbergHoffman.A2.PartF
