/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.IsCoalescingFamily
public import AhlbergHoffman.A2.Surface.Coalesce
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Statements.UnitDir
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.Core.Cocycle
public import AhlbergHoffman.A2.Prescribed.Core.Terminal
public import AhlbergHoffman.A2.Prescribed.Core.DeletedDistance
public import AhlbergHoffman.A2.Faces.Core.Calibration
public import AhlbergHoffman.A2.Faces.Core.Collection
public import AhlbergHoffman.A2.Faces.Core.ShapeEvent
public import AhlbergHoffman.A2.PartB.Defs
public import AhlbergHoffman.A2.Statements.OtherEdges
public import AhlbergHoffman.A2.Statements.LatticeShift
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.R418.Trap.Walk
public import AhlbergHoffman.A2.Prescribed.Obligations.Collection.EndChainAux

/-!
# All-root ends from a chain of feasible prescriptions
Part III, Section 2 (lem:collection: "Enumerate all lattice sites ... Their increasing unions give rays with common tails ... one sequence converges in prefixes simultaneously at every start").
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.A2.Prescribed

/-- **All-root ends from a chain of feasible prescriptions** (Part III, Section 2). Let `site` enumerate
all lattice sites and let `L k` be prescriptions (lists of finite paths from their starts to the common site `a k`) that
are feasible at every stage and where stage `k + 1` consists of the trivial path at `a (k + 1)`, the paths of stage `k`
continued by one nonempty finite path `W` from `a k` to `a (k + 1)`, and a path from `site k` to `a (k + 1)`. Then the
increasing unions of the paths form an end represented at every vertex, extending all prescribed paths, and there is one
sequence of terminals tending to `F` along which the geodesics from every start converge in prefixes to it. -/
theorem exists_isRepresentedEnd_of_chain (ω : Config) (hω : IsMetricConfig ω) (F : Filter (ℤ × ℤ))
    (T : ℕ → Set (ℤ × ℤ)) (hT : F.HasBasis (fun _ : ℕ => True) T) (hTmono : Antitone T)
    (site : ℕ → ℤ × ℤ) (hsite : Function.Surjective site) (a : ℕ → ℤ × ℤ)
    (L : (k : ℕ) → List (Σ u : ℤ × ℤ, grid.Walk u (a k)))
    (_hnil : (⟨a 0, SimpleGraph.Walk.nil⟩ : Σ u : ℤ × ℤ, grid.Walk u (a 0)) ∈ L 0)
    (hfeas : ∀ k, ∃ᶠ z in F, ∀ x ∈ L k, ∃ p : grid.Walk x.1 z, IsGeodesic ω p ∧
      x.2.length < p.length ∧ ∀ l ≤ x.2.length, p.getVert l = x.2.getVert l)
    (hstep : ∀ k, ∃ (W : grid.Walk (a k) (a (k + 1))) (ρ : grid.Walk (site k) (a (k + 1))),
      0 < W.length ∧ L (k + 1) = ⟨a (k + 1), SimpleGraph.Walk.nil⟩ :: ((L k).map (fun x =>
        (⟨x.1, x.2.append W⟩ : Σ u : ℤ × ℤ, grid.Walk u (a (k + 1)))) ++ [⟨site k, ρ⟩])) :
    ∃ (H : ℤ × ℤ → ℕ → ℤ × ℤ) (ζ : ℕ → ℤ × ℤ), IsRepresentedEnd ω H ∧ Tendsto ζ atTop F ∧
      (∀ k, ∀ x ∈ L k, ∀ l ≤ x.2.length, H x.1 l = x.2.getVert l) ∧
      ∀ (y : ℤ × ℤ) (m : ℕ), ∀ᶠ k in atTop, ∃ p : grid.Walk y (ζ k), IsGeodesic ω p ∧ m < p.length ∧
        ∀ l ≤ m, p.getVert l = H y l := by
  -- the two consequences of `hstep` used below
  have hext : ∀ k, ∃ W : grid.Walk (a k) (a (k + 1)), 0 < W.length ∧
      ∀ (y : ℤ × ℤ) (q : grid.Walk y (a k)), (⟨y, q⟩ : Σ u : ℤ × ℤ, grid.Walk u (a k)) ∈ L k →
        (⟨y, q.append W⟩ : Σ u : ℤ × ℤ, grid.Walk u (a (k + 1))) ∈ L (k + 1) := by
    intro k
    obtain ⟨W, ρ, hW, hL⟩ := hstep k
    refine ⟨W, hW, fun y q hq => ?_⟩
    rw [hL]
    exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.2 ⟨⟨y, q⟩, hq, rfl⟩))
  have hsiteL : ∀ k, ∃ ρ : grid.Walk (site k) (a (k + 1)),
      (⟨site k, ρ⟩ : Σ u : ℤ × ℤ, grid.Walk u (a (k + 1))) ∈ L (k + 1) := by
    intro k
    obtain ⟨W, ρ, hW, hL⟩ := hstep k
    refine ⟨ρ, ?_⟩
    rw [hL]
    exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_singleton_self _))
  -- the coordinates of the end: the common value of the paths of one start along the stages
  have hex : ∀ (y : ℤ × ℤ) (l : ℕ), ∃ v : ℤ × ℤ, ∃ k : ℕ, ∃ q : grid.Walk y (a k),
      (⟨y, q⟩ : Σ u : ℤ × ℤ, grid.Walk u (a k)) ∈ L k ∧ l ≤ q.length ∧ q.getVert l = v := by
    intro y l
    obtain ⟨k₁, hk₁⟩ := endChain_long hext hsiteL hsite y l
    obtain ⟨q, hq, hl⟩ := hk₁ k₁ le_rfl
    exact ⟨q.getVert l, k₁, q, hq, hl, rfl⟩
  choose H hH using hex
  have key : ∀ (k : ℕ) (y : ℤ × ℤ) (q : grid.Walk y (a k)),
      (⟨y, q⟩ : Σ u : ℤ × ℤ, grid.Walk u (a k)) ∈ L k → ∀ l ≤ q.length, H y l = q.getVert l := by
    intro k y q hq l hl
    obtain ⟨k', q', hq', hl', hv⟩ := hH y l
    rw [← hv]
    rcases le_total k k' with h | h
    · exact (endChain_getVert_eq_of_le hω hext hfeas h hq hq' hl hl').symm
    · exact endChain_getVert_eq_of_le hω hext hfeas h hq' hq hl' hl
  -- the terminals
  have hζ : ∀ k, ∃ z ∈ T k, ∀ x ∈ L k, ∃ p : grid.Walk x.1 z, IsGeodesic ω p ∧
      x.2.length < p.length ∧ ∀ l ≤ x.2.length, p.getVert l = x.2.getVert l :=
    fun k => (Filter.frequently_iff.1 (hfeas k)) (hT.mem_of_mem trivial)
  choose ζ hζT hζ using hζ
  refine ⟨H, ζ, ⟨fun y => ?_, fun x y => ?_⟩, ?_, ?_, ?_⟩
  · -- `H y` is a geodesic ray: every finite prefix is a prefix of a geodesic
    refine R418.Trap.mem_rays_of_approx fun m => ?_
    obtain ⟨k₁, hk₁⟩ := endChain_long hext hsiteL hsite y m
    obtain ⟨q, hq, hl⟩ := hk₁ k₁ le_rfl
    obtain ⟨p, hp, hlt, hpq⟩ := hζ k₁ _ hq
    have hlt' : q.length < p.length := hlt
    exact ⟨ζ k₁, p, hp, by omega, fun i hi =>
      (hpq i (hi.trans hl)).trans (key k₁ y q hq i (hi.trans hl)).symm⟩
  · -- common tails: the paths of two starts at a common stage continue by the same walks
    obtain ⟨k₁, hk₁⟩ := endChain_long hext hsiteL hsite x 0
    obtain ⟨k₂, hk₂⟩ := endChain_long hext hsiteL hsite y 0
    obtain ⟨qx, hqx, -⟩ := hk₁ (max k₁ k₂) (le_max_left _ _)
    obtain ⟨qy, hqy, -⟩ := hk₂ (max k₁ k₂) (le_max_right _ _)
    refine ⟨qx.length, qy.length, fun t => ?_⟩
    obtain ⟨V, hV, hVL⟩ := endChain_extend hext (max k₁ k₂) (max k₁ k₂ + t) (by omega)
    have e1 := key _ x _ (hVL x qx hqx) (qx.length + t)
      (by rw [SimpleGraph.Walk.length_append]; omega)
    have e2 := key _ y _ (hVL y qy hqy) (qy.length + t)
      (by rw [SimpleGraph.Walk.length_append]; omega)
    rw [e1, e2, SimpleGraph.Walk.getVert_append, SimpleGraph.Walk.getVert_append]
    simp
  · rw [hT.tendsto_right_iff]
    intro i _
    exact Filter.eventually_atTop.2 ⟨i, fun k hk => hTmono hk (hζT k)⟩
  · rintro k ⟨y, q⟩ hx l hl
    exact key k y q hx l hl
  · intro y m
    obtain ⟨k₁, hk₁⟩ := endChain_long hext hsiteL hsite y m
    refine Filter.eventually_atTop.2 ⟨k₁, fun k hk => ?_⟩
    obtain ⟨q, hq, hl⟩ := hk₁ k hk
    obtain ⟨p, hp, hlt, hpq⟩ := hζ k _ hq
    have hlt' : q.length < p.length := hlt
    refine ⟨p, hp, by omega, fun l hl' => ?_⟩
    rw [key k y q hq l (hl'.trans hl)]
    exact hpq l (hl'.trans hl)

end AhlbergHoffman.A2.Prescribed
