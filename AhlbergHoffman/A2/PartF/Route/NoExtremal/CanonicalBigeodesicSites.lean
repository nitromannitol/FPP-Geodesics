/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.PalmSystem.TwoSided
public import AhlbergHoffman.A2.PartF.Route.NoExtremal.WlogIntPlusRotation
public import AhlbergHoffman.A2.PartF.Stmt.OneSidedLimits

/-!
# Transport of ordered sites under order-reversing symmetries

Auxiliary results for the half-turn and reflection transports. Choose site data
on every section admitting an enumeration; identify it with the reversed,
transformed original enumeration on the Palm space, then check the inverse.
-/

@[expose] public section
open MeasureTheory Filter Set
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace NoExtremalAux

/-- Site data exist for every horizontal family, without probabilistic assumptions. -/
theorem exists_siteData_unconditionally (μ : PlaneNorm) (C : Canon) (J : Chart) (t H : ℝ) :
    ∃ X : Config → Slope → ℤ → Vertex, IsSiteData μ C J t H X := by
  classical
  let X := fun ω ρ => if h : ∃ x, IsSiteEnumeration μ C J t H ω ρ x then h.choose else fun _ => 0
  refine ⟨X, ?_⟩
  intro ω ρ x hx
  dsimp [X]
  rw [dite_eq_left ⟨x, hx⟩]
  exact PalmSystemAux.orderedEnumeration_unique (Exists.choose_spec ⟨x, hx⟩) hx

/-- Reversing the integer index compensates for reversal of the first coordinate. -/
theorem orderedEnumeration_reverse_image {A : Vertex → Vertex}
    (hA0 : A 0 = 0) (hA1 : ∀ v, (A v).1 = -v.1)
    {S : Set Vertex} {x : ℤ → Vertex} (hx : IsOrderedEnumeration S x) :
    IsOrderedEnumeration (A '' S) (fun m => A (x (-m))) := by
  refine ⟨by simpa only [neg_zero, hx.1] using hA0, ?_, ?_⟩
  · intro m
    rw [hA1, hA1]
    apply neg_lt_neg
    exact (strictMono_int_of_lt_succ hx.2.1) (by omega)
  · ext v
    constructor
    · rintro ⟨m, rfl⟩
      exact ⟨x (-m), hx.2.2 ▸ mem_range_self (-m), rfl⟩
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨m, rfl⟩ := hx.2.2.symm ▸ hw
      exact ⟨-m, by simp only [neg_neg]⟩

/-- An order-reversing spatial symmetry transports sites and the inverse map. -/
theorem exists_sites_inverse_of_symmetry
    {P : Measure Config} [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} {C C' : Canon} {J J' : Chart} {t H : ℝ}
    {X : Config → Slope → ℤ → Vertex}
    (e : Config → Config) (s : Slope → Slope) (A : Vertex → Vertex)
    (he : MeasurePreserving e P P)
    (hA0 : A 0 = 0) (hA1 : ∀ v, (A v).1 = -v.1)
    (hAneg : ∀ v, A (-v) = -A v)
    (hshift : ∀ ω v, e (latticeShift (A v) ω) = latticeShift v (e ω))
    (hspace : ∀ᵐ ω ∂P, ∀ ρ, (ω, ρ) ∈ palmSpace μ C' J' t H ↔
      (e ω, s ρ) ∈ palmSpace μ C J t H)
    (hset : ∀ᵐ ω ∂P, ∀ ρ, horizontalSet μ C' J' t H 0 ρ ω =
      A '' horizontalSet μ C J t H 0 (s ρ) (e ω))
    (henum : ∀ᵐ ω ∂P, ∀ ρ, (ω, ρ) ∈ palmSpace μ C J t H →
      IsSiteEnumeration μ C J t H ω ρ (X ω ρ))
    (hcov : ∀ᵐ ω ∂P, ∀ ρ, (ω, ρ) ∈ palmSpace μ C J t H → ∀ m,
      (latticeShift (X ω ρ m) ω, ρ) ∈ palmSpace μ C J t H ∧
      ∀ k, X (latticeShift (X ω ρ m) ω) ρ k = X ω ρ (m + k) - X ω ρ m) :
    ∃ (X' : Config → Slope → ℤ → Vertex) (R' : Config × Slope → Config × Slope),
      IsSiteData μ C' J' t H X' ∧ IsPalmInverse P μ C' J' t H X' R' ∧
      (∀ᵐ ω ∂P, ∀ ρ, (ω, ρ) ∈ palmSpace μ C' J' t H →
        ∀ m, X' ω ρ m = A (X (e ω) (s ρ) (-m))) ∧
      ∀ ω ρ, R' (ω, ρ) = (latticeShift (A (X (e ω) (s ρ) 1)) ω, ρ) := by
  obtain ⟨X', hX'⟩ := exists_siteData_unconditionally μ C' J' t H
  let R' : Config × Slope → Config × Slope := fun z =>
    (latticeShift (A (X (e z.1) (s z.2) 1)) z.1, z.2)
  have hxeq : ∀ᵐ ω ∂P, ∀ ρ, (ω, ρ) ∈ palmSpace μ C' J' t H →
      ∀ m, X' ω ρ m = A (X (e ω) (s ρ) (-m)) := by
    filter_upwards [hspace, hset, he.quasiMeasurePreserving.ae henum] with ω hp hs hn ρ hz m
    have hx := orderedEnumeration_reverse_image hA0 hA1 (hn (s ρ) ((hp ρ).1 hz))
    rw [← hs ρ] at hx
    exact congrFun (hX' ω ρ _ hx) m
  have hall : ∀ᵐ ω ∂P, ∀ v : Vertex,
      (∀ ρ, (latticeShift v ω, ρ) ∈ palmSpace μ C' J' t H ↔
        (e (latticeShift v ω), s ρ) ∈ palmSpace μ C J t H) ∧
      (∀ ρ, (latticeShift v ω, ρ) ∈ palmSpace μ C' J' t H →
        ∀ m, X' (latticeShift v ω) ρ m = A (X (e (latticeShift v ω)) (s ρ) (-m))) := by
    apply ae_all_iff.mpr
    intro v
    have hm : MeasurePreserving (latticeShift v) P P := by
      rw [latticeShift_eq_shift]
      exact hP.ergodic.1.measurePreserving_shift v
    exact hm.quasiMeasurePreserving.ae (hspace.and hxeq)
  refine ⟨X', R', hX', ?_, hxeq, fun _ _ => rfl⟩
  filter_upwards [hspace, hxeq, hall, he.quasiMeasurePreserving.ae henum,
    he.quasiMeasurePreserving.ae hcov] with ω hp hx hall hn hc ρ hz
  have hz0 := (hp ρ).1 hz
  have hzero := (hn (s ρ) hz0).1
  have hminus := hc (s ρ) hz0 (-1)
  have hplus := hc (s ρ) hz0 1
  have hx1 : X' ω ρ 1 = A (X (e ω) (s ρ) (-1)) := hx ρ hz 1
  have hem : e (latticeShift (X' ω ρ 1) ω) =
      latticeShift (X (e ω) (s ρ) (-1)) (e ω) := by rw [hx1, hshift]
  have her : e (latticeShift (A (X (e ω) (s ρ) 1)) ω) =
      latticeShift (X (e ω) (s ρ) 1) (e ω) := hshift _ _
  constructor
  · change (latticeShift (A (X (e (latticeShift (X' ω ρ 1) ω)) (s ρ) 1))
      (latticeShift (X' ω ρ 1) ω), ρ) = (ω, ρ)
    rw [hem, hminus.2 1]
    simp only [neg_add_cancel, hzero, zero_sub, hAneg]
    rw [← hx1, latticeShift_latticeShift, add_neg_cancel, latticeShift_zero]
  · have hzR : (latticeShift (A (X (e ω) (s ρ) 1)) ω, ρ) ∈ palmSpace μ C' J' t H := by
      apply ((hall _).1 ρ).2
      rw [her]
      exact hplus.1
    have hxR := (hall _).2 ρ hzR 1
    rw [her, hplus.2 (-1)] at hxR
    simp only [add_neg_cancel, hzero, zero_sub, hAneg] at hxR
    change (latticeShift (X' (latticeShift (A (X (e ω) (s ρ) 1)) ω) ρ 1)
      (latticeShift (A (X (e ω) (s ρ) 1)) ω), ρ) = (ω, ρ)
    rw [hxR, latticeShift_latticeShift, add_neg_cancel, latticeShift_zero]

end NoExtremalAux
end AhlbergHoffman.A2.PartF
