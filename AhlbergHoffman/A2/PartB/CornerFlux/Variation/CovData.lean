/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.CornerFlux.Variation.CovNodes
public import AhlbergHoffman.A2.PartB.CornerFlux.Variation.SelectedBusemann
public import AhlbergHoffman.A2.PartB.CornerFlux.Variation.SelectedParameters
public import AhlbergHoffman.A2.PartB.GapSetAux.B10Order

/-! # Environment translation of the ranked data

Translation of the Busemann cocycles of the canonical ends and of the rank order of the
selected interior ends. -/

@[expose] public section

open Set

namespace AhlbergHoffman.A2.PartB.CornerFlux

/-- The Busemann cocycle of the canonical end is covariant under translation of the
environment. -/
theorem busemann_cov_of_canonical {ω : Config} {z : Vertex} {G : Config → Vertex → Ray}
    {C C' : Cocycle}
    (hcov : ∀ k, G (latticeShift z ω) 0 k + z = G ω z k)
    (hC' : IsBusemann (latticeShift z ω) (G (latticeShift z ω) 0) C')
    (hC : IsBusemann ω (G ω z) C) : C' = shiftCocycle z C := by
  have ht := isBusemann_translate hC'
  have hray : (fun k => G (latticeShift z ω) 0 k + z) = G ω z := funext hcov
  rw [hray] at ht
  have := R418.isBusemann_unique ht hC
  funext x y
  have h := congrFun (congrFun this (x + z)) (y + z)
  simpa only [add_sub_cancel_right, shiftCocycle] using h

/-- A selected interior ray does not coalesce with the left end. -/
theorem not_coalesce_left_of_interior {ω : Config} (hω : IsMetricConfig ω)
    {Ga Gb : Config → Vertex → Ray} (hGa : ∀ x, Ga ω x ∈ rays ω x)
    (hca : ∀ x y, Coalesce (Ga ω x) (Ga ω y)) (hcb : ∀ x y, Coalesce (Gb ω x) (Gb ω y))
    {g : Ray} (hg : Interior Ga Gb ω (g 0) g) : ¬ Coalesce (Ga ω 0) g := by
  intro hc
  exact PartA.not_coalesce_of_endsCCW (Glue.isRay_planar hω.1 hg.1.2)
    (Glue.isRay_planar hω.1 (hGa 0).2) (interior_global_order hca hcb hg).rotate
    (PartA.coalesce_symmetric hc)

/-- The numerical rank of selected interior ends represents the cut order. -/
theorem endRank_lt_iff_of_interior {ω : Config} (hω : IsMetricConfig ω)
    {Ga Gb : Config → Vertex → Ray} (hGa : ∀ x, Ga ω x ∈ rays ω x)
    (hca : ∀ x y, Coalesce (Ga ω x) (Ga ω y)) (hcb : ∀ x y, Coalesce (Gb ω x) (Gb ω y))
    {σ : ℕ → Ray} (hσ : ∀ n, Interior Ga Gb ω (σ n 0) (σ n)) (i j : ℕ) :
    endRank (Ga ω 0) σ (σ i) < endRank (Ga ω 0) σ (σ j) ↔ EndsCCW (Ga ω 0) (σ i) (σ j) :=
  endRank_lt_iff_endsCCW hω (by simpa only [(hGa 0).1] using hGa 0) (fun n => (hσ n).1)
    (fun n => not_coalesce_left_of_interior hω hGa hca hcb (hσ n)) i j

/-- The end order cut at the left end is translation invariant. -/
theorem endsCCW_translate_iff {ω : Config} {z : Vertex} {Ga : Config → Vertex → Ray}
    (hθ : IsMetricConfig (latticeShift z ω))
    (hcov : ∀ k, Ga (latticeShift z ω) 0 k + z = Ga ω z k)
    (hcoal : Coalesce (Ga ω z) (Ga ω 0))
    (hE : Ga (latticeShift z ω) 0 ∈ rays (latticeShift z ω) (Ga (latticeShift z ω) 0 0))
    {a b : Ray} (ha : a ∈ rays (latticeShift z ω) (a 0))
    (hb : b ∈ rays (latticeShift z ω) (b 0)) :
    EndsCCW (Ga ω 0) (fun k => a k + z) (fun k => b k + z) ↔
      EndsCCW (Ga (latticeShift z ω) 0) a b := by
  have h := B10.endsCCW_shift_iff hθ hE ha hb
  have hray : (fun k => Ga (latticeShift z ω) 0 k + z) = Ga ω z := funext hcov
  rw [hray] at h
  rw [← h]
  exact (PartA.endsCCW_congr_coalesce_aux hcoal).symm

/-- The rank order of the selected ends is preserved by translation of the environment. -/
theorem endRank_lt_translate_iff {ω : Config} {z : Vertex} {Ga Gb : Config → Vertex → Ray}
    (hω : IsMetricConfig ω) (hθ : IsMetricConfig (latticeShift z ω))
    (hGa : ∀ x, Ga ω x ∈ rays ω x) (hca : ∀ x y, Coalesce (Ga ω x) (Ga ω y))
    (hcb : ∀ x y, Coalesce (Gb ω x) (Gb ω y))
    (hGaθ : ∀ x, Ga (latticeShift z ω) x ∈ rays (latticeShift z ω) x)
    (hcaθ : ∀ x y, Coalesce (Ga (latticeShift z ω) x) (Ga (latticeShift z ω) y))
    (hcbθ : ∀ x y, Coalesce (Gb (latticeShift z ω) x) (Gb (latticeShift z ω) y))
    (hcov : ∀ k, Ga (latticeShift z ω) 0 k + z = Ga ω z k)
    {σ σ' : ℕ → Ray} (hσ : ∀ n, Interior Ga Gb ω (σ n 0) (σ n))
    (hσ' : ∀ n, Interior Ga Gb (latticeShift z ω) (σ' n 0) (σ' n))
    {i' i j' j : ℕ} (hi : (fun k => σ' i' k + z) = σ i) (hj : (fun k => σ' j' k + z) = σ j) :
    endRank (Ga (latticeShift z ω) 0) σ' (σ' i') < endRank (Ga (latticeShift z ω) 0) σ' (σ' j') ↔
      endRank (Ga ω 0) σ (σ i) < endRank (Ga ω 0) σ (σ j) := by
  rw [endRank_lt_iff_of_interior hθ hGaθ hcaθ hcbθ hσ',
    endRank_lt_iff_of_interior hω hGa hca hcb hσ, ← hi, ← hj]
  exact (endsCCW_translate_iff hθ hcov (hca z 0) (by simpa only [(hGaθ 0).1] using hGaθ 0)
    (hσ' i').1 (hσ' j').1).symm

end AhlbergHoffman.A2.PartB.CornerFlux
