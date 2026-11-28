/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.VarParam.Omega5Chain
public import AhlbergHoffman.A2.PartF.Route.VarParam.EndpointValuesCylinders
public import AhlbergHoffman.A2.PartF.Route.AnchoredExcess.ExcessSupEqLimMinus

/-!
# Deterministic endpoint recovery

Helpers for the recovery of the two endpoints: admissible cylinders lie
strictly between the endpoints, and an immediate predecessor or successor
is unique among rays at a root.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace VarParamAux

theorem strict_of_mem_admissible {C : Canon} {J : Chart} {O : OneSided} {ω : Config}
    {v : Vertex} {ρ : Slope} {p : List Vertex} {g : Ray} (hmet : IsMetricConfig ω)
    (hp : O.Gp ρ ω v ∈ rays ω v) (hm : O.Gm ρ ω v ∈ rays ω v)
    (hadm : IsAdmissibleCyl C J O ω v ρ p)
    (hinterval : labelRays ω v ρ = endInterval C J O ω v ρ)
    (hg : g ∈ PartD.cyl ω v p) :
    cutLT C J ω v (O.Gp ρ ω v) g ∧ cutLT C J ω v g (O.Gm ρ ω v) := by
  have hi := hadm.2.2.1 hg
  rw [hinterval] at hi
  have hn : p ≠ PartD.pathPrefix (O.Gp ρ ω v) p.length ∧
      p ≠ PartD.pathPrefix (O.Gm ρ ω v) p.length := by
    constructor
    · intro he
      exact hadm.2.2.2 (by simp only [List.mem_cons]; exact Or.inl he)
    · intro he
      exact hadm.2.2.2 (by simp only [List.mem_cons]; exact Or.inr (Or.inl he))
  constructor
  · apply endsLT_of_endsLE_of_not_coalesce hi.2.1
    intro hc
    have he := eq_of_coalesce_of_mem_rays hmet hp hg.1 hc
    exact hn.1 (by rw [he]; exact (pathPrefix_eq_of_mem_cyl hg).symm)
  · apply endsLT_of_endsLE_of_not_coalesce hi.2.2
    intro hc
    have he := eq_of_coalesce_of_mem_rays hmet hg.1 hm hc
    exact hn.2 (by rw [← he]; exact (pathPrefix_eq_of_mem_cyl hg).symm)

theorem eq_of_immediate_predecessors {C : Canon} {J : Chart} {ω : Config} {v : Vertex}
    {g h u : Ray} (hmet : IsMetricConfig ω) (hE : C.G J.rStar ω v ∈ rays ω v)
    (hg : g ∈ rays ω v) (hh : h ∈ rays ω v)
    (hgu : cutLT C J ω v g u) (hhu : cutLT C J ω v h u)
    (hgn : ∀ w ∈ rays ω v, ¬ (cutLT C J ω v g w ∧ cutLT C J ω v w u))
    (hhn : ∀ w ∈ rays ω v, ¬ (cutLT C J ω v h w ∧ cutLT C J ω v w u)) : g = h := by
  by_cases hc : Coalesce g h
  · exact eq_of_coalesce_of_mem_rays hmet hg hh hc
  rcases PartD.endsLE_or_endsLT (E := C.G J.rStar ω v) (g := g) (h := h) hmet (by rw [hE.1]; exact hE)
    (by rw [hg.1]; exact hg) (by rw [hh.1]; exact hh) with hle | hlt
  · exact (hgn h hh ⟨endsLT_of_endsLE_of_not_coalesce hle hc, hhu⟩).elim
  · exact (hhn g hg ⟨hlt, hgu⟩).elim

theorem eq_of_immediate_successors {C : Canon} {J : Chart} {ω : Config} {v : Vertex}
    {g h u : Ray} (hmet : IsMetricConfig ω) (hE : C.G J.rStar ω v ∈ rays ω v)
    (hg : g ∈ rays ω v) (hh : h ∈ rays ω v)
    (hug : cutLT C J ω v u g) (huh : cutLT C J ω v u h)
    (hgn : ∀ w ∈ rays ω v, ¬ (cutLT C J ω v u w ∧ cutLT C J ω v w g))
    (hhn : ∀ w ∈ rays ω v, ¬ (cutLT C J ω v u w ∧ cutLT C J ω v w h)) : g = h := by
  by_cases hc : Coalesce g h
  · exact eq_of_coalesce_of_mem_rays hmet hg hh hc
  rcases PartD.endsLE_or_endsLT (E := C.G J.rStar ω v) (g := g) (h := h) hmet (by rw [hE.1]; exact hE)
    (by rw [hg.1]; exact hg) (by rw [hh.1]; exact hh) with hle | hlt
  · exact (hhn g hg ⟨hug, endsLT_of_endsLE_of_not_coalesce hle hc⟩).elim
  · exact (hgn h hh ⟨huh, hlt⟩).elim

theorem eq_of_mem_all_prefix_cylinders {ω : Config} {v : Vertex} {q h : Ray} {m₀ : ℕ}
    (hq : q 0 = v) (hh : ∀ m, m₀ ≤ m → h ∈ PartD.cyl ω v (PartD.pathPrefix q m)) : h = q := by
  funext n
  cases n with
  | zero => exact (hh m₀ le_rfl).1.1.trans hq.symm
  | succ n =>
    let m := max m₀ (n + 1)
    have hm : n < m := Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (le_max_right _ _)
    have he := (hh m (le_max_left _ _)).2 n (by simpa only [PartD.length_pathPrefix] using hm)
    rw [PartD.getElem_pathPrefix] at he
    exact he

theorem rayDefect_eq_zero_of_isBusemann {ω : Config} {v : Vertex} {g h : Ray} {B : Cocycle}
    (hg : g ∈ rays ω v) (hh : h ∈ rays ω v)
    (hBg : IsBusemann ω g B) (hBh : IsBusemann ω h B) (n : ℕ) :
    rayDefect ω g v (h n) hg = 0 := by
  have he : PartE.rayBusemann ω g v (h n) hg = PartE.rayBusemann ω h v (h n) hh := by
    rw [PartE.rayBusemann_eq_limBusemann, PartE.limBusemann_eq_of_isBusemann hBg,
      PartE.rayBusemann_eq_limBusemann, PartE.limBusemann_eq_of_isBusemann hBh]
  change (passageTime ω v (h n) : ℝ) - PartE.rayBusemann ω g v (h n) hg = 0
  rw [he]
  have hl := PartE.le_rayBusemann (z := h n) hh n
  have hu := PartE.rayBusemann_le (z := h n) hh
  simp only [Shape.passageTime_self, NNReal.coe_zero, sub_zero] at hl
  exact sub_eq_zero.mpr (le_antisymm hl hu)

theorem canonExcessPlus_eq_zero_of_isBusemann {O : OneSided} {ω : Config} {v : Vertex}
    {ρ : Slope} {g : Ray} (hg : g ∈ rays ω v) (hp : O.Gp ρ ω v ∈ rays ω v)
    (hBg : IsBusemann ω g (O.Bp ρ ω)) (hBp : IsBusemann ω (O.Gp ρ ω v) (O.Bp ρ ω)) :
    canonExcessPlus O ω v ρ g hg = 0 := by
  rw [canonExcessPlus_eq_iSup_nat]
  simp only [rayDefect_eq_zero_of_isBusemann hg hp hBg hBp, EReal.coe_zero, iSup_const]

theorem canonExcessMinus_eq_zero_of_isBusemann {O : OneSided} {ω : Config} {v : Vertex}
    {ρ : Slope} {g : Ray} (hg : g ∈ rays ω v) (hm : O.Gm ρ ω v ∈ rays ω v)
    (hBg : IsBusemann ω g (O.Bm ρ ω)) (hBm : IsBusemann ω (O.Gm ρ ω v) (O.Bm ρ ω)) :
    canonExcessMinus O ω v ρ g hg = 0 := by
  rw [canonExcessMinus_eq_iSup_nat]
  simp only [rayDefect_eq_zero_of_isBusemann hg hm hBg hBm, EReal.coe_zero, iSup_const]

end VarParamAux
end AhlbergHoffman.A2.PartF
