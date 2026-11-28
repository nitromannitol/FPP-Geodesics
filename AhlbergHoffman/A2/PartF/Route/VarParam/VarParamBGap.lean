/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.VarParam

/-!
# The profile on a gap

On a gap `(l, r)` of `(0, 𝔏_ρ) ∖ K_ρ` the function `v ↦ b_{ρ,v}(0, x)` is affine,
so the profile `a_{ρ,t}(x)` is the chord slope; additivity turns the increment along an edge into the chord slope of
`b_{ρ,·}(x, y)`, whose sign is read off from domination by `T` and tightness at an endpoint.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux

namespace VarParamAux

/-- On an interval where `B` is the affine interpolation of its endpoint values, the derivative of the
potential at an interior point is the chord slope. -/
theorem deriv_eq_chord {B : ℝ → Cocycle} {l r t : ℝ} (hlt : l < t) (htr : t < r)
    (haff : ∀ s ∈ Icc l r, ∀ x y, B s x y = (r - s) / (r - l) * B l x y + (s - l) / (r - l) * B r x y)
    (y : Vertex) : deriv (fun s => B s 0 y) t = (B r 0 y - B l 0 y) / (r - l) := by
  have hlr : l < r := hlt.trans htr
  have hne : r - l ≠ 0 := (sub_pos.2 hlr).ne'
  have heq : (fun s => B s 0 y) =ᶠ[𝓝 t]
      fun s => (r - s) / (r - l) * B l 0 y + (s - l) / (r - l) * B r 0 y := by
    filter_upwards [Ioo_mem_nhds hlt htr] with s hs
    exact haff s ⟨hs.1.le, hs.2.le⟩ 0 y
  have hd : HasDerivAt (fun s => (r - s) / (r - l) * B l 0 y + (s - l) / (r - l) * B r 0 y)
      ((-1) / (r - l) * B l 0 y + 1 / (r - l) * B r 0 y) t := by
    have h1 : HasDerivAt (fun s => (r - s) / (r - l)) ((-1) / (r - l)) t :=
      ((hasDerivAt_id t).const_sub r).div_const (r - l)
    have h2 : HasDerivAt (fun s => (s - l) / (r - l)) (1 / (r - l)) t :=
      ((hasDerivAt_id t).sub_const l).div_const (r - l)
    exact (h1.mul_const (B l 0 y)).add (h2.mul_const (B r 0 y))
  rw [heq.deriv_eq, hd.deriv]
  field_simp
  ring

end VarParamAux

theorem Route.F716 (hF711 : Stmt.F711) : Stmt.F716 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO Ms Xint D hD
  filter_upwards [hF711 P hP hμ hQ hC hJ hO Ms Xint D hD, hD.affine_on_gaps] with ω h711 haff
  intro ρ hρ l r hl hr hlr hsub t ht
  have hb := (Ioo_subset_Ioo_iff hlr).1 (hsub.trans sdiff_subset)
  have hlI : l ∈ Icc 0 (D.L ω ρ) := ⟨hb.1, hlr.le.trans hb.2⟩
  have hrI : r ∈ Icc 0 (D.L ω ρ) := ⟨hb.1.trans hlr.le, hb.2⟩
  obtain ⟨hadl, hdoml, -⟩ := h711 ρ hρ l hlI
  obtain ⟨hadr, hdomr, -⟩ := h711 ρ hρ r hrI
  have hform := haff ρ hρ l r hl hr hlr hsub
  have hprof : ∀ x : Vertex, Profile (D.bAt ρ) ω t x = (D.b ω ρ r 0 x - D.b ω ρ l 0 x) / (r - l) :=
    fun x => VarParamAux.deriv_eq_chord (B := fun s => D.b ω ρ s) ht.1.1 ht.1.2 hform x
  have hpos : 0 < r - l := sub_pos.2 hlr
  refine ⟨hprof, fun x y _ => ?_⟩
  have hdiff : Profile (D.bAt ρ) ω t y - Profile (D.bAt ρ) ω t x =
      (D.b ω ρ r x y - D.b ω ρ l x y) / (r - l) := by
    rw [hprof y, hprof x, ← sub_div]
    congr 1
    have h1 := hadr 0 x y
    have h2 := hadl 0 x y
    linarith only [h1, h2]
  constructor
  · intro hT
    have : 0 ≤ (D.b ω ρ r x y - D.b ω ρ l x y) / (r - l) := by
      apply div_nonneg _ hpos.le
      linarith only [hT, le_abs_self (D.b ω ρ l x y), hdoml x y]
    linarith only [hdiff, this]
  · intro hT
    have : (D.b ω ρ r x y - D.b ω ρ l x y) / (r - l) ≤ 0 := by
      apply div_nonpos_of_nonpos_of_nonneg _ hpos.le
      linarith only [hT, le_abs_self (D.b ω ρ r x y), hdomr x y]
    linarith only [hdiff, this]

end AhlbergHoffman.A2.PartF
