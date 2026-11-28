/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.TwoSided
public import AhlbergHoffman.A2.PartF.Route.TwoSided.EndsChart

/-!
# The reflection of the heavy objects

Proof of `reflected_heavy_objects_iff`. With `H = gridHRefl` and
`Hc = PartA.configMap H`, for every `ω` and `x`: the cone height of the reflected data is that of the
original data at `(Hc ω, H u)` (the rays of `C'` are the images under `H` of those of `C`, with the
chart endpoints swapped, and `s_J |w₁ - u₁| ∓ (w₂ - u₂)` is invariant under `(w, u) ↦ (Hw, Hu)`); the
heavy slopes correspond (bigeodesics, Busemann linearity and edges are transported by `H`, the
interior of the chart by `mem_int_Hs_iff`); the box `K₁(x)` and the lattice `Λ_{H₀}` are invariant
under `H`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux

namespace TwoSidedAux

theorem mapEdgeSet_gridHRefl_gridHRefl (e : Edge) :
    gridHRefl.mapEdgeSet (gridHRefl.mapEdgeSet e) = e := by
  apply Subtype.ext
  change Sym2.map gridHRefl (Sym2.map gridHRefl e.1) = e.1
  rw [Sym2.map_map]
  have h : (⇑gridHRefl ∘ ⇑gridHRefl) = id := funext gridHRefl_gridHRefl
  rw [h, Sym2.map_id]
  rfl

/-- The union of the images of two sets under `H` and the supremum over it. -/
theorem iSup_image_union_gridHRefl (S T : Set Vertex) (φ ψ : Vertex → ℝ)
    (h : ∀ w, φ (gridHRefl w) = ψ w) :
    ⨆ w ∈ gridHRefl '' S ∪ gridHRefl '' T, (φ w : EReal) = ⨆ w ∈ T ∪ S, (ψ w : EReal) := by
  rw [← Set.image_union, iSup_image, Set.union_comm]
  exact biSup_congr fun w _ => by rw [h w]

theorem coneHeight_reflected {Hs : Slope → Slope} (hHs : ∀ ρ u, Hs ρ u = ρ (planeH u))
    {C C' : Canon} {J J' : Chart}
    (hG : ∀ r ω x n, C'.G r ω x n =
      gridHRefl (C.G (Hs r) (PartA.configMap gridHRefl ω) (gridHRefl x) n))
    (hl : J'.ρl = Hs J.ρr) (hr : J'.ρr = Hs J.ρl) (ω : Config) (u : Vertex) :
    coneHeight C' J' ω u = coneHeight C J (PartA.configMap gridHRefl ω) (gridHRefl u) := by
  have hHH := Hs_Hs hHs
  have hrange : ∀ r, Set.range (C'.G r ω u) =
      gridHRefl '' Set.range (C.G (Hs r) (PartA.configMap gridHRefl ω) (gridHRefl u)) := by
    intro r
    ext w
    simp only [Set.mem_range, Set.mem_image, hG]
    constructor
    · rintro ⟨n, rfl⟩
      exact ⟨_, ⟨n, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
      exact ⟨n, rfl⟩
  have e1 : Hs J'.ρl = J.ρr := by rw [hl, hHH]
  have e2 : Hs J'.ρr = J.ρl := by rw [hr, hHH]
  have e3 : Hs (-J'.ρl) = -J.ρr := by rw [Hs_neg hHs, e1]
  have e4 : Hs (-J'.ρr) = -J.ρl := by rw [Hs_neg hHs, e2]
  unfold coneHeight
  rw [hrange J'.ρl, hrange J'.ρr, hrange (-J'.ρl), hrange (-J'.ρr), e1, e2, e3, e4]
  refine congrArg₂ max ?_ ?_
  · refine iSup_image_union_gridHRefl _ _ _ _ fun w => ?_
    simp only [gridHRefl_apply]
    push_cast
    rw [show |-(w.1 : ℝ) - u.1| = |(w.1 : ℝ) - -(u.1 : ℝ)| by
      rw [← abs_neg]
      ring_nf]
  · refine iSup_image_union_gridHRefl _ _ _ _ fun w => ?_
    simp only [gridHRefl_apply]
    push_cast
    rw [show |-(w.1 : ℝ) - u.1| = |(w.1 : ℝ) - -(u.1 : ℝ)| by
      rw [← abs_neg]
      ring_nf]

/-- One direction of the correspondence of heavy slopes: `Hs` carries `Sbi^heavy_{J₁}(x; ω)` into
`Sbi^heavy_{J₂}(Hx; Hc ω)` when `J₁ = (Hs ρ_r, Hs ρ_ℓ)` for `J₂ = (ρ_ℓ, ρ_r)`. -/
theorem heavyBigeoSlopes_reflect {μ : PlaneNorm}
    (hsym : ∀ x, μ.1 (planeRot x) = μ.1 x ∧ μ.1 (planeRefl x) = μ.1 x)
    {Hs : Slope → Slope} (hHs : ∀ ρ u, Hs ρ u = ρ (planeH u)) {J₁ J₂ : Chart}
    (hl : J₁.ρl = Hs J₂.ρr) (hr : J₁.ρr = Hs J₂.ρl) {t₀ : ℝ} {ω : Config} {x : Vertex}
    {ρ : Slope} (h : ρ ∈ heavyBigeoSlopes μ J₁ t₀ ω x) :
    Hs ρ ∈ heavyBigeoSlopes μ J₂ t₀ (PartA.configMap gridHRefl ω) (gridHRefl x) := by
  obtain ⟨hρ, e, hxe, hte, q, hq, hbl, hue⟩ := h
  obtain ⟨hq0, hqi, hqb, ρ'', hρ''int, hρ''⟩ := mem_Qbi₀.1 hq
  refine ⟨(mem_int_Hs_iff hsym hHs hl hr ρ).1 hρ, gridHRefl.mapEdgeSet e, ?_, ?_,
    fun n => gridHRefl (q n), ?_, ?_, ?_⟩
  · exact Sym2.mem_map.2 ⟨x, hxe, rfl⟩
  · change t₀ < (ω (gridHRefl.mapEdgeSet (gridHRefl.mapEdgeSet e)) : ℝ)
    rw [mapEdgeSet_gridHRefl_gridHRefl]
    exact hte
  · refine mem_Qbi₀.2 ⟨by simp [hq0], gridHRefl.injective.comp hqi,
      (isBigeodesic_configMap_gridHRefl_iff ω q).2 hqb, Hs ρ'',
      (mem_int_Hs_iff hsym hHs hl hr ρ'').1 hρ''int, ?_⟩
    exact (busemannLinearTo_Hs_iff hHs ω (fun n : ℕ => q n) ρ'').2 hρ''
  · exact (busemannLinearTo_Hs_iff hHs ω (fun n : ℕ => q n) ρ).2 hbl
  · obtain ⟨n, hn⟩ := hue
    refine ⟨n, ?_⟩
    change _ = Sym2.map gridHRefl (e : Sym2 Vertex)
    rw [← hn, Sym2.map_mk]

theorem mem_heavyBigeoSlopes_Hs_iff {μ : PlaneNorm}
    (hsym : ∀ x, μ.1 (planeRot x) = μ.1 x ∧ μ.1 (planeRefl x) = μ.1 x)
    {Hs : Slope → Slope} (hHs : ∀ ρ u, Hs ρ u = ρ (planeH u)) {J J' : Chart}
    (hl : J'.ρl = Hs J.ρr) (hr : J'.ρr = Hs J.ρl) (t₀ : ℝ) (ω : Config) (x : Vertex)
    (ρ : Slope) :
    ρ ∈ heavyBigeoSlopes μ J' t₀ ω x ↔
      Hs ρ ∈ heavyBigeoSlopes μ J t₀ (PartA.configMap gridHRefl ω) (gridHRefl x) := by
  have hHH := Hs_Hs hHs
  constructor
  · exact fun h => heavyBigeoSlopes_reflect hsym hHs hl hr h
  · intro h
    have hl' : J.ρl = Hs J'.ρr := by rw [hr, hHH]
    have hr' : J.ρr = Hs J'.ρl := by rw [hl, hHH]
    have h' := heavyBigeoSlopes_reflect hsym hHs hl' hr' h
    rwa [hHH, configMap_gridHRefl_gridHRefl, gridHRefl_gridHRefl] at h'

theorem mem_boxK_gridHRefl_iff (R : ℝ) (x u : Vertex) :
    gridHRefl u ∈ boxK R (gridHRefl x) ↔ u ∈ boxK R x := by
  simp only [mem_boxK, mem_cubeK, gridHRefl_apply, Prod.fst_sub, Prod.snd_sub, Int.cast_sub,
    Int.cast_neg]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨by linarith, by linarith, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨by linarith, by linarith, h3, h4⟩

theorem gridHRefl_mem_horizLattice_iff (H₀ : ℝ) (v : Vertex) :
    gridHRefl v ∈ horizLattice H₀ ↔ v ∈ horizLattice H₀ := by
  have key : ∀ w : Vertex, w ∈ horizLattice H₀ → gridHRefl w ∈ horizLattice H₀ := by
    rintro w ⟨k, rfl⟩
    exact ⟨-k, by simp [gridHRefl_apply]⟩
  refine ⟨fun h => ?_, key v⟩
  simpa only [gridHRefl_gridHRefl] using key _ h

theorem gridHRefl_sub_mem_horizLattice_iff (H₀ : ℝ) (x y : Vertex) :
    gridHRefl y - gridHRefl x ∈ horizLattice H₀ ↔ y - x ∈ horizLattice H₀ := by
  rw [← gridHRefl_sub, gridHRefl_mem_horizLattice_iff]

end TwoSidedAux

open TwoSidedAux in
/-- **The reflection of the heavy objects.** -/
theorem Route.F463 : Stmt.F463 := by
  intro P _ hP μ hμ C J t₀ δ₀ γ hc Hv hHv Hr hHr Hc hHc Hs hHs C' hC'G J' hJ'l hJ'r ω x
  have hHs' : ∀ ρ u, Hs ρ u = ρ (planeH u) := hHs
  have hsym := isShapeNorm_symmetric P hP.symmetric hμ
  obtain ⟨rfl, rfl, rfl⟩ := reflData_eq hHv hHr hHc
  have hG : ∀ r ω x n, C'.G r ω x n =
      gridHRefl (C.G (Hs r) (PartA.configMap gridHRefl ω) (gridHRefl x) n) :=
    fun r ω x n => by rw [hC'G]
  have hcone := coneHeight_reflected hHs' hG hJ'l hJ'r
  have hheavy := mem_heavyBigeoSlopes_Hs_iff hsym hHs' hJ'l hJ'r t₀
  have hHH := Hs_Hs hHs'
  have hA : ∀ (H₀ : ℝ) (ω : Config) (x : Vertex), ω ∈ heavyEventA μ C' J' t₀ H₀ x ↔
      PartA.configMap gridHRefl ω ∈ heavyEventA μ C J t₀ H₀ (gridHRefl x) := by
    intro H₀ ω x
    refine and_congr ?_ ?_
    · constructor
      · intro h u hu
        have hu' : gridHRefl u ∈ boxK 1 x :=
          (mem_boxK_gridHRefl_iff 1 x (gridHRefl u)).1 (by rwa [gridHRefl_gridHRefl])
        have h1 := h _ hu'
        rwa [hcone, gridHRefl_gridHRefl] at h1
      · intro h u hu
        have h1 := h (gridHRefl u) ((mem_boxK_gridHRefl_iff 1 x u).2 hu)
        rwa [← hcone] at h1
    · constructor
      · rintro ⟨ρ, hρ⟩
        exact ⟨Hs ρ, (hheavy ω x ρ).1 hρ⟩
      · rintro ⟨ρ, hρ⟩
        exact ⟨Hs ρ, (hheavy ω x (Hs ρ)).2 (by rwa [hHH])⟩
  refine ⟨fun u => hcone ω u, fun ρ => hheavy ω x ρ, fun H₀ => hA H₀ ω x, ?_⟩
  intro H₀ ρ y
  exact and_congr (gridHRefl_sub_mem_horizLattice_iff H₀ x y).symm
    (and_congr (hA H₀ ω y) (hheavy ω y ρ))

end AhlbergHoffman.A2.PartF
