/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.Anchoring
public import AhlbergHoffman.A2.PartF.Stmt.JumpDiverge
public import AhlbergHoffman.A2.PartF.Stmt.OneSidedLimits
public import AhlbergHoffman.A2.PartF.Stmt.PalmSystem
public import AhlbergHoffman.A2.PartF.Route.SmoothReduction.CountableReduction
public import AhlbergHoffman.A2.PartD.Route.Psi.CutOrder
public import AhlbergHoffman.A2.PartA.RealizedSlopesAuxMain
public import AhlbergHoffman.A2.Core.Wedge

/-!
# Two-sided anchoring on the restricted Palm set

* `Route.F601`: on a `𝐐₀`-full set, a point `z = (ω, ρ)` of `𝒳_int^+` has `ρ ∈ D ∩ int(J)` (the bigeodesic of
  `palmIntPlus` is Busemann-linear to `ρ`, and the slope of a ray is in `D`), and at every site `y = y_m` the shift
  `(θ_y ω, ρ)` lies in `𝒳_int^+`, so a bigeodesic of `θ_y ω` has its forward ray strictly between
  `G_{ρ+}(0)` and `G_{ρ-}(0)` unless these coincide (uniqueness of rays with a common end), and covariance
  gives `G_{ρ+}(y) ≠ G_{ρ-}(y)`. By additivity and domination the jump
  `B_{ρ+} - B_{ρ-}` between `y_{∓m}` and `x` differs from the one between `y_{∓m}` and `0` by at most `2 T(0, x)`
  (resp. `2 T(x, 0)`); the latter tends to `+∞`.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux

namespace AnchoringAux

/-- The one-sided rays at a point of `𝒳_int^+` differ at the origin: a bigeodesic of the shifted configuration
has its forward ray strictly between them. -/
theorem gp_ne_gm_of_mem_palmIntPlus {μ : PlaneNorm} {C : Canon} {J : Chart} {t₀ H₀ : ℝ} {O : OneSided}
    {ω : Config} {ρ : Slope} (hmet : IsMetricConfig ω)
    (hmin : O.Gp ρ ω 0 ∈ labelRays ω 0 ρ ∧ ∀ g ∈ labelRays ω 0 ρ, cutLE C J ω 0 (O.Gp ρ ω 0) g)
    (hmax : O.Gm ρ ω 0 ∈ labelRays ω 0 ρ ∧ ∀ g ∈ labelRays ω 0 ρ, cutLE C J ω 0 g (O.Gm ρ ω 0))
    (hz : (ω, ρ) ∈ palmIntPlus μ C J t₀ H₀ O) : O.Gp ρ ω 0 ≠ O.Gm ρ ω 0 := by
  obtain ⟨-, q, hq, hlin, hnot⟩ := hz
  obtain ⟨hq0, -, hbi, -⟩ := mem_Qbi₀.1 hq
  have hqp : (fun n : ℕ => q n) ∈ rays ω 0 := by
    have h : (fun n : ℕ => q n) ∈ rays ω (q 0) := ⟨rfl, by simpa using hbi 0⟩
    rwa [hq0] at h
  have hql : (fun n : ℕ => q n) ∈ labelRays ω 0 ρ := ⟨hqp, hlin⟩
  intro heq
  have h1 := hmin.2 _ hql
  have h2 := hmax.2 _ hql
  rw [← heq] at h2
  have hco : Coalesce (O.Gp ρ ω 0) (fun n : ℕ => q n) := PartD.coalesce_of_endsLE_of_endsLE h1 h2
  have hEq := eq_of_coalesce_of_mem_rays hmet hmin.1.1 hqp hco
  exact hnot (Or.inl hEq.symm)

/-- The slope of a point of `𝒳_int^+` lies in `D`, given that every ray has a slope in `D`. -/
theorem mem_slopeSet_of_mem_palmIntPlus {P : Measure Config} {μ : PlaneNorm} {C : Canon} {J : Chart}
    {t₀ H₀ : ℝ} {O : OneSided} {ω : Config} {ρ : Slope}
    (hray : ∀ x : Vertex, ∀ g ∈ rays ω x, ∃ r ∈ slopeSet P, BusemannLinearTo ω g r)
    (hz : (ω, ρ) ∈ palmIntPlus μ C J t₀ H₀ O) : ρ ∈ slopeSet P := by
  obtain ⟨-, q, hq, hlin, -⟩ := hz
  obtain ⟨hq0, -, hbi, -⟩ := mem_Qbi₀.1 hq
  have hqp : (fun n : ℕ => q n) ∈ rays ω (q 0) := ⟨rfl, by simpa using hbi 0⟩
  obtain ⟨r, hr, hrlin⟩ := hray (q 0) _ hqp
  have e : ρ = r := PartA.busemannLinearTo_unique hlin hrlin
  rw [e]
  exact hr

/-- Left anchoring from the divergence of the jump at the sites `w m`. -/
theorem exists_left_anchor {ω : Config} {Bp Bm : Vertex → Vertex → ℝ} {Gp Gm : Vertex → Ray}
    (hcp : IsCocycle Bp) (hdp : IsDominated ω Bp) (hcm : IsCocycle Bm) (hdm : IsDominated ω Bm)
    {w : ℕ → Vertex} (hw : ∀ m, Gp (w m) ≠ Gm (w m))
    (ht : Tendsto (fun m => Bp (w m) 0 - Bm (w m) 0) atTop atTop) (Ms : ℝ) (x : Vertex) :
    ∃ w₀, Gp w₀ ≠ Gm w₀ ∧ 2 * Ms < Bp w₀ x - Bm w₀ x := by
  obtain ⟨m, hm⟩ := (tendsto_atTop.1 ht (2 * Ms + 2 * (passageTime ω 0 x : ℝ) + 1)).exists
  refine ⟨w m, hw m, ?_⟩
  have h1 := hcp (w m) 0 x
  have h2 := hcm (w m) 0 x
  have h3 := abs_le.1 (hdp 0 x)
  have h4 := abs_le.1 (hdm 0 x)
  linarith [h3.1, h3.2, h4.1, h4.2]

/-- Right anchoring from the divergence of the jump at the sites `w m`. -/
theorem exists_right_anchor {ω : Config} {Bp Bm : Vertex → Vertex → ℝ} {Gp Gm : Vertex → Ray}
    (hcp : IsCocycle Bp) (hdp : IsDominated ω Bp) (hcm : IsCocycle Bm) (hdm : IsDominated ω Bm)
    {w : ℕ → Vertex} (hw : ∀ m, Gp (w m) ≠ Gm (w m))
    (ht : Tendsto (fun m => Bp 0 (w m) - Bm 0 (w m)) atTop atTop) (Ms : ℝ) (x : Vertex) :
    ∃ w₀, Gp w₀ ≠ Gm w₀ ∧ 2 * Ms < Bp x w₀ - Bm x w₀ := by
  obtain ⟨m, hm⟩ := (tendsto_atTop.1 ht (2 * Ms + 2 * (passageTime ω x 0 : ℝ) + 1)).exists
  refine ⟨w m, hw m, ?_⟩
  have h1 := hcp x 0 (w m)
  have h2 := hcm x 0 (w m)
  have h3 := abs_le.1 (hdp x 0)
  have h4 := abs_le.1 (hdm x 0)
  linarith [h3.1, h3.2, h4.1, h4.2]

/-- Almost surely, a property of `ω` holds at every lattice shift of `ω`. -/
theorem ae_forall_latticeShift {P : Measure Config} [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {Φ : Config → Prop} (h : ∀ᵐ ω ∂P, Φ ω) : ∀ᵐ ω ∂P, ∀ u : Vertex, Φ (latticeShift u ω) :=
  ae_all_iff.2 fun u => (hP.ergodic.1 u).quasiMeasurePreserving.ae h

end AnchoringAux

open AnchoringAux in
/-- **Two-sided anchoring**: `𝐐₀`-almost every point of `𝒳_int^+` is two-sided anchored at every vertex. -/
theorem Route.F601 (hF557 : Stmt.F557) (hF506 : Stmt.F506) (hF502 : Stmt.F502) (hF219 : Stmt.F219)
    (hF220 : Stmt.F220) (hF546 : Stmt.F546) : Stmt.F601 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc H₀ hH₀ hA X hX R hR Q₀ hQ₀ Xint hXint Y hY Ms
  subst hXint
  have hac : Measure.map Prod.fst Q₀ ≪ P :=
    (hF506 P hP hμ hQ hC hJ hc H₀ hH₀ hA hQ₀).2.2.2.2.2.2
  have transfer : ∀ {Ψ : Config → Prop}, (∀ᵐ ω ∂P, Ψ ω) → ∀ᵐ z ∂Q₀, Ψ z.1 := fun h =>
    ae_of_ae_map measurable_fst.aemeasurable (hac.ae_le h)
  have h220 := ae_forall_latticeShift hP (Φ := fun ω => IsMetricConfig ω ∧
      ∀ ρ ∈ slopeSet P ∩ J.int μ, ∀ x : Vertex,
        (O.Gp ρ ω x ∈ labelRays ω x ρ ∧ ∀ g ∈ labelRays ω x ρ, cutLE C J ω x (O.Gp ρ ω x) g) ∧
        (O.Gm ρ ω x ∈ labelRays ω x ρ ∧ ∀ g ∈ labelRays ω x ρ, cutLE C J ω x g (O.Gm ρ ω x)))
    (by
      filter_upwards [ae_isMetricConfig P hP, hF220 P hP hμ hQ hC hJ hO] with ω h1 h2
      exact ⟨h1, h2⟩)
  filter_upwards [transfer (hF546 P hP hμ hQ hC hJ hO hc H₀ hH₀ hX hR hY),
    transfer (hF219 P hP hμ hQ hC hJ hO), transfer h220, transfer (hF502 P hP hμ hQ hC hJ hO),
    transfer (SmoothReductionAux.ae_exists_ray_slope P hP),
    hF557 P hP hμ hQ hC hJ hO hc H₀ hH₀ hA hX hR hQ₀ hY] with z h546 h219 h220z h502 hray h557 hzX x
  obtain ⟨ω, ρ⟩ := z
  have hzP : (ω, ρ) ∈ palmIntPlus μ C J t₀ (H₀ : ℝ) O := palmIntPlusRec_subset hzX
  have hint : ρ ∈ J.int μ := hzP.1.1
  have hD : ρ ∈ slopeSet P := mem_slopeSet_of_mem_palmIntPlus hray hzP
  have hρ : ρ ∈ slopeSet P ∩ J.int μ := ⟨hD, hint⟩
  have hsite : ∀ m : ℤ, O.Gp ρ ω (Y ω ρ m) ≠ O.Gm ρ ω (Y ω ρ m) := fun m heq => by
    obtain ⟨hmemRec, -⟩ := (h546 ρ hzX).2 m
    have h1 := h220z (Y ω ρ m)
    have h2 := h1.2 ρ hρ 0
    have hne := gp_ne_gm_of_mem_palmIntPlus h1.1 h2.1 h2.2 (palmIntPlusRec_subset hmemRec)
    obtain ⟨hGp, hGm, -⟩ := h502 (Y ω ρ m) ρ hρ 0 0
    apply hne
    rw [hGp, hGm, zero_add, heq]
  have hcp : IsCocycle (O.Bp ρ ω) := (h219 ρ hρ (O.Gp ρ ω, O.Bp ρ ω) (by simp)).1
  have hdp : IsDominated ω (O.Bp ρ ω) := (h219 ρ hρ (O.Gp ρ ω, O.Bp ρ ω) (by simp)).2.1
  have hcm : IsCocycle (O.Bm ρ ω) := (h219 ρ hρ (O.Gm ρ ω, O.Bm ρ ω) (by simp)).1
  have hdm : IsDominated ω (O.Bm ρ ω) := (h219 ρ hρ (O.Gm ρ ω, O.Bm ρ ω) (by simp)).2.1
  obtain ⟨ht1, ht2⟩ := h557 hzX
  exact ⟨⟨hD, hint, exists_left_anchor hcp hdp hcm hdm (w := fun m : ℕ => Y ω ρ (-(m : ℤ)))
      (fun m => hsite _) ht2 Ms x⟩,
    ⟨hD, hint, exists_right_anchor hcp hdp hcm hdm (w := fun m : ℕ => Y ω ρ (m : ℤ))
      (fun m => hsite _) ht1 Ms x⟩⟩

end AhlbergHoffman.A2.PartF
