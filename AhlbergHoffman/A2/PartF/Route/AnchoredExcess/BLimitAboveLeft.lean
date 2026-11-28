/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.AnchoredExcess
public import AhlbergHoffman.A2.PartF.Stmt.AnchoredExcessRedraw
public import AhlbergHoffman.A2.PartF.Stmt.Selector
public import AhlbergHoffman.A2.PartF.Stmt.PalmSystem
public import AhlbergHoffman.A2.PartF.Stmt.OneSidedLimits
public import AhlbergHoffman.A2.PartF.Route.AnchoredExcess.AMinusSuccessor
public import AhlbergHoffman.A2.PartF.Route.AnchoredExcess.BLimitAboveLeftWindows
public import AhlbergHoffman.A2.PartF.Route.NonCoalescence.Sides

/-!
# Left anchoring: boundary divergence

At the origin, a left anchored slope `ρ` with two distinct
one-sided rays lies in `E₀(w₀, P₂, P₊, P₋)` for `P₂ = G_{ρ-}(w₀)[0, m₂]` and for
the prefixes `P_± = G_{ρ±}(0)[0, m₁]` past the fork. Almost surely `Φ_0^+ = +∞` on `E₀`
(`ae_e0_phiZero_eq_top`), and `Φ_0^+ ≤ F_0^+(G_{ρ-}(0))`. The general
vertex is the origin of the shifted configuration `θ_x ω` (covariance, translation
invariance of `P`); the exceptional events are countable.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux

namespace AnchoredExcessAux

/-- At the origin a left anchored slope with distinct one-sided rays has infinite `Φ_0^+`, given
the almost sure inputs at the configuration. -/
theorem phiZero_eq_top_of_anchoredLeft {P : Measure Config} {μ : PlaneNorm} {C : Canon}
    {J : Chart} {O : OneSided} {Ms : ℝ} {ω : Config} {ρ : Slope}
    (h607 : ∀ (w₀ : Vertex) (P₂ : List Vertex) (ρ : Slope), ρ ∈ slopeSet P ∩ J.int μ →
      1 ≤ P₂.length → PartD.pathPrefix (O.Gm ρ ω w₀) P₂.length = P₂ →
      P₂ ≠ PartD.pathPrefix (O.Gp ρ ω w₀) P₂.length →
      P₂ ≠ PartD.pathPrefix (C.G J.ρl ω w₀) P₂.length →
      P₂ ≠ PartD.pathPrefix (C.G J.rStar ω w₀) P₂.length → IsRhoStar C J ω w₀ P₂ ρ)
    (h608 : ∀ (w₀ : Vertex) (ρ : Slope), ρ ∈ slopeSet P ∩ J.int μ →
      O.Gp ρ ω w₀ ≠ O.Gm ρ ω w₀ → ∃ M : ℕ, ∀ m₂ : ℕ, M ≤ m₂ → 1 ≤ m₂ →
        PartD.pathPrefix (O.Gm ρ ω w₀) m₂ ≠ PartD.pathPrefix (O.Gp ρ ω w₀) m₂ ∧
        PartD.pathPrefix (O.Gm ρ ω w₀) m₂ ≠ PartD.pathPrefix (C.G J.ρl ω w₀) m₂ ∧
        PartD.pathPrefix (O.Gm ρ ω w₀) m₂ ≠ PartD.pathPrefix (C.G J.rStar ω w₀) m₂)
    (hnull : ∀ (w₀ : Vertex) (P₂ Pplus Pminus : List Vertex),
      Pplus.length = Pminus.length → Pplus ≠ Pminus → ∀ ρ : Slope,
        e0Event P μ C J O Ms w₀ P₂ Pplus Pminus ω ρ → 0 ≤ phiZero O ω ρ →
          phiZero O ω ρ ≠ ⊤ → False)
    (hGp : O.Gp ρ ω 0 ∈ rays ω 0) (hGm : O.Gm ρ ω 0 ∈ rays ω 0)
    (hnn : 0 ≤ phiZero O ω ρ) (hanch : IsAnchoredLeft P μ J O Ms ω 0 ρ)
    (hne : O.Gp ρ ω 0 ≠ O.Gm ρ ω 0) : phiZero O ω ρ = ⊤ := by
  by_contra hfin
  obtain ⟨hρD, hρJ, w₀, hne₀, hjump⟩ := hanch
  have hρ : ρ ∈ slopeSet P ∩ J.int μ := ⟨hρD, hρJ⟩
  obtain ⟨M, hM⟩ := h608 w₀ ρ hρ hne₀
  obtain ⟨hne1, hne2, hne3⟩ := hM (max M 1) (le_max_left _ _) (le_max_right _ _)
  obtain ⟨k, hk⟩ := exists_prefix_ne_of_ne hGp.1 hGm.1 hne
  have hlen2 : (PartD.pathPrefix (O.Gm ρ ω w₀) (max M 1)).length = max M 1 :=
    PartD.length_pathPrefix _ _
  have hstar := h607 w₀ (PartD.pathPrefix (O.Gm ρ ω w₀) (max M 1)) ρ hρ
    (by rw [hlen2]; exact le_max_right _ _) (by rw [hlen2]) (by rw [hlen2]; exact hne1)
    (by rw [hlen2]; exact hne2) (by rw [hlen2]; exact hne3)
  exact hnull w₀ (PartD.pathPrefix (O.Gm ρ ω w₀) (max M 1)) (PartD.pathPrefix (O.Gp ρ ω 0) k)
    (PartD.pathPrefix (O.Gm ρ ω 0) k)
    (by simp only [PartD.length_pathPrefix]) (hk k le_rfl) ρ
    ⟨hstar, hρ, by rw [hlen2], by rw [hlen2]; exact hne1, by rw [hlen2]; exact hne2, hjump,
      by simp only [PartD.length_pathPrefix], by simp only [PartD.length_pathPrefix]⟩ hnn hfin

end AnchoredExcessAux

theorem Route.F629 (hF638 : Stmt.F638) (hF639 : Stmt.F639) (hF640 : Stmt.F640)
    (hF619 : Stmt.F619) (hF607 : Stmt.F607) (hF608 : Stmt.F608) (hF502 : Stmt.F502)
    (hF219 : Stmt.F219) : Stmt.F629 := by
  intro P inst hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc A₀ Ms hMs hA₀
  have hgood := (hF607 P hP hμ hQ hC hJ hO).and ((hF608 P hP hμ hQ hC hJ hO).and
    ((hF219 P hP hμ hQ hC hJ hO).and
      (AnchoredExcessAux.ae_e0_phiZero_eq_top hF638 hF639 hF640 P hP hμ hQ hC hJ hO hc A₀ Ms hMs
        hA₀)))
  have hgoodall := ae_all_iff.2 fun x : Vertex =>
    (hP.ergodic.1 x).quasiMeasurePreserving.ae hgood
  filter_upwards [hgoodall, hF502 P hP hμ hQ hC hJ hO, hF619 P hP hμ hQ hC hJ hO]
    with ω hg h502 h619
  intro x ρ ha hne h
  obtain ⟨h607, h608, h219, hnull⟩ := hg x
  have hρ : ρ ∈ slopeSet P ∩ J.int μ := ⟨ha.1, ha.2.1⟩
  have hGp1 : O.Gp ρ (latticeShift x ω) 0 ∈ rays (latticeShift x ω) 0 :=
    (h219 ρ hρ (O.Gp ρ (latticeShift x ω), O.Bp ρ (latticeShift x ω)) (by simp)).2.2.1 0
  have hmin := h219 ρ hρ (O.Gm ρ (latticeShift x ω), O.Bm ρ (latticeShift x ω)) (by simp)
  have hGm1 : O.Gm ρ (latticeShift x ω) 0 ∈ rays (latticeShift x ω) 0 := hmin.2.2.1 0
  have hnn : 0 ≤ AnchoredExcessAux.phiZero O (latticeShift x ω) ρ := by
    unfold AnchoredExcessAux.phiZero
    refine le_iSup₂_of_le (O.Gp ρ (latticeShift x ω) 0 0) ⟨0, rfl⟩ ?_
    have h0 : ((passageTime (latticeShift x ω) 0 (O.Gp ρ (latticeShift x ω) 0 0) : ℝ) -
        O.Bm ρ (latticeShift x ω) 0 (O.Gp ρ (latticeShift x ω) 0 0)) = 0 := by
      rw [hGp1.1, R418.Exist.passageTime_self]
      have := NonCoalescenceAux.cocycle_self hmin.1 0
      simpa using this
    rw [h0]
    exact le_rfl
  obtain ⟨_, _, w₀, hne₀, hjump⟩ := ha
  have hGp₀ : O.Gp ρ (latticeShift x ω) (w₀ - x) = fun n => O.Gp ρ ω w₀ n - x := by
    rw [(h502 x ρ hρ 0 (w₀ - x)).1, sub_add_cancel]
  have hGm₀ : O.Gm ρ (latticeShift x ω) (w₀ - x) = fun n => O.Gm ρ ω w₀ n - x := by
    rw [(h502 x ρ hρ 0 (w₀ - x)).2.1, sub_add_cancel]
  have hanch : IsAnchoredLeft P μ J O Ms (latticeShift x ω) 0 ρ := by
    refine ⟨hρ.1, hρ.2, w₀ - x, ?_, ?_⟩
    · rw [hGp₀, hGm₀]
      intro he
      exact hne₀ (funext fun n => sub_left_injective (congrFun he n))
    · rw [(h502 x ρ hρ (w₀ - x) 0).2.2.2.2.1, (h502 x ρ hρ (w₀ - x) 0).2.2.2.2.2.1,
        sub_add_cancel, zero_add]
      exact hjump
  have hGp₁ : O.Gp ρ (latticeShift x ω) 0 = fun n => O.Gp ρ ω x n - x := by
    rw [(h502 x ρ hρ 0 0).1, zero_add]
  have hGm₁ : O.Gm ρ (latticeShift x ω) 0 = fun n => O.Gm ρ ω x n - x := by
    rw [(h502 x ρ hρ 0 0).2.1, zero_add]
  have hne₁ : O.Gp ρ (latticeShift x ω) 0 ≠ O.Gm ρ (latticeShift x ω) 0 := by
    rw [hGp₁, hGm₁]
    intro he
    exact hne (funext fun n => sub_left_injective (congrFun he n))
  have htop := AnchoredExcessAux.phiZero_eq_top_of_anchoredLeft h607 h608 hnull hGp1 hGm1 hnn hanch
    hne₁
  have hle : AnchoredExcessAux.phiZero O (latticeShift x ω) ρ ≤
      ⨆ z ∈ Set.range (O.Gp ρ ω x), (((passageTime ω x z : ℝ) - O.Bm ρ ω x z : ℝ) : EReal) := by
    unfold AnchoredExcessAux.phiZero
    refine iSup₂_le fun z hz => ?_
    obtain ⟨n, rfl⟩ := hz
    rw [hGp₁]
    refine le_iSup₂_of_le (O.Gp ρ ω x n) ⟨n, rfl⟩ (le_of_eq ?_)
    simp only [passageTime_latticeShift, sub_add_cancel, zero_add,
      (h502 x ρ hρ 0 (O.Gp ρ ω x n - x)).2.2.2.2.2.1]
  exact top_unique (htop ▸ hle |>.trans (h619 ρ hρ.1 hρ.2 x h))

end AhlbergHoffman.A2.PartF
