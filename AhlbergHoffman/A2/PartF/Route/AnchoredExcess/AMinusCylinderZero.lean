/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.AnchoredExcess
public import AhlbergHoffman.A2.PartF.Stmt.AnchoredExcessRedraw
public import AhlbergHoffman.A2.PartF.Stmt.Selector
public import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Cylinder excess divergence at the origin

The origin case. The countable family of
null windows covers every finite nonnegative excess. The finite prefix that recovers the anchored
slope comes from the measurable slope selector.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal
namespace AhlbergHoffman.A2.PartF.AnchoredExcessAux
open PartB.CornerFlux

theorem excessPhi_eq_cylinder_iSup (O : OneSided) (ω : Config) (x : Vertex) (ρ : Slope)
    (P₁ : List Vertex) :
    PartE.excessPhi (fun ω' x' => O.Gp ρ ω' x') ω x P₁ =
      ⨆ (g : Ray) (hg : g ∈ PartD.cyl ω x P₁), canonExcessPlus O ω x ρ g hg.1 := by
  simp only [PartE.excessPhi, PartE.excessPsi, canonExcessPlus_eq_iSup_nat, rayDefect]
  rw [iSup_comm]
  congr 1
  funext g
  exact iSup_comm

theorem ae_cylinder_divergence_zero (hF643 : Stmt.F643) (hF607 : Stmt.F607)
    (hF608 : Stmt.F608) (hF617 : Stmt.F617)
    (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ)
    (A₀ Ms : ℝ) (hMs : Ms = Mstar A₀ t₀ γ hc.2.2.1)
    (hA₀ : 6 * μ.1 (toPlane (1, 0)) < A₀) :
    ∀ᵐ ω ∂P, ∀ ρ, IsAnchoredLeft P μ J O Ms ω 0 ρ → ∀ P₁,
      IsAdmissibleCyl C J O ω 0 ρ P₁ →
      (⨆ (g : Ray) (hg : g ∈ PartD.cyl ω 0 P₁), canonExcessPlus O ω 0 ρ g hg.1) = ⊤ := by
  have hδ : 0 < δ₀ := hc.2.1
  let E₁cl : Vertex → List Vertex → List Vertex → Config → Slope → Prop :=
    fun w₀ P₂ P₁ ω ρ => IsRhoStar C J ω w₀ P₂ ρ ∧ ρ ∈ slopeSet P ∩ J.int μ ∧
      PartD.pathPrefix (O.Gm ρ ω w₀) P₂.length = P₂ ∧
      P₂ ≠ PartD.pathPrefix (O.Gp ρ ω w₀) P₂.length ∧
      P₂ ≠ PartD.pathPrefix (C.G J.ρl ω w₀) P₂.length ∧
      2 * Ms < O.Bp ρ ω w₀ 0 - O.Bm ρ ω w₀ 0 ∧
      1 ≤ P₁.length ∧ (PartD.cyl ω 0 P₁).Nonempty ∧
      P₁ ∉ [PartD.pathPrefix (O.Gp ρ ω 0) P₁.length,
        PartD.pathPrefix (O.Gm ρ ω 0) P₁.length, PartD.pathPrefix (C.G J.rStar ω 0) P₁.length] ∧
      PartD.cyl ω 0 P₁ ⊆ endInterval C J O ω 0 ρ
  have hnull : ∀ᵐ ω ∂P, ∀ w₀ P₂ P₁ (j : ℕ),
      ¬ ∃ ρ, E₁cl w₀ P₂ P₁ ω ρ ∧
        PartE.excessPhi (fun ω' x' => O.Gp ρ ω' x') ω 0 P₁ ∈
          Icc (((j : ℝ) * δ₀ / 2 : ℝ) : EReal) (((j : ℝ) * δ₀ / 2 + δ₀ / 2 : ℝ) : EReal) := by
    simp only [ae_all_iff]
    intro w₀ P₂ P₁ j
    exact measure_eq_zero_iff_ae_notMem.mp
      (hF643 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ w₀ P₂ P₁ ((j : ℝ) * δ₀ / 2)
        (by positivity) (E₁cl w₀ P₂ P₁) (fun _ _ => Iff.rfl))
  filter_upwards [hnull, hF607 P hP hμ hQ hC hJ hO, hF608 P hP hμ hQ hC hJ hO,
    hF617 P hP hμ hQ hC hJ hO] with ω hn hrec hpre hlab
  intro ρ ha P₁ hAdm
  obtain ⟨w₀, hne, hjump⟩ := ha.2.2
  obtain ⟨M, hM⟩ := hpre w₀ ρ ⟨ha.1, ha.2.1⟩ hne
  let m := M + 1
  have hm := hM m (by dsimp [m]; omega) (by dsimp [m]; omega)
  let P₂ := PartD.pathPrefix (O.Gm ρ ω w₀) m
  have hlen : P₂.length = m := PartD.length_pathPrefix _ _
  have hP₂ : PartD.pathPrefix (O.Gm ρ ω w₀) P₂.length = P₂ := by rw [hlen]
  have hP₂p : P₂ ≠ PartD.pathPrefix (O.Gp ρ ω w₀) P₂.length := by rw [hlen]; exact hm.1
  have hP₂l : P₂ ≠ PartD.pathPrefix (C.G J.ρl ω w₀) P₂.length := by rw [hlen]; exact hm.2.1
  have hP₂E : P₂ ≠ PartD.pathPrefix (C.G J.rStar ω w₀) P₂.length := by rw [hlen]; exact hm.2.2
  have hP₂len : 1 ≤ P₂.length := by rw [hlen]; dsimp [m]; omega
  have hev : E₁cl w₀ P₂ P₁ ω ρ :=
    ⟨hrec w₀ P₂ ρ ⟨ha.1, ha.2.1⟩ hP₂len hP₂ hP₂p hP₂l hP₂E,
      ⟨ha.1, ha.2.1⟩, hP₂, hP₂p, hP₂l, hjump, hAdm.1, hAdm.2.1,
      hAdm.2.2.2, fun g hg => (hlab ρ ha.1 ha.2.1 0) ▸ hAdm.2.2.1 hg⟩
  rw [← excessPhi_eq_cylinder_iSup]
  by_contra htop
  let Φ := PartE.excessPhi (fun ω' x' => O.Gp ρ ω' x') ω 0 P₁
  obtain ⟨g, hg⟩ := hAdm.2.1
  have hΦ0 : ((0 : ℝ) : EReal) ≤ Φ :=
    (EReal.coe_le_coe (sub_nonneg.mpr (PartE.rayBusemann_le (z := O.Gp ρ ω 0 0) hg.1))).trans
      (le_iSup_of_le 0 (le_iSup_of_le g (le_iSup_of_le hg le_rfl)))
  have hbot : Φ ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot 0) hΦ0
  have heq : Φ = ((Φ.toReal : ℝ) : EReal) := (EReal.coe_toReal htop hbot).symm
  let r := Φ.toReal
  have hr : 0 ≤ r := EReal.coe_le_coe_iff.mp (hΦ0.trans_eq heq)
  let j : ℕ := ⌊2 * r / δ₀⌋₊
  have hj1 : (j : ℝ) ≤ 2 * r / δ₀ := Nat.floor_le (by positivity)
  have hj2 : 2 * r / δ₀ < j + 1 := Nat.lt_floor_add_one _
  rw [le_div_iff₀ hδ] at hj1
  rw [div_lt_iff₀ hδ] at hj2
  apply hn w₀ P₂ P₁ j
  refine ⟨ρ, hev, ?_, ?_⟩
  · change (((j : ℝ) * δ₀ / 2 : ℝ) : EReal) ≤ Φ
    rw [heq]
    exact EReal.coe_le_coe (by dsimp [r] at hj1 ⊢; linarith only [hj1])
  · change Φ ≤ (((j : ℝ) * δ₀ / 2 + δ₀ / 2 : ℝ) : EReal)
    rw [heq]
    exact EReal.coe_le_coe (by dsimp [r] at hj2 ⊢; linarith only [hj2])

end AhlbergHoffman.A2.PartF.AnchoredExcessAux
