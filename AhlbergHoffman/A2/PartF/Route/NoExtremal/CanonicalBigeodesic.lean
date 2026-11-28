/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.NoExtremal
public import AhlbergHoffman.A2.PartF.Stmt.PalmSystem
public import AhlbergHoffman.A2.PartF.Route.DetourCost.BasicTranslate
public import AhlbergHoffman.A2.Extension.Surface.RealizedSlopesEqSlopeSet

/-!
# Iterates of the extremal Palm space

Site covariance identifies the orbit from a shifted site
with the original orbit with the integer index translated.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux

/-- Every shifted site remains in the extremal Palm space. -/
theorem Route.F558 (hF509 : Stmt.F509) (hF511 : Stmt.F511) : Stmt.F558 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O _ t₀ δ₀ γ hc H₀ hH₀ X hX R hR
  have hi := hF511 P hP hμ hQ hC hJ hc H₀ hH₀ hX hR
  have his : ∀ᵐ ω ∂P, ∀ x : Vertex, ∀ ρ : Slope,
      (latticeShift x ω, ρ) ∈ palmSpace μ C J t₀ (H₀ : ℝ) → ∀ k : ℤ,
      zIter (siteShift X) R k (latticeShift x ω, ρ) =
        (latticeShift (X (latticeShift x ω) ρ k) (latticeShift x ω), ρ) := by
    apply ae_all_iff.mpr
    intro x
    have hm : MeasurePreserving (latticeShift x) P P := by
      rw [latticeShift_eq_shift]
      exact hP.ergodic.1.measurePreserving_shift x
    exact hm.quasiMeasurePreserving.ae hi
  filter_upwards [hi, his, hF509 P hP hμ hQ hC hJ hc H₀ hH₀ hX]
    with ω hi his hs ρ hz m
  have hp := palmExt_subset_palmSpace hz
  have hsm := hs ρ hp m
  intro k
  rw [his _ ρ hsm.1 k, hsm.2 k, latticeShift_latticeShift, show X ω ρ m + (X ω ρ (m + k) - X ω ρ m) = X ω ρ (m + k) by abel]
  rw [← hi ρ hp (m + k)]
  exact hz (m + k)

/-- Exclusion of both interior events determines the two arms at every site. -/
theorem Route.F516 (hF502 : Stmt.F502) (hF511 : Stmt.F511) : Stmt.F516 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc H₀ hH₀ X hX R hR
  filter_upwards [hF502 P hP hμ hQ hC hJ hO,
    hF511 P hP hμ hQ hC hJ hc H₀ hH₀ hX hR,
    (realized_slopes_eq_slopeSet P hP).1] with ω ho hi hs ρ hz m q hq hb
  let x := X ω ρ m
  have hρ : ρ ∈ slopeSet P := by
    rw [← hs x]
    exact ⟨fun n : ℕ => q n, ⟨Qbi.zero hq, by simpa using (Qbi.isBigeodesic hq) 0⟩, hb⟩
  have hρJ := (palmExt_subset_palmSpace hz).1
  have horbit := hz m
  rw [hi ρ (palmExt_subset_palmSpace hz) m] at horbit
  have hqt : (fun i => q i - x) ∈ Qbi₀ (latticeShift x ω) 0 (J.int μ) := by
    have ht := DetourCostAux.Qbi_translate (latticeShift x ω) (-x) x q (J.int μ) []
      (by simpa only [latticeShift_latticeShift, add_neg_cancel, latticeShift_zero, Qbi₀] using hq)
    simpa only [Qbi₀, add_neg_cancel, List.map_nil, sub_eq_add_neg] using ht
  have hbt : BusemannLinearTo (latticeShift x ω) (fun n : ℕ => q n - x) ρ := by
    have ht := PartA.fixed_busemannLinearTo_shift (z := -x)
      (ω := latticeShift x ω) (g := fun n : ℕ => q n) (by
        simpa only [latticeShift_latticeShift, add_neg_cancel, latticeShift_zero] using hb)
    simpa only [sub_eq_add_neg] using ht
  have hc := ho x ρ ⟨hρ, hρJ⟩ 0 0
  have hp : (fun n : ℕ => q n - x) ∈
      ({O.Gp ρ (latticeShift x ω) 0, O.Gm ρ (latticeShift x ω) 0} : Set Ray) := by
    by_contra hn
    exact horbit.2 (Or.inl ⟨horbit.1, _, hqt, hbt, hn⟩)
  have hm : (fun n : ℕ => q (-(n : ℤ)) - x) ∈
      ({O.Gnp ρ (latticeShift x ω) 0, O.Gnm ρ (latticeShift x ω) 0} : Set Ray) := by
    by_contra hn
    exact horbit.2 (Or.inr ⟨horbit.1, _, hqt, hbt, hn⟩)
  rw [hc.1, hc.2.1, zero_add] at hp
  rw [hc.2.2.1, hc.2.2.2.1, zero_add] at hm
  have hinj : Function.Injective (fun g : Ray => fun n => g n - x) := by
    intro g h he
    funext n
    have ht := congrArg (fun v : Vertex => v + x) (congrFun he n)
    simpa only [sub_add_cancel] using ht
  exact ⟨hp.elim (fun he => Or.inl (hinj he)) (fun he => Or.inr (hinj he)),
    hm.elim (fun he => Or.inl (hinj he)) (fun he => Or.inr (hinj he))⟩

end AhlbergHoffman.A2.PartF
