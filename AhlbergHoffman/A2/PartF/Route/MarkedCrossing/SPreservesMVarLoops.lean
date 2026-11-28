/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.MarkedCrossing
public import AhlbergHoffman.A2.PartF.Stmt.VarParamGraph
public import AhlbergHoffman.A2.PartE.Route.OrbitLine

/-!
# Absence of periodic marked crossings

Apply the deterministic winding argument to the two
simple graph rays confined to opposite phases at each crossed edge.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux PartB.CornerFlux.Contour
namespace MarkedCrossingAux

/-- The marked orbit is the successor orbit in the reverse direction on its slice. -/
theorem markedAt_mk_orb {D : MarkedVarData} (ρ : Slope)
    (ξ : CrossingState (D.lAt ρ) (D.bAt ρ)) (n : ℤ) :
    markedAt D ⟨ρ, ξ⟩ n = ⟨ρ, orb ξ (-n)⟩ := by
  have hs (k : ℤ) : markedAt D ⟨ρ, ξ⟩ (k + 1) = markedPerm D (markedAt D ⟨ρ, ξ⟩ k) := by
    simp only [markedAt, add_comm k 1, zpow_add, zpow_one, Equiv.Perm.mul_apply]
  have hp (k : ℤ) : markedAt D ⟨ρ, ξ⟩ (k - 1) = (markedPerm D).symm (markedAt D ⟨ρ, ξ⟩ k) := by
    simp only [markedAt, sub_eq_add_neg, add_comm k (-1), zpow_add, zpow_neg_one,
      Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
  induction n using Int.induction_on with
  | zero => simp [markedAt, orb_zero]
  | succ n ih =>
    rw [hs, ih]
    have he : -((n : ℤ) + 1) = -(n : ℤ) - 1 := by omega
    rw [he, orb_pred]
    rfl
  | pred n ih =>
    rw [hp, ih]
    have he : -(-(n : ℤ) - 1) = -(-(n : ℤ)) + 1 := by omega
    rw [he, orb_succ]
    rfl

/-- Opposite simple phase rays rule out every period of a slice orbit. -/
theorem injective_orb_of_phase_rays {L : Config → ℝ} {B : Config → ℝ → Cocycle}
    (ξ : CrossingState L B) (gh gl : Vertex → Ray)
    (hh : ∀ x, Planar.IsRay Planar.squareLattice (gh x))
    (hl : ∀ x, Planar.IsRay Planar.squareLattice (gl x))
    (hh0 : ∀ x, gh x 0 = x) (hl0 : ∀ x, gl x 0 = x)
    (hhp : ∀ x, ξ.s < Profile B ξ.ω ξ.t x → ∀ k, ξ.s < Profile B ξ.ω ξ.t (gh x k))
    (hlp : ∀ x, Profile B ξ.ω ξ.t x < ξ.s → ∀ k, Profile B ξ.ω ξ.t (gl x k) < ξ.s) :
    Function.Injective (orb ξ) := by
  have key : ∀ m n : ℤ, m < n → orb ξ m ≠ orb ξ n := by
    intro m n hmn heq
    have henv := orb_env ξ m
    have hp := PartE.orbitLine_crossedEdge_profile ξ m
    have hper : orb (orb ξ m) (((n - m).toNat : ℕ) : ℤ) = orb ξ m := by
      rw [Int.toNat_of_nonneg (by omega), PartE.orbitLine_orb_add]
      have he : m + (n - m) = n := by omega
      rw [he]
      exact heq.symm
    refine PartE.orbitLine_orb_ne_self (orb ξ m)
      (hh0 _) (hl0 _) (hh _).injective (hl _).injective (hh _).adj (hl _).adj ?_ ?_
      (d := (n - m).toNat) (by omega) hper
    · simpa only [henv.1, henv.2.1, henv.2.2] using hhp _ hp.1
    · simpa only [henv.1, henv.2.1, henv.2.2] using hlp _ hp.2
  intro m n heq
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact key m n h heq
  · exact key n m h heq.symm

end MarkedCrossingAux
open MarkedCrossingAux

theorem Route.F808 (hF807 : Stmt.F807) (hF806 : Stmt.F806)
    (hF747 : Stmt.F747) : Stmt.F808 := by
  intro P inst hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc A₀ Ms hMs hA₀
    H₀ hH₀ hA X hX R hR Q₀ hQ₀ Xb hXb D hD G hG
  filter_upwards [hF807 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA
      hX hR hQ₀ Xb hXb hD hG,
    hF806 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA
      hX hR hQ₀ Xb hXb hD,
    hF747 P hP hμ hQ hC hJ hO Ms Xb D hD G hG 0,
    ae_isMetricConfig P hP] with ω hphase hdomain htight hmetric
  intro ξ hξ hsigma
  subst ω
  obtain ⟨hl, hu⟩ := hdomain ξ rfl hsigma.2.1
  have hm := tMinus_mem C J O ξ.ω ξ.ρ ξ.t hl
  have hp := tPlus_mem D C J O ξ.ω ξ.ρ ξ.t hu
  let gh := markedRay G ξ.ω ξ.ρ (tPlus D C J O ξ.ω ξ.ρ ξ.t hu)
  let gl := markedRay G ξ.ω ξ.ρ (tMinus C J O ξ.ω ξ.ρ ξ.t hl)
  have hgh (x : Vertex) : Planar.IsRay Planar.squareLattice (gh x) :=
    Glue.isRay_planar hmetric.1 (htight ξ.ρ hsigma.2.1 _ hp.1 x).2.1.2.1.2
  have hgl (x : Vertex) : Planar.IsRay Planar.squareLattice (gl x) :=
    Glue.isRay_planar hmetric.1 (htight ξ.ρ hsigma.2.1 _ hm.1 x).2.1.2.1.2
  have hinj := injective_orb_of_phase_rays ξ.state gh gl hgh hgl
    (fun x => markedRay_zero G ξ.ω ξ.ρ _ x) (fun x => markedRay_zero G ξ.ω ξ.ρ _ x)
    (fun x => (hphase ξ rfl hsigma hl hu x).1)
    (fun x => (hphase ξ rfl hsigma hl hu x).2)
  have hat (n : ℤ) : markedAt D ξ n = ⟨ξ.ρ, orb ξ.state (-n)⟩ :=
    markedAt_mk_orb ξ.ρ ξ.state n
  have hi : Function.Injective (markedAt D ξ) := by
    intro m n heq
    rw [hat, hat] at heq
    have he : orb ξ.state (-m) = orb ξ.state (-n) := by
      have hm := orb_env ξ.state (-m)
      have hn := orb_env ξ.state (-n)
      exact CrossingState.ext (hm.1.trans hn.1.symm) (hm.2.1.trans hn.2.1.symm)
        (hm.2.2.trans hn.2.2.symm) (congrArg MarkedState.q heq) (congrArg MarkedState.i heq)
    have := hinj he
    omega
  refine ⟨hi, fun m n heq => hi ?_⟩
  obtain ⟨h1, h2⟩ := Prod.mk.inj heq
  have hcorn := PartE.orbitLine_corner_pair_injective h1 h2
  rw [hat, hat] at hcorn ⊢
  congr 1
  have hem := orb_env ξ.state (-m)
  have hen := orb_env ξ.state (-n)
  exact CrossingState.ext (hem.1.trans hen.1.symm) (hem.2.1.trans hen.2.1.symm)
    (hem.2.2.trans hen.2.2.symm) hcorn.1 hcorn.2

end AhlbergHoffman.A2.PartF
