/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.AnchoredExcess
public import AhlbergHoffman.A2.PartF.Route.NonCoalescence.Final
public import AhlbergHoffman.A2.PartD.Route.CutCylinder.Extremes
public import AhlbergHoffman.A2.PartD.Route.CutCylinder.Convex

/-!
# Finite excess forces the immediate successor property

A cylinder around a putative intermediate ray,
avoiding the cut and the boundary rays, lies below the finite-excess ray.
Its maximal ray has infinite excess by the cylinder divergence, a contradiction.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux

namespace AnchoredExcessAux

theorem exists_prefix_ne_of_ne {x : Vertex} {g h : Ray}
    (hg : g 0 = x) (hh : h 0 = x) (hne : g ≠ h) :
    ∃ k, ∀ n, k ≤ n → PartD.pathPrefix g n ≠ PartD.pathPrefix h n := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  have hi0 : 1 ≤ i := by
    by_contra hn
    have he : i = 0 := by omega
    exact hi (he ▸ hg.trans hh.symm)
  refine ⟨i, fun n hn he => ?_⟩
  have hlen : i - 1 < (PartD.pathPrefix g n).length := by
    rw [PartD.length_pathPrefix]; omega
  have hv := List.getElem_of_eq he hlen
  simp only [PartD.getElem_pathPrefix] at hv
  rw [Nat.sub_add_cancel hi0] at hv
  exact hi hv

end AnchoredExcessAux

theorem Route.F625 (hF624 : Stmt.F624) (hF617 : Stmt.F617) (hF220 : Stmt.F220) : Stmt.F625 := by
  intro P inst hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc A₀ Ms hMs hA₀
  filter_upwards [hF624 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀,
    hF617 P hP hμ hQ hC hJ hO, hF220 P hP hμ hQ hC hJ hO,
    ae_isMetricConfig P hP, NonCoalescenceAux.ae_canon_net_mem_rays hQ hC]
    with ω h624 h617 h220 hω hnet
  intro x ρ hρ hρJ ha h hh _ hhm hfin w hw hbetween
  have hρD := smoothSlopes_subset μ (slopeSet P) Q hρ
  have hp := (h220 ρ ⟨hρD, hρJ⟩ x).1.1
  have hm := (h220 ρ ⟨hρD, hρJ⟩ x).2.1
  have hE := hnet _ (NonCoalescenceAux.rStar_mem_net hQ hJ.1) x
  have hwp := hbetween.1
  have hwh := hbetween.2
  have hwm := hwh.endsLE.trans_endsLT hhm
  have hwE : w ≠ C.G J.rStar ω x := fun he =>
    NonCoalescenceAux.not_coalesce_of_endsLT hwp (he ▸ (show Coalesce _ _ from ⟨0, 0, fun _ => rfl⟩))
  have ne_of_lt {a b : Ray} (hlt : cutLT C J ω x a b) : a ≠ b := by
    intro he
    exact hlt.not_endsLE (he ▸ PartD.endsLE_of_coalesce ((show Coalesce _ _ from ⟨0, 0, fun _ => rfl⟩)))
  obtain ⟨kE, hkE⟩ := AnchoredExcessAux.exists_prefix_ne_of_ne hw.1 hE.1 hwE
  obtain ⟨kp, hkp⟩ := AnchoredExcessAux.exists_prefix_ne_of_ne hw.1 hp.1.1 (ne_of_lt hwp).symm
  obtain ⟨kh, hkh⟩ := AnchoredExcessAux.exists_prefix_ne_of_ne hw.1 hh.1.1 (ne_of_lt hwh)
  obtain ⟨km, hkm⟩ := AnchoredExcessAux.exists_prefix_ne_of_ne hw.1 hm.1.1 (ne_of_lt hwm)
  let n := kE + kp + kh + km + 1
  let P₁ := PartD.pathPrefix w n
  have hlen : P₁.length = n := PartD.length_pathPrefix w n
  have hwC : w ∈ PartD.cyl ω x P₁ := PartD.mem_cyl_pathPrefix hw n
  have hPE : P₁ ≠ PartD.pathPrefix (C.G J.rStar ω x) P₁.length := by
    rw [hlen]; exact hkE n (by dsimp [n]; omega)
  have hPp : P₁ ≠ PartD.pathPrefix (O.Gp ρ ω x) P₁.length := by
    rw [hlen]; exact hkp n (by dsimp [n]; omega)
  have hPh : P₁ ≠ PartD.pathPrefix h P₁.length := by
    rw [hlen]; exact hkh n (by dsimp [n]; omega)
  have hPm : P₁ ≠ PartD.pathPrefix (O.Gm ρ ω x) P₁.length := by
    rw [hlen]; exact hkm n (by dsimp [n]; omega)
  have ray_self {v : Ray} (hv : v ∈ rays ω x) : v ∈ rays ω (v 0) := by
    rw [hv.1]; exact hv
  have horder : ∀ v ∈ PartD.cyl ω x P₁,
      cutLE C J ω x (O.Gp ρ ω x) v ∧ cutLE C J ω x v h := by
    intro v hv
    constructor
    · rcases PartD.endsLE_or_endsLT hω (ray_self hE) (ray_self hp.1) (ray_self hv.1) with hle | hlt
      · exact hle
      · have hpC := PartD.mem_cyl_of_endsLE_proof hω hE hPE hv hwC hp.1
          hlt.endsLE hwp.endsLE
        exact (PartD.cutCylinder_ne_cut hPp hpC rfl).elim
    · rcases PartD.endsLE_or_endsLT hω (ray_self hE) (ray_self hv.1) (ray_self hh.1) with hle | hlt
      · exact hle
      · have hhC := PartD.mem_cyl_of_endsLE_proof hω hE hPE hwC hv hh.1
          hwh.endsLE hlt.endsLE
        exact (PartD.cutCylinder_ne_cut hPh hhC rfl).elim
  have hAdm : IsAdmissibleCyl C J O ω x ρ P₁ := by
    refine ⟨?_, ⟨w, hwC⟩, ?_, ?_⟩
    · rw [hlen]; dsimp [n]; omega
    · intro v hv
      rw [h617 ρ hρD hρJ x]
      exact ⟨hv.1, (horder v hv).1, (horder v hv).2.trans hhm.endsLE⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      exact not_or.mpr ⟨hPp, not_or.mpr ⟨hPm, hPE⟩⟩
  obtain ⟨v, hv, hvmax⟩ := (PartD.exists_max_min_cyl_proof hω hE hPE ⟨w, hwC⟩).1
  have htop := ((h624 ρ hρ hρJ x).2 P₁ hAdm).1 ha v ⟨hv, hvmax⟩ hv.1
  have hle := ((h624 ρ hρ hρJ x).1 v h (hAdm.2.2.1 hv) hh (horder v hv).2).1
  rw [htop] at hle
  exact hfin (top_unique hle)

end AhlbergHoffman.A2.PartF
