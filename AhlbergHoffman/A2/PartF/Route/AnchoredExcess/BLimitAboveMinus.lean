/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.AnchoredExcess
public import AhlbergHoffman.A2.PartF.Route.AnchoredExcess.BLimitAbove

/-!
# Single-exception recovery at the minus end

The mirror of the successor and limit-from-above statements with the order reversed, `F^+` replaced by
`F^-` and the maximum of a cylinder by its minimum. Both halves choose a prefix cylinder past the
forks with the cut ray and the boundary rays; right anchoring and the cone-separation lemma make the excess at its
minimum infinite, while the monotonicity (M) carries it to `h`.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux

theorem Route.F628 (hF624 : Stmt.F624) (hF617 : Stmt.F617) (hF220 : Stmt.F220) :
    Stmt.F628 := by
  intro P inst hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc A₀ Ms hMs hA₀
  filter_upwards [hF624 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀,
    hF617 P hP hμ hQ hC hJ hO, hF220 P hP hμ hQ hC hJ hO,
    ae_isMetricConfig P hP, NonCoalescenceAux.ae_canon_net_mem_rays hQ hC]
    with ω h624 h617 h220 hω hnet
  intro x ρ hρ hρJ ha h hh hph hhm hfin
  have hρD := smoothSlopes_subset μ (slopeSet P) Q hρ
  have hp := (h220 ρ ⟨hρD, hρJ⟩ x).1.1
  have hm := (h220 ρ ⟨hρD, hρJ⟩ x).2.1
  have hE := hnet _ (NonCoalescenceAux.rStar_mem_net hQ hJ.1) x
  have hlab := h617 ρ hρD hρJ x
  constructor
  · -- no ray strictly between `h` and `G_{ρ-}(x)`
    rintro w hw ⟨hhw, hwm⟩
    have hpw : cutLT C J ω x (O.Gp ρ ω x) w := hph.endsLE.trans_endsLT hhw
    obtain ⟨kE, hkE⟩ := AnchoredExcessAux.exists_prefix_ne_of_ne hw.1 hE.1
      (AnchoredExcessAux.ne_cut_of_cutLT_right hhw)
    obtain ⟨kp, hkp⟩ := AnchoredExcessAux.exists_prefix_ne_of_ne hw.1 hp.1.1
      (AnchoredExcessAux.ne_of_cutLT hpw).symm
    obtain ⟨kh, hkh⟩ := AnchoredExcessAux.exists_prefix_ne_of_ne hw.1 hh.1.1
      (AnchoredExcessAux.ne_of_cutLT hhw).symm
    obtain ⟨km, hkm⟩ := AnchoredExcessAux.exists_prefix_ne_of_ne hw.1 hm.1.1
      (AnchoredExcessAux.ne_of_cutLT hwm)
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
    have horder := AnchoredExcessAux.cyl_order_between hω hE hh.1 hm.1 hwC hPE hPh hPm hhw hwm
    have hAdm : IsAdmissibleCyl C J O ω x ρ P₁ :=
      AnchoredExcessAux.isAdmissibleCyl_of_between hlab (by rw [hlen]; dsimp [n]; omega) hwC
        (fun v hv => ⟨hph.endsLE.trans (horder v hv).1, (horder v hv).2⟩) hPp hPm hPE
    obtain ⟨v, hv, hvmin⟩ := (PartD.exists_max_min_cyl_proof hω hE hPE ⟨w, hwC⟩).2
    have htop := ((h624 ρ hρ hρJ x).2 P₁ hAdm).2 ha v ⟨hv, hvmin⟩ hv.1
    have hle := ((h624 ρ hρ hρJ x).1 h v hh (hAdm.2.2.1 hv) (horder v hv).1).2
    rw [htop] at hle
    exact hfin (top_unique hle)
  · -- a limit from below in the label set
    intro m₀ _
    by_contra hno
    push Not at hno
    obtain ⟨kE, hkE⟩ := AnchoredExcessAux.exists_prefix_ne_of_ne hh.1.1 hE.1
      (AnchoredExcessAux.ne_cut_of_cutLT_right hph)
    obtain ⟨kp, hkp⟩ := AnchoredExcessAux.exists_prefix_ne_of_ne hh.1.1 hp.1.1
      (AnchoredExcessAux.ne_of_cutLT hph).symm
    obtain ⟨km, hkm⟩ := AnchoredExcessAux.exists_prefix_ne_of_ne hh.1.1 hm.1.1
      (AnchoredExcessAux.ne_of_cutLT hhm)
    let n := m₀ + kE + kp + km + 1
    let P₁ := PartD.pathPrefix h n
    have hlen : P₁.length = n := PartD.length_pathPrefix h n
    have hhC : h ∈ PartD.cyl ω x P₁ := PartD.mem_cyl_pathPrefix hh.1 n
    have hPE : P₁ ≠ PartD.pathPrefix (C.G J.rStar ω x) P₁.length := by
      rw [hlen]; exact hkE n (by dsimp [n]; omega)
    have hPp : P₁ ≠ PartD.pathPrefix (O.Gp ρ ω x) P₁.length := by
      rw [hlen]; exact hkp n (by dsimp [n]; omega)
    have hPm : P₁ ≠ PartD.pathPrefix (O.Gm ρ ω x) P₁.length := by
      rw [hlen]; exact hkm n (by dsimp [n]; omega)
    have horder := AnchoredExcessAux.cyl_order_between hω hE hp.1 hm.1 hhC hPE hPp hPm hph hhm
    have hAdm : IsAdmissibleCyl C J O ω x ρ P₁ :=
      AnchoredExcessAux.isAdmissibleCyl_of_between hlab (by rw [hlen]; dsimp [n]; omega) hhC
        horder hPp hPm hPE
    obtain ⟨v, hv, hvmin⟩ := (PartD.exists_max_min_cyl_proof hω hE hPE ⟨h, hhC⟩).2
    have htop := ((h624 ρ hρ hρJ x).2 P₁ hAdm).2 ha v ⟨hv, hvmin⟩ hv.1
    have hvm₀ : v ∈ PartD.cyl ω x (PartD.pathPrefix h m₀) ∩ labelRays ω x ρ :=
      ⟨AnchoredExcessAux.cyl_pathPrefix_mono h (show m₀ ≤ n by dsimp [n]; omega) hv,
        hAdm.2.2.1 hv⟩
    have hhv : cutLE C J ω x h v := by
      rcases PartD.endsLE_or_endsLT hω (AnchoredExcessAux.ray_self_mem hE)
        (AnchoredExcessAux.ray_self_mem hh.1) (AnchoredExcessAux.ray_self_mem hv.1)
        with hle | hlt
      · exact hle
      · exact (hno v hvm₀ hlt).elim
    have hle := ((h624 ρ hρ hρJ x).1 h v hh (hAdm.2.2.1 hv) hhv).2
    rw [htop] at hle
    exact hfin (top_unique hle)

end AhlbergHoffman.A2.PartF
