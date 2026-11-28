/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.AnchoredExcess
public import AhlbergHoffman.A2.PartF.Route.AnchoredExcess.AMinusSuccessor
public import AhlbergHoffman.A2.PartF.Route.NonCoalescence.Final
public import AhlbergHoffman.A2.PartD.Route.CutCylinder.Extremes
public import AhlbergHoffman.A2.PartD.Route.CutCylinder.Convex

/-!
# The exceptional ray is a limit from above

If no ray of the label set lies above `h` in a
prefix cylinder around `h`, a smaller cylinder past the forks of `h` with the cut ray and
the two boundary rays is admissible with maximum of the same excess as `h`, and the cone-separation lemma
makes that excess infinite. Together with the successor property this gives the full statement.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux

namespace AnchoredExcessAux

theorem cyl_pathPrefix_mono {ω : Config} {x : Vertex} (h : Ray) {m₀ m : ℕ} (hm : m₀ ≤ m) :
    PartD.cyl ω x (PartD.pathPrefix h m) ⊆ PartD.cyl ω x (PartD.pathPrefix h m₀) := by
  intro g hg
  refine ⟨hg.1, fun i hi => ?_⟩
  have hi' : i < (PartD.pathPrefix h m).length := by
    rw [PartD.length_pathPrefix]
    rw [PartD.length_pathPrefix] at hi
    omega
  rw [hg.2 i hi', PartD.getElem_pathPrefix, PartD.getElem_pathPrefix]

theorem ray_self_mem {ω : Config} {x : Vertex} {v : Ray} (hv : v ∈ rays ω x) :
    v ∈ rays ω (v 0) := by
  rw [hv.1]; exact hv

theorem ne_of_cutLT {C : Canon} {J : Chart} {ω : Config} {x : Vertex} {a b : Ray}
    (hlt : cutLT C J ω x a b) : a ≠ b := by
  intro he
  exact hlt.not_endsLE (he ▸ PartD.endsLE_of_coalesce
    (show Coalesce _ _ from ⟨0, 0, fun _ => rfl⟩))

theorem ne_cut_of_cutLT_right {C : Canon} {J : Chart} {ω : Config} {x : Vertex} {a b : Ray}
    (hlt : cutLT C J ω x a b) : b ≠ C.G J.rStar ω x := fun he =>
  NonCoalescenceAux.not_coalesce_of_endsLT hlt
    (he ▸ (show Coalesce _ _ from ⟨0, 0, fun _ => rfl⟩))

/-- Every ray of a prefix cylinder around `w` that avoids three flanking prefixes lies between the
flanking rays `a ≺ w ≺ b` of the cut order. -/
theorem cyl_order_between {ω : Config} (hω : IsMetricConfig ω) {x : Vertex} {E a b w : Ray}
    (hE : E ∈ rays ω x) (ha : a ∈ rays ω x) (hb : b ∈ rays ω x) {P₁ : List Vertex}
    (hwC : w ∈ PartD.cyl ω x P₁) (hPE : P₁ ≠ PartD.pathPrefix E P₁.length)
    (hPa : P₁ ≠ PartD.pathPrefix a P₁.length) (hPb : P₁ ≠ PartD.pathPrefix b P₁.length)
    (haw : PartD.EndsLT E a w) (hwb : PartD.EndsLT E w b) :
    ∀ v ∈ PartD.cyl ω x P₁, PartD.EndsLE E a v ∧ PartD.EndsLE E v b := by
  intro v hv
  constructor
  · rcases PartD.endsLE_or_endsLT hω (ray_self_mem hE) (ray_self_mem ha) (ray_self_mem hv.1)
      with hle | hlt
    · exact hle
    · have haC := PartD.mem_cyl_of_endsLE_proof hω hE hPE hv hwC ha
        hlt.endsLE haw.endsLE
      exact (PartD.cutCylinder_ne_cut hPa haC rfl).elim
  · rcases PartD.endsLE_or_endsLT hω (ray_self_mem hE) (ray_self_mem hv.1) (ray_self_mem hb)
      with hle | hlt
    · exact hle
    · have hbC := PartD.mem_cyl_of_endsLE_proof hω hE hPE hwC hv hb
        hwb.endsLE hlt.endsLE
      exact (PartD.cutCylinder_ne_cut hPb hbC rfl).elim

/-- The cylinder of the prefix `P₁` around `h`, whose prefix avoids those of the cut ray and of the
two boundary rays, is `ρ`-admissible when it sits between the boundary rays. -/
theorem isAdmissibleCyl_of_between {C : Canon} {J : Chart} {O : OneSided} {ω : Config}
    {x : Vertex} {ρ : Slope} {P₁ : List Vertex} {h : Ray}
    (h617 : labelRays ω x ρ = endInterval C J O ω x ρ) (hlen : 1 ≤ P₁.length)
    (hhC : h ∈ PartD.cyl ω x P₁)
    (hbetween : ∀ v ∈ PartD.cyl ω x P₁,
      cutLE C J ω x (O.Gp ρ ω x) v ∧ cutLE C J ω x v (O.Gm ρ ω x))
    (hPp : P₁ ≠ PartD.pathPrefix (O.Gp ρ ω x) P₁.length)
    (hPm : P₁ ≠ PartD.pathPrefix (O.Gm ρ ω x) P₁.length)
    (hPE : P₁ ≠ PartD.pathPrefix (C.G J.rStar ω x) P₁.length) :
    IsAdmissibleCyl C J O ω x ρ P₁ := by
  refine ⟨hlen, ⟨h, hhC⟩, ?_, ?_⟩
  · intro v hv
    rw [h617]
    exact ⟨hv.1, (hbetween v hv).1, (hbetween v hv).2⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    exact not_or.mpr ⟨hPp, not_or.mpr ⟨hPm, hPE⟩⟩

end AnchoredExcessAux

theorem Route.F626 (hF624 : Stmt.F624) (hF617 : Stmt.F617) (hF220 : Stmt.F220) :
    Stmt.F626 := by
  intro P inst hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc A₀ Ms hMs hA₀
  filter_upwards [hF624 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀,
    hF617 P hP hμ hQ hC hJ hO, hF220 P hP hμ hQ hC hJ hO,
    ae_isMetricConfig P hP, NonCoalescenceAux.ae_canon_net_mem_rays hQ hC]
    with ω h624 h617 h220 hω hnet
  intro x ρ hρ hρJ ha h hh hph hhm hfin m₀ _
  by_contra hno
  push Not at hno
  have hρD := smoothSlopes_subset μ (slopeSet P) Q hρ
  have hp := (h220 ρ ⟨hρD, hρJ⟩ x).1.1
  have hm := (h220 ρ ⟨hρD, hρJ⟩ x).2.1
  have hE := hnet _ (NonCoalescenceAux.rStar_mem_net hQ hJ.1) x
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
    AnchoredExcessAux.isAdmissibleCyl_of_between (h617 ρ hρD hρJ x)
      (by rw [hlen]; dsimp [n]; omega) hhC horder hPp hPm hPE
  obtain ⟨v, hv, hvmax⟩ := (PartD.exists_max_min_cyl_proof hω hE hPE ⟨h, hhC⟩).1
  have htop := ((h624 ρ hρ hρJ x).2 P₁ hAdm).1 ha v ⟨hv, hvmax⟩ hv.1
  have hvm₀ : v ∈ PartD.cyl ω x (PartD.pathPrefix h m₀) ∩ labelRays ω x ρ :=
    ⟨AnchoredExcessAux.cyl_pathPrefix_mono h (show m₀ ≤ n by dsimp [n]; omega) hv,
      hAdm.2.2.1 hv⟩
  have hvh : cutLE C J ω x v h := by
    rcases PartD.endsLE_or_endsLT hω (AnchoredExcessAux.ray_self_mem hE)
      (AnchoredExcessAux.ray_self_mem hv.1) (AnchoredExcessAux.ray_self_mem hh.1) with hle | hlt
    · exact hle
    · exact (hno v hvm₀ hlt).elim
  have hle := ((h624 ρ hρ hρJ x).1 v h (hAdm.2.2.1 hv) hh hvh).1
  rw [htop] at hle
  exact hfin (top_unique hle)

theorem Route.F627 (hF625 : Stmt.F625) (hF626 : Stmt.F626) : Stmt.F627 := by
  intro P inst hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc A₀ Ms hMs hA₀
  filter_upwards [hF625 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀,
    hF626 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀] with ω h625 h626
  intro x ρ hρ hρJ ha h hh hph hhm hfin
  exact ⟨h625 x ρ hρ hρJ ha h hh hph hhm hfin, h626 x ρ hρ hρJ ha h hh hph hhm hfin⟩

end AhlbergHoffman.A2.PartF
