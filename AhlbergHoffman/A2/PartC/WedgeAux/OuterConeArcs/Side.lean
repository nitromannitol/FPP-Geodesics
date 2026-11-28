/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.WedgeAux.OuterConeArcs.Topology
public import AhlbergHoffman.A2.PartC.WedgeAux.OuterConeArcs.Box

/-! # Directions strictly between the boundary ends lie on the prescribed side -/

@[expose] public section

open Set Filter SimpleGraph AhlbergHoffman.Planar
open scoped Topology

namespace AhlbergHoffman.A2.PartC.OuterConeArcs

open InnerCone

/-- The clockwise closing arc and a radial segment distinguish the left side of the line. -/
theorem not_isLeftOf_of_radial_gap {ω : Config} (hω : IsMetricConfig ω)
    {x : ℤ × ℤ} {a b : ℕ → ℤ × ℤ} (ha : a ∈ rays ω x) (hb : b ∈ rays ω x)
    (hne : a ≠ b) {c : Plane} {ε B : ℝ} (hε : 0 < ε) {K : ℕ}
    (hord : ∀ i ≥ K, ∀ j ≥ K, ∀ d ∈ Metric.ball c ε,
      ArgCCW (complexOfPlane (unitDir (a i))) (complexOfPlane d)
        (complexOfPlane (unitDir (b j))))
    (hgap : ∀ p ∈ raySegments a ∪ raySegments b, B < ‖p‖ →
      ε / 2 ≤ dist (normalize p) c)
    {z : ℤ × ℤ} (hzfar : max (B + 2) (16 / ε + 2) < ‖toPlane z‖)
    (hzdir : unitDir z ∈ Metric.ball c (ε / 8)) :
    ¬ IsLeftOf (lineOfRays a b) z := by
  rintro ⟨n, y, hny, p, hp⟩
  have h0 : a 0 = b 0 := ha.1.trans hb.1.symm
  have hzn : 0 < ‖toPlane z‖ := by
    have hh := (le_max_right (B + 2) (16 / ε + 2)).trans_lt hzfar
    exact (by positivity : 0 < 16 / ε + 2).trans hh
  have hz0 : z ≠ 0 := by
    intro he
    rw [he, R418.toPlane_zero', norm_zero] at hzn
    exact lt_irrefl 0 hzn
  let q : ℤ := max |z.1| |z.2|
  have hq : 1 ≤ q := by
    by_contra h
    have h1 := abs_nonneg z.1
    have h2 := abs_nonneg z.2
    have ha0 : |z.1| = 0 := by dsimp [q] at h; omega
    have hb0 : |z.2| = 0 := by dsimp [q] at h; omega
    exact hz0 (Prod.ext (abs_eq_zero.mp ha0) (abs_eq_zero.mp hb0))
  let M : ℕ := max K n.natAbs + 2
  let d := splitIndex a b
  obtain ⟨B₁, hB₁⟩ := exists_bound_list p.support (fun v => |v.1|)
  obtain ⟨B₂, hB₂⟩ := exists_bound_list p.support (fun v => |v.2|)
  let m : ℤ := max 2 (max (max B₁ B₂ + 1)
    (max (|x.1| + (d + M + 1 : ℕ) + 1) (|x.2| + (d + M + 1 : ℕ) + 1)))
  have hm : 2 ≤ m := le_max_left _ _
  have hmpos : 0 < m := by omega
  let r := m * q
  have hmr : m ≤ r := by dsimp [r]; nlinarith only [hq, hmpos]
  have hr : 0 < r := hmpos.trans_le hmr
  have hR1 : |x.1| + ((splitIndex a b + M + 1 : ℕ) : ℤ) < r := by
    have hh := le_max_right 2 (max (max B₁ B₂ + 1)
      (max (|x.1| + (d + M + 1 : ℕ) + 1) (|x.2| + (d + M + 1 : ℕ) + 1)))
    dsimp [m] at *
    dsimp [d] at *
    omega
  have hR2 : |x.2| + ((splitIndex a b + M + 1 : ℕ) : ℤ) < r := by
    dsimp [m, d] at hmr
    omega
  have hpBox : ∀ v ∈ p.support, InBox r v := by
    intro v hv
    have h1 := hB₁ v hv
    have h2 := hB₂ v hv
    have hmb : max B₁ B₂ + 1 ≤ m := by dsimp [m]; omega
    unfold InBox
    have h1' := abs_lt.mp (lt_of_lt_of_le h1 (show B₁ ≤ r by omega))
    have h2' := abs_lt.mp (lt_of_lt_of_le h2 (show B₂ ≤ r by omega))
    exact ⟨h1'.1, h1'.2, h2'.1, h2'.2⟩
  obtain ⟨ta, tb, s, L, u, P, hta, htb, hbS, haS, hL, -, hP,
    hwindow, harc, hlocal⟩ := exists_polygon hω ha hb hne M hr hR1 hR2
  have htaK : K ≤ ta := by dsimp [M] at hta; omega
  have htbK : K ≤ tb := by dsimp [M] at htb; omega
  have hboundary := smul_mem_boundary (z := z) hmpos
  have hwclosed : InClosedBox r (m • z) := hboundary.1
  have hwnot : ¬ InBox r (m • z) := hboundary.2
  obtain ⟨j, hj0, hj8, hj⟩ := exists_sqPt_eq hr s hwclosed hwnot
  obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hj0
  have hunit : normalize (toPlane (m • z)) = unitDir z := by
    rw [R418.toPlane_zsmul, normalize_pos_smul (Int.cast_pos.mpr hmpos)]
    rfl
  have hane : a ta ≠ 0 := by rw [haS]; exact sqPt_ne_zero hr _
  have hbne : b tb ≠ 0 := by rw [hbS]; exact sqPt_ne_zero hr _
  have hwne : m • z ≠ 0 := by
    intro he
    apply hwnot
    rw [he]
    unfold InBox
    change -r < 0 ∧ 0 < r ∧ -r < 0 ∧ 0 < r
    omega
  have hraw : ArgCCW (complexOfPlane (toPlane (a ta)))
      (complexOfPlane (toPlane (m • z))) (complexOfPlane (toPlane (b tb))) := by
    apply (argCCW_normalize_iff (R418.Sector.toPlane_ne_zero' hane)
      (R418.Sector.toPlane_ne_zero' hwne) (R418.Sector.toPlane_ne_zero' hbne)).mp
    rw [hunit]
    exact hord ta htaK tb htbK (unitDir z)
      (Metric.ball_subset_ball (by linarith only [hε]) hzdir)
  have hjL : j < L := (sqPt_index_lt hr hL hj8 (by
    simpa only [haS, hbS, ← hj] using hraw)).2
  let v := rightFace (sqPt r (s + j)) (sqPt r (s + j + 1))
  have hqdist : ‖squareCenter v - (m : ℝ) • toPlane z‖ ≤ 1 := by
    rw [← R418.toPlane_zsmul, ← hj]
    exact squareCenter_face_dist (sqPt r (s + j))
      (dirIndex (sqPt r (s + j + 1) - sqPt r (s + j)) - 1)
  let S := segment ℝ (squareCenter z) (squareCenter v)
  have hSbox : S ⊆ planeBox r := (convex_planeBox r).segment_subset
    (squareCenter_mem_planeBox (hpBox z (Walk.start_mem_support p)))
    (rightFace_mem_planeBox hr)
  have hSoff : Disjoint S (raySegments a ∪ raySegments b) := by
    rw [Set.disjoint_left]
    intro w hw hwrays
    have hh := segment_radial_estimates hzn (show (1 : ℝ) ≤ m by exact_mod_cast (by omega : 1 ≤ m))
      (squareCenter_dist z) hqdist hw
    have hnorm : B < ‖w‖ := by
      have hh' := (le_max_left (B + 2) (16 / ε + 2)).trans_lt hzfar
      linarith only [hh.1, hh']
    have hsmall : 2 / ‖toPlane z‖ < ε / 8 := by
      apply (div_lt_iff₀ hzn).mpr
      have h16 : 16 < ‖toPlane z‖ * ε := (div_lt_iff₀ hε).mp
        (lt_trans (by linarith : 16 / ε < 16 / ε + 2)
          ((le_max_right (B + 2) _).trans_lt hzfar))
      nlinarith only [h16]
    have hdist : dist (normalize w) c < ε / 2 := by
      have hz := Metric.mem_ball.mp hzdir
      have ht := dist_triangle (normalize w) (unitDir z) c
      have hh2 := hh.2
      change dist (normalize w) (unitDir z) ≤ 2 / ‖toPlane z‖ at hh2
      linarith only [ht, hh2, hsmall, hz, hε]
    exact not_lt_of_ge (hgap w hwrays hnorm) hdist
  have hSc : Disjoint S (walkCurve P) := by
    rw [Set.disjoint_left]
    intro w hw hwP
    rcases polygon_curve_subset h0 hne hr hlocal hwP with hwrays | hwbox
    · exact Set.disjoint_left.mp hSoff hw hwrays
    · exact hwbox (hSbox hw)
  have hwindS : winding P z = winding P v := winding_eq_of_isPreconnected P
    (convex_segment _ _).isPreconnected hSc
    ⟨squareCenter z, left_mem_segment ℝ _ _, squareCenter_mem z⟩
    ⟨squareCenter v, right_mem_segment ℝ _ _, squareCenter_mem v⟩
  have hpP : ∀ w ∈ p.support, w ∉ P.support := fun w hw =>
    polygon_support_not_mem hr hP hlocal (hpBox w hw) (hp w hw)
  have hnlo : -(M : ℤ) ≤ n - 1 := by
    have hh := Int.natCast_natAbs n
    dsimp [M]
    omega
  have hnhi : n < (M : ℤ) := by
    have hh := Int.natCast_natAbs n
    dsimp [M]
    omega
  have hdart1 := hwindow (n - 1) hnlo (by omega)
  rw [sub_add_cancel] at hdart1
  have hdart2 := hwindow n (by omega) hnhi
  have hywind := winding_left_neighbor hP hdart1 hdart2 hny.1
    (hpP y (Walk.end_mem_support p)) hny.2.2
  have hlinewind := winding_eq_of_walk P p hpP
  have hfacewind := winding_leftFaces_eq hP hdart2 (harc j hjL)
  have hrightwind := winding_rightFace_eq hP (harc j hjL)
  dsimp only [v] at hwindS
  omega

end AhlbergHoffman.A2.PartC.OuterConeArcs
