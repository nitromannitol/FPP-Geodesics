/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Faces.Obligations.Area.PositiveCommonSlopeAux

/-!
# The cone argument for the common-slope positive area (`exists_faceArea_pos_of_common_slope`)

The `d`-coloured sites on the far side of the joined line are finite in number
(Part II, Section 5.3): an escaping sequence of them would have a limiting direction in the contact
arc, contradicting calibration.
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Faces

/-- **Finiteness of the `d`-sites of the far side, common slope.**  Let `H 0, H 1, H 2` be three
represented ends, the first two with directions in the contact arc of `r` and the third with
Busemann function linear to `r`, in counterclockwise order, and `h` a lattice half-line at
positive angular distance from the contact arc meeting the first two ends finitely often and
counterclockwise after them.  For the joined line `ℓ` of the `a`-ray from `x` and a continuation
whose late tail is that of `H 1`, with finitely many `d`-sites on `ℓ`, the `d`-sites of the side
of `ℓ` away from the `d`-tail are finite in number. -/
lemma commonSlopeAux_finite_of_cone (μ : PlaneNorm) (ω : Config) (hω : IsShapeConfig μ ω)
    (H : Fin 3 → ℤ × ℤ → ℕ → ℤ × ℤ) (B : Fin 3 → ℤ × ℤ → ℤ × ℤ → ℝ)
    (hH : ∀ i, IsRepresentedEnd ω (H i)) (hB : ∀ i, IsBusemann ω (H i 0) (B i))
    (r : Plane →L[ℝ] ℝ) (hr : IsSupporting μ r)
    (hlin : Tendsto (fun y : ℤ × ℤ => |B 2 0 y - r (toPlane y)| / ‖toPlane y‖) cofinite (𝓝 0))
    (hd0 : dir (H 0 0) ⊆ contactArc μ r) (hd1 : dir (H 1 0) ⊆ contactArc μ r)
    (hord : EndsCCW (H 0 0) (H 1 0) (H 2 0))
    (h : ℕ → ℤ × ℤ) (hhray : Planar.IsRay Planar.squareLattice h) (ε₀ : ℝ) (hε₀ : 0 < ε₀)
    (hf0 : (range (H 0 0) ∩ range h).Finite) (hf1 : (range (H 1 0) ∩ range h).Finite)
    (hfar : ∀ᶠ k in atTop, ε₀ ≤ Metric.infDist (unitDir (h k)) (contactArc μ r))
    (hordh : EndsCCW (H 0 0) (H 1 0) h)
    (x y : ℤ × ℤ) (S : Fin 3 → ℤ × ℤ → ℝ) (c : Fin 3 → ℝ) (col : ℤ × ℤ → Fin 3)
    (Rp : ℕ → ℤ × ℤ) (V T : ℤ × ℤ → Prop)
    (hRpdef : Rp = fun k : ℕ => if k = 0 then x else H 1 y (k - 1))
    (hRp : Rp ∈ rays ω x) (hne : H 0 x ≠ Rp) (hsplit : Planar.splitIndex (H 0 x) Rp = 0)
    (hfinD : (range (H 2 0) ∩ range (Planar.lineOfRays (H 0 x) Rp)).Finite)
    (hS : ∀ i w, S i w = B i 0 w + c i) (hcol : ∀ w, IsStrictColor S (col w) w)
    (hWf : {w : ℤ × ℤ | w ∈ range (Planar.lineOfRays (H 0 x) Rp) ∧ col w = 2}.Finite)
    (hVT : (V = Planar.IsRightOf (Planar.lineOfRays (H 0 x) Rp) ∧
        T = Planar.IsLeftOf (Planar.lineOfRays (H 0 x) Rp)) ∨
      (V = Planar.IsLeftOf (Planar.lineOfRays (H 0 x) Rp) ∧
        T = Planar.IsRightOf (Planar.lineOfRays (H 0 x) Rp)))
    (htail : ∀ᶠ k in atTop, T (H 2 0 k)) :
    {z : ℤ × ℤ | V z ∧ col z = 2}.Finite := by
  classical
  have hmet : IsMetricConfig ω := hω.1
  have hRm : H 0 x ∈ rays ω x := (hH 0).mem_rays x
  have h0 : H 0 x 0 = Rp 0 := hRm.1.trans hRp.1.symm
  have hpm : Planar.IsRay Planar.squareLattice (H 0 x) := Glue.isRay_planar hmet.1 hRm.2
  have hpp : Planar.IsRay Planar.squareLattice Rp := Glue.isRay_planar hmet.1 hRp.2
  have hab : Planar.TreeLike (H 0 x) Rp := Glue.treeLike_of_mem_rays hmet.2.2 hRm hRp
  have hℓ : Planar.IsLine Planar.squareLattice (Planar.lineOfRays (H 0 x) Rp) :=
    Planar.isLine_lineOfRays hpm hpp h0 hab hne
  have hsep : ∀ z, ¬ (Planar.IsLeftOf (Planar.lineOfRays (H 0 x) Rp) z ∧
      Planar.IsRightOf (Planar.lineOfRays (H 0 x) Rp) z) :=
    fun z hz => PartC.not_isLeftOf_and_isRightOf_lineOfRays hmet hRm hRp hne z hz
  -- the contact arc
  obtain ⟨hSc, w, δ, hw1, hδ, hSw⟩ := isConnected_contactArc_of_isSupporting μ r hr
  have hScomp : IsCompact (contactArc μ r) :=
    AhlbergHoffman.Convex.isCompact_contactArc (μ := μ.1) r
  have hS1 : ∀ u ∈ contactArc μ r, ‖u‖ = 1 := fun u hu => hu.1
  -- coalescence with the original ends
  have hcm : Coalesce (H 0 x) (H 0 0) := (hH 0).coalesce x 0
  have hcp : Coalesce Rp (H 1 0) := by
    rw [hRpdef]
    exact commonSlopeAux_coalesce_cons (hH 1) x y
  have hdm : dir (H 0 x) ⊆ contactArc μ r := by
    rw [PartA.dir_eq_of_coalesce hcm]
    exact hd0
  have hdp : dir Rp ⊆ contactArc μ r := by
    rw [PartA.dir_eq_of_coalesce hcp]
    exact hd1
  have hord' : EndsCCW (H 0 x) Rp (H 2 0) :=
    (commonSlopeAux_endsCCW_congr hcm hcp (commonSlopeAux_coalesce_refl _)).mpr hord
  have hordh' : EndsCCW (H 0 x) Rp h :=
    (commonSlopeAux_endsCCW_congr hcm hcp (commonSlopeAux_coalesce_refl _)).mpr hordh
  -- both rays lie on the line
  have hRmsub : range (H 0 x) ⊆ range (Planar.lineOfRays (H 0 x) Rp) := by
    rintro _ ⟨k, rfl⟩
    exact ⟨-(k : ℤ), by rw [Planar.lineOfRays_neg' h0 hne k, hsplit, zero_add]⟩
  have hRpsub : range Rp ⊆ range (Planar.lineOfRays (H 0 x) Rp) := by
    rintro _ ⟨k, rfl⟩
    exact ⟨k, by rw [Planar.lineOfRays_natCast, hsplit, zero_add]⟩
  have hfinD' : (range (H 2 0) ∩ (range (H 0 x) ∪ range Rp)).Finite :=
    hfinD.subset fun v hv => ⟨hv.1, Set.union_subset hRmsub hRpsub hv.2⟩
  have hfinh : (range h ∩ (range (H 0 x) ∪ range Rp)).Finite := by
    have h1 : (range (H 0 x) ∩ range h).Finite := commonSlopeAux_finite_inter_of_coalesce hcm hf0
    have h2 : (range Rp ∩ range h).Finite := commonSlopeAux_finite_inter_of_coalesce hcp hf1
    refine (h1.union h2).subset ?_
    rintro v ⟨hvh, hv | hv⟩
    · exact Or.inl ⟨hv, hvh⟩
    · exact Or.inr ⟨hv, hvh⟩
  -- the side test
  have hray2 : Planar.IsRay Planar.squareLattice (H 2 0) := Glue.isRay_planar hmet.1 ((hH 2).isRay 0)
  have hsideD : ∀ᶠ k in atTop, Planar.IsLeftOf (Planar.lineOfRays (H 0 x) Rp) (H 2 0 k) :=
    (eventually_isLeftOf_iff_endsCCW ω hmet hRm hRp hne (H 2 0) hray2 hfinD').mpr hord'
  have hsideh : ∀ᶠ k in atTop, Planar.IsLeftOf (Planar.lineOfRays (H 0 x) Rp) (h k) :=
    (eventually_isLeftOf_iff_endsCCW ω hmet hRm hRp hne h hhray hfinh).mpr hordh'
  obtain ⟨hVeq, hTeq⟩ : V = Planar.IsRightOf (Planar.lineOfRays (H 0 x) Rp) ∧
      T = Planar.IsLeftOf (Planar.lineOfRays (H 0 x) Rp) := by
    rcases hVT with hV | ⟨-, hT⟩
    · exact hV
    · exfalso
      rw [hT] at htail
      obtain ⟨k, hk1, hk2⟩ := (htail.and hsideD).exists
      exact hsep _ ⟨hk2, hk1⟩
  -- an infinite family of `d`-sites on the far side
  by_contra hinf
  have hinf' : {z : ℤ × ℤ | V z ∧ col z = 2}.Infinite := hinf
  obtain ⟨zs, hzs, hmem⟩ : ∃ zs : ℕ → ℤ × ℤ, Function.Injective zs ∧ ∀ n, V (zs n) ∧ col (zs n) = 2 :=
    ⟨fun n => (hinf'.natEmbedding _ n : ℤ × ℤ),
      fun a b hab => (hinf'.natEmbedding _).injective (Subtype.ext hab),
      fun n => (hinf'.natEmbedding _ n).2⟩
  have hanc : ∀ n, ∃ w ∈ hWf.toFinset, zs n ∈ ancestors (H 2) w := by
    intro n
    have hzd : IsStrictColor S 2 (zs n) := by
      have := hcol (zs n)
      rwa [(hmem n).2] at this
    obtain ⟨w', hwℓ, hwd, hwa⟩ := exists_ancestor_on_line_of_side ω hmet H B hH hB S c hS
      (Planar.lineOfRays (H 0 x) Rp) hℓ hsep V T (Or.inl ⟨hVeq, hTeq⟩) htail (zs n) (hmem n).1 hzd
    refine ⟨w', ?_, hwa⟩
    rw [Set.Finite.mem_toFinset]
    exact ⟨hwℓ, (hcol w').eq hwd⟩
  -- the directions of the sites accumulate somewhere on the circle
  have hzscof : Tendsto zs atTop cofinite := by
    rw [← Nat.cofinite_eq_atTop]
    exact hzs.tendsto_cofinite
  have hzsnorm : Tendsto (fun n => ‖toPlane (zs n)‖) atTop atTop :=
    Shape.tendsto_norm_toPlane_cofinite.comp hzscof
  have hsph : ∀ᶠ n in atTop, unitDir (zs n) ∈ Metric.sphere (0 : Plane) 1 := by
    filter_upwards [hzsnorm.eventually_ge_atTop 1] with n hn
    have hpos : 0 < ‖toPlane (zs n)‖ := lt_of_lt_of_le zero_lt_one hn
    simp only [Metric.mem_sphere, dist_zero_right, unitDir, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ hpos.ne']
  obtain ⟨v, -, hv⟩ := (isCompact_sphere (0 : Plane) 1).exists_mapClusterPt (tendsto_principal.2 hsph)
  -- the accumulation point lies in the contact arc
  have hvS : v ∈ contactArc μ r := by
    by_contra hv'
    have hclosed : IsClosed (contactArc μ r) := hScomp.isClosed
    have he : 0 < Metric.infDist v (contactArc μ r) :=
      (hclosed.notMem_iff_infDist_pos hSc.nonempty).mp hv'
    set e := Metric.infDist v (contactArc μ r) with he_def
    set ε : ℝ := min (min ε₀ (δ / 2)) (e / 2) with hε_def
    have hε : 0 < ε := lt_min (lt_min hε₀ (half_pos hδ)) (half_pos he)
    have hεSw : ∀ u ∈ contactArc μ r, ε < inner ℝ u w := fun u hu =>
      lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (by linarith [hSw u hu])
    obtain ⟨R, hR⟩ := isLeftOf_iff_of_far_outside_cone ω hmet hRm hRp hne (contactArc μ r)
      hScomp hS1 hSc w hw1 ε hε hεSw hdm hdp
    have hhnorm : Tendsto (fun k => ‖toPlane (h k)‖) atTop atTop :=
      Shape.tendsto_norm_toPlane_cofinite.comp hhray.tendsto_cofinite
    have hfar' : ∀ᶠ k in atTop, ε ≤ Metric.infDist (unitDir (h k)) (contactArc μ r) :=
      hfar.mono fun k hk => le_trans ((min_le_left _ _).trans (min_le_left _ _)) hk
    obtain ⟨k₀, hk0R, hk0far, hk0left⟩ :=
      ((hhnorm.eventually_ge_atTop R).and (hfar'.and hsideh)).exists
    have hfreq : ∃ᶠ n in atTop, unitDir (zs n) ∈ Metric.ball v (e / 2) :=
      mapClusterPt_iff_frequently.mp hv _ (Metric.ball_mem_nhds v (half_pos he))
    obtain ⟨n, hn1, hn2⟩ := (hfreq.and_eventually (hzsnorm.eventually_ge_atTop R)).exists
    have hdist : ε ≤ Metric.infDist (unitDir (zs n)) (contactArc μ r) := by
      have h1 := Metric.infDist_le_infDist_add_dist (x := v) (y := unitDir (zs n))
        (s := contactArc μ r)
      have h2 : dist v (unitDir (zs n)) < e / 2 := by
        rw [dist_comm]
        exact hn1
      have h3 : ε ≤ e / 2 := min_le_right _ _
      linarith
    have hleft : Planar.IsLeftOf (Planar.lineOfRays (H 0 x) Rp) (zs n) :=
      (hR (zs n) (h k₀) hn2 hk0R hdist hk0far).mpr hk0left
    have hright : Planar.IsRightOf (Planar.lineOfRays (H 0 x) Rp) (zs n) := by
      rw [← hVeq]
      exact (hmem n).1
    exact hsep _ ⟨hleft, hright⟩
  exact false_of_calibrated_ancestors_in_arc μ ω hω r (H 2) (B 2) (hH 2) (hB 2) hlin
    hWf.toFinset zs hzs hanc v hv hvS

end AhlbergHoffman.A2.Faces
