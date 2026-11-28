/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Faces.Obligations.Area.PositiveCommonSlopeAuxAssembly
public import AhlbergHoffman.A2.Faces.Obligations.Positive.SideTest
public import AhlbergHoffman.A2.Faces.Obligations.Cone.LineInTranslatedCone
public import AhlbergHoffman.A2.Faces.Obligations.Cone.AncestorsInCone
public import AhlbergHoffman.A2.PartC.WedgeAux.LineSides

/-!
# The positive area, cone form (`exists_faceArea_pos_of_cone`)

Part IV, Section 4.  The common part of the assembly (edge,
offsets, joined line, three-colour face) is `commonSlopeAux_exists_face`; here we supply its
finiteness hypothesis in the cone form: the side of the joined line away from the `c`-tail lies in
a translate of the cone, where only finitely many ancestors of each boundary site occur.
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Faces

/-- **Finiteness of the `c`-sites of the far side, cone form.**  With the data of the joined line
of the `a`-ray from `x` and a continuation whose late tail is that of `H 1`, and the exterior end
`E` counterclockwise after `H 0, H 1`, the `c`-sites of the side of the joined line away from the
`c`-tail are finite in number. -/
lemma positiveConeAux_finite (ω : Config) (hmet : IsMetricConfig ω)
    (H : Fin 3 → ℤ × ℤ → ℕ → ℤ × ℤ) (B : Fin 3 → ℤ × ℤ → ℤ × ℤ → ℝ)
    (hH : ∀ i, IsRepresentedEnd ω (H i)) (hB : ∀ i, IsBusemann ω (H i 0) (B i))
    (E : ℕ → ℤ × ℤ) (hE : E ∈ rays ω (E 0))
    (hord : EndsCCW (H 0 0) (H 1 0) (H 2 0)) (hordE : EndsCCW (H 0 0) (H 1 0) E)
    (C : Set Plane) (hCc : IsClosed C) (hCv : Convex ℝ C)
    (hCk : ∀ x ∈ C, ∀ t : ℝ, 0 ≤ t → t • x ∈ C)
    (ρ₀ : Plane →L[ℝ] ℝ) (hρ₀ : ∀ x ∈ C, x ≠ 0 → 0 < ρ₀ x)
    (hdA : dir (H 0 0) ⊆ interior C) (hdB : dir (H 1 0) ⊆ interior C)
    (hcpos : ∀ (w : ℤ × ℤ) (p : Plane), ∃ R : ℝ, ∀ z : ℤ × ℤ, R ≤ ‖toPlane z‖ →
      toPlane z - p ∈ C → 0 < B 2 w z)
    (hEout : ∃ v ∈ dir E, v ∉ C)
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
  have hI : ∀ i, Planar.IsRay Planar.squareLattice (H i 0) := fun i =>
    Glue.isRay_planar hmet.1 ((hH i).isRay 0)
  have hpE : Planar.IsRay Planar.squareLattice E := Glue.isRay_planar hmet.1 hE.2
  have hH0 : ∀ i, H i 0 ∈ rays ω (H i 0 0) := fun i => by
    rw [(hH i).apply_zero 0]
    exact (hH i).mem_rays 0
  -- coalescence with the original ends
  have hcm : Coalesce (H 0 x) (H 0 0) := (hH 0).coalesce x 0
  have hcp : Coalesce Rp (H 1 0) := by
    rw [hRpdef]
    exact commonSlopeAux_coalesce_cons (hH 1) x y
  have hdm : dir (H 0 x) ⊆ interior C := by
    rw [PartA.dir_eq_of_coalesce hcm]
    exact hdA
  have hdp : dir Rp ⊆ interior C := by
    rw [PartA.dir_eq_of_coalesce hcp]
    exact hdB
  have hord' : EndsCCW (H 0 x) Rp (H 2 0) :=
    (commonSlopeAux_endsCCW_congr hcm hcp (commonSlopeAux_coalesce_refl _)).mpr hord
  have hordE' : EndsCCW (H 0 x) Rp E :=
    (commonSlopeAux_endsCCW_congr hcm hcp (commonSlopeAux_coalesce_refl _)).mpr hordE
  -- both rays lie on the line
  have hRmsub : range (H 0 x) ⊆ range (Planar.lineOfRays (H 0 x) Rp) := by
    rintro _ ⟨k, rfl⟩
    exact ⟨-(k : ℤ), by rw [Planar.lineOfRays_neg' h0 hne k, hsplit, zero_add]⟩
  have hRpsub : range Rp ⊆ range (Planar.lineOfRays (H 0 x) Rp) := by
    rintro _ ⟨k, rfl⟩
    exact ⟨k, by rw [Planar.lineOfRays_natCast, hsplit, zero_add]⟩
  have hfinD' : (range (H 2 0) ∩ (range (H 0 x) ∪ range Rp)).Finite :=
    hfinD.subset fun v hv => ⟨hv.1, Set.union_subset hRmsub hRpsub hv.2⟩
  -- the exterior end meets the line finitely often
  have hnE0 : ¬ Coalesce (H 0 0) E := PartA.not_coalesce_of_endsCCW (hI 0) hpE hordE
  have hnE1 : ¬ Coalesce (H 1 0) E := fun hc =>
    PartA.not_coalesce_of_endsCCW hpE (hI 1) hordE.rotate.rotate
      (commonSlopeAux_coalesce_symm hc)
  have hfinE : (range E ∩ (range (H 0 x) ∪ range Rp)).Finite := by
    have h1 : (range (H 0 x) ∩ range E).Finite :=
      commonSlopeAux_finite_inter_of_coalesce hcm
        (PartA.finite_range_inter_of_not_coalesce hmet (hH0 0) hE hnE0)
    have h2 : (range Rp ∩ range E).Finite :=
      commonSlopeAux_finite_inter_of_coalesce hcp
        (PartA.finite_range_inter_of_not_coalesce hmet (hH0 1) hE hnE1)
    refine (h1.union h2).subset ?_
    rintro v ⟨hvE, hv | hv⟩
    · exact Or.inl ⟨hv, hvE⟩
    · exact Or.inr ⟨hv, hvE⟩
  -- the side test: late vertices of the `c`-tail and of `E` lie on the left
  have hsideC : ∀ᶠ k in atTop, Planar.IsLeftOf (Planar.lineOfRays (H 0 x) Rp) (H 2 0 k) :=
    (eventually_isLeftOf_iff_endsCCW ω hmet hRm hRp hne (H 2 0) (hI 2) hfinD').mpr hord'
  have hsideE : ∀ᶠ k in atTop, Planar.IsLeftOf (Planar.lineOfRays (H 0 x) Rp) (E k) :=
    (eventually_isLeftOf_iff_endsCCW ω hmet hRm hRp hne E hpE hfinE).mpr hordE'
  -- the translated cone
  obtain ⟨p, -, hfreq, hsd⟩ := exists_translatedCone_side ω hmet hRm hRp hne hE C hCc hCv hCk ρ₀
    hρ₀ hdm hdp hEout
  have hleft : ∀ z : ℤ × ℤ, toPlane z - p ∉ C →
      Planar.IsLeftOf (Planar.lineOfRays (H 0 x) Rp) z := by
    rcases hsd with h | h
    · exact h
    · exfalso
      obtain ⟨k, hk1, hk2⟩ := (hfreq.and_eventually hsideE).exists
      exact hsep _ ⟨hk2, h _ hk1⟩
  obtain ⟨hVeq, hTeq⟩ : V = Planar.IsRightOf (Planar.lineOfRays (H 0 x) Rp) ∧
      T = Planar.IsLeftOf (Planar.lineOfRays (H 0 x) Rp) := by
    rcases hVT with hV | ⟨-, hT⟩
    · exact hV
    · exfalso
      rw [hT] at htail
      obtain ⟨k, hk1, hk2⟩ := (htail.and hsideC).exists
      exact hsep _ ⟨hk2, hk1⟩
  -- the right side lies in the translated cone
  have hVC : ∀ z : ℤ × ℤ, V z → toPlane z - p ∈ C := by
    intro z hz
    by_contra hnot
    rw [hVeq] at hz
    exact hsep _ ⟨hleft z hnot, hz⟩
  -- the `c`-sites of the right side are ancestors of the finitely many `c`-sites of the line
  refine (hWf.biUnion fun w _ =>
    finite_ancestors_in_translatedCone ω (H 2) (B 2) (hH 2) (hB 2) C p
      (fun w' => hcpos w' p) w).subset ?_
  intro z hz
  have hzd : IsStrictColor S 2 z := by
    have := hcol z
    rwa [hz.2] at this
  obtain ⟨w, hwℓ, hwd, hwa⟩ := exists_ancestor_on_line_of_side ω hmet H B hH hB S c hS
    (Planar.lineOfRays (H 0 x) Rp) hℓ hsep V T (Or.inl ⟨hVeq, hTeq⟩) htail z hz.1 hzd
  exact Set.mem_iUnion₂.mpr ⟨w, ⟨hwℓ, (hcol w).eq hwd⟩, hVC z hz.1, hwa⟩

/-- **Positive area, cone form, indexed triple.**  Three represented ends with Busemann functions,
in counterclockwise order with an exterior ray `E`, the first two with directions in the interior
of a closed convex cone `C` that carries a form positive away from `0`, `E` with a direction
outside `C`, and the Busemann function of the third positive far out in every translate of `C`,
give a unit face with positive area of offsets with three strict colours. -/
lemma positiveConeAux_main (ω : Config) (hω : IsMetricConfig ω)
    (H : Fin 3 → ℤ × ℤ → ℕ → ℤ × ℤ) (B : Fin 3 → ℤ × ℤ → ℤ × ℤ → ℝ)
    (hH : ∀ i, IsRepresentedEnd ω (H i)) (hB : ∀ i, IsBusemann ω (H i 0) (B i))
    (E : ℕ → ℤ × ℤ) (hE : E ∈ rays ω (E 0))
    (hord : EndsCCW (H 0 0) (H 1 0) (H 2 0)) (hordE : EndsCCW (H 0 0) (H 1 0) E)
    (C : Set Plane) (hCc : IsClosed C) (hCv : Convex ℝ C)
    (hCk : ∀ x ∈ C, ∀ t : ℝ, 0 ≤ t → t • x ∈ C)
    (ρ₀ : Plane →L[ℝ] ℝ) (hρ₀ : ∀ x ∈ C, x ≠ 0 → 0 < ρ₀ x)
    (hdA : dir (H 0 0) ⊆ interior C) (hdB : dir (H 1 0) ⊆ interior C)
    (hcpos : ∀ (w : ℤ × ℤ) (p : Plane), ∃ R : ℝ, ∀ z : ℤ × ℤ, R ≤ ‖toPlane z‖ →
      toPlane z - p ∈ C → 0 < B 2 w z)
    (hEout : ∃ v ∈ dir E, v ∉ C) :
    ∃ c : ℤ × ℤ, 0 < faceArea (B 0 0) (B 1 0) (B 2 0) (unitFace c) := by
  have hI : ∀ i, Planar.IsRay Planar.squareLattice (H i 0) := fun i =>
    Glue.isRay_planar hω.1 ((hH i).isRay 0)
  have h02 : ¬ Coalesce (H 0 0) (H 2 0) := PartA.not_coalesce_of_endsCCW (hI 0) (hI 2) hord
  have h10 : ¬ Coalesce (H 1 0) (H 0 0) :=
    PartA.not_coalesce_of_endsCCW (hI 1) (hI 0) hord.rotate
  have h21 : ¬ Coalesce (H 2 0) (H 1 0) :=
    PartA.not_coalesce_of_endsCCW (hI 2) (hI 1) hord.rotate.rotate
  exact commonSlopeAux_exists_face ω hω H B hH hB
    (fun hc => h10 (commonSlopeAux_coalesce_symm hc))
    (fun hc => h21 (commonSlopeAux_coalesce_symm hc)) h02
    (fun x y S c col Rp V T hRpdef hRp hne hsplit hfinD hS hcol hWf hVT htail =>
      positiveConeAux_finite ω hω H B hH hB E hE hord hordE C hCc hCv hCk ρ₀ hρ₀ hdA hdB hcpos
        hEout x y S c col Rp V T hRpdef hRp hne hsplit hfinD hS hcol hWf hVT htail)

end AhlbergHoffman.A2.Faces
