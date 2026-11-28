/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.Barrier.Support
public import AhlbergHoffman.A2.PartC.Barrier.GapEndpoints
public import AhlbergHoffman.A2.PartC.WedgeAux.EndOrder

/-! # Exterior negative normals for corner intervals and adjacent gaps -/

@[expose] public section

open Set

namespace AhlbergHoffman.A2.PartC.Barrier

open InnerCone

theorem isSupporting_neg {μ : PlaneNorm} {r : Plane →L[ℝ] ℝ}
    (hr : IsSupporting μ r) : IsSupporting μ (-r) := by
  obtain ⟨p, hp, hrp, hle⟩ := hr
  refine ⟨-p, by rw [map_neg_eq_map]; exact hp, by simp only [neg_apply, map_neg, neg_neg, hrp], ?_⟩
  intro q hq
  have hh := hle (-q) (by rwa [map_neg_eq_map])
  simpa only [neg_apply, map_neg] using hh

theorem argCCW_neg_other {a b : Circle} (h : ArgCCW a b (-a)) : ArgCCW b (-b) a := by
  have hlt := (argCCW_iff_angleDiff (p := a) (s := b) (q := -a)).mp h
  rw [angleDiff_neg] at hlt
  have hne : a ≠ b := by
    intro he
    subst b
    exact h.rotate.not_swap h
  have hsum := Circle.angleDiff_add_angleDiff hne
  apply (argCCW_iff_angleDiff (p := b) (s := -b) (q := a)).mpr
  rw [angleDiff_neg]
  exact ⟨Real.pi_pos, by linarith only [hsum, hlt.2]⟩

/-- Both negative endpoint normals are strictly exterior to the oriented corner interval. -/
theorem slopeCCW_neg_right_of_supportInterior_orientation {μ : PlaneNorm} {p : Plane}
    (hp : μ.1 p = 1) {a b : Plane →L[ℝ] ℝ}
    (ha : a ∈ supportSet μ p) (hb : b ∈ supportSet μ p) (hab : a ≠ b)
    (horient : ∀ r ∈ supportInterior μ p, SlopeCCW a r b) : SlopeCCW b (-b) a := by
  have hbase := (slopeCCW_neg_of_supportInterior_orientation hp ha hb hab horient :
    ArgCCW _ _ _).rotate.rotate
  have hcircle := (supportingCircle_slopeCCW_iff μ ⟨a, ha.1⟩ ⟨b, hb.1⟩
    ⟨-a, isSupporting_neg ha.1⟩).mpr hbase
  rw [supportingCircle_neg μ ⟨a, ha.1⟩ (isSupporting_neg ha.1)] at hcircle
  have hother := argCCW_neg_other hcircle
  apply (supportingCircle_slopeCCW_iff μ ⟨b, hb.1⟩ ⟨-b, isSupporting_neg hb.1⟩ ⟨a, ha.1⟩).mp
  rwa [supportingCircle_neg μ ⟨b, hb.1⟩ (isSupporting_neg hb.1)]

theorem slopeCCW_or_swap {μ : PlaneNorm} {a b c : Plane →L[ℝ] ℝ}
    (ha : IsSupporting μ a) (hb : IsSupporting μ b) (hc : IsSupporting μ c)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) : SlopeCCW a b c ∨ SlopeCCW a c b := by
  let e := supportingCircle μ
  let aa := e ⟨a, ha⟩
  let bb := e ⟨b, hb⟩
  let cc := e ⟨c, hc⟩
  have hab' : (aa : ℂ).arg ≠ (bb : ℂ).arg := by
    intro he
    have hsub := e.injective (Circle.injective_arg he)
    exact hab (congrArg Subtype.val hsub)
  have hbc' : (bb : ℂ).arg ≠ (cc : ℂ).arg := by
    intro he
    have hsub := e.injective (Circle.injective_arg he)
    exact hbc (congrArg Subtype.val hsub)
  have hac' : (aa : ℂ).arg ≠ (cc : ℂ).arg := by
    intro he
    have hsub := e.injective (Circle.injective_arg he)
    exact hac (congrArg Subtype.val hsub)
  rcases cyc_or_swap hab' hbc' hac' with h | h
  · exact Or.inl ((supportingCircle_slopeCCW_iff μ ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩).mp
      ⟨aa.coe_ne_zero, bb.coe_ne_zero, cc.coe_ne_zero, h⟩)
  · exact Or.inr ((supportingCircle_slopeCCW_iff μ ⟨a, ha⟩ ⟨c, hc⟩ ⟨b, hb⟩).mp
      ⟨aa.coe_ne_zero, cc.coe_ne_zero, bb.coe_ne_zero, h⟩)

theorem slopeCCW_exterior_of_not_norming {μ : PlaneNorm} {p : Plane}
    {a b e : Plane →L[ℝ] ℝ} (ha : IsSupporting μ a) (hb : IsSupporting μ b)
    (he : IsSupporting μ e) (hab : a ≠ b)
    (hJ : ∀ r : Plane →L[ℝ] ℝ, IsSupporting μ r → SlopeCCW a r b → r p = 1)
    (hep : e p ≠ 1) : SlopeCCW b e a := by
  obtain ⟨haP, hbP⟩ := mem_supportSet_endpoints_of_arc ha hb hab hJ
  have hae : a ≠ e := fun h => hep (h ▸ haP.2)
  have hbe : b ≠ e := fun h => hep (h ▸ hbP.2)
  rcases slopeCCW_or_swap ha hb he hab hbe hae with h | h
  · exact (h : ArgCCW _ _ _).rotate
  · exact False.elim (hep (hJ e he h))

/-- A gap whose open arc norms `p` has the negative of either endpoint strictly outside
the arc. This uses its actual norming equations, with no bound on an angular width. -/
theorem slopeCCW_neg_of_norming_arc {μ : PlaneNorm} {p : Plane}
    {a b : Plane →L[ℝ] ℝ} (ha : IsSupporting μ a) (hb : IsSupporting μ b) (hab : a ≠ b)
    (hJ : ∀ r : Plane →L[ℝ] ℝ, IsSupporting μ r → SlopeCCW a r b → r p = 1) :
    SlopeCCW b (-b) a ∧ SlopeCCW b (-a) a := by
  obtain ⟨haP, hbP⟩ := mem_supportSet_endpoints_of_arc ha hb hab hJ
  have hnb : b ≠ -b := by
    intro he
    have hh := congrArg (fun r : Plane →L[ℝ] ℝ => r p) he
    rw [neg_apply, hbP.2] at hh
    norm_num at hh
  have hanb : a ≠ -b := by
    intro he
    have hh := haP.2
    rw [he, neg_apply, hbP.2] at hh
    norm_num at hh
  have hna : a ≠ -a := by
    intro he
    have hh := congrArg (fun r : Plane →L[ℝ] ℝ => r p) he
    rw [neg_apply, haP.2] at hh
    norm_num at hh
  have hbna : b ≠ -a := by
    intro he
    have hh := hbP.2
    rw [he, neg_apply, haP.2] at hh
    norm_num at hh
  constructor
  · rcases slopeCCW_or_swap ha hb (isSupporting_neg hb) hab hnb hanb with h | h
    · exact (h : ArgCCW _ _ _).rotate
    · have hh := hJ (-b) (isSupporting_neg hb) h
      rw [neg_apply, hbP.2] at hh
      norm_num at hh
  · rcases slopeCCW_or_swap ha hb (isSupporting_neg ha) hab hbna hna with h | h
    · exact (h : ArgCCW _ _ _).rotate
    · have hh := hJ (-a) (isSupporting_neg ha) h
      rw [neg_apply, haP.2] at hh
      norm_num at hh

end AhlbergHoffman.A2.PartC.Barrier
