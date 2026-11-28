/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily
public import AhlbergHoffman.A2.Surface.EndsCCW
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.Statements.UnitDir
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.Core.Cocycle
public import AhlbergHoffman.A2.Core.Arrows
public import AhlbergHoffman.A2.Prescribed.Core.DualBall
public import AhlbergHoffman.A2.Prescribed.Core.Terminal
public import AhlbergHoffman.A2.Faces.Core.Calibration
public import AhlbergHoffman.A2.Faces.Core.ShapeEvent
public import AhlbergHoffman.A2.Faces.Core.Collection
public import AhlbergHoffman.A2.Faces.Core.Colors
public import AhlbergHoffman.A2.Faces.Core.EndLists
public import AhlbergHoffman.A2.Faces.Core.Column
public import AhlbergHoffman.A2.Faces.Obligations.Positive.EdgeChoice
public import AhlbergHoffman.A2.Faces.Obligations.Positive.JoinedLine
public import AhlbergHoffman.A2.Faces.Obligations.Positive.AncestorsInSide
public import AhlbergHoffman.A2.Faces.Obligations.Positive.ThreeColourFace
public import AhlbergHoffman.A2.Faces.Obligations.Colors.AreaPos
public import AhlbergHoffman.A2.PartC.WedgeAux.LineSides

/-!
# A face with three strict colours, condition (a)
Part II, Section 5.3 (subsec:positive, condition (a)); Part II, Section 5.1; Part IV, Section 5.
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Faces

/-- **A face with three strict colours, condition (a)** (Part II, Section 5.3). On a metric
configuration, for three distinct represented ends `a, b, d` where the `d`-family has finite ancestor sets, some
unit face has positive area of offsets giving three strict colours. -/
theorem exists_faceArea_pos_of_finite_ancestors (ω : Config) (hω : IsMetricConfig ω)
    (Ha Hb Hd : ℤ × ℤ → ℕ → ℤ × ℤ) (Ba Bb Bd : ℤ × ℤ → ℤ × ℤ → ℝ) (ha : IsRepresentedEnd ω Ha)
    (hb : IsRepresentedEnd ω Hb) (hd : IsRepresentedEnd ω Hd) (hBa : IsBusemann ω (Ha 0) Ba)
    (hBb : IsBusemann ω (Hb 0) Bb) (hBd : IsBusemann ω (Hd 0) Bd) (hab : ¬ Coalesce (Ha 0) (Hb 0))
    (hbd : ¬ Coalesce (Hb 0) (Hd 0)) (had : ¬ Coalesce (Ha 0) (Hd 0))
    (hfin : ∀ y : ℤ × ℤ, (ancestors Hd y).Finite) :
    ∃ c : ℤ × ℤ, 0 < faceArea (Ba 0) (Bb 0) (Bd 0) (unitFace c) := by
  classical
  let H : Fin 3 → ℤ × ℤ → ℕ → ℤ × ℤ := ![Ha, Hb, Hd]
  let B : Fin 3 → ℤ × ℤ → ℤ × ℤ → ℝ := ![Ba, Bb, Bd]
  have hH : ∀ i, IsRepresentedEnd ω (H i) := by
    intro i
    fin_cases i <;> assumption
  have hB : ∀ i, IsBusemann ω (H i 0) (B i) := by
    intro i
    fin_cases i <;> assumption
  obtain ⟨x, y, s, t, S, hxy, hy, hS, haRay, hbRay, hstrict, hdxy, hlatea, hlateb⟩ :=
    exists_edge_and_offsets ω hω H B hH hB hab hbd had
  have hdisj : Disjoint (range (H 0 x)) (range (H 1 y)) := by
    rw [Set.disjoint_left]
    rintro w ⟨i, rfl⟩ ⟨j, hj⟩
    have h1 := haRay i
    have h2 := hbRay j
    rw [hj] at h2
    exact lt_asymm h1 h2
  obtain ⟨hRp, hne, hsplit, hinter⟩ :=
    joinedLine_rays ω hω H B hH hB hbd had x y hxy hy hdisj
  let Rp : ℕ → ℤ × ℤ := fun k => if k = 0 then x else H 1 y (k - 1)
  let ℓ := Planar.lineOfRays (H 0 x) Rp
  have hRm : H 0 x ∈ rays ω x := (hH 0).mem_rays x
  have hroot : H 0 x 0 = Rp 0 := by simp only [Rp, ite_eq_left rfl]; exact hRm.1
  have hline : Planar.IsLine Planar.squareLattice ℓ :=
    Planar.isLine_lineOfRays (Glue.isRay_planar hω.1 hRm.2)
      (Glue.isRay_planar hω.1 hRp.2) hroot
      (Glue.treeLike_of_mem_rays hω.2.2 hRm hRp) hne
  have hsep : ∀ z, ¬ (Planar.IsLeftOf ℓ z ∧ Planar.IsRightOf ℓ z) :=
    PartC.not_isLeftOf_and_isRightOf_lineOfRays hω hRm hRp hne
  let col : ℤ × ℤ → Fin 3 := fun w => Classical.choose (hstrict w)
  have hcol : ∀ w, IsStrictColor S (col w) w := fun w => Classical.choose_spec (hstrict w)
  have heq : ∀ {i w}, IsStrictColor S i w → col w = i :=
    fun {_ w} hi => (hcol w).eq hi
  have hneg : ∀ n : ℤ, n ≤ 0 → ℓ n = H 0 x n.natAbs := by
    intro n hn
    have hn' : n = -(n.natAbs : ℤ) := by omega
    dsimp [ℓ]
    rw [hn', Planar.lineOfRays_neg' hroot hne, hsplit, Nat.zero_add]
    simp only [Int.natAbs_neg, Int.natAbs_natCast]
  have hpos : ∀ n : ℤ, 1 ≤ n → ℓ n = H 1 y (n.toNat - 1) := by
    intro n hn
    have hn' : n = (n.toNat : ℤ) := by omega
    dsimp [ℓ]
    rw [hn', Planar.lineOfRays_natCast, hsplit, Nat.zero_add]
    simp only [Rp, ite_eq_right (by omega : n.toNat ≠ 0), Int.toNat_natCast]
  have hA : ∀ n : ℤ, n ≤ 0 → col (ℓ n) ≠ 1 := by
    intro n hn hc
    have hi := hcol (ℓ n)
    rw [hc, hneg n hn] at hi
    exact lt_asymm (haRay _) (hi 0 (by decide))
  have hBline : ∀ n : ℤ, 1 ≤ n → col (ℓ n) ≠ 0 := by
    intro n hn hc
    have hi := hcol (ℓ n)
    rw [hc, hpos n hn] at hi
    exact lt_asymm (hbRay _) (hi 1 (by decide))
  obtain ⟨Ka, hKa⟩ := hlatea
  obtain ⟨Kb, hKb⟩ := hlateb
  have hAt : ∃ K : ℤ, ∀ n : ℤ, n ≤ -K → col (ℓ n) = 0 := by
    refine ⟨Ka, fun n hn => ?_⟩
    rw [hneg n (by omega)]
    exact heq (hKa _ (by omega))
  have hBt : ∃ K : ℤ, ∀ n : ℤ, K ≤ n → col (ℓ n) = 1 := by
    refine ⟨(Kb : ℤ) + 1, fun n hn => ?_⟩
    rw [hpos n (by omega)]
    exact heq (hKb _ (by omega))
  have hcentral : col (ℓ 0) = 2 ∨ col (ℓ 1) = 2 := by
    rcases hdxy with hx | hy'
    · left
      rw [hneg 0 le_rfl, Int.natAbs_zero, (hH 0).apply_zero]
      exact heq hx
    · right
      rw [hpos 1 le_rfl]
      change col (H 1 y 0) = 2
      rw [(hH 1).apply_zero]
      exact heq hy'
  have hlinefin : {w | w ∈ range ℓ ∧ col w = 2}.Finite := by
    obtain ⟨A, hA'⟩ := hAt
    obtain ⟨D, hD⟩ := hBt
    apply ((Set.finite_Icc (-A) D).image ℓ).subset
    rintro w ⟨⟨n, rfl⟩, hc⟩
    refine ⟨n, ⟨?_, ?_⟩, rfl⟩
    · by_contra hn
      have := hA' n (by omega)
      rw [hc] at this
      contradiction
    · by_contra hn
      have := hD n (by omega)
      rw [hc] at this
      contradiction
  have htailoff : ∀ᶠ k in atTop, H 2 0 k ∉ range ℓ := by
    have hf : {k | H 2 0 k ∈ range ℓ}.Finite := by
      apply (hinter.preimage (Glue.isRay_planar hω.1 ((hH 2).isRay 0)).injective.injOn).subset
      intro k hk
      exact ⟨⟨k, rfl⟩, hk⟩
    exact Nat.cofinite_eq_atTop ▸ hf.eventually_cofinite_notMem
  have hadj : ∀ k, Planar.squareLattice.Adj (H 2 0 k) (H 2 0 (k + 1)) :=
    (Glue.isRay_planar hω.1 ((hH 2).isRay 0)).adj
  have hside : ∃ (V T : ℤ × ℤ → Prop),
      ((V = Planar.IsRightOf ℓ ∧ T = Planar.IsLeftOf ℓ) ∨
        (V = Planar.IsLeftOf ℓ ∧ T = Planar.IsRightOf ℓ)) ∧
      (∀ᶠ k in atTop, T (H 2 0 k)) := by
    rcases Planar.eventually_isLeftOf_or_eventually_isRightOf hline hadj htailoff with hleft | hright
    · exact ⟨_, _, Or.inl ⟨rfl, rfl⟩, hleft⟩
    · exact ⟨_, _, Or.inr ⟨rfl, rfl⟩, hright⟩
  obtain ⟨V, T, hVT, htail⟩ := hside
  have hscore : ∀ i w, S i w = B i 0 w + (![0, -s, t] : Fin 3 → ℝ) i := by
    intro i w
    rw [hS]
    fin_cases i <;> simp [offsetScores, sub_eq_add_neg]
  have hfinite : {z | V z ∧ col z = 2}.Finite := by
    apply (hlinefin.biUnion (fun w _ => hfin w)).subset
    intro z hz
    obtain ⟨w, hw, hwd, hzw⟩ := exists_ancestor_on_line_of_side ω hω H B hH hB
      S ![0, -s, t] hscore ℓ hline hsep V T hVT htail z hz.1 (hz.2 ▸ hcol z)
    exact Set.mem_iUnion₂.mpr ⟨w, ⟨hw, heq hwd⟩, hzw⟩
  have hV : (∀ z, V z ↔ Planar.IsRightOf ℓ z) ∨
      (∀ z, V z ↔ Planar.IsLeftOf ℓ z) := by
    rcases hVT with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact Or.inl (fun _ => Iff.rfl)
    · exact Or.inr (fun _ => Iff.rfl)
  obtain ⟨c, hc⟩ := exists_face_hasThreeStrictColors_of_finite ω hω hRm hRp hne
    S col hcol hA hBline hAt hBt hcentral V hV hfinite
  refine ⟨c, faceArea_pos_of_hasThreeStrictColors (Ba 0) (Bb 0) (Bd 0) (unitFace c) s t ?_⟩
  rw [hS] at hc
  exact hc

end AhlbergHoffman.A2.Faces
