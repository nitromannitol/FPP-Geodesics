/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core
import AhlbergHoffman.A2.PartC.Obligations.Wedge
import AhlbergHoffman.A2.PartC.WedgeAux.Empty
import AhlbergHoffman.A2.PartC.WedgeAux.Sides
import AhlbergHoffman.R418.Basic.Geodesic
import AhlbergHoffman.R418.Trap.Walk

/-! # A shortcut vertex in a rooted wedge -/

@[expose] public section

open Filter Set
open AhlbergHoffman.Planar

namespace AhlbergHoffman.A2.PartC

/-- If every ray in a rooted wedge has a strict passage-time advantage at some vertex,
then one such vertex beats the root uniformly outside a finite radius. -/
theorem exists_radius_passageTime_lt_of_interval {ω : Config} (hω : IsMetricConfig ω) {x z : ℤ × ℤ}
    {Rm Rp E : ℕ → ℤ × ℤ} (hRm : Rm ∈ rays ω x) (hRp : Rp ∈ rays ω x) (hE : E ∈ rays ω x)
    (hext : EndsCCW Rp E Rm)
    (hpos : ∀ g ∈ rays ω x, (g = Rm ∨ g = Rp ∨ EndsCCW Rm g Rp) →
      ∃ k, (passageTime ω z (g k) : ℝ) < passageTime ω x (g k)) :
    ∃ R : ℝ, ∀ v ∈ wedge Rm Rp E hω hRm hRp hE (Or.inr hext), R ≤ ‖toPlane (v - x)‖ →
      (passageTime ω z v : ℝ) < passageTime ω x v := by
  classical
  by_contra hgoal
  have hbad : ∀ R : ℝ, ∃ v : ℤ × ℤ,
      v ∈ wedge Rm Rp E hω hRm hRp hE (Or.inr hext) ∧
      R ≤ ‖toPlane (v - x)‖ ∧ (passageTime ω x v : ℝ) ≤ passageTime ω z v := by
    intro R
    by_contra hno
    push Not at hno
    apply hgoal
    refine ⟨R, ?_⟩
    intro v hv hR
    exact hno v hv hR
  choose v hv hnorm htime using fun n : ℕ => hbad (2 * (n : ℝ))
  let p : ∀ n, grid.Walk x (v n) := fun n => (hω.2.2 x (v n)).choose
  have hp (n : ℕ) : IsGeodesic ω (p n) := by
    dsimp [p]
    exact (hω.2.2 x (v n)).choose_spec.1
  have hlength (n : ℕ) : n ≤ (p n).length := by
    have hnorm2 := AhlbergHoffman.R418.norm_toPlane_le_two_mul_supNorm (v n - x)
    have hsup : (n : ℝ) ≤ (AhlbergHoffman.Shape.supNorm (v n - x) : ℝ) := by
      nlinarith [hnorm n, hnorm2]
    have hsupLength : (AhlbergHoffman.Shape.supNorm (v n - x) : ℝ) ≤ ((p n).length : ℝ) := by
      have hdist := AhlbergHoffman.A2.PartC.supDist_le_walkLength (p n)
      have hcast : (AhlbergHoffman.Shape.supNorm (v n - x) : ℝ) =
          (max |(v n - x).1| |(v n - x).2| : ℝ) := by
        simp [AhlbergHoffman.Shape.supNorm]
      rw [hcast]
      exact_mod_cast hdist
    have hlengthReal : (n : ℝ) ≤ ((p n).length : ℝ) := hsup.trans hsupLength
    exact_mod_cast hlengthReal
  have hlen (k : ℕ) : ∀ᶠ n in atTop, k ≤ (p n).length := by
    filter_upwards [eventually_ge_atTop k] with n hn
    exact hn.trans (hlength n)
  obtain ⟨g, hg, φ, hφ, hprefix⟩ :=
    exists_ray_limit_of_long_geodesics v p hp hlen
  have hgW : ∀ k, g k ∈ wedge Rm Rp E hω hRm hRp hE (Or.inr hext) := by
    intro k
    obtain ⟨n, hn⟩ := (hprefix k).exists
    have hgeoSet : (p (φ n)).getVert k ∈ AhlbergHoffman.A2.geoSet ω x (v (φ n)) := by
      rw [AhlbergHoffman.A2.mem_geoSet]
      exact ⟨p (φ n), hp (φ n), (p (φ n)).getVert_mem_support k⟩
    have hw := (geoSet_subset_wedge hω hRm hRp hE (Or.inr hext) (hv (φ n))) hgeoSet
    rw [hn.1 k le_rfl] at hw
    exact hw
  have hRmRp : Rm ≠ Rp := hext.left_ne_right.symm
  by_cases hgRm : g = Rm
  · obtain ⟨k, hk⟩ := hpos g hg (Or.inl hgRm)
    exact False.elim (by
      obtain ⟨n, hn⟩ := (hprefix k).exists
      have hsplit := hpassageTime_split (hp (φ n)) (hn.1 k le_rfl)
      have htri := AhlbergHoffman.R418.passageTime_tri ω z (g k) (v (φ n))
      have hbadTime := htime (φ n)
      rw [hsplit] at hbadTime
      linarith)
  · by_cases hgRp : g = Rp
    · obtain ⟨k, hk⟩ := hpos g hg (Or.inr (Or.inl hgRp))
      exact False.elim (by
        obtain ⟨n, hn⟩ := (hprefix k).exists
        have hsplit := hpassageTime_split (hp (φ n)) (hn.1 k le_rfl)
        have htri := AhlbergHoffman.R418.passageTime_tri ω z (g k) (v (φ n))
        have hbadTime := htime (φ n)
        rw [hsplit] at hbadTime
        linarith)
    · have hRmG : Rm ≠ g := fun h => hgRm h.symm
      have hgRpNe : g ≠ Rp := hgRp
      have hTreeRmG : TreeLike Rm g :=
        AhlbergHoffman.Glue.treeLike_of_mem_rays hω.2.2 hRm hg
      have hTreeGRp : TreeLike g Rp :=
        AhlbergHoffman.Glue.treeLike_of_mem_rays hω.2.2 hg hRp
      have h0RmG : Rm 0 = g 0 := hRm.1.trans hg.1.symm
      have h0GRp : g 0 = Rp 0 := hg.1.trans hRp.1.symm
      let k : ℕ := max (splitIndex Rm g) (splitIndex g Rp) + 1
      have hkRm : splitIndex Rm g < k := by dsimp [k]; omega
      have hkRp : splitIndex g Rp < k := by dsimp [k]; omega
      have hnotRm : g k ∉ Set.range Rm := by
        rintro ⟨j, hj⟩
        exact (hTreeRmG.ne_of_lt_right h0RmG hRmG hkRm) hj
      have hnotRp : g k ∉ Set.range Rp := by
        rintro ⟨j, hj⟩
        exact (hTreeGRp.ne_of_lt_left h0GRp hgRpNe hkRp) hj.symm
      have hnot : g k ∉ Set.range Rm ∪ Set.range Rp := by
        simpa only [Set.mem_union, not_or] using And.intro hnotRm hnotRp
      have hright : IsRightOf (lineOfRays Rm Rp) (g k) := by
        rcases (mem_wedge_iff_of_endsCCW hω hRm hRp hE hext (g k)).mp (hgW k) with h | h | h
        · exact (hnotRm h).elim
        · exact (hnotRp h).elim
        · exact h
      have htree : TreeSBtw Rm g Rp :=
        (treeSBtw_iff_isRightOf_lineOfRays hω hRm hRp hg hRmRp hnot).2 hright
      have hsector : EndsCCW Rm g Rp :=
        (endsCCW_iff_treeSBtw hω hRm hg hRp hRmG hgRpNe hRmRp).2 htree
      obtain ⟨j, hj⟩ := hpos g hg (Or.inr (Or.inr hsector))
      exact False.elim (by
        obtain ⟨n, hn⟩ := (hprefix j).exists
        have hsplit := hpassageTime_split (hp (φ n)) (hn.1 j le_rfl)
        have htri := AhlbergHoffman.R418.passageTime_tri ω z (g j) (v (φ n))
        have hbadTime := htime (φ n)
        rw [hsplit] at hbadTime
        linarith)

where
  hpassageTime_split {u y v : ℤ × ℤ} {q : grid.Walk u v} (hq : IsGeodesic ω q)
      {k : ℕ} (hyk : q.getVert k = y) :
      (passageTime ω u v : ℝ) = (passageTime ω u y : ℝ) + passageTime ω y v := by
    have hleft : (passageTime ω u y : ℝ) ≤ (walkCost ω (q.take k) : ℝ) := by
      have hh := Glue.passageTime_le ω (q.take k)
      have hh' : passageTime ω u y ≤ walkCost ω (q.take k) := by
        simpa only [hyk] using hh
      exact_mod_cast hh'
    have hright : (passageTime ω y v : ℝ) ≤ (walkCost ω (q.drop k) : ℝ) := by
      have hh := Glue.passageTime_le ω (q.drop k)
      have hh' : passageTime ω y v ≤ walkCost ω (q.drop k) := by
        simpa only [hyk] using hh
      exact_mod_cast hh'
    have hcost : (walkCost ω (q.take k) : ℝ) + (walkCost ω (q.drop k) : ℝ) =
        (passageTime ω u v : ℝ) := by
      have hh := AhlbergHoffman.R418.Trap.walkCost_take_add_drop ω q k
      rw [hq] at hh
      exact_mod_cast hh
    have hupper : (passageTime ω u y : ℝ) + passageTime ω y v ≤ (passageTime ω u v : ℝ) := by
      calc
        _ ≤ (walkCost ω (q.take k) : ℝ) + (walkCost ω (q.drop k) : ℝ) := add_le_add hleft hright
        _ = (passageTime ω u v : ℝ) := hcost
    exact le_antisymm (AhlbergHoffman.R418.passageTime_tri ω u y v) hupper

end AhlbergHoffman.A2.PartC
