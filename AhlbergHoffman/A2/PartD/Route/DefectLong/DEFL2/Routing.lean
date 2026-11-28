/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.Infra.RayGlue
public import AhlbergHoffman.Infra.Shape.Bypass

/-!
# Routing a geodesic along the boundary of a half-plane

Pathwise: a geodesic from a boundary site `p_j` to a vertex `y` strictly inside the half-plane reaches a site
`p_i` after its last vertex outside `H` and stays in `H` afterwards, so `T_H(p_j, y)` exceeds `T(p_j, y)` by at
most the boundary sum between `p_j` and `p_i`.
-/

@[expose] public section

open Filter
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.A2.PartD

theorem defl2_walkCost_reverse (ω : Config) {u v : ℤ × ℤ} (p : grid.Walk u v) :
    walkCost ω p.reverse = walkCost ω p := by
  simp only [walkCost, SimpleGraph.Walk.darts_reverse, List.map_reverse, List.sum_reverse, List.map_map]
  congr 1
  refine List.map_congr_left fun d _ => ?_
  simp only [Function.comp_apply]
  congr 1
  exact Subtype.ext (SimpleGraph.Dart.edge_symm d)

theorem defl2_pTI_trans (ω : Config) (H : Set (ℤ × ℤ)) (x y z : ℤ × ℤ) :
    passageTimeIn ω H x z ≤ passageTimeIn ω H x y + passageTimeIn ω H y z := by
  unfold passageTimeIn
  simp only [ENNReal.iInf_add, ENNReal.add_iInf]
  refine le_iInf₂ fun q hq => le_iInf₂ fun p hp => ?_
  refine (iInf₂_le (p.append q) ?_).trans ?_
  · intro v hv
    rw [SimpleGraph.Walk.mem_support_append_iff] at hv
    exact hv.elim (hp v) (hq v)
  · rw [Glue.walkCost_append]; push_cast; exact le_rfl

theorem defl2_pTI_symm_le (ω : Config) (H : Set (ℤ × ℤ)) (x y : ℤ × ℤ) :
    passageTimeIn ω H y x ≤ passageTimeIn ω H x y := by
  unfold passageTimeIn
  refine le_iInf₂ fun p hp => ?_
  refine (iInf₂_le p.reverse ?_).trans ?_
  · intro v hv
    rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hv
    exact hp v hv
  · rw [defl2_walkCost_reverse]

theorem defl2_pTI_symm (ω : Config) (H : Set (ℤ × ℤ)) (x y : ℤ × ℤ) :
    passageTimeIn ω H x y = passageTimeIn ω H y x :=
  le_antisymm (defl2_pTI_symm_le ω H y x) (defl2_pTI_symm_le ω H x y)

theorem defl2_bdrySite_mem (n t : ℤ × ℤ) (j : ℤ) : bdrySite n t j ∈ fwdHalfPlane n t := by
  simp only [fwdHalfPlane, mem_halfPlane, bdrySite, tangent]
  split_ifs <;> simp <;> nlinarith [mul_self_nonneg n.1]

theorem defl2_pTI_self_site (ω : Config) (n t : ℤ × ℤ) (a : ℤ) :
    passageTimeIn ω (fwdHalfPlane n t) (bdrySite n t a) (bdrySite n t a) = 0 := by
  refine le_antisymm ?_ zero_le
  refine (passageTimeIn_le_walkCost (SimpleGraph.Walk.nil : grid.Walk (bdrySite n t a) _) ?_).trans ?_
  · intro z hz
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
    subst hz; exact defl2_bdrySite_mem n t a
  · simp [walkCost]

theorem defl2_pTI_site_forward (ω : Config) (n t : ℤ × ℤ) (a : ℤ) (d : ℕ) :
    passageTimeIn ω (fwdHalfPlane n t) (bdrySite n t a) (bdrySite n t (a + d)) ≤
      ∑ l ∈ Finset.Ico a (a + d), siteTime ω n t l := by
  induction d with
  | zero => simp [defl2_pTI_self_site]
  | succ d ih =>
    have h1 : Finset.Ico a (a + ((d + 1 : ℕ) : ℤ)) =
        insert (a + d) (Finset.Ico a (a + d)) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; push_cast; omega
    rw [h1, Finset.sum_insert (by simp)]
    refine (defl2_pTI_trans ω _ _ (bdrySite n t (a + d)) _).trans ?_
    rw [add_comm]
    refine add_le_add ?_ ih
    have : a + ((d + 1 : ℕ) : ℤ) = a + d + 1 := by push_cast; ring
    rw [this]; exact le_rfl

theorem defl2_pTI_site_le_sum (ω : Config) (n t : ℤ × ℤ) (j i : ℤ) :
    passageTimeIn ω (fwdHalfPlane n t) (bdrySite n t j) (bdrySite n t i) ≤
      ∑ l ∈ Finset.Ico (min j i) (max j i), siteTime ω n t l := by
  rcases le_total j i with h | h
  · have := defl2_pTI_site_forward ω n t j (i - j).toNat
    have e : j + ((i - j).toNat : ℤ) = i := by omega
    rw [e] at this
    simpa [min_eq_left h, max_eq_right h] using this
  · have := defl2_pTI_site_forward ω n t i (j - i).toNat
    have e : i + ((j - i).toNat : ℤ) = j := by omega
    rw [e] at this
    rw [defl2_pTI_symm]
    simpa [min_eq_right h, max_eq_left h] using this

theorem defl2_step_nx {n : ℤ × ℤ} (hn : IsAxialOrDiagonal n) {u v : ℤ × ℤ} (h : grid.Adj u v) :
    |(n.1 * v.1 + n.2 * v.2) - (n.1 * u.1 + n.2 * u.2)| ≤ 1 ∧
      ((n.1 ≠ 0 ∧ n.2 ≠ 0) → (n.1 * v.1 + n.2 * v.2) ≠ (n.1 * u.1 + n.2 * u.2)) := by
  obtain ⟨-, ha, hb⟩ := hn
  have hs := Shape.grid_adj_iff.1 h
  unfold Shape.IsStep at hs
  have ha' : n.1 = -1 ∨ n.1 = 0 ∨ n.1 = 1 := by rw [abs_le] at ha; omega
  have hb' : n.2 = -1 ∨ n.2 = 0 ∨ n.2 = 1 := by rw [abs_le] at hb; omega
  rcases ha' with ha' | ha' | ha' <;> rcases hb' with hb' | hb' | hb' <;> rw [ha', hb'] <;>
    simp only [abs_le] <;> rcases hs with hs | hs | hs | hs <;> constructor <;> (try intro hh) <;>
    (try simp at hh) <;> omega

theorem defl2_exists_site {n : ℤ × ℤ} (hn : IsAxialOrDiagonal n) (t : ℤ × ℤ) {x : ℤ × ℤ}
    (h1 : (n.1 ≠ 0 ∧ n.2 ≠ 0) → n.1 * x.1 + n.2 * x.2 = n.1 * t.1 + n.2 * t.2 + 1)
    (h0 : ¬ (n.1 ≠ 0 ∧ n.2 ≠ 0) → n.1 * x.1 + n.2 * x.2 = n.1 * t.1 + n.2 * t.2) :
    ∃ i, x = bdrySite n t i := by
  obtain ⟨hne, ha, hb⟩ := hn
  obtain ⟨a, b⟩ := n
  have ha' : a = -1 ∨ a = 0 ∨ a = 1 := by simp only [abs_le] at ha; omega
  have hb' : b = -1 ∨ b = 0 ∨ b = 1 := by simp only [abs_le] at hb; omega
  simp only at h1 h0
  rcases ha' with rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl <;> simp at h1 h0 hne <;>
  first
  | (refine ⟨x.2 - t.2, ?_⟩; ext <;> simp [bdrySite, tangent] <;> omega)
  | (refine ⟨t.2 - x.2, ?_⟩; ext <;> simp [bdrySite, tangent] <;> omega)
  | (refine ⟨t.1 - x.1, ?_⟩; ext <;> simp [bdrySite, tangent] <;> omega)
  | (refine ⟨x.1 - t.1, ?_⟩; ext <;> simp [bdrySite, tangent]; omega)

theorem defl2_suffix_in_halfPlane (ω : Config) {n : ℤ × ℤ} (hn : IsAxialOrDiagonal n) (t : ℤ × ℤ) :
    ∀ {a y : ℤ × ℤ} (w : grid.Walk a y), n.1 * t.1 + n.2 * t.2 + 1 ≤ n.1 * y.1 + n.2 * y.2 →
      (∀ z ∈ w.support, z ∈ fwdHalfPlane n t) ∨
        ∃ i, ∃ w' : grid.Walk (bdrySite n t i) y, (∀ z ∈ w'.support, z ∈ fwdHalfPlane n t) ∧
          (∀ z ∈ w'.support, z ∈ w.support) ∧ walkCost ω w' ≤ walkCost ω w := by
  intro a y w
  induction w with
  | nil =>
    intro hy
    left
    intro z hz
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
    subst hz
    simp only [fwdHalfPlane, mem_halfPlane]; omega
  | @cons a b y h w ih =>
    intro hy
    obtain ⟨hstep, hstepd⟩ := defl2_step_nx hn h
    rw [abs_le] at hstep
    rcases ih hy with hall | ⟨i, w', hw'H, hsub, hcost⟩
    · by_cases ha : a ∈ fwdHalfPlane n t
      · left
        intro z hz
        rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
        exact hz.elim (fun e => e ▸ ha) (hall z)
      · right
        have hb := hall b (SimpleGraph.Walk.start_mem_support w)
        simp only [fwdHalfPlane, mem_halfPlane] at ha hb
        have hcons : walkCost ω w ≤ walkCost ω (SimpleGraph.Walk.cons h w) := by
          rw [Glue.walkCost_cons]; exact le_add_self
        by_cases hd : n.1 ≠ 0 ∧ n.2 ≠ 0
        · have hne := hstepd hd
          cases w with
          | nil => omega
          | @cons _ b2 _ h2 w2 =>
            have hb2 := hall b2 (by simp)
            simp only [fwdHalfPlane, mem_halfPlane] at hb2
            obtain ⟨hstep2, hstep2d⟩ := defl2_step_nx hn h2
            rw [abs_le] at hstep2
            have hne2 := hstep2d hd
            obtain ⟨i, hi⟩ := defl2_exists_site hn t (x := b2) (fun _ => by omega)
              (fun hh => absurd hd hh)
            refine ⟨i, hi ▸ w2, ?_, ?_, ?_⟩
            · intro z hz
              exact hall z (by subst hi; simp [hz])
            · intro z hz
              subst hi
              simp [hz]
            · subst hi
              refine le_trans ?_ hcons
              rw [Glue.walkCost_cons]; exact le_add_self
        · obtain ⟨i, hi⟩ := defl2_exists_site hn t (x := b) (fun hh => absurd hh hd)
            (fun _ => by omega)
          subst hi
          refine ⟨i, w, hall, fun z hz => by simp [hz], hcons⟩
    · right
      refine ⟨i, w', hw'H, fun z hz => ?_, ?_⟩
      · rw [SimpleGraph.Walk.support_cons, List.mem_cons]; exact Or.inr (hsub z hz)
      · rw [Glue.walkCost_cons]; exact hcost.trans le_add_self

/-- **Routing along `∂H`.** -/
theorem restricted_routing_via_last_site_proof (ω : Config) {n : ℤ × ℤ} (hn : IsAxialOrDiagonal n)
    (t : ℤ × ℤ) (j : ℤ) {y : ℤ × ℤ}
    (hy : n.1 * t.1 + n.2 * t.2 + 1 ≤ n.1 * y.1 + n.2 * y.2)
    (w : grid.Walk (bdrySite n t j) y) (hw : IsGeodesic ω w) :
    ∃ i : ℤ, bdrySite n t i ∈ w.support ∧
      passageTimeIn ω (fwdHalfPlane n t) (bdrySite n t j) y ≤
        (passageTime ω (bdrySite n t j) y : ℝ≥0∞) +
          ∑ l ∈ Finset.Ico (min j i) (max j i), siteTime ω n t l := by
  have hwc : (walkCost ω w : ℝ≥0∞) = (passageTime ω (bdrySite n t j) y : ℝ≥0∞) := by
    rw [show walkCost ω w = passageTime ω (bdrySite n t j) y from hw]
  rcases defl2_suffix_in_halfPlane ω hn t w hy with hall | ⟨i, w', hw'H, hsub, hcost⟩
  · refine ⟨j, SimpleGraph.Walk.start_mem_support w, ?_⟩
    have : (Finset.Ico (min j j) (max j j)) = ∅ := by simp
    rw [this, Finset.sum_empty, add_zero, ← hwc]
    exact passageTimeIn_le_walkCost w hall
  · refine ⟨i, hsub _ (SimpleGraph.Walk.start_mem_support w'), ?_⟩
    calc _ ≤ _ := defl2_pTI_trans ω _ (bdrySite n t j) (bdrySite n t i) y
      _ ≤ (∑ l ∈ Finset.Ico (min j i) (max j i), siteTime ω n t l) +
          (passageTime ω (bdrySite n t j) y : ℝ≥0∞) :=
        add_le_add (defl2_pTI_site_le_sum ω n t j i)
          ((passageTimeIn_le_walkCost w' hw'H).trans (hwc ▸ by exact_mod_cast hcost))
      _ = _ := add_comm _ _

end AhlbergHoffman.A2.PartD
