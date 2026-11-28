/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.FixedSlope.BasicAux
public import AhlbergHoffman.A2.PartA.FixedSlope.OrderAuxMetric
public import AhlbergHoffman.A2.PartA.FixedSlope.OrderAuxTails

/-!
# Order of restricted rays and their boundary Busemann limits

The order comparison is pathwise. Strict level sets of the difference of distances to two
boundary roots contain the respective minimizing paths. The assumed limits put the remote tails
in the same strict level sets. Reversed boundary and end orders would force these disjoint walks
to meet. Unique restricted minimizers supply totality of the end order.
-/

@[expose] public section

open Filter Set
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.A2.PartA

local notation "Z2" => (ℤ × ℤ)

theorem fixed_restrictedLimits_le_of_below
    {ω : Config} (hω : IsMetricConfig ω) (hties : fixedNoTies ω)
    (n : Z2) (hn : n ∈ eightNormals) (a : Z2)
    (p : ℤ → fixedHalfPlane n a) (hp : fixedBoundaryParam n a p)
    (g h : ℕ → fixedHalfPlane n a)
    (hg : ∀ k, grid.Adj (g k : Z2) (g (k + 1) : Z2))
    (hh : ∀ k, grid.Adj (h k : Z2) (h (k + 1) : Z2))
    (hgf : Tendsto (fun k => normalCoord n (g k : Z2)) atTop atTop)
    (hhf : Tendsto (fun k => normalCoord n (h k : Z2)) atTop atTop)
    (Bg Bh : fixedHalfPlane n a → fixedHalfPlane n a → ℝ)
    (hBg : fixedRestrictedLimits ω (fixedHalfPlane n a) g Bg)
    (hBh : fixedRestrictedLimits ω (fixedHalfPlane n a) h Bh)
    (hbelow : Planar.EventuallyBelow (fixedCoords n (fixedUnderlying g))
      (fixedCoords n (fixedUnderlying h))) :
    ∀ i j : ℤ, i < j → Bg (p i) (p j) ≤ Bh (p i) (p j) := by
  classical
  intro i j hij
  by_contra hle
  obtain ⟨c, hHc, hcG⟩ := exists_between (lt_of_not_ge hle)
  let d := fun x y : fixedHalfPlane n a =>
    (fixedRestrictedTime ω (fixedHalfPlane n a) x y).toReal
  let F := fun z : fixedHalfPlane n a => d (p i) z - d (p j) z
  obtain ⟨K, hK⟩ : ∃ K, ∀ k ≥ K, c < F (g k) :=
    eventually_atTop.mp ((hBg (p i) (p j)).eventually (Ioi_mem_nhds hcG))
  obtain ⟨L, hL⟩ : ∃ L, ∀ k ≥ L, F (h k) < c :=
    eventually_atTop.mp ((hBh (p i) (p j)).eventually (Iio_mem_nhds hHc))
  obtain ⟨q, hq, _⟩ := (fixed_restricted_metric hω hties n hn a).2.1 (p i) (h L)
  obtain ⟨r, hr, _⟩ := (fixed_restricted_metric hω hties n hn a).2.1 (p j) (g K)
  have hfin := (fixed_restricted_metric hω hties n hn a).1
  have hqF (z : fixedHalfPlane n a) (hz : (z : Z2) ∈ q.support) : F z < c :=
    (fixedMinimizes_sub_le_of_mem_support hfin hq hz).trans_lt (hL L le_rfl)
  have hrF (z : fixedHalfPlane n a) (hz : (z : Z2) ∈ r.support) : c < F z := by
    have he := fixedMinimizes_sub_le_of_mem_support hfin (y := p i) hr hz
    have he' := hK K le_rfl
    dsimp only [F, d] at he' ⊢
    linarith only [he, he']
  let f : grid →g Planar.squareLattice :=
    { toFun := id, map_rel' := fun hab => Glue.grid_eq_squareLattice ▸ hab }
  let q' := q.map f
  let r' := r.map f
  have hqs : q'.support = q.support := by simp [q', f]
  have hrs : r'.support = r.support := by simp [r', f]
  let U := prependRay q' (fun k => (h (L + k) : Z2))
  let V := prependRay r' (fun k => (g (K + k) : Z2))
  have hh' : ∀ k, Planar.squareLattice.Adj (h k : Z2) (h (k + 1) : Z2) :=
    fun k => Glue.grid_eq_squareLattice ▸ hh k
  have hg' : ∀ k, Planar.squareLattice.Adj (g k : Z2) (g (k + 1) : Z2) :=
    fun k => Glue.grid_eq_squareLattice ▸ hg k
  have hUa := fixed_prependRay_adj q'
    (fun k => by simpa only [Nat.add_assoc] using hh' (L + k)) (by simp only [Nat.add_zero]; rfl)
  have hVa := fixed_prependRay_adj r'
    (fun k => by simpa only [Nat.add_assoc] using hg' (K + k)) (by simp only [Nat.add_zero]; rfl)
  have hUc : Coalesce (fixedUnderlying h) U :=
    ⟨L, q'.length, fun k => (prependRay_tail q' (g := fun k => (h (L + k) : Z2))
      (by simp only [Nat.add_zero]; rfl) k).symm⟩
  have hVc : Coalesce (fixedUnderlying g) V :=
    ⟨K, r'.length, fun k => (prependRay_tail r' (g := fun k => (g (K + k) : Z2))
      (by simp only [Nat.add_zero]; rfl) k).symm⟩
  have hU (k : ℕ) : ∃ z : fixedHalfPlane n a, U k = (z : Z2) ∧ F z < c := by
    by_cases hk : k ≤ q'.length
    · have hz : q'.getVert k ∈ q.support := hqs ▸ q'.getVert_mem_support k
      exact ⟨⟨q'.getVert k, hq.1 _ hz⟩, prependRay_prefix _ _ hk, hqF _ hz⟩
    · exact ⟨h (L + (k - q'.length)), by simp only [U, prependRay, ite_eq_right hk],
        hL _ (by omega)⟩
  have hV (k : ℕ) : ∃ z : fixedHalfPlane n a, V k = (z : Z2) ∧ c < F z := by
    by_cases hk : k ≤ r'.length
    · have hz : r'.getVert k ∈ r.support := hrs ▸ r'.getVert_mem_support k
      exact ⟨⟨r'.getVert k, hr.1 _ hz⟩, prependRay_prefix _ _ hk, hrF _ hz⟩
    · exact ⟨g (K + (k - r'.length)), by simp only [V, prependRay, ite_eq_right hk],
        hK _ (by omega)⟩
  have hU0 : U 0 = (p i : Z2) := prependRay_zero _ _
  have hV0 : V 0 = (p j : Z2) := prependRay_zero _ _
  obtain ⟨s, t, hst⟩ := fixed_meet_boundary hn a (up := U) (lo := V) hUa hVa
    (fun k => by obtain ⟨z, hz, _⟩ := hU k; rw [hz]; exact z.property)
    (fun k => by obtain ⟨z, hz, _⟩ := hV k; rw [hz]; exact z.property)
    (by rw [hU0, hp i]; exact fixedBoundaryPoint_normal hn a i)
    (by rw [hV0, hp j]; exact fixedBoundaryPoint_normal hn a j)
    (by rw [hU0, hV0, hp i, hp j]; exact fixedBoundaryPoint_transverse_lt hn a hij)
    (fixed_normal_tendsto_of_coalesce n hhf hUc)
    (fixed_normal_tendsto_of_coalesce n hgf hVc)
    ((fixed_below_congr_coalesce hn hg' hh' hgf hhf hVc hUc).mp hbelow)
  obtain ⟨z, hz, hzc⟩ := hU s
  obtain ⟨w, hw, hcw⟩ := hV t
  have he : z = w := Subtype.ext (hz.symm.trans (hst.trans hw))
  rw [he] at hzc
  exact lt_asymm hzc hcw

/-- Restricted forward rays are ordered, and their boundary limits preserve that order. -/
theorem fixed_restricted_order
    {ω : Config} (hω : IsMetricConfig ω) (hties : fixedNoTies ω)
    (n : Z2) (hn : n ∈ eightNormals) (a : Z2)
    (p : ℤ → fixedHalfPlane n a) (hp : fixedBoundaryParam n a p)
    (g h : ℕ → fixedHalfPlane n a)
    (hg : fixedRestrictedRay ω (fixedHalfPlane n a) g)
    (hh : fixedRestrictedRay ω (fixedHalfPlane n a) h)
    (hgf : Tendsto (fun k => normalCoord n (g k : Z2)) atTop atTop)
    (hhf : Tendsto (fun k => normalCoord n (h k : Z2)) atTop atTop)
    (Bg Bh : fixedHalfPlane n a → fixedHalfPlane n a → ℝ)
    (hBg : fixedRestrictedLimits ω (fixedHalfPlane n a) g Bg)
    (hBh : fixedRestrictedLimits ω (fixedHalfPlane n a) h Bh) :
    (fixedEndLE n (fixedUnderlying g) (fixedUnderlying h) ∨
      fixedEndLE n (fixedUnderlying h) (fixedUnderlying g)) ∧
    (fixedEndLE n (fixedUnderlying g) (fixedUnderlying h) →
      ∀ i j : ℤ, i < j → Bg (p i) (p j) ≤ Bh (p i) (p j)) := by
  have hga := hg.1
  have hha := hh.1
  have hg' : ∀ k, Planar.squareLattice.Adj (g k : Z2) (g (k + 1) : Z2) :=
    fun k => Glue.grid_eq_squareLattice ▸ hga k
  have hh' : ∀ k, Planar.squareLattice.Adj (h k : Z2) (h (k + 1) : Z2) :=
    fun k => Glue.grid_eq_squareLattice ▸ hha k
  constructor
  · by_cases hc : Coalesce (fixedUnderlying g) (fixedUnderlying h)
    · exact Or.inl (Or.inl hc)
    · obtain hb | hb := fixed_below_total hn hg' hh' hgf hhf
        (fixed_restrictedRay_disjoint_tails hω hties n hn a hg hh hc)
      · exact Or.inl (Or.inr hb)
      · exact Or.inr (Or.inr hb)
  · intro hle
    rcases hle with hc | hb
    · rw [fixedRestrictedLimits_eq_of_coalesce hBg hBh hc]
      exact fun _ _ _ => le_rfl
    · exact fixed_restrictedLimits_le_of_below hω hties n hn a p hp g h hga hha
        hgf hhf Bg Bh hBg hBh hb

end AhlbergHoffman.A2.PartA
