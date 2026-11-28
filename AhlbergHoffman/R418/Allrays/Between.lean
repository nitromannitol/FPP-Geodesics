/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R418.Allrays.Setup

/-!
# Theorem `allrays`: planar facts about trapped rays

Pathwise lemmas for one configuration with positive weights and unique finite geodesics, in a
frame `F`:

* `Allrays.inSector_of_mem_dir`: a ray from the origin with an accumulation direction `u` in the
  contact arc of `ρ` ends inside the sector of two rays directed in the arcs of supports strictly
  below and strictly above `ρ`. The side of the ray is read off from its accumulation direction
  and the barrier lines of the `trap` lemma, so no order cut is needed to compare an arbitrary ray
  with the reference rays.
* `Allrays.weak_between`: the closed sector is closed in the prefix topology: a
  ray from the origin approximated by rays ending inside the sector of `a, b` is `a`, `b`, or ends
  inside it.
* `Allrays.false_of_sides`: the prefix sandwich. If a ray `d` agrees with `c` on a
  long prefix, every ray from the origin that splits from `c` earlier lies on the same side of
  any line built from the tails of `c` and `d`; so a ray ending inside and a reference ray ending
  outside cannot both split early from `c`.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace AhlbergHoffman.R418.Allrays

open Trap Crossing Sector

variable {μ : PlaneNorm} {ω : Config}

/-- **Rays with an accumulation direction in `S_ρ` end between barriers on both sides.** -/
theorem inSector_of_mem_dir (hsmooth : ∀ x ≠ 0, DifferentiableAt ℝ μ.1 x)
    (hpos : ∀ e : Edge, 0 < ω e) (hu : ∀ u v : ℤ × ℤ, ∃! p : grid.Walk u v, IsGeodesic ω p)
    {F : Frame} {qm ρ qp : Plane →L[ℝ] ℝ} (hqm : IsSupporting μ qm) (hρ : IsSupporting μ ρ)
    (hqp : IsSupporting μ qp) (hHm : ∀ u ∈ contactArc μ qm, 0 < inner ℝ F.e₁ u)
    (hHρ : ∀ u ∈ contactArc μ ρ, 0 < inner ℝ F.e₁ u)
    (hHp : ∀ u ∈ contactArc μ qp, 0 < inner ℝ F.e₁ u) (hlo : qm F.e₂ < ρ F.e₂)
    (hhi : ρ F.e₂ < qp F.e₂) {a b g : ℕ → ℤ × ℤ} (ha : a ∈ rays ω 0) (hb : b ∈ rays ω 0)
    (had : IsDirectedIn (contactArc μ qm) a) (hbd : IsDirectedIn (contactArc μ qp) b)
    (hg : g ∈ rays ω 0) {u : Plane} (hug : u ∈ dir g) (huρ : u ∈ contactArc μ ρ) :
    ∀ᶠ k in atTop, InSector F a b (g k) := by
  obtain ⟨θa, θb, hab, h1, h2⟩ := Continuity.exists_slope_sep hsmooth F hqm hρ hHm hHρ hlo
  obtain ⟨θc, θd, hcd, h3, h4⟩ := Continuity.exists_slope_sep hsmooth F hρ hqp hHρ hHp hhi
  obtain ⟨lo, _, hlo'⟩ := Continuity.exists_slope_bounds F
    (Convex.isCompact_contactArc (μ := μ.1) qm) hHm
  obtain ⟨_, hi, hhi'⟩ := Continuity.exists_slope_bounds F
    (Convex.isCompact_contactArc (μ := μ.1) qp) hHp
  have hac := F.eventually_mem_slopeCone (α := lo) (β := θa)
    (fun w hw => ⟨hHm w hw, (hlo' w hw).1, h1 w hw⟩) had
  have hbc := F.eventually_mem_slopeCone (α := θd) (β := hi)
    (fun w hw => ⟨hHp w hw, h4 w hw, (hhi' w hw).2⟩) hbd
  have hbu := h2 u huρ
  have hcu := h3 u huρ
  have had' : θa < θd := by linarith
  obtain ⟨⟨R₀, hR₀⟩, -, hJ⟩ := barrier_sides hpos hu ha hb had' hac hbc
  have hL := (isLine_columnFinite_line hpos hu ha hb had' hac hbc).1
  -- frequently inside
  set V : Set Plane := {w | 0 < inner ℝ F.e₁ w} ∩ F.slope ⁻¹' Ioo θb θc
  have hVo : IsOpen V := F.continuousOn_slope.isOpen_inter_preimage F.isOpen_halfPlane isOpen_Ioo
  have huV : u ∈ V := ⟨hHρ u huρ, hbu, hcu⟩
  have hfreqV := (mapClusterPt_iff_frequently.1 hug.2) V (hVo.mem_nhds huV)
  have hesc := tendsto_cofinite_of_mem_rays hpos hg
  have hfin := Planar.finite_slopeCone_inter θb θc R₀
  have hev : ∀ᶠ k in atTop, g k ≠ 0 ∧ F.R (g k) ∉ {z | z ∈ Planar.slopeCone θb θc ∧ z.1 ≤ R₀} :=
    (hesc.eventually (eventually_cofinite_ne 0)).and
      ((tendsto_R_cofinite (F := F) hesc).eventually hfin.eventually_cofinite_notMem)
  have hfreqR : ∃ᶠ k in atTop, InSector F a b (g k) := by
    refine (hfreqV.and_eventually hev).mono fun k ⟨hk, hk0, hkf⟩ => ?_
    have hk1 : 0 < inner ℝ F.e₁ (unitDir (g k)) := hk.1
    have hk2 : θb < F.slope (unitDir (g k)) := hk.2.1
    have hk3 : F.slope (unitDir (g k)) < θc := hk.2.2
    rw [F.inner_e₁_unitDir_pos_iff hk0] at hk1
    rw [F.slope_unitDir hk0] at hk2 hk3
    rw [F.inner_e₁_toPlane] at hk1
    rw [F.slope_toPlane] at hk2 hk3
    rw [lt_div_iff₀ hk1] at hk2
    rw [div_lt_iff₀ hk1] at hk3
    have hcone : F.R (g k) ∈ Planar.slopeCone θb θc :=
      ⟨by exact_mod_cast hk1, by linarith, by linarith⟩
    have hR : R₀ < (F.R (g k)).1 := by
      by_contra h
      exact hkf ⟨hcone, by omega⟩
    exact hR₀ _ hR.le (by nlinarith) (by nlinarith)
  -- `g` is neither barrier ray
  have hga : g ≠ a := by
    rintro rfl
    have := mem_of_mem_dir (Convex.isCompact_contactArc (μ := μ.1) qm).isClosed had hug
    linarith [h1 u this]
  have hgb : g ≠ b := by
    rintro rfl
    have := mem_of_mem_dir (Convex.isCompact_contactArc (μ := μ.1) qp).isClosed hbd hug
    linarith [h4 u this]
  rcases eventually_side hu ha hb hg hL hga hgb with h | h
  · exact h
  · obtain ⟨k, hk1, hk2⟩ := (hfreqR.and_eventually h).exists
    exact (hJ _ ⟨hk2, hk1⟩).elim

/-- **The closed sector is closed in the prefix topology.** -/
theorem weak_between (hu : ∀ u v : ℤ × ℤ, ∃! p : grid.Walk u v, IsGeodesic ω p) {F : Frame}
    {a b h : ℕ → ℤ × ℤ} (ha : a ∈ rays ω 0) (hb : b ∈ rays ω 0) (hh : h ∈ rays ω 0)
    (hL : Planar.IsLine Planar.squareLattice (line F a b))
    (hJ : ∀ z, ¬ (Planar.IsLeftOf (line F a b) z ∧ Planar.IsRightOf (line F a b) z))
    {d : ℕ → ℕ → ℤ × ℤ} (hd : ∀ n, d n ∈ rays ω 0)
    (hclose : ∀ K, ∃ᶠ n in atTop, Agree K (d n) h)
    (hdin : ∀ᶠ n in atTop, ∀ᶠ k in atTop, InSector F a b (d n k)) :
    h = a ∨ h = b ∨ ∀ᶠ k in atTop, InSector F a b (h k) := by
  by_contra hcon
  simp only [not_or] at hcon
  obtain ⟨hha, hhb, hnot⟩ := hcon
  have hleft : ∀ᶠ k in atTop, Planar.IsLeftOf (line F a b) (F.R (h k)) :=
    (eventually_side hu ha hb hh hL hha hhb).resolve_left hnot
  set K := max (Planar.splitIndex h a) (Planar.splitIndex h b) + 1
  have hK : h K ∉ range a ∪ range b :=
    eventually_notMem_range hu ha hb hh hha hhb ⟨by omega, by omega⟩
  have hKR : ¬ Planar.IsRightOf (line F a b) (F.R (h K)) := by
    intro hR
    obtain ⟨j, hjL, hj⟩ := (hleft.and (eventually_ge_atTop K)).exists
    exact hJ _ ⟨hjL, (ray_side_const hu ha hb hh hK hj).1 hR⟩
  obtain ⟨n, hn1, hn2⟩ := ((hclose K).and_eventually hdin).exists
  have hdK : d n K = h K := hn1 K le_rfl
  obtain ⟨j, hj1, hj2⟩ := (hn2.and (eventually_ge_atTop K)).exists
  have hdK' : d n K ∉ range a ∪ range b := by rw [hdK]; exact hK
  have := (ray_side_const hu ha hb (hd n) hdK' hj2).2 hj1
  rw [hdK] at this
  exact hKR this

/-- **The prefix sandwich.** -/
theorem false_of_sides (hpos : ∀ e : Edge, 0 < ω e)
    (hu : ∀ u v : ℤ × ℤ, ∃! p : grid.Walk u v, IsGeodesic ω p) {F : Frame}
    {c d g r : ℕ → ℤ × ℤ} (hc : c ∈ rays ω 0) (hd : d ∈ rays ω 0) (hg : g ∈ rays ω 0)
    (hr : r ∈ rays ω 0) (hgc : g ≠ c) (hrc : r ≠ c) {K : ℕ}
    (hKg : Planar.splitIndex g c + 2 ≤ K) (hKr : Planar.splitIndex r c + 2 ≤ K)
    (hdc : Agree K d c) {ℓ : ℤ → ℤ × ℤ}
    (hℓ : ∀ z ∈ range ℓ, ∃ i, K ≤ i ∧ (z = F.R (d i) ∨ z = F.R (c i)))
    (hJ : ∀ z, ¬ (Planar.IsLeftOf ℓ z ∧ Planar.IsRightOf ℓ z))
    (hgR : ∀ᶠ k in atTop, Planar.IsRightOf ℓ (F.R (g k)))
    (hrL : ∀ᶠ k in atTop, Planar.IsLeftOf ℓ (F.R (r k))) : False := by
  have h0 : ∀ {e : ℕ → ℤ × ℤ}, e ∈ rays ω 0 → e 0 = c 0 := fun he => he.1.trans hc.1.symm
  -- vertices of a ray after its split from `c` are off the line
  have hoff : ∀ {e : ℕ → ℤ × ℤ}, e ∈ rays ω 0 → e ≠ c → Planar.splitIndex e c + 2 ≤ K →
      ∀ j, Planar.splitIndex e c ≤ j → F.R (e j) ∉ range ℓ := by
    intro e he hec hKe j hj hmem
    obtain ⟨hagree, hne⟩ := Planar.splitIndex_spec (h0 he) hec
    obtain ⟨i, hi, hzi⟩ := hℓ _ hmem
    rcases hzi with hz | hz
    · have hz' := F.injective hz
      obtain ⟨hji, hagr⟩ := Glue.treeLike_of_mem_rays hu he hd j i hz'
      exact hne ((hagr _ (by omega)).trans (hdc _ (by omega)))
    · have hz' := F.injective hz
      obtain ⟨hji, hagr⟩ := Glue.treeLike_of_mem_rays hu he hc j i hz'
      exact hne (hagr _ (by omega))
  -- vertices of `c` before `K` are off the line
  have hcoff : ∀ i, i < K → F.R (c i) ∉ range ℓ := by
    intro i hi hmem
    obtain ⟨i', hi', hz⟩ := hℓ _ hmem
    rcases hz with hz | hz
    · obtain ⟨hii, -⟩ := Glue.treeLike_of_mem_rays hu hc hd i i' (F.injective hz)
      omega
    · have := isRay_injective_of_pos hpos hc.2 (F.injective hz)
      omega
  -- sides along the three paths
  set kg := Planar.splitIndex g c
  set kr := Planar.splitIndex r c
  have hgk : g kg = c kg := (Planar.splitIndex_spec (h0 hg) hgc).1 kg le_rfl
  have hrk : r kr = c kr := (Planar.splitIndex_spec (h0 hr) hrc).1 kr le_rfl
  obtain ⟨j, hj1, hj2⟩ := (hgR.and (eventually_ge_atTop kg)).exists
  obtain ⟨j', hj1', hj2'⟩ := (hrL.and (eventually_ge_atTop kr)).exists
  have sg := isRightOf_iff_of_steps (ℓ := ℓ) (f := F.R ∘ g) hj2
    (fun i _ _ => F.adj_grid (hg.2.1 i)) fun i hi _ => hoff hg hgc hKg i hi
  have sr := isRightOf_iff_of_steps (ℓ := ℓ) (f := F.R ∘ r) hj2'
    (fun i _ _ => F.adj_grid (hr.2.1 i)) fun i hi _ => hoff hr hrc hKr i hi
  have sc := isRightOf_iff_of_steps (ℓ := ℓ) (f := F.R ∘ c) (min_le_max (a := kg) (b := kr))
    (fun i _ _ => F.adj_grid (hc.2.1 i)) fun i _ hi => hcoff i (by omega)
  simp only [Function.comp_apply] at sg sr sc
  rw [hgk] at sg
  rw [hrk] at sr
  have hcg : Planar.IsRightOf ℓ (F.R (c kg)) := sg.2 hj1
  have hcr : Planar.IsRightOf ℓ (F.R (c kr)) := by
    rcases le_total kg kr with hle | hle
    · rw [min_eq_left hle, max_eq_right hle] at sc; exact sc.1 hcg
    · rw [min_eq_right hle, max_eq_left hle] at sc; exact sc.2 hcg
  exact hJ _ ⟨hj1', sr.1 hcr⟩

end AhlbergHoffman.R418.Allrays
