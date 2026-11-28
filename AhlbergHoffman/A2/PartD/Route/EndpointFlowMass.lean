/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartA.Obligations.Variation
public import AhlbergHoffman.A2.PartB.TransferAux.Resample.Order

/-!
# Positive gap mass, brackets and squeeze for the endpoint flow

Positive mass of the rays strictly between `L` and `U` (`splitMeasure_gap_pos_of_convex`), the two-sided bracket
of the cut masses (`cutMass_bracket_proof`), the decrease of the cylinder masses `η_{s,k}` to `0`
(`tendsto_splitMeasure_cyl_diff_proof`) and the squeeze (`cutMass_squeeze_of_convex`). The order-convexity of
cut-avoiding cylinders is the hypothesis `hconv`.
-/

@[expose] public section

open Filter Set MeasureTheory Topology
open scoped ENNReal NNReal

namespace AhlbergHoffman.A2.PartD

section EndpointFlowMass

private theorem efm_ne23 {a b c : ℕ → ℤ × ℤ} (h : EndsCCW a b c) : b ≠ c := fun e => by
  subst e; exact h.not_swap h

private theorem efm_ne12 {a b c : ℕ → ℤ × ℤ} (h : EndsCCW a b c) : a ≠ b :=
  efm_ne23 h.rotate.rotate

private theorem efm_ne13 {a b c : ℕ → ℤ × ℤ} (h : EndsCCW a b c) : a ≠ c :=
  (efm_ne23 h.rotate).symm

private theorem efm_trans {E a b c : ℕ → ℤ × ℤ} (h1 : EndsCCW E a b) (h2 : EndsCCW E b c) :
    EndsCCW E a c :=
  (PartB.Transfer.endsCCW_trans_at_cut (E := b) h2.rotate h1.rotate.rotate).rotate

private theorem efm_cut_left {E L U g : ℕ → ℤ × ℤ} (h1 : EndsCCW E L U) (h2 : EndsCCW L g U) :
    EndsCCW E L g :=
  PartB.Transfer.endsCCW_trans_at_cut (E := U) h1.rotate.rotate h2.rotate.rotate

private theorem efm_cut_right {E L U g : ℕ → ℤ × ℤ} (h1 : EndsCCW E L U) (h2 : EndsCCW L g U) :
    EndsCCW E g U :=
  (PartB.Transfer.endsCCW_trans_at_cut (E := L) h2 h1.rotate).rotate.rotate

private theorem efm_inner {E L g U : ℕ → ℤ × ℤ} (h1 : EndsCCW E L g) (h2 : EndsCCW E g U) :
    EndsCCW L g U :=
  PartB.Transfer.endsCCW_trans_at_cut h1 h2

private theorem efm_rays_zero {ω : Config} {v : ℤ × ℤ} {g : ℕ → ℤ × ℤ} (h : g ∈ rays ω v) :
    g ∈ rays ω (g 0) := by
  have := h.1
  rw [this]
  exact h

private theorem efm_tri {ω : Config} (hω : IsMetricConfig ω) {v : ℤ × ℤ} {E a b : ℕ → ℤ × ℤ}
    (hE : E ∈ rays ω v) (ha : a ∈ rays ω v) (hb : b ∈ rays ω v) (haE : a ≠ E) (hbE : b ≠ E)
    (hab : a ≠ b) : EndsCCW E a b ∨ EndsCCW E b a :=
  PartA.endsCCW_or_endsCCW hω (efm_rays_zero hE) (efm_rays_zero ha) (efm_rays_zero hb)
    (fun h => haE (eq_of_coalesce_of_mem_rays hω hE ha h).symm)
    (fun h => hab (eq_of_coalesce_of_mem_rays hω ha hb h))
    (fun h => hbE (eq_of_coalesce_of_mem_rays hω hE hb h).symm)

private theorem efm_coalesce_refl (g : ℕ → ℤ × ℤ) : Coalesce g g := ⟨0, 0, fun _ => rfl⟩

private theorem efm_mem_cyl_iff {ω : Config} {v : ℤ × ℤ} {s g : ℕ → ℤ × ℤ} {k : ℕ} :
    g ∈ cyl ω v (pathPrefix s k) ↔ g ∈ rays ω v ∧ ∀ i < k, g (i + 1) = s (i + 1) := by
  constructor
  · rintro ⟨hg, h⟩
    refine ⟨hg, fun i hi => ?_⟩
    have := h i (by simpa [pathPrefix] using hi)
    simpa [pathPrefix] using this
  · rintro ⟨hg, h⟩
    refine ⟨hg, fun i hi => ?_⟩
    have hi' : i < k := by simpa [pathPrefix] using hi
    simpa [pathPrefix] using h i hi'

private theorem efm_length (g : ℕ → ℤ × ℤ) (k : ℕ) : (pathPrefix g k).length = k := by
  simp [pathPrefix]

private theorem efm_not_mem_cyl {ω : Config} {v : ℤ × ℤ} {a b : ℕ → ℤ × ℤ} (ha : a ∈ rays ω v)
    (hb : b ∈ rays ω v) (hab : a ≠ b) : ∃ k, ∀ k' ≥ k, b ∉ cyl ω v (pathPrefix a k') := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hab
  have hj0 : j ≠ 0 := fun e => hj (by rw [e, ha.1, hb.1])
  refine ⟨j, fun k' hk' hm => ?_⟩
  have := (efm_mem_cyl_iff.1 hm).2 (j - 1) (by omega)
  rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hj0)] at this
  exact hj this.symm

private theorem efm_le_of_ccw {E a b : ℕ → ℤ × ℤ} (h : EndsCCW E a b) : EndsLE E a b :=
  Or.inr (Or.inr h)

private theorem efm_le_of_lt {E a b : ℕ → ℤ × ℤ} (h : EndsLT E a b) : EndsLE E a b := by
  rcases h with ⟨h, _⟩ | h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

/-- The two-sided bracket of the cut masses. -/
theorem cutMass_bracket_proof {ω : Config} (hω : IsMetricConfig ω) {u : ℤ × ℤ}
    (m : ProbabilityMeasure (ℕ → ℤ × ℤ)) {E L U : ℕ → ℤ × ℤ} (hE : E ∈ rays ω u) (hL : L ∈ rays ω u)
    (hU : U ∈ rays ω u) (hELU : EndsCCW E L U) {g : ℕ → ℤ × ℤ} (hg : g ∈ rays ω u)
    (hLgU : EndsCCW L g U) :
    cutMass m ω u E L ≤ cutMass m ω u E g ∧ cutMass m ω u E g ≤ cutMassLT m ω u E U := by
  have hEL := efm_cut_left hELU hLgU
  have hEg := efm_cut_right hELU hLgU
  constructor
  · refine NNReal.coe_le_coe.2 (ProbabilityMeasure.apply_mono m ?_)
    rintro g' ⟨hg', h⟩
    refine ⟨hg', ?_⟩
    rcases h with h | h | h
    · obtain rfl := eq_of_coalesce_of_mem_rays hω hg' hL h
      exact efm_le_of_ccw hEL
    · exact Or.inr (Or.inl h)
    · exact efm_le_of_ccw (efm_trans h hEL)
  · refine NNReal.coe_le_coe.2 (ProbabilityMeasure.apply_mono m ?_)
    rintro g' ⟨hg', h⟩
    refine ⟨hg', ?_⟩
    rcases h with h | h | h
    · obtain rfl := eq_of_coalesce_of_mem_rays hω hg' hg h
      exact Or.inr hEg
    · refine Or.inl ⟨h, fun hc => efm_ne13 hELU ?_⟩
      exact (eq_of_coalesce_of_mem_rays hω hU hE hc).symm
    · exact Or.inr (efm_trans h hEg)

private theorem efm_apply_eq {m : ProbabilityMeasure (ℕ → ℤ × ℤ)} (S : Set (ℕ → ℤ × ℤ)) :
    ((m S : ℝ≥0) : ℝ≥0∞) = (m : Measure (ℕ → ℤ × ℤ)) S :=
  ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure m S

/-- `η_{s,k} ↓ 0`. -/
theorem tendsto_splitMeasure_cyl_diff_proof {ω : Config} {u : ℤ × ℤ}
    {m : ProbabilityMeasure (ℕ → ℤ × ℤ)} {s : ℕ → ℤ × ℤ}
    (hs : s ∈ rays ω u) :
    Antitone (fun k => m (cyl ω u (pathPrefix s k) \ {s})) ∧
      Tendsto (fun k => m (cyl ω u (pathPrefix s k) \ {s})) atTop (𝓝 0) := by
  have hanti : Antitone (fun k => cyl ω u (pathPrefix s k) \ {s}) := by
    intro k k' hkk' g hg
    refine ⟨efm_mem_cyl_iff.2 ⟨(efm_mem_cyl_iff.1 hg.1).1, fun i hi => ?_⟩, hg.2⟩
    exact (efm_mem_cyl_iff.1 hg.1).2 i (by omega)
  refine ⟨fun k k' hkk' => ProbabilityMeasure.apply_mono m (hanti hkk'), ?_⟩
  let B : ℕ → Set (ℕ → ℤ × ℤ) := fun k =>
    ({g | g 0 = u} ∩ ⋂ i, ⋂ (_ : i < k), (fun g : ℕ → ℤ × ℤ => g (i + 1)) ⁻¹' {s (i + 1)}) \ {s}
  have hBmeas : ∀ k, MeasurableSet (B k) := fun k => by
    have h0 : MeasurableSet {g : ℕ → ℤ × ℤ | g 0 = u} :=
      (measurable_pi_apply (0 : ℕ) : Measurable fun g : ℕ → ℤ × ℤ => g 0) (measurableSet_singleton u)
    exact (h0.inter (MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
        (measurable_pi_apply (i + 1) : Measurable fun g : ℕ → ℤ × ℤ => g (i + 1))
          (measurableSet_singleton _))).diff (measurableSet_singleton s)
  have hBanti : Antitone B := by
    rintro k k' hkk' g ⟨⟨h0, hi⟩, hne⟩
    refine ⟨⟨h0, ?_⟩, hne⟩
    simp only [mem_iInter] at hi ⊢
    exact fun i hi' => hi i (by omega)
  have hAB : ∀ k, cyl ω u (pathPrefix s k) \ {s} ⊆ B k := by
    intro k g hg
    refine ⟨⟨(efm_mem_cyl_iff.1 hg.1).1.1, ?_⟩, hg.2⟩
    simp only [mem_iInter]
    exact fun i hi => (efm_mem_cyl_iff.1 hg.1).2 i hi
  have hinter : ⋂ k, B k = ∅ := by
    refine eq_empty_of_forall_notMem fun g hg => ?_
    rw [mem_iInter] at hg
    have h0 : g 0 = s 0 := by rw [(hg 0).1.1, hs.1]
    have hall : g = s := by
      funext n
      rcases n with _ | n
      · exact h0
      · have := (hg (n + 1)).1.2
        simp only [mem_iInter] at this
        exact this n (by omega)
    exact (hg 0).2 hall
  have hT := tendsto_measure_iInter_atTop (μ := (m : Measure (ℕ → ℤ × ℤ)))
    (fun k => (hBmeas k).nullMeasurableSet) hBanti ⟨0, measure_ne_top _ _⟩
  rw [hinter, measure_empty] at hT
  rw [← ENNReal.tendsto_coe]
  simp only [efm_apply_eq]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hT (fun k => bot_le)
    (fun k => measure_mono (hAB k))

/-- **Positive mass of a nonempty `𝒪_J(u)`** (needs the order-convexity `hconv`). -/
theorem splitMeasure_gap_pos_of_convex {ω : Config} (hω : IsMetricConfig ω)
    (hconv : ∀ v : ℤ × ℤ, ∀ E ∈ rays ω v, ∀ Q : List (ℤ × ℤ), Q ≠ pathPrefix E Q.length →
      ∀ g₁ g₂ g : ℕ → ℤ × ℤ, g₁ ∈ cyl ω v Q → g₂ ∈ cyl ω v Q → g ∈ rays ω v →
        EndsLE E g₁ g → EndsLE E g g₂ → g ∈ cyl ω v Q)
    {u : ℤ × ℤ}
    {m : ProbabilityMeasure (ℕ → ℤ × ℤ)} (hm : IsSplitMeasure ω u m) {E L U : ℕ → ℤ × ℤ}
    (hE : E ∈ rays ω u) (hL : L ∈ rays ω u) (hU : U ∈ rays ω u) (hELU : EndsCCW E L U)
    {g : ℕ → ℤ × ℤ} (hg : g ∈ rays ω u) (hLgU : EndsCCW L g U) :
    0 < m {g' | g' ∈ rays ω u ∧ EndsCCW L g' U} := by
  have hEL := efm_cut_left hELU hLgU
  have hEg := efm_cut_right hELU hLgU
  have hgE : g ≠ E := (efm_ne12 hEg).symm
  have hgL : g ≠ L := (efm_ne23 hEL).symm
  have hgU : g ≠ U := efm_ne23 hEg
  obtain ⟨kE, hkE⟩ := efm_not_mem_cyl hg hE hgE
  obtain ⟨kL, hkL⟩ := efm_not_mem_cyl hg hL hgL
  obtain ⟨kU, hkU⟩ := efm_not_mem_cyl hg hU hgU
  set k := max kE (max kL kU) with hk
  have hEn := hkE k (le_max_left _ _)
  have hLn := hkL k ((le_max_left _ _).trans (le_max_right _ _))
  have hUn := hkU k ((le_max_right _ _).trans (le_max_right _ _))
  set P := pathPrefix g k with hP
  have hgP : g ∈ cyl ω u P := efm_mem_cyl_iff.2 ⟨hg, fun _ _ => rfl⟩
  have hPE : P ≠ pathPrefix E P.length := by
    intro h
    rw [efm_length] at h
    exact hEn (h ▸ efm_mem_cyl_iff.2 ⟨hE, fun _ _ => rfl⟩)
  have hsub : cyl ω u P ⊆ {g' | g' ∈ rays ω u ∧ EndsCCW L g' U} := by
    intro g' hg'
    have hr := hg'.1
    have hg'E : g' ≠ E := fun e => hEn (e ▸ hg')
    have hg'L : g' ≠ L := fun e => hLn (e ▸ hg')
    have hg'U : g' ≠ U := fun e => hUn (e ▸ hg')
    refine ⟨hr, efm_inner (E := E) ?_ ?_⟩
    · rcases efm_tri hω hE hL hr (efm_ne12 hELU).symm hg'E hg'L.symm with h | h
      · exact h
      · exact absurd (hconv u E hE P hPE g' g L hg' hgP hL (efm_le_of_ccw h)
          (efm_le_of_ccw hEL)) hLn
    · rcases efm_tri hω hE hr hU hg'E (efm_ne13 hELU).symm hg'U with h | h
      · exact h
      · exact absurd (hconv u E hE P hPE g g' U hgP hg' hU (efm_le_of_ccw hEg)
          (efm_le_of_ccw h)) hUn
  have hpos : (m : Measure (ℕ → ℤ × ℤ)) (cyl ω u P) ≠ 0 := by
    rw [hm.2.2 P ⟨g, hgP⟩]
    simp only [splitMass]
    refine Finset.prod_ne_zero_iff.2 fun j _ => ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)
  rw [← ENNReal.coe_pos, efm_apply_eq]
  exact pos_iff_ne_zero.2 fun h0 => hpos (le_antisymm (h0 ▸ measure_mono hsub) bot_le)

/-- **The squeeze** (needs the order-convexity `hconv`). -/
theorem cutMass_squeeze_of_convex {ω : Config} (hω : IsMetricConfig ω)
    (hconv : ∀ v : ℤ × ℤ, ∀ E ∈ rays ω v, ∀ Q : List (ℤ × ℤ), Q ≠ pathPrefix E Q.length →
      ∀ g₁ g₂ g : ℕ → ℤ × ℤ, g₁ ∈ cyl ω v Q → g₂ ∈ cyl ω v Q → g ∈ rays ω v →
        EndsLE E g₁ g → EndsLE E g g₂ → g ∈ cyl ω v Q)
    {u : ℤ × ℤ}
    {m : ProbabilityMeasure (ℕ → ℤ × ℤ)} {E L U : ℕ → ℤ × ℤ}
    (hE : E ∈ rays ω u) (hL : L ∈ rays ω u) (hU : U ∈ rays ω u) (hELU : EndsCCW E L U) {k : ℕ}
    (hk : pathPrefix E k ≠ pathPrefix L k ∧ pathPrefix L k ≠ pathPrefix U k ∧
      pathPrefix E k ≠ pathPrefix U k)
    {g : ℕ → ℤ × ℤ} (hg : g ∈ rays ω u) (hLgU : EndsCCW L g U) :
    (pathPrefix g k = pathPrefix L k →
        0 ≤ cutMass m ω u E g - cutMass m ω u E L ∧
          cutMass m ω u E g - cutMass m ω u E L ≤ ((m (cyl ω u (pathPrefix L k) \ {L}) : ℝ≥0) : ℝ)) ∧
      (pathPrefix g k = pathPrefix U k →
        0 ≤ cutMassLT m ω u E U - cutMass m ω u E g ∧
          cutMassLT m ω u E U - cutMass m ω u E g ≤ ((m (cyl ω u (pathPrefix U k) \ {U}) : ℝ≥0) : ℝ)) := by
  have hEL := efm_cut_left hELU hLgU
  have hEg := efm_cut_right hELU hLgU
  have hbr := cutMass_bracket_proof hω m hE hL hU hELU hg hLgU
  have hgE : g ≠ E := (efm_ne12 hEg).symm
  -- the real-valued form of subadditivity
  have key : ∀ (A B C : Set (ℕ → ℤ × ℤ)), A ⊆ B ∪ C →
      ((m A : ℝ≥0) : ℝ) ≤ ((m B : ℝ≥0) : ℝ) + ((m C : ℝ≥0) : ℝ) := by
    intro A B C h
    rw [← NNReal.coe_add]
    refine NNReal.coe_le_coe.2 ?_
    rw [← ENNReal.coe_le_coe, ENNReal.coe_add, efm_apply_eq, efm_apply_eq, efm_apply_eq]
    exact (measure_mono h).trans (measure_union_le _ _)
  constructor
  · intro hgL
    refine ⟨by linarith [hbr.1], ?_⟩
    have hmem : ∀ x ∈ rays ω u, pathPrefix x k = pathPrefix L k → x ∈ cyl ω u (pathPrefix L k) :=
      fun x hx h => h ▸ efm_mem_cyl_iff.2 ⟨hx, fun _ _ => rfl⟩
    have hPE : pathPrefix L k ≠ pathPrefix E (pathPrefix L k).length := by
      rw [efm_length]; exact hk.1.symm
    have hLc : L ∈ cyl ω u (pathPrefix L k) := efm_mem_cyl_iff.2 ⟨hL, fun _ _ => rfl⟩
    have hgc : g ∈ cyl ω u (pathPrefix L k) := hgL ▸ efm_mem_cyl_iff.2 ⟨hg, fun _ _ => rfl⟩
    have := key {g' | g' ∈ rays ω u ∧ EndsLE E g' g}
      {g' | g' ∈ rays ω u ∧ EndsLE E g' L} (cyl ω u (pathPrefix L k) \ {L}) (by
        rintro g' ⟨hr, hle⟩
        by_cases h : EndsLE E g' L
        · exact Or.inl ⟨hr, h⟩
        · refine Or.inr ⟨?_, ?_⟩
          · have hg'E : g' ≠ E := fun e => h (e ▸ Or.inr (Or.inl (efm_coalesce_refl _)))
            have hg'L : g' ≠ L := fun e => h (e ▸ Or.inl (efm_coalesce_refl _))
            have hLE : L ≠ E := (efm_ne12 hELU).symm
            rcases efm_tri hω hE hr hL hg'E hLE hg'L with h1 | h1
            · exact absurd (efm_le_of_ccw h1) h
            · exact hconv u E hE _ hPE L g g' hLc hgc hr (efm_le_of_ccw h1) hle
          · intro e
            exact h (by rw [mem_singleton_iff.1 e]; exact Or.inl (efm_coalesce_refl _)))
    simp only [cutMass]
    linarith
  · intro hgU
    refine ⟨by linarith [hbr.2], ?_⟩
    have hPE : pathPrefix U k ≠ pathPrefix E (pathPrefix U k).length := by
      rw [efm_length]; exact hk.2.2.symm
    have hUc : U ∈ cyl ω u (pathPrefix U k) := efm_mem_cyl_iff.2 ⟨hU, fun _ _ => rfl⟩
    have hgc : g ∈ cyl ω u (pathPrefix U k) := hgU ▸ efm_mem_cyl_iff.2 ⟨hg, fun _ _ => rfl⟩
    have := key {g' | g' ∈ rays ω u ∧ EndsLT E g' U}
      {g' | g' ∈ rays ω u ∧ EndsLE E g' g} (cyl ω u (pathPrefix U k) \ {U}) (by
        rintro g' ⟨hr, hlt⟩
        by_cases h : EndsLE E g' g
        · exact Or.inl ⟨hr, h⟩
        · refine Or.inr ⟨?_, ?_⟩
          · have hg'E : g' ≠ E := fun e => h (e ▸ Or.inr (Or.inl (efm_coalesce_refl _)))
            have hg'g : g' ≠ g := fun e => h (e ▸ Or.inl (efm_coalesce_refl _))
            rcases efm_tri hω hE hg hr hgE hg'E hg'g.symm with h1 | h1
            · exact hconv u E hE _ hPE g U g' hgc hUc hr (efm_le_of_ccw h1) (efm_le_of_lt hlt)
            · exact absurd (efm_le_of_ccw h1) h
          · intro e
            rw [mem_singleton_iff.1 e] at hlt
            rcases hlt with ⟨h1, h2⟩ | h2
            · exact h2 h1
            · exact h2.not_swap h2)
    simp only [cutMass, cutMassLT]
    linarith

end EndpointFlowMass

end AhlbergHoffman.A2.PartD
