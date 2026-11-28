/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.Barrier.OuterSlopes
public import AhlbergHoffman.A2.PartC.Barrier.SparseSlopes

/-! # Slopes approaching the clockwise endpoint from inside a corner

The sequence-or-gap alternative is restricted to the actual supporting
interval. Every slope in the sequence is in its relative interior; in
the gap alternative the whole open gap is contained in the supporting
interval. No regularity or strict convexity is assumed.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology

namespace AhlbergHoffman.A2.PartC

theorem expectation_eventually_clockwise_slope_before {μ : PlaneNorm}
    {r q : Plane →L[ℝ] ℝ} {s : ℕ → Plane →L[ℝ] ℝ}
    (hr : IsSupporting μ r) (hq : IsSupporting μ q) (hs : ∀ n, IsSupporting μ (s n))
    (hhalf : ∀ n, SlopeCCW r (-r) (s n)) (hlim : Tendsto s atTop (𝓝 r))
    (hqr : q ≠ r) : ∀ᶠ n in atTop, SlopeCCW q (s n) r := by
  let e := Barrier.supportingCircle μ
  let p := e ⟨r, hr⟩
  let t : ℕ → Circle := fun n => e ⟨s n, hs n⟩
  let q' := e ⟨q, hq⟩
  have hsub : Tendsto (fun n : ℕ => (⟨s n, hs n⟩ : {r | IsSupporting μ r})) atTop
      (𝓝 ⟨r, hr⟩) := tendsto_subtype_rng.mpr hlim
  have htlim : Tendsto t atTop (𝓝 p) := (e.continuous.tendsto ⟨r, hr⟩).comp hsub
  have hthalf (n : ℕ) : Real.pi ≤ Circle.angleDiff p (t n) := by
    have hh := (Barrier.supportingCircle_slopeCCW_iff μ ⟨r, hr⟩
      ⟨-r, Barrier.isSupporting_neg hr⟩ ⟨s n, hs n⟩).mpr (hhalf n)
    rw [Barrier.supportingCircle_neg μ ⟨r, hr⟩ (Barrier.isSupporting_neg hr)] at hh
    have ht := (InnerCone.argCCW_iff_angleDiff (p := p) (s := -p) (q := t n)).mp hh
    rw [Barrier.angleDiff_neg] at ht
    exact ht.2.le
  have hne : q' ≠ p := fun he => hqr (congrArg Subtype.val (e.injective he))
  filter_upwards [Barrier.eventually_argCCW_of_clockwise_tendsto hthalf htlim hne] with n hn
  exact (Barrier.supportingCircle_slopeCCW_iff μ ⟨q, hq⟩ ⟨s n, hs n⟩ ⟨r, hr⟩).mp hn

theorem expectation_exists_lower_inner_slopes_or_gap {μ : PlaneNorm} {p : Plane}
    (hp : μ.1 p = 1) {D : Set (Plane →L[ℝ] ℝ)} (hDc : IsClosed D)
    (hDs : ∀ r ∈ D, IsSupporting μ r) {rm rp : Plane →L[ℝ] ℝ}
    (hm : rm ∈ (supportSet μ p).extremePoints ℝ)
    (hr : rp ∈ (supportSet μ p).extremePoints ℝ)
    (hparam : cornerSupportParam p rm < cornerSupportParam p rp)
    (hmD : rm ∈ D) (hnD : -rm ∈ D) (hrD : rp ∈ D) :
    (∃ s : ℕ → Plane →L[ℝ] ℝ,
      (∀ n, s n ∈ D ∩ supportInterior μ p ∧ SlopeCCW rm (s n) rp) ∧
      (∀ n, SlopeCCW rm (s (n + 1)) (s n)) ∧ Tendsto s atTop (𝓝 rm)) ∨
    ∃ b : Plane →L[ℝ] ℝ, IsGap D rm b ∧ b ∈ supportSet μ p ∧
      (b = rp ∨ b ∈ supportInterior μ p) ∧
      ∀ r : Plane →L[ℝ] ℝ, IsSupporting μ r → SlopeCCW rm r b → r ∈ supportSet μ p := by
  have hmS := extremePoints_subset hm
  have hrS := extremePoints_subset hr
  have hne : rm ≠ rp := fun he => (ne_of_lt hparam) (congrArg (cornerSupportParam p) he)
  have hinner {r : Plane →L[ℝ] ℝ} (hS : IsSupporting μ r) (ho : SlopeCCW rm r rp) :
      r ∈ supportInterior μ p := by
    have hmem := (Barrier.mem_supportSet_of_slopeCCW hp hmS hrS hparam hS ho).1
    apply Barrier.supportInterior_of_ne_extreme_endpoints hp hm hr hne hmem
    · intro he
      subst r
      exact (ho : ArgCCW _ _ _).not_swap ho.rotate
    · intro he
      subst r
      exact (ho : ArgCCW _ _ _).not_swap ho
  rcases Barrier.exists_counterclockwise_slopes_or_isGap μ hDc hDs hmD hnD with
    ⟨s, hs, hmono, hlim, -, hext⟩ | ⟨b, hgap, -⟩
  · let t : ℕ → Plane →L[ℝ] ℝ := fun n => s (n + 1)
    have htlim : Tendsto t atTop (𝓝 rm) :=
      hlim.comp (tendsto_add_atTop_nat 1)
    have hbefore := Barrier.eventually_slopeCCW_of_counterclockwise_tendsto hmS.1 hrS.1
      (fun n => hDs _ (hs (n + 1))) hext htlim hne.symm
    obtain ⟨N, hN⟩ := eventually_atTop.mp hbefore
    refine Or.inl ⟨fun n => t (n + N), ?_, ?_, htlim.comp (tendsto_add_atTop_nat N)⟩
    · intro n
      have ho := hN (n + N) (by omega)
      exact ⟨⟨hs (n + N + 1), hinner (hDs _ (hs (n + N + 1))) ho⟩, ho⟩
    · intro n
      simpa only [t, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hmono (n + N + 1)
  · have hbS := hDs b hgap.2.1
    have hb : b = rp ∨ SlopeCCW rm b rp := by
      by_cases he : b = rp
      · exact Or.inl he
      · rcases Barrier.slopeCCW_or_swap hmS.1 hbS hrS.1 hgap.2.2.1 he hne with ho | ho
        · exact Or.inr ho
        · exact False.elim (hgap.2.2.2 rp hrD ho)
    have hbmem : b ∈ supportSet μ p := by
      rcases hb with he | ho
      · exact he ▸ hrS
      · exact (hinner hbS ho).1
    have hparamb : cornerSupportParam p rm < cornerSupportParam p b := by
      rcases hb with he | ho
      · simpa only [he] using hparam
      · exact (Barrier.mem_supportSet_of_slopeCCW hp hmS hrS hparam hbS ho).2.1
    refine Or.inr ⟨b, hgap, hbmem, hb.imp_right (fun ho => hinner hbS ho), ?_⟩
    intro r hr ho
    exact (Barrier.mem_supportSet_of_slopeCCW hp hmS hbmem hparamb hr ho).1

theorem expectation_exists_upper_inner_slopes_or_gap {μ : PlaneNorm} {p : Plane}
    (hp : μ.1 p = 1) {D : Set (Plane →L[ℝ] ℝ)} (hDc : IsClosed D)
    (hDs : ∀ r ∈ D, IsSupporting μ r) {rm rp : Plane →L[ℝ] ℝ}
    (hm : rm ∈ (supportSet μ p).extremePoints ℝ)
    (hr : rp ∈ (supportSet μ p).extremePoints ℝ)
    (hparam : cornerSupportParam p rm < cornerSupportParam p rp)
    (hrD : rp ∈ D) (hnD : -rp ∈ D) (hmD : rm ∈ D) :
    (∃ s : ℕ → Plane →L[ℝ] ℝ,
      (∀ n, s n ∈ D ∩ supportInterior μ p ∧ SlopeCCW rm (s n) rp) ∧
      (∀ n, SlopeCCW (s n) (s (n + 1)) rp) ∧ Tendsto s atTop (𝓝 rp)) ∨
    ∃ a : Plane →L[ℝ] ℝ, IsGap D a rp ∧ a ∈ supportSet μ p ∧
      (a = rm ∨ a ∈ supportInterior μ p) ∧
      ∀ r : Plane →L[ℝ] ℝ, IsSupporting μ r → SlopeCCW a r rp → r ∈ supportSet μ p := by
  have hmS := extremePoints_subset hm
  have hrS := extremePoints_subset hr
  have hne : rm ≠ rp := fun he => (ne_of_lt hparam) (congrArg (cornerSupportParam p) he)
  have hinner {r : Plane →L[ℝ] ℝ} (hS : IsSupporting μ r) (ho : SlopeCCW rm r rp) :
      r ∈ supportInterior μ p := by
    have hmem := (Barrier.mem_supportSet_of_slopeCCW hp hmS hrS hparam hS ho).1
    apply Barrier.supportInterior_of_ne_extreme_endpoints hp hm hr hne hmem
    · intro he
      subst r
      exact (ho : ArgCCW _ _ _).not_swap ho.rotate
    · intro he
      subst r
      exact (ho : ArgCCW _ _ _).not_swap ho
  rcases Barrier.exists_clockwise_slopes_or_isGap μ hDc hDs hrD hnD with
    ⟨s, hs, hmono, hlim, -, hext⟩ | ⟨a, hgap, -⟩
  · let t : ℕ → Plane →L[ℝ] ℝ := fun n => s (n + 1)
    have htlim : Tendsto t atTop (𝓝 rp) := hlim.comp (tendsto_add_atTop_nat 1)
    have hbefore := expectation_eventually_clockwise_slope_before hrS.1 hmS.1
      (fun n => hDs _ (hs (n + 1))) hext htlim hne
    obtain ⟨N, hN⟩ := eventually_atTop.mp hbefore
    refine Or.inl ⟨fun n => t (n + N), ?_, ?_, htlim.comp (tendsto_add_atTop_nat N)⟩
    · intro n
      have ho := hN (n + N) (by omega)
      exact ⟨⟨hs (n + N + 1), hinner (hDs _ (hs (n + N + 1))) ho⟩, ho⟩
    · intro n
      simpa only [t, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hmono (n + N + 1)
  · have haS := hDs a hgap.1
    have ha : a = rm ∨ SlopeCCW rm a rp := by
      by_cases he : a = rm
      · exact Or.inl he
      · rcases Barrier.slopeCCW_or_swap hmS.1 haS hrS.1 (Ne.symm he) hgap.2.2.1 hne with ho | ho
        · exact Or.inr ho
        · exact False.elim (hgap.2.2.2 rm hmD (ho : ArgCCW _ _ _).rotate.rotate)
    have hamem : a ∈ supportSet μ p := by
      rcases ha with he | ho
      · exact he ▸ hmS
      · exact (hinner haS ho).1
    have hparama : cornerSupportParam p a < cornerSupportParam p rp := by
      rcases ha with he | ho
      · simpa only [he] using hparam
      · exact (Barrier.mem_supportSet_of_slopeCCW hp hmS hrS hparam haS ho).2.2
    refine Or.inr ⟨a, hgap, hamem, ha.imp_right (fun ho => hinner haS ho), ?_⟩
    intro r hr ho
    exact (Barrier.mem_supportSet_of_slopeCCW hp hamem hrS hparama hr ho).1

/-- If the entire open supporting interval is one empty gap, the corner is sparse. -/
theorem expectation_sparse_of_empty_full_support_gap (P : Measure Config)
    {μ : PlaneNorm} {p : Plane} (hp : μ.1 p = 1)
    (hDs : ∀ r ∈ slopeSet P, IsSupporting μ r) {rm rp : Plane →L[ℝ] ℝ}
    (hm : rm ∈ (supportSet μ p).extremePoints ℝ)
    (hr : rp ∈ (supportSet μ p).extremePoints ℝ) (hne : rm ≠ rp)
    (horient : ∀ r ∈ supportInterior μ p, SlopeCCW rm r rp)
    (hgap : IsGap (slopeSet P) rm rp) (hempty : GapEmpty P rm rp) :
    IsSparseCorner P μ p := by
  have hmS := extremePoints_subset hm
  have hrS := extremePoints_subset hr
  have hnotint (r : Plane →L[ℝ] ℝ) (hrD : r ∈ slopeSet P)
      (hrI : r ∈ supportInterior μ p) : False := hgap.2.2.2 r hrD (horient r hrI)
  have hends (r : Plane →L[ℝ] ℝ) (hrD : r ∈ slopeSet P)
      (hrI : r ∈ supportSet μ p) : r = rm ∨ r = rp := by
    by_cases he : r = rm
    · exact Or.inl he
    by_cases he' : r = rp
    · exact Or.inr he'
    exact False.elim (hnotint r hrD
      (Barrier.supportInterior_of_ne_extreme_endpoints hp hm hr hne hrI he he'))
  refine ⟨⟨hp, ⟨rm, hmS, rp, hrS, hne⟩⟩, ?_, ?_⟩
  · have heq : slopeSet P ∩ supportInterior μ p = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      exact fun r hr => hnotint r hr.1 hr.2
    rw [heq]
    exact finite_empty
  · intro a b hab hJ
    obtain ⟨haI, hbI⟩ := Barrier.mem_supportSet_endpoints_of_arc
      (hDs a hab.1) (hDs b hab.2.1) hab.2.2.1 (fun r hr ho => (hJ r hr ho).2)
    rcases hends a hab.1 haI with ha | ha
    · rcases hends b hab.2.1 hbI with hb | hb
      · exact False.elim (hab.2.2.1 (ha.trans hb.symm))
      · simpa only [ha, hb] using hempty
    · rcases hends b hab.2.1 hbI with hb | hb
      · have ho : SlopeCCW a (-rm) b := by
          rw [ha, hb]
          exact Barrier.slopeCCW_neg_of_supportInterior_orientation hp hmS hrS hne horient
        have hneg := hJ (-rm) (Barrier.isSupporting_neg hmS.1) ho
        have hh := hneg.2
        rw [neg_apply, hmS.2] at hh
        norm_num at hh
      · exact False.elim (hab.2.2.1 (ha.trans hb.symm))

/-- Thus an empty lower boundary gap at an active corner ends strictly inside the support set. -/
theorem expectation_inner_endpoint_of_active_empty_gap (P : Measure Config)
    {μ : PlaneNorm} {p : Plane} (hact : IsActiveCorner P μ p)
    (hDs : ∀ r ∈ slopeSet P, IsSupporting μ r) {rm rp b : Plane →L[ℝ] ℝ}
    (hm : rm ∈ (supportSet μ p).extremePoints ℝ)
    (hr : rp ∈ (supportSet μ p).extremePoints ℝ) (hne : rm ≠ rp)
    (horient : ∀ r ∈ supportInterior μ p, SlopeCCW rm r rp)
    (hgap : IsGap (slopeSet P) rm b) (hb : b ∈ supportSet μ p)
    (hempty : GapEmpty P rm b) : b ∈ supportInterior μ p := by
  apply Barrier.supportInterior_of_ne_extreme_endpoints hact.1.1 hm hr hne hb hgap.2.2.1.symm
  intro heq
  subst b
  exact hact.2 (expectation_sparse_of_empty_full_support_gap P hact.1.1 hDs
    hm hr hne horient hgap hempty)

theorem expectation_upper_inner_endpoint_of_active_empty_gap (P : Measure Config)
    {μ : PlaneNorm} {p : Plane} (hact : IsActiveCorner P μ p)
    (hDs : ∀ r ∈ slopeSet P, IsSupporting μ r) {rm rp a : Plane →L[ℝ] ℝ}
    (hm : rm ∈ (supportSet μ p).extremePoints ℝ)
    (hr : rp ∈ (supportSet μ p).extremePoints ℝ) (hne : rm ≠ rp)
    (horient : ∀ r ∈ supportInterior μ p, SlopeCCW rm r rp)
    (hgap : IsGap (slopeSet P) a rp) (ha : a ∈ supportSet μ p)
    (hempty : GapEmpty P a rp) : a ∈ supportInterior μ p := by
  apply Barrier.supportInterior_of_ne_extreme_endpoints hact.1.1 hm hr hne ha
    (fun heq => ?_) hgap.2.2.1
  subst a
  exact hact.2 (expectation_sparse_of_empty_full_support_gap P hact.1.1 hDs
    hm hr hne horient hgap hempty)

end AhlbergHoffman.A2.PartC
