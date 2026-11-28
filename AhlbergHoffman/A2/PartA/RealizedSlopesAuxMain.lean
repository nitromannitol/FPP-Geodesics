/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.RealizedSlopesAux
public import AhlbergHoffman.A2.PartA.RealizedSlopesAuxZeroOne
public import AhlbergHoffman.A2.PartA.Obligations.Retained
public import AhlbergHoffman.A2.PartA.Obligations.TheoremA
public import AhlbergHoffman.A2.PartA.Obligations.Families
public import AhlbergHoffman.A2.PartA.SkeletonAux

/-!
# Assembly of the realized slope set

The set `C = D ∪ {r_J}` of the realized slope theorem, built from the gap dichotomy (taken as a hypothesis) and the
dichotomy "empty or infinite" for `𝒪_J` (taken as a hypothesis).
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartA

/-- Retained rays are Busemann-linear to a label (consequence of the well-definedness of labels and of
the retained ray theorem). -/
theorem ae_retained_linear_to_label (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (Q : Set (Plane →L[ℝ] ℝ)) (hQ : IsLabelSkeleton (slopeSet P) Q)
    (G : (Plane →L[ℝ] ℝ) → Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (hG : ∀ q ∈ Q, IsCanonicalFamily P (G q) q) :
    ∀ᵐ ω ∂P, ∀ v : ℤ × ℤ, ∀ g ∈ rays ω v, IsRetained (slopeSet P) G ω g →
      ∃ ℓ ∈ slopeSet P, BusemannLinearTo ω g ℓ := by
  filter_upwards [ae_retained_uniform P hP Q hQ G hG, ae_existsUnique_isLabel P hP Q hQ G hG]
    with ω hu hl v g hg hret
  obtain ⟨ℓ, hℓ, -⟩ := hl v g hg hret
  obtain ⟨B, hB⟩ := R418.exists_isBusemann ω hg.2
  refine ⟨ℓ, hℓ.1, B, hB, ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := hu 0 (ε / 2) (half_pos hε)
  obtain ⟨C, hC, hbound⟩ := hN v g hg hret
  have he : C = B := R418.isBusemann_unique hC hB
  filter_upwards [R418.tendsto_norm_toPlane_cofinite.eventually (eventually_ge_atTop N),
    R418.tendsto_norm_toPlane_cofinite.eventually (eventually_gt_atTop 0)] with z hz hn
  have herr := hbound ℓ hℓ z hz
  rw [he, zero_add] at herr
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (div_nonneg (abs_nonneg _) (norm_nonneg _))]
  exact lt_of_le_of_lt ((div_le_iff₀ hn).mpr herr) (half_lt_self hε)

/-- Slopes of Busemann-linear rays are unique. -/
theorem busemannLinearTo_unique {ω : Config} {g : ℕ → ℤ × ℤ} {r s : Plane →L[ℝ] ℝ}
    (hr : BusemannLinearTo ω g r) (hs : BusemannLinearTo ω g s) : r = s :=
  slope_eq_of_busemannLinearTo_coalesce hr hs ⟨0, 0, fun _ => rfl⟩

/-- The gap dichotomy, as a hypothesis form. -/
def A43Form (P : Measure Config) (μ : PlaneNorm) : Prop :=
  ∀ a b : Plane →L[ℝ] ℝ, IsGap (slopeSet P) a b →
    (∀ G : (Plane →L[ℝ] ℝ) → Config → ℤ × ℤ → ℕ → ℤ × ℤ,
        IsCanonicalFamily P (G a) a → IsCanonicalFamily P (G b) b →
        ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, ∀ g ∈ rays ω x, EndsCCW (G a ω x) g (G b ω x) →
          ∀ r : Plane →L[ℝ] ℝ, ¬ BusemannLinearTo ω g r) ∨
      ∃ rJ : Plane →L[ℝ] ℝ, IsSupporting μ rJ ∧ SlopeCCW a rJ b ∧
        ∀ G : (Plane →L[ℝ] ℝ) → Config → ℤ × ℤ → ℕ → ℤ × ℤ,
          IsCanonicalFamily P (G a) a → IsCanonicalFamily P (G b) b →
          ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, ∀ g ∈ rays ω x, EndsCCW (G a ω x) g (G b ω x) →
            BusemannLinearTo ω g rJ

/-- The dichotomy "empty or infinite" for `𝒪_J`, as a hypothesis form. -/
def B06Form (P : Measure Config) : Prop :=
  ∀ a b : Plane →L[ℝ] ℝ, IsGap (slopeSet P) a b →
    ∀ Ga Gb : Config → ℤ × ℤ → ℕ → ℤ × ℤ, IsCanonicalFamily P Ga a → IsCanonicalFamily P Gb b →
    ∀ᵐ ω ∂P, (∀ x : ℤ × ℤ, ∀ g ∈ rays ω x, ¬ EndsCCW (Ga ω x) g (Gb ω x)) ∨
      ∀ x : ℤ × ℤ, {g | g ∈ rays ω x ∧ EndsCCW (Ga ω x) g (Gb ω x)}.Infinite

/-- `𝒪_J` is almost surely empty at every root. -/
def gapEmp (P : Measure Config) (G : (Plane →L[ℝ] ℝ) → Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (a b : Plane →L[ℝ] ℝ) : Prop :=
  ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, ∀ g ∈ rays ω x, ¬ EndsCCW (G a ω x) g (G b ω x)

/-- `𝒪_J` is almost surely nonempty at every root. -/
def gapNE (P : Measure Config) (G : (Plane →L[ℝ] ℝ) → Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (a b : Plane →L[ℝ] ℝ) : Prop :=
  ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, ∃ g ∈ rays ω x, EndsCCW (G a ω x) g (G b ω x)

/-- The first alternative of the gap dichotomy for the family `G`. -/
def gapAlt1 (P : Measure Config) (G : (Plane →L[ℝ] ℝ) → Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (a b : Plane →L[ℝ] ℝ) : Prop :=
  ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, ∀ g ∈ rays ω x, EndsCCW (G a ω x) g (G b ω x) →
    ∀ r : Plane →L[ℝ] ℝ, ¬ BusemannLinearTo ω g r

/-- The second alternative of the gap dichotomy for the family `G` and the slope `r`. -/
def gapAlt2 (P : Measure Config) (μ : PlaneNorm)
    (G : (Plane →L[ℝ] ℝ) → Config → ℤ × ℤ → ℕ → ℤ × ℤ) (a b r : Plane →L[ℝ] ℝ) : Prop :=
  IsSupporting μ r ∧ SlopeCCW a r b ∧
    ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, ∀ g ∈ rays ω x, EndsCCW (G a ω x) g (G b ω x) →
      BusemannLinearTo ω g r

/-- The extra slopes `r_J`. -/
def extraSlopes (P : Measure Config) (μ : PlaneNorm)
    (G : (Plane →L[ℝ] ℝ) → Config → ℤ × ℤ → ℕ → ℤ × ℤ) : Set (Plane →L[ℝ] ℝ) :=
  {r | ∃ a b, IsGap (slopeSet P) a b ∧ ¬ gapEmp P G a b ∧ gapAlt2 P μ G a b r}

theorem gap_emp_or_ne (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {G : (Plane →L[ℝ] ℝ) → Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hG : ∀ q ∈ slopeSet P, IsCanonicalFamily P (G q) q) (hB : B06Form P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) : gapEmp P G a b ∨ gapNE P G a b :=
  zero_one_gap_nonempty P hP (hG a hab.1).1 (hG b hab.2.1).1
    (hB a b hab (G a) (G b) (hG a hab.1) (hG b hab.2.1))

theorem alt2_unique (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (μ : PlaneNorm) {G : (Plane →L[ℝ] ℝ) → Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hG : ∀ q ∈ slopeSet P, IsCanonicalFamily P (G q) q) (hB : B06Form P)
    {a b r r' : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) (hn : ¬ gapEmp P G a b)
    (h : gapAlt2 P μ G a b r) (h' : gapAlt2 P μ G a b r') : r = r' := by
  rcases gap_emp_or_ne P hP hG hB hab with he | hne
  · exact (hn he).elim
  obtain ⟨ω, h1, h2, h3⟩ := (hne.and (h.2.2.and h'.2.2)).exists
  obtain ⟨g, hg, hE⟩ := h1 0
  exact busemannLinearTo_unique (h2 0 g hg hE) (h3 0 g hg hE)

theorem extra_unique_in_gap (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (μ : PlaneNorm) {G : (Plane →L[ℝ] ℝ) → Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hG : ∀ q ∈ slopeSet P, IsCanonicalFamily P (G q) q) (hB : B06Form P)
    (hD : ∀ r ∈ slopeSet P, IsSupporting μ r)
    {a b r r' : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b)
    (hr : r ∈ extraSlopes P μ G) (hr' : r' ∈ extraSlopes P μ G)
    (h1 : SlopeCCW a r b) (h1' : SlopeCCW a r' b) : r = r' := by
  obtain ⟨c, d, hcd, hn, hA⟩ := hr
  obtain ⟨c', d', hcd', hn', hA'⟩ := hr'
  obtain ⟨rfl, rfl⟩ := gap_eq_of_common hD hab hcd h1 hA.2.1
  obtain ⟨rfl, rfl⟩ := gap_eq_of_common hD hab hcd' h1' hA'.2.1
  exact alt2_unique P hP μ hG hB hab hn hA hA'

/-- The set `C` of linear slopes from the gap dichotomy (hypothesis `hA43`) and the empty-or-infinite
dichotomy (hypothesis `hB06`). -/
theorem exists_realized_slope_set_of_inputs (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (hA43 : A43Form P μ)
    (hB06 : B06Form P) :
    ∃ C : Set (Plane →L[ℝ] ℝ), slopeSet P ⊆ C ∧ C ⊆ {r | IsSupporting μ r} ∧ IsCompact C ∧
      (∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, {r | ∃ g ∈ rays ω x, BusemannLinearTo ω g r} = C) ∧
      ∀ r ∈ C, r ∉ slopeSet P → ∃ a b : Plane →L[ℝ] ℝ, IsGap (slopeSet P) a b ∧
        SlopeCCW a r b ∧ (∀ r' ∈ C, SlopeCCW a r' b → r' = r) ∧
        ∃ ε : ℝ, 0 < ε ∧ ∀ r' ∈ C, ‖r' - r‖ < ε → r' = r := by
  classical
  obtain ⟨Q, G, hQ, hG⟩ := exists_labelSkeleton_canonical P hP
  have hD : ∀ r ∈ slopeSet P, IsSupporting μ r := fun r ⟨H, hH⟩ =>
    isSupporting_of_isCanonicalFamily P hP μ hμ hH
  have hDc := isCompact_slopeSet P hP
  have hsuppC : IsCompact {r : Plane →L[ℝ] ℝ | IsSupporting μ r} :=
    AhlbergHoffman.Convex.isCompact_setOf_isSupporting μ.2
  have hcount := countable_isGap P hP
  have hGQ : ∀ q ∈ Q, IsCanonicalFamily P (G q) q := fun q hq => hG q (hQ.1 hq)
  -- the good event, simultaneously for all components
  have hgoodgap : ∀ᵐ ω ∂P, ∀ p ∈ {ab : (Plane →L[ℝ] ℝ) × (Plane →L[ℝ] ℝ) |
      IsGap (slopeSet P) ab.1 ab.2},
      (gapEmp P G p.1 p.2 → ∀ x : ℤ × ℤ, ∀ g ∈ rays ω x, ¬ EndsCCW (G p.1 ω x) g (G p.2 ω x)) ∧
      (gapNE P G p.1 p.2 → ∀ x : ℤ × ℤ, ∃ g ∈ rays ω x, EndsCCW (G p.1 ω x) g (G p.2 ω x)) ∧
      (¬ gapEmp P G p.1 p.2 → ∀ r, gapAlt2 P μ G p.1 p.2 r → ∀ x : ℤ × ℤ, ∀ g ∈ rays ω x,
        EndsCCW (G p.1 ω x) g (G p.2 ω x) → BusemannLinearTo ω g r) ∧
      (gapAlt1 P G p.1 p.2 → ∀ x : ℤ × ℤ, ∀ g ∈ rays ω x,
        EndsCCW (G p.1 ω x) g (G p.2 ω x) → ∀ r, ¬ BusemannLinearTo ω g r) := by
    refine (ae_ball_iff hcount).2 fun p hp => ?_
    have hpg : IsGap (slopeSet P) p.1 p.2 := hp
    have h1 : ∀ᵐ ω ∂P, gapEmp P G p.1 p.2 → ∀ x : ℤ × ℤ, ∀ g ∈ rays ω x,
        ¬ EndsCCW (G p.1 ω x) g (G p.2 ω x) :=
      Filter.eventually_imp_distrib_left.2 id
    have h2 : ∀ᵐ ω ∂P, gapNE P G p.1 p.2 → ∀ x : ℤ × ℤ, ∃ g ∈ rays ω x,
        EndsCCW (G p.1 ω x) g (G p.2 ω x) :=
      Filter.eventually_imp_distrib_left.2 id
    have h4 : ∀ᵐ ω ∂P, gapAlt1 P G p.1 p.2 → ∀ x : ℤ × ℤ, ∀ g ∈ rays ω x,
        EndsCCW (G p.1 ω x) g (G p.2 ω x) → ∀ r, ¬ BusemannLinearTo ω g r :=
      Filter.eventually_imp_distrib_left.2 id
    have h3 : ∀ᵐ ω ∂P, ¬ gapEmp P G p.1 p.2 → ∀ r, gapAlt2 P μ G p.1 p.2 r →
        ∀ x : ℤ × ℤ, ∀ g ∈ rays ω x, EndsCCW (G p.1 ω x) g (G p.2 ω x) →
          BusemannLinearTo ω g r := by
      refine Filter.eventually_imp_distrib_left.2 fun hn => ?_
      by_cases hex : ∃ r0, gapAlt2 P μ G p.1 p.2 r0
      · obtain ⟨r0, hr0⟩ := hex
        filter_upwards [hr0.2.2] with ω h r hr
        obtain rfl := alt2_unique P hP μ hG hB06 hpg hn hr hr0
        exact h
      · exact Filter.Eventually.of_forall fun ω r hr => (hex ⟨r, hr⟩).elim
    exact h1.and (h2.and (h3.and h4))
  have hae : ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, {r | ∃ g ∈ rays ω x, BusemannLinearTo ω g r} =
      slopeSet P ∪ extraSlopes P μ G := by
    filter_upwards [ae_retained_realized P hP Q hQ G hGQ, ae_retained_linear_to_label P hP Q hQ G hGQ,
      hgoodgap] with ω hreal hlab hgood x
    ext r
    constructor
    · rintro ⟨g, hg, hlin⟩
      by_cases hret : IsRetained (slopeSet P) G ω g
      · obtain ⟨ℓ, hℓ, hlℓ⟩ := hlab x g hg hret
        have := busemannLinearTo_unique hlin hlℓ
        exact Or.inl (this ▸ hℓ)
      · unfold IsRetained at hret
        push Not at hret
        obtain ⟨a, b, hab, hE⟩ := hret
        have hgood' := hgood (a, b) hab
        have hg' : g ∈ rays ω (g 0) := ⟨rfl, hg.2⟩
        by_cases hemp : gapEmp P G a b
        · exact absurd hE (hgood'.1 hemp (g 0) g hg')
        · rcases hA43 a b hab with h1 | ⟨rJ, hs, hccw, hlin2⟩
          · exact absurd hlin (hgood'.2.2.2 (h1 G (hG a hab.1) (hG b hab.2.1)) (g 0) g hg' hE r)
          · have hA2 : gapAlt2 P μ G a b rJ :=
              ⟨hs, hccw, hlin2 G (hG a hab.1) (hG b hab.2.1)⟩
            have := busemannLinearTo_unique hlin (hgood'.2.2.1 hemp rJ hA2 (g 0) g hg' hE)
            exact Or.inr ⟨a, b, hab, hemp, this ▸ hA2⟩
    · rintro (hr | ⟨a, b, hab, hn, hA2⟩)
      · obtain ⟨g, hg, -, hl⟩ := hreal r hr x
        exact ⟨g, hg, hl⟩
      · have hgood' := hgood (a, b) hab
        have hne : gapNE P G a b := (gap_emp_or_ne P hP hG hB06 hab).resolve_left hn
        obtain ⟨g, hg, hE⟩ := hgood'.2.1 hne x
        exact ⟨g, hg, hgood'.2.2.1 hn r hA2 x g hg hE⟩
  have hsub : slopeSet P ∪ extraSlopes P μ G ⊆ {r | IsSupporting μ r} := by
    rintro r (hr | ⟨a, b, hab, hn, hA⟩)
    · exact hD r hr
    · exact hA.1
  have hne0 : ∀ r ∈ slopeSet P, r ≠ 0 := by
    intro r hr he
    apply slopeNormal_ne_zero_of_supporting (hD r hr)
    rw [he]
    apply Complex.ext <;> simp [slopeNormal]
  have hclosed : IsClosed (slopeSet P ∪ extraSlopes P μ G) := by
    refine isClosed_of_closure_subset fun s hs => ?_
    rw [closure_union, hDc.isClosed.closure_eq] at hs
    rcases hs with hsD | hsE
    · exact Or.inl hsD
    by_cases hsD : s ∈ slopeSet P
    · exact Or.inl hsD
    right
    have hsupp : IsSupporting μ s :=
      (hsuppC.isClosed.closure_subset_iff.2 (fun r hr => hsub (Or.inr hr))) hsE
    obtain ⟨p, hp, -⟩ := hQ.2.2.2.2
    obtain ⟨q, hq, hqp, -⟩ := exists_mem_skeleton_ne_pair hQ hne0 p p
    obtain ⟨a, b, hab, hccw⟩ := exists_isGap_around hDc hD (hQ.1 hp) (hQ.1 hq) hqp.symm hsupp hsD
    obtain ⟨r', hr'U, hr'E⟩ := mem_closure_iff.1 hsE _ (isOpen_slopeCCW a b) hccw
    by_cases hsr : s = r'
    · exact hsr ▸ hr'E
    exfalso
    obtain ⟨r'', ⟨hU'', hne''⟩, hE''⟩ := mem_closure_iff.1 hsE _
      ((isOpen_slopeCCW a b).inter isOpen_compl_singleton) ⟨hccw, hsr⟩
    exact hne'' (extra_unique_in_gap P hP μ hG hB06 hD hab hE'' hr'E hU'' hr'U)
  refine ⟨slopeSet P ∪ extraSlopes P μ G, subset_union_left, hsub,
    hsuppC.of_isClosed_subset hclosed hsub, hae, ?_⟩
  intro r hrC hrD
  obtain ⟨a, b, hab, hn, hA⟩ : r ∈ extraSlopes P μ G := hrC.resolve_left hrD
  have hrE : r ∈ extraSlopes P μ G := ⟨a, b, hab, hn, hA⟩
  have huniq : ∀ r' ∈ slopeSet P ∪ extraSlopes P μ G, SlopeCCW a r' b → r' = r := by
    intro r' hr' hccw
    rcases hr' with hD' | hE'
    · exact (hab.2.2.2 r' hD' hccw).elim
    · exact extra_unique_in_gap P hP μ hG hB06 hD hab hE' hrE hccw hA.2.1
  refine ⟨a, b, hab, hA.2.1, huniq, ?_⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (isOpen_slopeCCW a b) r hA.2.1
  exact ⟨ε, hε, fun r' hr' hd => huniq r' hr' (hball (by simpa [dist_eq_norm] using hd))⟩

end AhlbergHoffman.A2.PartA
