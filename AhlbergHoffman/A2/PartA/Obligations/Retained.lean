/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core
public import AhlbergHoffman.A2.Surface.SlopeSet
public import AhlbergHoffman.A2.Surface.IsLabel
public import AhlbergHoffman.A2.Surface.IsLabelSkeleton
public import AhlbergHoffman.A2.Surface.IsRetained
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.A2.PartA.EnvelopeAux
public import AhlbergHoffman.A2.PartA.LabelAuxExists
public import AhlbergHoffman.A2.PartA.LabelAuxUnique
public import AhlbergHoffman.A2.PartA.Obligations.Compare
public import AhlbergHoffman.A2.PartA.Obligations.Variation
public import AhlbergHoffman.A2.PartA.Obligations.TheoremA
public import AhlbergHoffman.A2.PartA.LocalUniquenessAux
public import AhlbergHoffman.A2.PartA.RetainedUniformAux
public import AhlbergHoffman.A2.PartA.RealizationAux
public import AhlbergHoffman.A2.PartA.FiniteNetAuxMesh
public import AhlbergHoffman.A2.PartA.FiniteNetAuxModulus

/-!
# Retained rays

Retained rays, their labels, the local lemma, the finite envelope, and the proposition on retained rays,
which give the retained ray theorem.
-/

@[expose] public section

open MeasureTheory Filter Set

namespace AhlbergHoffman.A2.PartA

/-- **Labels are well defined**: under A2, for a label skeleton `Q` with canonical
families `G q` (`q ∈ Q`), almost surely every retained ray has exactly one label. -/
theorem ae_existsUnique_isLabel (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (Q : Set (Plane →L[ℝ] ℝ)) (hQ : IsLabelSkeleton (slopeSet P) Q)
    (G : (Plane →L[ℝ] ℝ) → Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (hG : ∀ q ∈ Q, IsCanonicalFamily P (G q) q) :
    ∀ᵐ ω ∂P, ∀ v : ℤ × ℤ, ∀ g ∈ rays ω v, IsRetained (slopeSet P) G ω g →
      ∃! r : Plane →L[ℝ] ℝ, IsLabel (slopeSet P) Q G ω g r := by
  classical
  obtain ⟨μ, hμ, _, _⟩ := exists_isShapeNorm_of_assumptionA2 P hP
  have hD : ∀ r ∈ slopeSet P, IsSupporting μ r := by
    rintro r ⟨H, hH⟩
    exact isSupporting_of_isCanonicalFamily P hP μ hμ hH
  have : Countable Q := hQ.2.1.to_subtype
  have horders : ∀ᵐ ω ∂P, ∀ a b c : Q, ∀ x : ℤ × ℤ,
      EndsCCW (G a ω x) (G b ω x) (G c ω x) ↔ SlopeCCW a b c := by
    exact ae_all_iff.mpr fun a => ae_all_iff.mpr fun b => ae_all_iff.mpr fun c =>
      ae_endsCCW_iff_slopeCCW P hP (hG a a.2) (hG b b.2) (hG c c.2)
  have hfams : ∀ᵐ ω ∂P, ∀ q : Q,
      (∀ x : ℤ × ℤ, G q ω x ∈ rays ω x) ∧
        ∀ x : ℤ × ℤ, BusemannLinearTo ω (G q ω x) q := by
    exact ae_all_iff.mpr fun q =>
      (hG q q.2).1.2.1.and (ae_busemannLinearTo_all_roots (hG q q.2))
  filter_upwards [horders, hfams, ae_isMetricConfig P hP] with ω horder hfam hω
  intro v g hg hret
  have hg' : g ∈ rays ω (g 0) := ⟨rfl, hg.2⟩
  have horder' : ∀ a ∈ Q, ∀ b ∈ Q, ∀ c ∈ Q,
      EndsCCW (G a ω (g 0)) (G b ω (g 0)) (G c ω (g 0)) ↔ SlopeCCW a b c := by
    intro a ha b hb c hc
    exact horder ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ (g 0)
  have hex : ∃ r : Plane →L[ℝ] ℝ, IsLabel (slopeSet P) Q G ω g r := by
    by_cases hc : ∃ q ∈ Q, Coalesce g (G q ω (g 0))
    · obtain ⟨q, hq, hc⟩ := hc
      have hqray : G q ω (g 0) ∈ rays ω (G q ω (g 0) 0) :=
        ⟨rfl, ((hfam ⟨q, hq⟩).1 (g 0)).2⟩
      refine ⟨q, hQ.1 hq, ?_⟩
      intro a ha b hb hs
      have hends := (horder' a ha q hq b hb).mpr hs
      exact ((endsCCW_congr_coalesce hω hg' hqray hc).mpr hends.rotate).rotate.rotate
    · have htotal : ∀ a ∈ Q, ∀ b ∈ Q, a ≠ b →
          EndsCCW g (G a ω (g 0)) (G b ω (g 0)) ∨
            EndsCCW g (G b ω (g 0)) (G a ω (g 0)) := by
        intro a ha b hb hab
        have hga : ¬ Coalesce g (G a ω (g 0)) := fun h => hc ⟨a, ha, h⟩
        have hgb : ¬ Coalesce g (G b ω (g 0)) := fun h => hc ⟨b, hb, h⟩
        have hab' : ¬ Coalesce (G a ω (g 0)) (G b ω (g 0)) := by
          intro h
          exact hab (slope_eq_of_busemannLinearTo_coalesce
            ((hfam ⟨a, ha⟩).2 (g 0)) ((hfam ⟨b, hb⟩).2 (g 0)) h)
        exact endsCCW_or_endsCCW hω hg'
          ⟨rfl, ((hfam ⟨a, ha⟩).1 (g 0)).2⟩
          ⟨rfl, ((hfam ⟨b, hb⟩).1 (g 0)).2⟩ hga hab' hgb
      obtain ⟨q, hq, _⟩ := hQ.2.2.2.2
      exact exists_label_of_compact (slopeSet P) Q (isCompact_slopeSet P hP) hQ.1
        ⟨q, hq⟩ (fun r => G r ω (g 0)) g horder' htotal
  obtain ⟨r, hr⟩ := hex
  exact ⟨r, hr, fun s hs => isLabel_unique_of_retained hD hQ hret hs hr⟩

/-- **Local lemma**: under A2, for each fixed `r` with canonical family `G_r`,
almost surely at every root every retained ray with label `r` equals `G_r` at its root. -/
theorem ae_eq_of_isLabel (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (Q : Set (Plane →L[ℝ] ℝ)) (hQ : IsLabelSkeleton (slopeSet P) Q)
    (G : (Plane →L[ℝ] ℝ) → Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (hG : ∀ q ∈ Q, IsCanonicalFamily P (G q) q) {r : Plane →L[ℝ] ℝ}
    {Gr : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hGr : IsCanonicalFamily P Gr r) :
    ∀ᵐ ω ∂P, ∀ v : ℤ × ℤ, ∀ g ∈ rays ω v, IsRetained (slopeSet P) G ω g →
      IsLabel (slopeSet P) Q G ω g r → g = Gr ω v := by
  classical
  obtain ⟨μ, hμ, _, _⟩ := exists_isShapeNorm_of_assumptionA2 P hP
  have hD : ∀ a ∈ slopeSet P, IsSupporting μ a := by
    rintro a ⟨H, hH⟩
    exact isSupporting_of_isCanonicalFamily P hP μ hμ hH
  have hne : ∀ a ∈ slopeSet P, a ≠ 0 := by
    intro a ha he
    have hn := slopeNormal_ne_zero_of_supporting (hD a ha)
    apply hn
    rw [he]
    apply Complex.ext <;> simp [slopeNormal]
  obtain ⟨q, hq, hqr, _⟩ := exists_mem_skeleton_ne_pair hQ hne r r
  have hr : r ∈ slopeSet P := ⟨Gr, hGr⟩
  have hcompact := isCompact_slopeSet P hP
  have : Countable Q := hQ.2.1.to_subtype
  have hrays : ∀ᵐ ω ∂P, ∀ a : Q, ∀ x : ℤ × ℤ, G a ω x ∈ rays ω x :=
    ae_all_iff.mpr fun a => (hG a a.2).1.2.1
  have heq : ∀ᵐ ω ∂P, r ∈ Q → ∀ x : ℤ × ℤ, G r ω x = Gr ω x := by
    by_cases hrQ : r ∈ Q
    · exact (ae_eq_of_isCanonicalFamily P hP (hG r hrQ) hGr).mono fun _ h _ => h
    · exact Filter.Eventually.of_forall fun _ h => (hrQ h).elim
  have hleft : ∀ᵐ ω ∂P, ∀ g ∈ rays ω (g 0), IsRetained (slopeSet P) G ω g →
      IsLabel (slopeSet P) Q G ω g r → ¬ EndsCCW (G q ω (g 0)) g (Gr ω (g 0)) := by
    rcases exists_left_sequence_or_gap hcompact hD hQ hq hr hqr with
      ⟨s, hs, hm, hl⟩ | ⟨a, hgap, hqa⟩
    · have hc := ae_tendsto_of_monotone P hP s r (fun n => hQ.1 (hs n).1)
        (Or.inl fun n => Or.inr (Or.inr (hm n))) hl
        (fun n => G (s n)) Gr (fun n => hG (s n) (hs n).1) hGr
      filter_upwards [hc, hrays, hGr.1.2.1, ae_isMetricConfig P hP]
        with ω hcω hraysω hGrω hω
      intro g hg _ hlabel
      exact not_endsCCW_of_left_sequence hω hg (hraysω ⟨q, hq⟩ (g 0))
        (hGrω (g 0)) hs hq (fun n => hraysω ⟨s n, (hs n).1⟩ (g 0))
        (hcω.1 (g 0)) hlabel
    · filter_upwards [heq] with ω heqω
      intro g _ hret hlabel
      have hrQ := (hQ.2.2.2.1 a r hgap).2
      simpa only [heqω hrQ (g 0)] using
        not_endsCCW_of_left_gap hQ hq hgap hqa hret hlabel
  have hright : ∀ᵐ ω ∂P, ∀ g ∈ rays ω (g 0), IsRetained (slopeSet P) G ω g →
      IsLabel (slopeSet P) Q G ω g r → ¬ EndsCCW (G q ω (g 0)) (Gr ω (g 0)) g := by
    rcases exists_right_sequence_or_gap hcompact hD hQ hq hr hqr with
      ⟨s, hs, hm, hl⟩ | ⟨b, hgap, hrb⟩
    · have hc := ae_tendsto_of_monotone P hP s r (fun n => hQ.1 (hs n).1)
        (Or.inr fun n => Or.inr (Or.inr (hm n))) hl
        (fun n => G (s n)) Gr (fun n => hG (s n) (hs n).1) hGr
      filter_upwards [hc, hrays, hGr.1.2.1, ae_isMetricConfig P hP]
        with ω hcω hraysω hGrω hω
      intro g hg _ hlabel
      exact not_endsCCW_of_right_sequence hω hg (hraysω ⟨q, hq⟩ (g 0))
        (hGrω (g 0)) hs hq (fun n => hraysω ⟨s n, (hs n).1⟩ (g 0))
        (hcω.1 (g 0)) hlabel
    · filter_upwards [heq] with ω heqω
      intro g _ hret hlabel
      have hrQ := (hQ.2.2.2.1 r b hgap).1
      simpa only [heqω hrQ (g 0)] using
        not_endsCCW_of_right_gap hQ hq hgap hrb hret hlabel
  have horders : ∀ᵐ ω ∂P, ∀ a b : Q, ∀ x : ℤ × ℤ,
      EndsCCW (G a ω x) (G q ω x) (G b ω x) ↔ SlopeCCW a q b :=
    ae_all_iff.mpr fun a => ae_all_iff.mpr fun b =>
      ae_endsCCW_iff_slopeCCW P hP (hG a a.2) (hG q hq) (hG b b.2)
  filter_upwards [hleft, hright, hrays, hGr.1.2.1, horders,
    ae_not_coalesce_of_slopes_ne (hG q hq) hGr hqr, ae_isMetricConfig P hP]
    with ω hleftω hrightω hraysω hGrω hordersω hdistinctω hω
  intro v g hg hret hlabel
  have hg' : g ∈ rays ω (g 0) := ⟨rfl, hg.2⟩
  have hqray := hraysω ⟨q, hq⟩ (g 0)
  have hrray := hGrω (g 0)
  have hgq : g ≠ G q ω (g 0) := by
    intro h
    have hlabelq : IsLabel (slopeSet P) Q G ω (G q ω (g 0)) q := by
      refine ⟨hQ.1 hq, ?_⟩
      intro a ha b hb hs
      rw [hqray.1]
      exact (hordersω ⟨a, ha⟩ ⟨b, hb⟩ (g 0)).mpr hs
    have hlabelq' : IsLabel (slopeSet P) Q G ω g q := by
      simpa only [← h] using hlabelq
    exact hqr (isLabel_unique_of_retained hD hQ hret hlabelq' hlabel)
  by_contra hgr
  have hgr' : g ≠ Gr ω (g 0) := by simpa only [hg.1] using hgr
  have hqg : ¬ Coalesce (G q ω (g 0)) g := by
    intro hc
    exact hgq (eq_of_coalesce_of_mem_rays hω hqray hg' hc).symm
  have hgrc : ¬ Coalesce g (Gr ω (g 0)) := by
    intro hc
    exact hgr' (eq_of_coalesce_of_mem_rays hω hg' hrray hc)
  rcases endsCCW_or_endsCCW hω ⟨rfl, hqray.2⟩ hg' ⟨rfl, hrray.2⟩
      hqg hgrc (hdistinctω (g 0) (g 0)) with ho | ho
  · exact hleftω g hg' hret hlabel ho
  · exact hrightω g hg' hret hlabel ho

/-- **Finite envelope** (pathwise): on the metric event,
let `h s` (`s ∈ S`) be rays with Busemann functions `B s`, let `a, b ∈ S`, and suppose every other `h s` has
its end strictly counterclockwise between `h b` and `h a`. Then every ray `g` whose end lies strictly
between `h a` and `h b` satisfies `min(B_a, B_b) − (T + L_S) ≤ B_g ≤ max(B_a, B_b) + (T − U_S)`, with
`U_S = max_{s ∈ S} B_s`, `L_S = min_{s ∈ S} B_s`. -/
theorem busemann_between_le {ω : Config} (hω : IsMetricConfig ω) (S : Finset (Plane →L[ℝ] ℝ))
    (h : (Plane →L[ℝ] ℝ) → ℕ → ℤ × ℤ) (hh : ∀ s ∈ S, h s ∈ rays ω (h s 0))
    (B : (Plane →L[ℝ] ℝ) → ℤ × ℤ → ℤ × ℤ → ℝ) (hB : ∀ s ∈ S, IsBusemann ω (h s) (B s))
    {a b : Plane →L[ℝ] ℝ} (ha : a ∈ S) (hb : b ∈ S)
    (hout : ∀ s ∈ S, s ≠ a → s ≠ b → EndsCCW (h b) (h s) (h a))
    {g : ℕ → ℤ × ℤ} (hg : g ∈ rays ω (g 0)) (hbetween : EndsCCW (h a) g (h b))
    {Bg : ℤ × ℤ → ℤ × ℤ → ℝ} (hBg : IsBusemann ω g Bg) (x y : ℤ × ℤ) :
    min (B a x y) (B b x y) - ((passageTime ω x y : ℝ) + S.inf' ⟨a, ha⟩ (fun s => B s x y)) ≤
        Bg x y ∧
      Bg x y ≤ max (B a x y) (B b x y) + ((passageTime ω x y : ℝ) - S.sup' ⟨a, ha⟩ (fun s => B s x y)) := by
  constructor
  · let L : ℝ := S.inf' ⟨a, ha⟩ (fun s => B s x y)
    let V : ℝ := S.sup' ⟨a, ha⟩ (fun s => B s y x)
    have hV : -L ≤ V := by
      obtain ⟨s, hs, hsL⟩ := Finset.exists_mem_eq_inf' ⟨a, ha⟩ (fun s => B s x y)
      have hval : -L ≤ B s y x := by
        rw [isBusemann_antisymm (hB s hs) x y]
        dsimp [L]
        rw [← hsL]
      dsimp [V]
      exact Finset.le_sup'_of_le (fun s => B s y x) hs hval
    have hmax : max (B a y x) (B b y x) = -min (B a x y) (B b x y) := by
      rw [isBusemann_antisymm (hB a ha) x y, isBusemann_antisymm (hB b hb) x y]
      exact max_neg_neg _ _
    have htime : (passageTime ω y x : ℝ) = (passageTime ω x y : ℝ) := by
      exact_mod_cast AhlbergHoffman.Shape.passageTime_symm ω y x
    have hupRev := busemann_between_upper hω S h hh B hB ha hb hout hg hbetween hBg y x
    rw [isBusemann_antisymm hBg x y, hmax, htime] at hupRev
    dsimp [L, V] at hV
    linarith
  · exact busemann_between_upper hω S h hh B hB ha hb hout hg hbetween hBg x y

/-- **Finite subsets `S_ε`** (deterministic): for a compact `D ⊆ 𝒮` containing the endpoints of every `I_p`, a label skeleton `Q`, a finite
`F ⊆ Q` and `ε > 0`, there is a finite `S ⊆ Q` containing `F` whose maxima approximate `μ` within `ε|z|` and
such that every pair `a, b` consecutive in `S` either bounds a component of `𝒮 \ D` or spans an arc all of
whose supporting functionals are within `ε` of `a` and of `b`. -/
theorem exists_finite_net (μ : PlaneNorm) {D Q : Set (Plane →L[ℝ] ℝ)} (hDc : IsCompact D)
    (hDs : D ⊆ {r | IsSupporting μ r})
    (hext : ∀ p : Plane, μ.1 p = 1 → (supportSet μ p).extremePoints ℝ ⊆ D)
    (hQ : IsLabelSkeleton D Q) (F : Finset (Plane →L[ℝ] ℝ)) (hF : (F : Set (Plane →L[ℝ] ℝ)) ⊆ Q)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Finset (Plane →L[ℝ] ℝ), (S : Set (Plane →L[ℝ] ℝ)) ⊆ Q ∧ F ⊆ S ∧
      (∀ z : Plane, ∃ s ∈ S, μ.1 z - ε * ‖z‖ ≤ s z) ∧
      ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (∀ c ∈ S, ¬ SlopeCCW a c b) →
        IsGap D a b ∨ ∀ r : Plane →L[ℝ] ℝ, IsSupporting μ r → SlopeCCW a r b →
          ‖r - a‖ ≤ ε ∧ ‖r - b‖ ≤ ε := by
  classical
  obtain ⟨q, hqQ, _⟩ := hQ.2.2.2.2
  have hqD : q ∈ D := hQ.1 hqQ
  have hq : IsSupporting μ q := hDs hqD
  obtain ⟨η, hη, hangleMod⟩ := exists_slope_angle_coordinate_modulus μ (q := q) hε
  let δ : ℝ := η / 4
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδsmall : δ < η := by dsimp [δ]; linarith
  have h3δsmall : 3 * δ < η := by dsimp [δ]; linarith
  obtain ⟨U, hUT, hCFU, hzeroU, hUnet, hUgap⟩ :=
    exists_finset_slope_angle_mesh μ hDc hDs hQ F hF hδ q hqQ
  let T : Set ℝ := slopeAngleCover q Q
  let L : ℝ → Plane →L[ℝ] ℝ := fun t =>
    if ht : t ∈ T then (slopeAngleDecode q Q hqQ t ht).1 else q
  have hLQ : ∀ t, L t ∈ Q := by
    intro t
    dsimp [L]
    split
    · exact slopeAngleDecode_mem q Q hqQ t ‹t ∈ T›
    · exact hqQ
  have hLangle (t : ℝ) (ht : t ∈ T) (ht0 : t ≠ 0) : slopeAngle q (L t) = t := by
    dsimp [L]
    rw [dite_eq_left ht]
    exact slopeAngleDecode_angle q Q hqQ t ht ht0
  have hLphase (t : ℝ) (ht : t ∈ T) :
      slopeAnglePhase t = slopeTurn q (L t) := by
    dsimp [L]
    rw [dite_eq_left ht]
    exact slopeAngleDecode_phase hDs hQ.1 q hqQ hq t ht
  have hLzero : L 0 = q := by
    have h0T : (0 : ℝ) ∈ T := Or.inr (mem_singleton 0)
    dsimp [L]
    rw [dite_eq_left h0T]
    simp [slopeAngleDecode]
  let S : Finset (Plane →L[ℝ] ℝ) := F ∪ U.image L
  have hSsub : (S : Set (Plane →L[ℝ] ℝ)) ⊆ Q := by
    intro s hs
    rcases Finset.mem_union.mp hs with hs | hs
    · exact hF hs
    · rcases Finset.mem_image.mp hs with ⟨t, htU, rfl⟩
      exact hLQ t
  have hFS : F ⊆ S := fun s hs => Finset.mem_union.mpr (Or.inl hs)
  have hqS : q ∈ S := by
    have hqV : q ∈ U.image L := Finset.mem_image.mpr ⟨0, hzeroU, hLzero⟩
    exact Finset.mem_union.mpr (Or.inr hqV)
  have hcoordS : ∀ s ∈ S, s ≠ q → slopeAngle q s ∈ U := by
    intro s hs hsq
    rcases Finset.mem_union.mp hs with hsF | hsV
    · have hangle := slopeAngle_mem (q := q) (hDs (hQ.1 (hF hsF)))
      have hcf : slopeAngle q s ∈ insert 0 (insert (2 * Real.pi) (F.image (slopeAngle q))) := by
        apply Finset.mem_insert.mpr
        right
        apply Finset.mem_insert.mpr
        right
        exact Finset.mem_image.mpr ⟨s, hsF, rfl⟩
      exact hCFU hcf
    · rcases Finset.mem_image.mp hsV with ⟨t, htU, hts⟩
      have htT : t ∈ T := hUT htU
      have hLtne : L t ≠ q := by
        intro hLq
        apply hsq
        exact hts.symm.trans hLq
      have ht0 : t ≠ 0 := by
        intro htzero
        apply hLtne
        calc
          L t = L 0 := congrArg L htzero
          _ = q := hLzero
      have hangle := hLangle t htT ht0
      rw [← hts, hangle]
      exact htU
  have hSnet : ∀ d ∈ D, ∃ s ∈ S, dist d s < ε := by
    intro d hd
    let t := slopeAngle q d
    have htK : t ∈ closure (slopeAngleCover q D) :=
      subset_closure (Or.inl ⟨d, hd, rfl⟩)
    obtain ⟨u, huU, hdist⟩ := hUnet t htK
    have huT : u ∈ T := hUT huU
    have huSup : IsSupporting μ (L u) := hDs (hQ.1 (hLQ u))
    have htIcc : t ∈ Icc 0 (2 * Real.pi) :=
      Ioc_subset_Icc_self (slopeAngle_mem (q := q) (hDs hd))
    have huIcc : u ∈ Icc 0 (2 * Real.pi) :=
      slopeAngleCover_bounded (q := q) (fun r hr => hDs (hQ.1 hr)) huT
    have hphaseT : slopeAnglePhase t = slopeTurn q d :=
      slopeAnglePhase_eq_turn (q := q) (hDs hd)
    have habs : |t - u| < η := by
      have hdist' : |t - u| < δ := by simpa [Real.dist_eq] using hdist
      exact lt_trans hdist' hδsmall
    have hclose := hangleMod d (L u) (hDs hd) huSup t u htIcc huIcc
      hphaseT (hLphase u huT) habs
    refine ⟨L u, Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨u, huU, rfl⟩)), ?_⟩
    simpa [dist_eq_norm] using hclose
  have happrox := exists_slope_approx_of_net μ hext hSnet
  have hTbound : T ⊆ Icc 0 (2 * Real.pi) :=
    slopeAngleCover_bounded (q := q) (fun r hr => hDs (hQ.1 hr))
  have hTsubK : T ⊆ closure (slopeAngleCover q D) := by
    intro t ht
    rcases ht with ⟨r, hrQ, rfl⟩ | hzero
    · exact subset_closure (Or.inl ⟨r, hQ.1 hrQ, rfl⟩)
    · simp only [mem_singleton_iff] at hzero
      subst t
      exact subset_closure (Or.inr rfl)
  have hKcompact : IsCompact (closure (slopeAngleCover q D)) :=
    isCompact_slopeAngleClosure (q := q) hDs
  have hUsubK : (U : Set ℝ) ⊆ closure (slopeAngleCover q D) :=
    fun _ hu => hTsubK (hUT hu)
  have hUnetAbs : ∀ t ∈ closure (slopeAngleCover q D),
      ∃ u ∈ U, |t - u| < δ := by
    intro t ht
    obtain ⟨u, huU, hdist⟩ := hUnet t ht
    refine ⟨u, huU, ?_⟩
    simpa [Real.dist_eq] using hdist
  refine ⟨S, hSsub, hFS, happrox, ?_⟩
  intro a ha b hb hab hconsec
  let x := slopeArcStartCoord q a
  let y := slopeArcEndCoord q b
  have haSup : IsSupporting μ a := hDs (hQ.1 (hSsub ha))
  have hbSup : IsSupporting μ b := hDs (hQ.1 (hSsub hb))
  have hxU : x ∈ U := by
    by_cases haq : a = q
    · simp [x, slopeArcStartCoord, haq, hzeroU]
    · simpa [x, slopeArcStartCoord, haq] using hcoordS a ha haq
  have h2piU : (2 * Real.pi : ℝ) ∈ U := hCFU (by simp)
  have hyU : y ∈ U := by
    by_cases hbq : b = q
    · simp [y, slopeArcEndCoord, hbq, h2piU]
    · simpa [y, slopeArcEndCoord, hbq] using hcoordS b hb hbq
  have hxy : x < y := by
    by_cases haq : a = q
    · have hbq : b ≠ q := by intro he; exact hab (haq.trans he.symm)
      have hpos := (slopeAngle_mem (q := q) hbSup).1
      simpa [x, y, slopeArcStartCoord, slopeArcEndCoord, haq, hbq] using hpos
    · by_cases hbq : b = q
      · have htop := slopeAngle_ne_two_pi hq haSup haq
        simpa [x, y, slopeArcStartCoord, slopeArcEndCoord, haq, hbq] using htop
      · have hangleNe : slopeAngle q a ≠ slopeAngle q b := by
          intro he
          exact hab (slopeAngle_injective haSup hbSup he)
        rcases lt_or_gt_of_ne hangleNe with hlt | hgt
        · simpa [x, y, slopeArcStartCoord, slopeArcEndCoord, haq, hbq] using hlt
        · have htaTop : slopeAngle q a < 2 * Real.pi := slopeAngle_ne_two_pi hq haSup haq
          have hcyc : cyclicAngle (slopeAngle q a) (slopeAngle q q) (slopeAngle q b) := by
            rw [(slopeAngle_eq_two_pi_iff hq hq).2 rfl]
            exact Or.inr (Or.inr ⟨hgt, htaTop⟩)
          have harc : SlopeCCW a q b :=
            (slopeCCW_iff_cyclic_slopeAngle (q := q) haSup hq hbSup).2 hcyc
          exact False.elim (hconsec q hqS harc)
  have hUconsec : ∀ t ∈ U, ¬ (x < t ∧ t < y) := by
    intro t htU hbetween
    have htT : t ∈ T := hUT htU
    have hxnonneg : 0 ≤ x := by
      by_cases haq : a = q
      · simp [x, slopeArcStartCoord, haq]
      · simpa [x, slopeArcStartCoord, haq] using
          (Ioc_subset_Icc_self (slopeAngle_mem (q := q) haSup)).1
    have ht0 : t ≠ 0 := ne_of_gt (lt_of_le_of_lt hxnonneg hbetween.1)
    let c := L t
    have htcS : c ∈ S := Finset.mem_union.mpr
      (Or.inr (Finset.mem_image.mpr ⟨t, htU, rfl⟩))
    have hangleC : slopeAngle q c = t := hLangle t htT ht0
    have hcSup : IsSupporting μ c := hDs (hQ.1 (hLQ t))
    have harc : SlopeCCW a c b := by
      apply (slopeCCW_iff_slopeArcCoord hq haSup hcSup hbSup hab hxy).2
      exact ⟨by simpa [x, hangleC] using hbetween.1,
        by simpa [y, hangleC] using hbetween.2⟩
    exact hconsec c htcS harc
  by_cases hgap : IsGap D a b
  · exact Or.inl hgap
  · right
    have hDwit : ∃ d ∈ D, SlopeCCW a d b := by
      by_contra hnone
      apply hgap
      refine ⟨hQ.1 (hSsub ha), hQ.1 (hSsub hb), hab, ?_⟩
      intro d hd harc
      exact hnone ⟨d, hd, harc⟩
    obtain ⟨d, hdD, hdarc⟩ := hDwit
    have hdcoord :=
      (slopeCCW_iff_slopeArcCoord hq haSup (hDs hdD) hbSup hab hxy).mp hdarc
    have hdK : slopeAngle q d ∈ closure (slopeAngleCover q D) :=
      subset_closure (Or.inl ⟨d, hdD, rfl⟩)
    have hinter : ∃ t ∈ closure (slopeAngleCover q D), x < t ∧ t < y :=
      ⟨slopeAngle q d, hdK, by simpa [x, y] using hdcoord⟩
    have hwidth := interval_length_le_of_no_large_gap hKcompact hδ hUsubK
      hUnetAbs hUgap hxU hyU hUconsec hinter
    intro r hr harc
    have hrSup : IsSupporting μ r := hr
    have hcoord := (slopeCCW_iff_slopeArcCoord hq haSup hrSup hbSup hab hxy).mp harc
    have hrAngle : slopeAngle q r ∈ Ioc 0 (2 * Real.pi) := slopeAngle_mem (q := q) hrSup
    have hphaseR : slopeAnglePhase (slopeAngle q r) = slopeTurn q r :=
      slopeAnglePhase_eq_turn (q := q) hrSup
    have hphaseA : slopeAnglePhase x = slopeTurn q a := by
      by_cases haq : a = q
      · subst a
        simp [x, slopeArcStartCoord, slopeAnglePhase_zero, slopeTurn_self hq]
      · have hx : x = slopeAngle q a := by simp [x, slopeArcStartCoord, haq]
        rw [hx]
        exact slopeAnglePhase_eq_turn (q := q) haSup
    have hphaseB : slopeAnglePhase y = slopeTurn q b := by
      by_cases hbq : b = q
      · subst b
        simp [y, slopeArcEndCoord, slopeAnglePhase_two_pi, slopeTurn_self hq]
      · have hy : y = slopeAngle q b := by simp [y, slopeArcEndCoord, hbq]
        rw [hy]
        exact slopeAnglePhase_eq_turn (q := q) hbSup
    have hxIcc : x ∈ Icc 0 (2 * Real.pi) := by
      by_cases haq : a = q
      · simp [x, slopeArcStartCoord, haq]; positivity
      · simpa [x, slopeArcStartCoord, haq] using
          Ioc_subset_Icc_self (slopeAngle_mem (q := q) haSup)
    have hyIcc : y ∈ Icc 0 (2 * Real.pi) := by
      by_cases hbq : b = q
      · simp [y, slopeArcEndCoord, hbq]; positivity
      · simpa [y, slopeArcEndCoord, hbq] using
          Ioc_subset_Icc_self (slopeAngle_mem (q := q) hbSup)
    have hleft : |slopeAngle q r - x| < η := by
      have hle : slopeAngle q r - x ≤ y - x := by linarith [hcoord.2]
      have hstrict : slopeAngle q r - x < η := lt_of_le_of_lt hle
        (lt_of_le_of_lt hwidth h3δsmall)
      rw [abs_of_pos (by linarith [hcoord.1])]
      exact hstrict
    have hright : |slopeAngle q r - y| < η := by
      have hle : y - slopeAngle q r ≤ y - x := by linarith [hcoord.1]
      have hstrict : y - slopeAngle q r < η := lt_of_le_of_lt hle
        (lt_of_le_of_lt hwidth h3δsmall)
      rw [abs_of_neg (by linarith [hcoord.2])]
      linarith
    have hcloseA := hangleMod r a hrSup haSup (slopeAngle q r) x
      (Ioc_subset_Icc_self hrAngle) hxIcc hphaseR hphaseA hleft
    have hcloseB := hangleMod r b hrSup hbSup (slopeAngle q r) y
      (Ioc_subset_Icc_self hrAngle) hyIcc hphaseR hphaseB hright
    exact ⟨hcloseA.le, hcloseB.le⟩

/-- **Uniform Busemann linearity**: under A2,
almost surely, for each test root `x`, Busemann linearity to the label holds uniformly over retained rays. -/
theorem ae_retained_uniform (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (Q : Set (Plane →L[ℝ] ℝ)) (hQ : IsLabelSkeleton (slopeSet P) Q)
    (G : (Plane →L[ℝ] ℝ) → Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (hG : ∀ q ∈ Q, IsCanonicalFamily P (G q) q) :
    ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, ∀ ε : ℝ, 0 < ε → ∃ N : ℝ, ∀ v : ℤ × ℤ, ∀ g ∈ rays ω v,
      IsRetained (slopeSet P) G ω g → ∃ B : ℤ × ℤ → ℤ × ℤ → ℝ, IsBusemann ω g B ∧
        ∀ r : Plane →L[ℝ] ℝ, IsLabel (slopeSet P) Q G ω g r → ∀ z : ℤ × ℤ,
          N ≤ ‖toPlane z‖ → |B x (x + z) - r (toPlane z)| ≤ ε * ‖toPlane z‖ := by
  classical
  obtain ⟨μ, hμ, _, _⟩ := exists_isShapeNorm_of_assumptionA2 P hP
  have hD : ∀ r ∈ slopeSet P, IsSupporting μ r := by
    rintro r ⟨H, hH⟩
    exact isSupporting_of_isCanonicalFamily P hP μ hμ hH
  have hne : ∀ r ∈ slopeSet P, r ≠ 0 := by
    intro r hr he
    have hn := slopeNormal_ne_zero_of_supporting (hD r hr)
    apply hn
    rw [he]
    apply Complex.ext <;> simp [slopeNormal]
  obtain ⟨p, hp, _⟩ := hQ.2.2.2.2
  obtain ⟨q, hq, hqp, _⟩ := exists_mem_skeleton_ne_pair hQ hne p p
  let F : Finset (Plane →L[ℝ] ℝ) := {p, q}
  have hF : (F : Set (Plane →L[ℝ] ℝ)) ⊆ Q := by
    intro s hs
    rcases Finset.mem_insert.mp hs with rfl | hs
    · exact hp
    · exact (Finset.mem_singleton.mp hs) ▸ hq
  have : Countable Q := hQ.2.1.to_subtype
  have horders : ∀ᵐ ω ∂P, ∀ a b c : Q, ∀ v : ℤ × ℤ,
      EndsCCW (G a ω v) (G b ω v) (G c ω v) ↔ SlopeCCW a b c :=
    ae_all_iff.mpr fun a => ae_all_iff.mpr fun b => ae_all_iff.mpr fun c =>
      ae_endsCCW_iff_slopeCCW P hP (hG a a.2) (hG b b.2) (hG c c.2)
  have hfams : ∀ᵐ ω ∂P, ∀ s : Q,
      (∀ v : ℤ × ℤ, G s ω v ∈ rays ω v) ∧
      (∀ v w : ℤ × ℤ, Coalesce (G s ω v) (G s ω w)) ∧
      BusemannLinearTo ω (G s ω 0) s :=
    ae_all_iff.mpr fun s => (hG s s.2).1.2.1.and
      ((hG s s.2).1.2.2.2.and (hG s s.2).2)
  have hlocal : ∀ᵐ ω ∂P, ∀ s : Q, ∀ v : ℤ × ℤ, ∀ g ∈ rays ω v,
      IsRetained (slopeSet P) G ω g → IsLabel (slopeSet P) Q G ω g s →
        g = G s ω v :=
    ae_all_iff.mpr fun s => ae_eq_of_isLabel P hP Q hQ G hG (hG s s.2)
  filter_upwards [horders, hfams, hlocal,
    ae_forall_root_tendsto_of_isShapeNorm hP.ergodic.1 hμ, ae_isMetricConfig P hP]
    with ω horder hfam hloc hshape hω
  let B : (Plane →L[ℝ] ℝ) → ℤ × ℤ → ℤ × ℤ → ℝ := fun s x y =>
    limUnder atTop (fun n : ℕ =>
      (passageTime ω x (G s ω 0 n) : ℝ) - (passageTime ω y (G s ω 0 n) : ℝ))
  have hB : ∀ s ∈ Q, (∀ v : ℤ × ℤ, IsBusemann ω (G s ω v) (B s)) ∧
      R418.AsympLinearTo (B s 0) s := by
    intro s hs
    obtain ⟨C, hC, hlin⟩ := (hfam ⟨s, hs⟩).2.2
    have he : B s = C := by
      funext x y
      exact (hC x y).limUnder_eq
    rw [he]
    exact ⟨fun v => R418.IsBusemann.of_coalesce hC ((hfam ⟨s, hs⟩).2.1 0 v), hlin⟩
  intro x ε hε
  let δ : ℝ := ε / 5
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨S, hSQ, hFS, hnet, hclose⟩ := exists_finite_net μ
    (isCompact_slopeSet P hP) (fun r hr => hD r hr)
    (extremePoints_supportSet_subset_slopeSet P hP μ hμ) hQ F hF hδ
  have hpS : p ∈ S := hFS (Finset.mem_insert_self _ _)
  have hqS : q ∈ S := hFS (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  obtain ⟨N, hN⟩ := exists_radius_shape_and_finite_asymptotes hshape S B
    (fun s hs => ⟨G s ω 0, (hB s (hSQ hs)).1 0⟩)
    (fun s hs => (hB s (hSQ hs)).2) x hδ
  refine ⟨N, ?_⟩
  intro v g hg hret
  obtain ⟨Bg, hBg⟩ := R418.exists_isBusemann ω hg.2
  refine ⟨Bg, hBg, ?_⟩
  intro r hr z hz
  obtain ⟨hT, hBerr⟩ := hN z hz
  by_cases hrS : r ∈ S
  · have he := hloc ⟨r, hSQ hrS⟩ v g hg hret hr
    have hBgr : Bg = B r := by
      apply R418.isBusemann_unique hBg
      rw [he]
      exact (hB r (hSQ hrS)).1 v
    rw [hBgr]
    exact (hBerr r hrS).trans (mul_le_mul_of_nonneg_right
      (by dsimp [δ]; linarith only [hε] : δ ≤ ε) (norm_nonneg _))
  · obtain ⟨a, ha, b, hb, hab, harb, hconsec, hout⟩ :=
      exists_consecutive_slope_bracket S (fun s hs => hD s (hQ.1 (hSQ hs)))
        hpS hqS hqp.symm (hD r hr.1) hrS
    have hnear : ‖r - a‖ ≤ δ ∧ ‖r - b‖ ≤ δ := by
      rcases hclose a ha b hb hab hconsec with hgap | hnear
      · exact (hgap.2.2.2 r hr.1 harb).elim
      · exact hnear r (hD r hr.1) harb
    have henvelope := busemann_between_le hω S (fun s => G s ω (g 0))
      (fun s hs => ⟨rfl, ((hfam ⟨s, hSQ hs⟩).1 (g 0)).2⟩) B
      (fun s hs => (hB s (hSQ hs)).1 (g 0)) ha hb
      (fun s hs hsa hsb =>
        (horder ⟨b, hSQ hb⟩ ⟨s, hSQ hs⟩ ⟨a, hSQ ha⟩ (g 0)).mpr
          (hout s hs hsa hsb))
      ⟨rfl, hg.2⟩ (hr.2 a (hSQ ha) b (hSQ hb) harb) hBg x (x + z)
    have hbound := finite_envelope_error_le μ S ⟨a, ha⟩
      (fun s => B s x (x + z)) (toPlane z) (passageTime ω x (x + z) : ℝ)
      (Bg x (x + z)) ha hb hnet hT hBerr hnear.1 hnear.2
      henvelope.1 henvelope.2
    calc
      |Bg x (x + z) - r (toPlane z)| ≤ 5 * δ * ‖toPlane z‖ := hbound
      _ = ε * ‖toPlane z‖ := by dsimp [δ]; ring

/-- **Realization of every slope**: under A2, almost surely
every `r ∈ D` is realized at every root by a retained ray Busemann-linear to `r`. -/
theorem ae_retained_realized (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (Q : Set (Plane →L[ℝ] ℝ)) (hQ : IsLabelSkeleton (slopeSet P) Q)
    (G : (Plane →L[ℝ] ℝ) → Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (hG : ∀ q ∈ Q, IsCanonicalFamily P (G q) q) :
    ∀ᵐ ω ∂P, ∀ r ∈ slopeSet P, ∀ x : ℤ × ℤ, ∃ g ∈ rays ω x, IsRetained (slopeSet P) G ω g ∧
      BusemannLinearTo ω g r := by
  classical
  have : Countable Q := hQ.2.1.to_subtype
  have horders : ∀ᵐ ω ∂P, ∀ a b c : Q, ∀ x : ℤ × ℤ,
      EndsCCW (G a ω x) (G b ω x) (G c ω x) ↔ SlopeCCW a b c :=
    ae_all_iff.mpr fun a => ae_all_iff.mpr fun b => ae_all_iff.mpr fun c =>
      ae_endsCCW_iff_slopeCCW P hP (hG a a.2) (hG b b.2) (hG c c.2)
  have hrays : ∀ᵐ ω ∂P, ∀ q : Q, ∀ x : ℤ × ℤ, G q ω x ∈ rays ω x :=
    ae_all_iff.mpr fun q => (hG q q.2).1.2.1
  filter_upwards [horders, hrays, ae_retained_uniform P hP Q hQ G hG,
    ae_isMetricConfig P hP] with ω horder hray huniform hω
  intro r hr x
  obtain ⟨g, hg, hret, hlabel⟩ := exists_retained_isLabel_of_skeleton hω hQ
    (fun q hq => hray ⟨q, hq⟩ x)
    (fun a ha b hb c hc => horder ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ x) hr
  obtain ⟨B, hB⟩ := R418.exists_isBusemann ω hg.2
  refine ⟨g, hg, hret, B, hB, ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := huniform 0 (ε / 2) (half_pos hε)
  obtain ⟨C, hC, hbound⟩ := hN x g hg hret
  have he : C = B := R418.isBusemann_unique hC hB
  filter_upwards [R418.tendsto_norm_toPlane_cofinite.eventually (eventually_ge_atTop N),
    R418.tendsto_norm_toPlane_cofinite.eventually (eventually_gt_atTop 0)] with z hz hn
  have herr := hbound r hlabel z hz
  rw [he, zero_add] at herr
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (div_nonneg (abs_nonneg _) (norm_nonneg _))]
  exact lt_of_le_of_lt ((div_le_iff₀ hn).mpr herr) (half_lt_self hε)

end AhlbergHoffman.A2.PartA
