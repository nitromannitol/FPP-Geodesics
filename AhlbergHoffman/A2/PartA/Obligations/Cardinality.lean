/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core
public import AhlbergHoffman.A2.Surface.SlopeSet
public import AhlbergHoffman.A2.Surface.IsGap
public import Mathlib.SetTheory.Cardinal.Continuum
public import AhlbergHoffman.A2.PartA.Obligations.TheoremA
public import Mathlib.Topology.MetricSpace.Perfect
public import Mathlib.Analysis.Real.Cardinality
public import AhlbergHoffman.R418.Cshape.Main
public import AhlbergHoffman.A2.PartA.SkeletonAux
public import AhlbergHoffman.A2.PartA.CyclicOrderAux
public import AhlbergHoffman.A2.PartA.Obligations.Retained

/-!
# Ray cardinality in the two determined regimes
-/

@[expose] public section

open MeasureTheory Set

namespace AhlbergHoffman.A2.PartA

/-- **Lower bound**: under A2, almost surely every root has at least
`|D|` rays (every `r ∈ D` is realized at every root by the retained ray theorem, and distinct slopes need distinct
rays). -/
theorem ae_card_slopeSet_le (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P) :
    ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, Cardinal.mk (slopeSet P) ≤ Cardinal.mk (rays ω x) := by
  classical
  obtain ⟨Q, G, hQ, hG⟩ := exists_labelSkeleton_canonical P hP
  filter_upwards [ae_retained_realized P hP Q hQ G (fun q hq => hG q (hQ.1 hq))] with ω hω x
  choose g hg _ hlin using fun r : slopeSet P => hω r.1 r.2 x
  refine Cardinal.mk_le_of_injective (f := fun r => (⟨g r, hg r⟩ : rays ω x)) ?_
  intro r s h
  have h' : g r = g s := congrArg Subtype.val h
  refine Subtype.ext (slope_eq_of_busemannLinearTo_coalesce (hlin r) ?_ ⟨0, 0, fun _ => by rw [h']⟩)
  exact hlin s

/-- **Perfect-set step**: under A2, if `D` is uncountable it has the
cardinality of the continuum (`D` is compact). -/
theorem card_slopeSet_of_not_countable (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (hD : ¬ (slopeSet P).Countable) :
    Cardinal.mk (slopeSet P) = Cardinal.continuum := by
  have : ProperSpace (Plane →L[ℝ] ℝ) := FiniteDimensional.proper_real _
  have : SecondCountableTopology (Plane →L[ℝ] ℝ) := secondCountable_of_proper
  refine le_antisymm ?_ ?_
  · refine (Cardinal.mk_set_le _).trans ?_
    have hinj : Function.Injective fun r : Plane →L[ℝ] ℝ => (r Convex.e0, r Convex.e1) := by
      intro r s h
      simp only [Prod.mk.injEq] at h
      rw [R418.eq_linearOfPair r, R418.eq_linearOfPair s, h.1, h.2]
    refine (Cardinal.mk_le_of_injective hinj).trans ?_
    rw [Cardinal.mk_prod, Cardinal.mk_real, Cardinal.lift_id, Cardinal.continuum_mul_self]
  · obtain ⟨f, hfr, -, hfi⟩ :=
      (isCompact_slopeSet P hP).isClosed.exists_nat_bool_injection_of_not_countable hD
    have := Cardinal.mk_le_of_injective
      (f := fun x : ℕ → Bool => (⟨f x, hfr ⟨x, rfl⟩⟩ : slopeSet P))
      fun x y h => hfi (congrArg Subtype.val h)
    rw [Cardinal.mk_arrow, Cardinal.mk_bool, Cardinal.mk_nat] at this
    simpa [Cardinal.two_power_aleph0] using this

/-- **Upper bound**: the rays from a root are at most continuum many
(rays are nearest-neighbor step sequences). -/
theorem card_rays_le_continuum (ω : Config) (x : ℤ × ℤ) :
    Cardinal.mk (rays ω x) ≤ Cardinal.continuum := by
  refine (Cardinal.mk_set_le _).trans (le_of_eq ?_)
  rw [Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_eq_aleph0 (ℤ × ℤ),
    Cardinal.mk_nat, Cardinal.aleph0_power_aleph0]

/-- **Countable case**: under A2, if `D` is countable and almost
surely every complementary end interval `𝒪_J` is empty, then almost surely every root has exactly `|D|`
rays (every ray is retained, and labels are a bijection with `D`). -/
theorem ae_card_rays_of_countable (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (hD : (slopeSet P).Countable)
    (G : (Plane →L[ℝ] ℝ) → Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (hG : ∀ a b : Plane →L[ℝ] ℝ, IsGap (slopeSet P) a b →
      IsCanonicalFamily P (G a) a ∧ IsCanonicalFamily P (G b) b)
    (hempty : ∀ᵐ ω ∂P, ∀ a b : Plane →L[ℝ] ℝ, IsGap (slopeSet P) a b →
      ∀ x : ℤ × ℤ, ∀ g ∈ rays ω x, ¬ EndsCCW (G a ω x) g (G b ω x)) :
    ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, Cardinal.mk (rays ω x) = Cardinal.mk (slopeSet P) := by
  classical
  obtain ⟨Q, G', hQ, hG'⟩ := exists_labelSkeleton_canonical P hP
  have hG'Q : ∀ q ∈ Q, IsCanonicalFamily P (G' q) q := fun q hq => hG' q (hQ.1 hq)
  have : Countable Q := hQ.2.1.to_subtype
  have : Countable (slopeSet P) := hD.to_subtype
  -- transfer of the gap endpoints
  have hend : ∀ᵐ ω ∂P, ∀ a : Q, ∀ b : Plane →L[ℝ] ℝ,
      (IsGap (slopeSet P) a b ∨ IsGap (slopeSet P) b a) → ∀ x, G a ω x = G' a ω x := by
    refine ae_all_iff.mpr fun a => ?_
    by_cases h : ∃ b, IsGap (slopeSet P) a b ∨ IsGap (slopeSet P) b a
    · obtain ⟨b, hb | hb⟩ := h
      · filter_upwards [ae_eq_of_isCanonicalFamily P hP (hG a b hb).1 (hG'Q a a.2)] with ω h
        exact fun c _ => h
      · filter_upwards [ae_eq_of_isCanonicalFamily P hP (hG b a hb).2 (hG'Q a a.2)] with ω h
        exact fun c _ => h
    · exact Filter.Eventually.of_forall fun ω b hb => (h ⟨b, hb⟩).elim
  have hlab := ae_existsUnique_isLabel P hP Q hQ G' hG'Q
  have hloc : ∀ᵐ ω ∂P, ∀ r : slopeSet P, ∀ v : ℤ × ℤ, ∀ g ∈ rays ω v,
      IsRetained (slopeSet P) G' ω g → IsLabel (slopeSet P) Q G' ω g r → g = G' r ω v :=
    ae_all_iff.mpr fun r => ae_eq_of_isLabel P hP Q hQ G' hG'Q (hG' r r.2)
  have horders : ∀ᵐ ω ∂P, ∀ a b c : Q, ∀ x : ℤ × ℤ,
      EndsCCW (G' a ω x) (G' b ω x) (G' c ω x) ↔ SlopeCCW a b c :=
    ae_all_iff.mpr fun a => ae_all_iff.mpr fun b => ae_all_iff.mpr fun c =>
      ae_endsCCW_iff_slopeCCW P hP (hG'Q a a.2) (hG'Q b b.2) (hG'Q c c.2)
  have hrays : ∀ᵐ ω ∂P, ∀ q : Q, ∀ x : ℤ × ℤ, G' q ω x ∈ rays ω x :=
    ae_all_iff.mpr fun q => (hG'Q q q.2).1.2.1
  filter_upwards [hend, hempty, hlab, hloc, horders, hrays, ae_isMetricConfig P hP]
    with ω hend hemp hlab hloc horder hray hω x
  have hret : ∀ g ∈ rays ω x, IsRetained (slopeSet P) G' ω g := by
    intro g hg a b hab ho
    have hg' : g ∈ rays ω (g 0) := ⟨rfl, hg.2⟩
    obtain ⟨ha, hb⟩ := hQ.2.2.2.1 a b hab
    have e1 := hend ⟨a, ha⟩ b (Or.inl hab) (g 0)
    have e2 := hend ⟨b, hb⟩ a (Or.inr hab) (g 0)
    simp only at e1 e2
    rw [← e1, ← e2] at ho
    exact hemp a b hab (g 0) g hg' ho
  have hlabx : ∀ g : rays ω x, ∃ r : slopeSet P, IsLabel (slopeSet P) Q G' ω g.1 r := by
    intro g
    obtain ⟨r, hr, -⟩ := hlab x g.1 g.2 (hret g.1 g.2)
    exact ⟨⟨r, hr.1⟩, hr⟩
  choose ℓ hℓ using hlabx
  have hdet : ∀ (g : rays ω x) (r : slopeSet P), IsLabel (slopeSet P) Q G' ω g.1 r → r = ℓ g := by
    intro g r hr
    obtain ⟨s, -, hs⟩ := hlab x g.1 g.2 (hret g.1 g.2)
    have h1 := hs r hr
    have h2 := hs (ℓ g) (hℓ g)
    exact Subtype.ext (h1.trans h2.symm)
  refine le_antisymm ?_ ?_
  · refine Cardinal.mk_le_of_injective (f := ℓ) ?_
    intro g h hgh
    have h1 := hloc ⟨ℓ g, (ℓ g).2⟩ x g.1 g.2 (hret g.1 g.2) (hℓ g)
    have h2 := hloc ⟨ℓ g, (ℓ g).2⟩ x h.1 h.2 (hret h.1 h.2) (hgh ▸ hℓ h)
    exact Subtype.ext (h1.trans h2.symm)
  · have hex : ∀ r : slopeSet P, ∃ g : rays ω x, IsLabel (slopeSet P) Q G' ω g.1 r := by
      intro r
      obtain ⟨g, hg, -, hl⟩ := exists_retained_isLabel_of_skeleton hω hQ
        (fun q hq => hray ⟨q, hq⟩ x)
        (fun a ha b hb c hc => horder ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ x) r.2
      exact ⟨⟨g, hg⟩, hl⟩
    choose g hg using hex
    refine Cardinal.mk_le_of_injective (f := g) ?_
    intro r s h
    have h1 := hdet (g r) r (hg r)
    have h2 := hdet (g r) s (h ▸ hg s)
    exact h1.trans h2.symm

end AhlbergHoffman.A2.PartA
