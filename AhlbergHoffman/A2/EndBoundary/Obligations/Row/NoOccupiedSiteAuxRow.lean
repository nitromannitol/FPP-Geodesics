/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.EndBoundary.Obligations.Row.NoOccupiedSiteAux
public import AhlbergHoffman.A2.EndBoundary.Obligations.Row.TransverseEscape
public import AhlbergHoffman.A2.EndBoundary.Obligations.Row.Reciprocal
public import AhlbergHoffman.A2.EndBoundary.Obligations.Lines.OccupiedMeasurable

/-!
# The retained-site charge `X m` of `measure_isOccupied_eq_zero`

Retained sites of the row `iτ` (Part IV, Section 6) and the charge `X m`,
its measurability, and its divergence at a retained site.
-/

@[expose] public section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace AhlbergHoffman.A2.EndBoundary

/-- The row site `iτ` is *retained*: occupied, with direction in `U`, and no later occupied row site
has the same direction. -/
def noOccSite_Ret (d : Config → ℤ × ℤ → Plane) (τ : ℤ × ℤ) (U : Set Plane) (ω : Config) (i : ℤ) :
    Prop :=
  IsOccupied ω (i • τ) ∧ d ω (i • τ) ∈ U ∧
    ∀ l : ℤ, i < l → IsOccupied ω (l • τ) → d ω (l • τ) ≠ d ω (i • τ)

/-- The charge `X m` of the pair formed by the retained site `0` and its next retained site of the
same dyadic cell of depth `m`. -/
noncomputable def noOccSite_X (d : Config → ℤ × ℤ → Plane)
    (Bf : ℤ × ℤ → ℤ → Config → ℤ × ℤ → ℤ × ℤ → ℝ) (τ : ℤ × ℤ) (U : Set Plane)
    (κ : ℕ → Plane → ℕ) (m : ℕ) (ω : Config) : ℝ≥0∞ :=
  ∑' j : ℤ,
    {j : ℤ | noOccSite_Ret d τ U ω 0 ∧ noOccSite_Ret d τ U ω j ∧ 0 < j ∧
        κ m (d ω (j • τ)) = κ m (d ω ((0 : ℤ) • τ)) ∧
        ∀ l : ℤ, 0 < l → l < j → noOccSite_Ret d τ U ω l →
          κ m (d ω (l • τ)) ≠ κ m (d ω ((0 : ℤ) • τ))}.indicator
      (fun j => ∑ t ∈ Finset.Ico (0 : ℤ) j, ENNReal.ofReal
        (|Bf (j • τ) 1 ω (t • τ) ((t + 1) • τ) - Bf ((0 : ℤ) • τ) 1 ω (t • τ) ((t + 1) • τ)| +
          |Bf (j • τ) (-1) ω (t • τ) ((t + 1) • τ) -
            Bf ((0 : ℤ) • τ) (-1) ω (t • τ) ((t + 1) • τ)|)) j

theorem noOccSite_measurable_Ret (d : Config → ℤ × ℤ → Plane) (hdm : ∀ z, Measurable fun ω => d ω z)
    (τ : ℤ × ℤ) (U : Set Plane) (hUm : MeasurableSet U) (i : ℤ) :
    Measurable fun ω => noOccSite_Ret d τ U ω i := by
  unfold noOccSite_Ret
  refine Measurable.and (measurableSet_setOfPred.1 (measurableSet_isOccupied _))
    (Measurable.and (measurableSet_setOfPred.1 ((hdm _) hUm))
      (Measurable.forall fun l => Measurable.imp measurable_const (Measurable.imp
        (measurableSet_setOfPred.1 (measurableSet_isOccupied _)) ?_)))
  exact Measurable.not (measurableSet_setOfPred.1 (measurableSet_eq_fun (hdm _) (hdm _)))

theorem noOccSite_measurable_X (d : Config → ℤ × ℤ → Plane) (hdm : ∀ z, Measurable fun ω => d ω z)
    (Bf : ℤ × ℤ → ℤ → Config → ℤ × ℤ → ℤ × ℤ → ℝ) (hBm : ∀ z s x y, Measurable fun ω => Bf z s ω x y)
    (τ : ℤ × ℤ) (U : Set Plane) (hUm : MeasurableSet U) (κ : ℕ → Plane → ℕ)
    (hκm : ∀ m, Measurable (κ m)) (m : ℕ) : Measurable (noOccSite_X d Bf τ U κ m) := by
  unfold noOccSite_X
  refine Measurable.tsum fun j => ?_
  classical
  simp only [Set.indicator_apply, Set.mem_ofPred_eq]
  refine Measurable.ite ?_ ?_ measurable_const
  · refine measurableSet_setOfPred.2 ?_
    refine Measurable.and (noOccSite_measurable_Ret d hdm τ U hUm 0)
      (Measurable.and (noOccSite_measurable_Ret d hdm τ U hUm j) (Measurable.and measurable_const
        (Measurable.and ?_ (Measurable.forall fun l => Measurable.imp measurable_const
          (Measurable.imp measurable_const (Measurable.imp
            (noOccSite_measurable_Ret d hdm τ U hUm l) ?_))))))
    · exact measurableSet_setOfPred.1 (measurableSet_eq_fun ((hκm m).comp (hdm _))
        ((hκm m).comp (hdm _)))
    · exact Measurable.not (measurableSet_setOfPred.1 (measurableSet_eq_fun
        ((hκm m).comp (hdm _)) ((hκm m).comp (hdm _))))
  · refine Finset.measurable_sum _ fun t _ => ENNReal.measurable_ofReal.comp ?_
    exact (continuous_abs.measurable.comp ((hBm _ _ _ _).sub (hBm _ _ _ _))).add
      (continuous_abs.measurable.comp ((hBm _ _ _ _).sub (hBm _ _ _ _)))


theorem noOccSite_exists_least (R : ℤ → Prop) (h : ∃ j : ℤ, 0 < j ∧ R j) :
    ∃ j : ℤ, 0 < j ∧ R j ∧ ∀ l : ℤ, 0 < l → l < j → ¬ R l := by
  obtain ⟨lb, ⟨hlb0, hlbR⟩, hmin⟩ := Int.exists_least_of_bdd (P := fun z => 0 < z ∧ R z)
    ⟨0, fun z hz => hz.1.le⟩ h
  exact ⟨lb, hlb0, hlbR, fun l hl0 hlj hR => absurd (hmin l ⟨hl0, hR⟩) (not_le.2 hlj)⟩

/-- At a retained site of a shape configuration, the charges `X m` tend to infinity. -/
theorem noOccSite_tendsto_X (μ : PlaneNorm) (ω : Config) (hω : IsShapeConfig μ ω)
    (q : Config → ℤ × ℤ → ℤ → ℤ × ℤ) (d : Config → ℤ × ℤ → Plane)
    (Bf : ℤ × ℤ → ℤ → Config → ℤ × ℤ → ℤ × ℤ → ℝ) (τ : ℤ × ℤ) (U : Set Plane)
    (κ : ℕ → Plane → ℕ)
    (hql : ∀ o, IsOccupied ω o → q ω o 0 = o ∧ Function.Injective (q ω o) ∧
      IsBigeodesic ω (q ω o) ∧ ∃ hq : ∀ k, grid.Adj (q ω o k) (q ω o (k + 1)),
        HasBlockBounds ω (q ω o) hq)
    (hd : ∀ z : ℤ × ℤ, IsOccupied ω z → ∃ r₁ r₂ : Plane →L[ℝ] ℝ,
        dir (fun k : ℕ => q ω z k) = {d ω z} ∧ dir (fun k : ℕ => q ω z (-(k : ℤ))) = {-(d ω z)} ∧
        contactArc μ r₁ = {d ω z} ∧ contactArc μ r₂ = {-(d ω z)} ∧
        BusemannLinearTo ω (fun k : ℕ => q ω z k) r₁ ∧
        BusemannLinearTo ω (fun k : ℕ => q ω z (-(k : ℤ))) r₂)
    (hBb : ∀ (z : ℤ × ℤ) (s : ℤ), IsOccupied ω z → (s = 1 ∨ s = -1) →
      IsBusemann ω (fun k : ℕ => q ω z (s * k)) (Bf z s ω))
    (hnp : ∀ u ∈ U, ¬ ∃ c : ℝ, toPlane τ = c • u)
    (hs1 : ∀ (i : ℤ) (m : ℕ), noOccSite_Ret d τ U ω i →
      ∃ j : ℤ, i < j ∧ noOccSite_Ret d τ U ω j ∧ κ m (d ω (j • τ)) = κ m (d ω (i • τ)))
    (hs2 : ∀ i N : ℤ, noOccSite_Ret d τ U ω i → ∃ D : ℕ, ∀ m ≥ D, ∀ j : ℤ, i < j → j ≤ N →
      noOccSite_Ret d τ U ω j → κ m (d ω (j • τ)) ≠ κ m (d ω (i • τ)))
    (h0 : noOccSite_Ret d τ U ω 0) :
    Tendsto (fun m => noOccSite_X d Bf τ U κ m ω) atTop (𝓝 ∞) := by
  classical
  obtain ⟨hq0, hinj, hbi, hq, hbb⟩ := hql ((0 : ℤ) • τ) h0.1
  obtain ⟨r₁, r₂, -, -, hr₁, hr₂, hl₁, hl₂⟩ := hd ((0 : ℤ) • τ) h0.1
  have hBp : ∀ z, IsOccupied ω z → IsBusemann ω (fun k : ℕ => q ω z (k : ℤ)) (Bf z 1 ω) :=
    fun z hz => by simpa using hBb z 1 hz (Or.inl rfl)
  have hBm : ∀ z, IsOccupied ω z →
      IsBusemann ω (fun k : ℕ => q ω z (-(k : ℤ))) (Bf z (-1) ω) :=
    fun z hz => by simpa using hBb z (-1) hz (Or.inr rfl)
  have hesc := tendsto_excess_atTop_of_transverse μ ω hω (q ω ((0 : ℤ) • τ)) hq hinj hbi hbb
    (d ω ((0 : ℤ) • τ)) r₁ r₂ hr₁ hr₂ hl₁ hl₂ (Bf ((0 : ℤ) • τ) 1 ω) (Bf ((0 : ℤ) • τ) (-1) ω)
    (hBp _ h0.1) (hBm _ h0.1) τ (hnp _ h0.2.1)
  have hesc' : Tendsto (fun j : ℤ => Bf ((0 : ℤ) • τ) 1 ω (j • τ) ((0 : ℤ) • τ) +
      Bf ((0 : ℤ) • τ) (-1) ω (j • τ) ((0 : ℤ) • τ)) cofinite atTop := by
    have e : ∀ j : ℤ, (0 : ℤ) • τ + j • τ = j • τ := fun j => by simp
    simpa only [hq0, e] using hesc
  have hex : ∀ m : ℕ, ∃ j : ℤ, 0 < j ∧ noOccSite_Ret d τ U ω j ∧
      κ m (d ω (j • τ)) = κ m (d ω ((0 : ℤ) • τ)) ∧
      ∀ l : ℤ, 0 < l → l < j → noOccSite_Ret d τ U ω l →
        κ m (d ω (l • τ)) ≠ κ m (d ω ((0 : ℤ) • τ)) := by
    intro m
    obtain ⟨j, hj0, hjR, hjc⟩ := hs1 0 m h0
    obtain ⟨j', hj'0, ⟨hj'R, hj'c⟩, hmin⟩ := noOccSite_exists_least
      (fun j => noOccSite_Ret d τ U ω j ∧ κ m (d ω (j • τ)) = κ m (d ω ((0 : ℤ) • τ)))
      ⟨j, hj0, hjR, hjc⟩
    exact ⟨j', hj'0, hj'R, hj'c, fun l hl0 hlj hlR hlc => hmin l hl0 hlj ⟨hlR, hlc⟩⟩
  choose J hJ0 hJR hJc hJmin using hex
  have hJtop : Tendsto J atTop atTop := by
    refine tendsto_atTop.2 fun N => ?_
    obtain ⟨D, hD⟩ := hs2 0 N h0
    refine eventually_atTop.2 ⟨D, fun m hm => ?_⟩
    by_contra hlt
    exact hD m hm (J m) (hJ0 m) (not_le.1 hlt).le (hJR m) (hJc m)
  have hcof : Tendsto J atTop cofinite := hJtop.mono_right atTop_le_cofinite
  have hlow : ∀ m, ENNReal.ofReal (Bf ((0 : ℤ) • τ) 1 ω (J m • τ) ((0 : ℤ) • τ) +
      Bf ((0 : ℤ) • τ) (-1) ω (J m • τ) ((0 : ℤ) • τ)) ≤ noOccSite_X d Bf τ U κ m ω := by
    intro m
    obtain ⟨hq0', hinj', hbi', hq', hbb'⟩ := hql (J m • τ) (hJR m).1
    have hrec := excess_le_link_variation ω τ 0 (J m) (hJ0 m) (q ω ((0 : ℤ) • τ))
      (q ω (J m • τ)) hbi hbi' hq0 hq0' (Bf ((0 : ℤ) • τ) 1 ω) (Bf ((0 : ℤ) • τ) (-1) ω)
      (Bf (J m • τ) 1 ω) (Bf (J m • τ) (-1) ω) (hBp _ h0.1) (hBm _ h0.1)
      (hBp _ (hJR m).1) (hBm _ (hJR m).1)
    have hmem : J m ∈ {j : ℤ | noOccSite_Ret d τ U ω 0 ∧ noOccSite_Ret d τ U ω j ∧ 0 < j ∧
        κ m (d ω (j • τ)) = κ m (d ω ((0 : ℤ) • τ)) ∧
        ∀ l : ℤ, 0 < l → l < j → noOccSite_Ret d τ U ω l →
          κ m (d ω (l • τ)) ≠ κ m (d ω ((0 : ℤ) • τ))} :=
      ⟨h0, hJR m, hJ0 m, hJc m, hJmin m⟩
    unfold noOccSite_X
    refine le_trans ?_ (ENNReal.le_tsum (J m))
    rw [Set.indicator_of_mem hmem, ← ENNReal.ofReal_sum_of_nonneg
      (fun t _ => add_nonneg (abs_nonneg _) (abs_nonneg _))]
    exact ENNReal.ofReal_le_ofReal hrec.2
  have hten : Tendsto (fun m => ENNReal.ofReal (Bf ((0 : ℤ) • τ) 1 ω (J m • τ) ((0 : ℤ) • τ) +
      Bf ((0 : ℤ) • τ) (-1) ω (J m • τ) ((0 : ℤ) • τ))) atTop (𝓝 ∞) :=
    ENNReal.tendsto_ofReal_atTop.comp (hesc'.comp hcof)
  exact tendsto_nhds_top_mono hten (Eventually.of_forall hlow)

end AhlbergHoffman.A2.EndBoundary
