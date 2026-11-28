/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.VarParamCovariance.DichotomySetupIntegral
public import AhlbergHoffman.A2.PartF.Route.VarParamCovariance.DichotomySetupNodes

/-!
# Affine interpolation across gaps

On a gap every edge derivative is constant. Thus the shifted speed is constant,
and its integral is affine. These deterministic lemmas extend covariance from
nodes to the full interval, preserving the interpolation coefficients.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology NNReal ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace VarParamCovarianceAux

/-- The derivative of an affine interpolation is constant in the open interval. -/
theorem deriv_eq_of_interpolation {f : ℝ → ℝ} {l r : ℝ}
    (hf : ∀ t ∈ Icc l r, f t = (r - t) / (r - l) * f l + (t - l) / (r - l) * f r)
    {t : ℝ} (ht : t ∈ Ioo l r) : deriv f t = (f r - f l) / (r - l) := by
  have heq : f =ᶠ[𝓝 t] fun v => (r * f l - l * f r) / (r - l) +
      ((f r - f l) / (r - l)) * v := by
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with v hv
    rw [hf v hv]
    field_simp
    ring
  rw [heq.deriv_eq]
  have hd := ((hasDerivAt_id t).const_mul ((f r - f l) / (r - l))).const_add
    ((r * f l - l * f r) / (r - l))
  simpa only [id, mul_one] using hd.deriv

/-- Integration of a constant speed on a subinterval gives affine interpolation. -/
theorem rParam_interpolation {L : Config → ℝ} {B : Config → ℝ → Cocycle}
    {ω : Config} {z : Vertex} {l r : ℝ}
    (hint : IntegrableOn (fun t => mShift B ω z t) (Ioc 0 (L ω)))
    (hl : 0 ≤ l) (hr : r ≤ L ω) (hlr : l < r)
    (hf : ∀ t ∈ Icc l r, ∀ x y, B ω t x y =
      (r - t) / (r - l) * B ω l x y + (t - l) / (r - l) * B ω r x y)
    {t : ℝ} (ht : t ∈ Icc l r) :
    rParam L B ω z t = (r - t) / (r - l) * rParam L B ω z l +
      (t - l) / (r - l) * rParam L B ω z r := by
  let m : ℝ := ∑' e : EdgeIndex, edgeCoeff (shiftEdge z e) *
    |(edgeValue (B ω r) e - edgeValue (B ω l) e) / (r - l)|
  have hm : ∀ v ∈ Ioo l r, mShift B ω z v = m := by
    intro v hv
    apply tsum_congr
    intro e
    simp only [edgeValue]
    rw [deriv_eq_of_interpolation (fun u hu => hf u hu e.1 (edgeHead e)) hv]
  have integral_eq : ∀ u ∈ Icc l r, ∫ v in l..u, mShift B ω z v = (u - l) * m := by
    intro u hu
    have hae : ∀ᵐ v ∂(volume : Measure ℝ), v ∈ uIoc l u → mShift B ω z v = m := by
      filter_upwards [(Set.countable_singleton r).ae_notMem (volume : Measure ℝ)] with v hv hvi
      rw [uIoc_of_le hu.1] at hvi
      exact hm v ⟨hvi.1, lt_of_le_of_ne (hvi.2.trans hu.2) (by simpa only [mem_singleton_iff] using hv)⟩
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const, smul_eq_mul]
  have hpiece : ∀ u ∈ Icc l r, rParam L B ω z u = rParam L B ω z l + (u - l) * m := by
    intro u hu
    have h0l : IntervalIntegrable (mShift B ω z) volume 0 l :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hl).mpr
        (hint.mono_set (Ioc_subset_Ioc le_rfl (hlr.le.trans hr)))
    have hlu : IntervalIntegrable (mShift B ω z) volume l u :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hu.1).mpr
        (hint.mono_set (Ioc_subset_Ioc hl (hu.2.trans hr)))
    have hh := intervalIntegral.integral_add_adjacent_intervals h0l hlu
    change (∫ v in (0 : ℝ)..u, mShift B ω z v) = _
    rw [← hh, integral_eq u hu]
    rfl
  rw [hpiece t ht, hpiece r ⟨hlr.le, le_rfl⟩]
  field_simp [(sub_pos.mpr hlr).ne']
  ring

/-- The nearest nodes have no node strictly between them. -/
theorem no_node_between_nearest {D : MarkedVarData} {C : Canon} {J : Chart} {O : OneSided}
    {ω : Config} {ρ : Slope} {t : ℝ}
    (hl : (varNodes C J O ω ρ ∩ Icc 0 t).Nonempty)
    (hr : (varNodes C J O ω ρ ∩ Icc t (D.L ω ρ)).Nonempty) :
    Ioo (tMinus C J O ω ρ t hl) (tPlus D C J O ω ρ t hr) ∩ varNodes C J O ω ρ = ∅ := by
  have hm := tMinus_mem C J O ω ρ t hl
  have hp := tPlus_mem D C J O ω ρ t hr
  apply eq_empty_iff_forall_notMem.mpr
  rintro u ⟨hu, huK⟩
  by_cases hut : u ≤ t
  · exact (not_le_of_gt hu.1) (le_tMinus C J O ω ρ t hl ⟨huK, hm.2.1.trans hu.1.le, hut⟩)
  · exact (not_le_of_gt hu.2) (tPlus_le D C J O ω ρ t hr
      ⟨huK, le_of_not_ge hut, hu.2.le.trans hp.2.2⟩)

/-- Increasing interval bijections mapping node sets map complementary intervals to complementary intervals. -/
theorem image_gap_of_bijOn {f : ℝ → ℝ} {K K' : Set ℝ} {L M l r : ℝ}
    (hb : BijOn f (Icc 0 L) (Icc 0 M)) (hs : StrictMonoOn f (Icc 0 L))
    (hK : K ⊆ Icc 0 L) (himage : f '' K = K')
    (hl : l ∈ Icc 0 L) (hr : r ∈ Icc 0 L) (hgap : Ioo l r ∩ K = ∅) :
    Ioo (f l) (f r) ⊆ Ioo 0 M \ K' := by
  intro u hu
  have hl' := hb.mapsTo hl
  have hr' := hb.mapsTo hr
  refine ⟨⟨hl'.1.trans_lt hu.1, hu.2.trans_le hr'.2⟩, ?_⟩
  intro huK
  rw [← himage] at huK
  obtain ⟨v, hv, rfl⟩ := huK
  have hlv : l < v := by
    by_contra hn
    exact (not_le_of_gt hu.1) (hs.monotoneOn (hK hv) hl (le_of_not_gt hn))
  have hvr : v < r := by
    by_contra hn
    exact (not_le_of_gt hu.2) (hs.monotoneOn hr (hK hv) (le_of_not_gt hn))
  have hh : v ∈ Ioo l r ∩ K := ⟨⟨hlv, hvr⟩, hv⟩
  rw [hgap] at hh
  exact hh

/-- An affine increasing change of parameter preserves interpolation weights. -/
theorem interpolation_weights {f : ℝ → ℝ} {l r t : ℝ} (hlr : l < r)
    (hfr : f l < f r)
    (hf : f t = (r - t) / (r - l) * f l + (t - l) / (r - l) * f r) :
    (f r - f t) / (f r - f l) = (r - t) / (r - l) ∧
      (f t - f l) / (f r - f l) = (t - l) / (r - l) := by
  have hne := (sub_pos.mpr hlr).ne'
  have hne' := (sub_pos.mpr hfr).ne'
  rw [hf]
  constructor <;> field_simp [hne, hne'] <;> ring

end VarParamCovarianceAux
end AhlbergHoffman.A2.PartF
