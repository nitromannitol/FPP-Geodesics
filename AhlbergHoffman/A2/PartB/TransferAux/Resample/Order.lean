/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.TransferAux.Resample.Separation
public import AhlbergHoffman.A2.PartB.TransferAux.Resample.Trap
public import AhlbergHoffman.A2.PartA.EndOrderAuxMain

/-! # Combining interval trapping with exclusion of an intermediate end -/

@[expose] public section

open Filter Set

namespace AhlbergHoffman.A2.PartB.Transfer

private theorem argCCW_trans_at_cut {E a k h : ℂ} (h₁ : ArgCCW E a k)
    (h₂ : ArgCCW E k h) : ArgCCW a k h := by
  refine ⟨h₁.2.1, h₁.2.2.1, h₂.2.2.1, ?_⟩
  rcases h₁.2.2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rcases h₂.2.2.2 with ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
    first
    | (left; constructor <;> linarith only [h1, h2, h3, h4])
    | (right; left; constructor <;> linarith only [h1, h2, h3, h4])
    | (right; right; constructor <;> linarith only [h1, h2, h3, h4])

/-- Transitivity of the strict linear order obtained by cutting the circle
at the end of `E`. -/
theorem endsCCW_trans_at_cut {E a k h : ℕ → ℤ × ℤ}
    (h₁ : EndsCCW E a k) (h₂ : EndsCCW E k h) : EndsCCW a k h := by
  filter_upwards [h₁, h₂] with n hn₁ hn₂
  obtain ⟨iE, ia, ik, hE, ha, hk, ho₁⟩ := hn₁
  obtain ⟨jE, jk, ih, hE', hk', hh, ho₂⟩ := hn₂
  obtain rfl := hE.unique hE'
  obtain rfl := hk.unique hk'
  exact ⟨ia, ik, ih, ha, hk, hh, argCCW_trans_at_cut ho₁ ho₂⟩

/-- Meeting the common stem of the target and another ray makes
coalescence with that other ray a good limit as well. -/
theorem coalesce_of_prefixLimit_of_coalesce_through_stem {ω : Config}
    (hω : IsMetricConfig ω) {v x : ℤ × ℤ} {a h q k : ℕ → ℤ × ℤ}
    (ha : a ∈ rays ω v) (hq : q ∈ rays ω x) (hqh : Coalesce q h)
    {i l : ℕ} (hstem : q l = a i) (hk : IsGeodesicPrefixLimit ω x a k)
    (hkh : Coalesce k h) : Coalesce k a := by
  have hkr := mem_rays_of_prefixLimit hk
  have hkq : k = q := eq_of_coalesce_of_mem_rays hω hkr hq
    (PartA.coalesce_trans hkh (PartA.coalesce_symmetric hqh))
  exact coalesce_of_prefixLimit_meets hω ha hk (by simpa only [hkq] using hstem)

/-- Interval trapping below `h`, together with exclusion of `(a,h)`,
puts every prefix limit at or below `a`. -/
theorem prefixLimit_below_of_not_between {ω : Config} (hω : IsMetricConfig ω)
    {v x : ℤ × ℤ} {a h E Ex q k : ℕ → ℤ × ℤ}
    (ha : a ∈ rays ω v) (hE : E ∈ rays ω v)
    (hEx : Ex ∈ rays ω x) (hExE : Coalesce Ex E)
    (hext : EndsCCW h E a) (hq : q ∈ rays ω x) (hqh : Coalesce q h)
    {i l : ℕ} (hstem : q l = a i) (hk : IsGeodesicPrefixLimit ω x a k)
    (hexclude : ¬ EndsCCW a k h) :
    Coalesce k a ∨ Coalesce k E ∨ EndsCCW E k a := by
  by_cases hka : Coalesce k a
  · exact Or.inl hka
  by_cases hkE : Coalesce k E
  · exact Or.inr (Or.inl hkE)
  have hinterval : EndsCCW Ex a q := by
    have hEaH : EndsCCW E a h := hext.rotate
    have hExaH : EndsCCW Ex a h := (PartA.endsCCW_congr_coalesce_aux hExE).2 hEaH
    exact ((PartA.endsCCW_congr_coalesce_aux hqh).2 hExaH.rotate.rotate).rotate
  rcases prefixLimit_in_endInterval_of_endsCCW hω hEx hq ha hinterval hk with hc | hc | ho
  · exact (hkE (PartA.coalesce_trans hc hExE)).elim
  · exact (hka (coalesce_of_prefixLimit_of_coalesce_through_stem hω ha hq hqh hstem hk (PartA.coalesce_trans hc hqh))).elim
  have hEkh : EndsCCW E k h := by
    have hExkh : EndsCCW Ex k h :=
      ((PartA.endsCCW_congr_coalesce_aux hqh).1 ho.rotate.rotate).rotate
    exact (PartA.endsCCW_congr_coalesce_aux hExE).1 hExkh
  have hkr := mem_rays_of_prefixLimit hk
  have hncEa : ¬ Coalesce E a := fun hc =>
    PartA.not_coalesce_of_endsCCW (Glue.isRay_planar hω.1 ha.2)
      (Glue.isRay_planar hω.1 hE.2) hext.rotate.rotate (PartA.coalesce_symmetric hc)
  have hfEk := PartA.finite_range_inter_of_not_coalesce hω
    (by simpa only [hE.1] using hE) (by simpa only [hkr.1] using hkr)
    (fun hc => hkE (PartA.coalesce_symmetric hc))
  have hfka := PartA.finite_range_inter_of_not_coalesce hω
    (by simpa only [hkr.1] using hkr) (by simpa only [ha.1] using ha) hka
  have hfEa := PartA.finite_range_inter_of_not_coalesce hω
    (by simpa only [hE.1] using hE) (by simpa only [ha.1] using ha) hncEa
  rcases PartA.endsCCW_or_endsCCW_of_finite_intersections
    (Glue.isRay_planar hω.1 hE.2) (Glue.isRay_planar hω.1 hkr.2)
    (Glue.isRay_planar hω.1 ha.2) hfEk hfka hfEa with hgood | hbad
  · exact Or.inr (Or.inr hgood)
  · exact (hexclude (endsCCW_trans_at_cut hbad hEkh)).elim

/-- Interval trapping above `h`, together with exclusion of `(h,a)`,
puts every prefix limit at or above `a`. -/
theorem prefixLimit_above_of_not_between {ω : Config} (hω : IsMetricConfig ω)
    {v x : ℤ × ℤ} {a h E Ex q k : ℕ → ℤ × ℤ}
    (ha : a ∈ rays ω v) (hE : E ∈ rays ω v)
    (hEx : Ex ∈ rays ω x) (hExE : Coalesce Ex E)
    (hext : EndsCCW a E h) (hq : q ∈ rays ω x) (hqh : Coalesce q h)
    {i l : ℕ} (hstem : q l = a i) (hk : IsGeodesicPrefixLimit ω x a k)
    (hexclude : ¬ EndsCCW h k a) :
    Coalesce k a ∨ Coalesce k E ∨ EndsCCW E a k := by
  by_cases hka : Coalesce k a
  · exact Or.inl hka
  by_cases hkE : Coalesce k E
  · exact Or.inr (Or.inl hkE)
  have hinterval : EndsCCW q a Ex := by
    have hhAE : EndsCCW h a E := hext.rotate.rotate
    have hqaE : EndsCCW q a E := (PartA.endsCCW_congr_coalesce_aux hqh).2 hhAE
    exact ((PartA.endsCCW_congr_coalesce_aux hExE).2 hqaE.rotate.rotate).rotate
  rcases prefixLimit_in_endInterval_of_endsCCW hω hq hEx ha hinterval hk with hc | hc | ho
  · exact (hka (coalesce_of_prefixLimit_of_coalesce_through_stem hω ha hq hqh hstem hk
      (PartA.coalesce_trans hc hqh))).elim
  · exact (hkE (PartA.coalesce_trans hc hExE)).elim
  have hEhk : EndsCCW E h k := by
    have hhkEx : EndsCCW h k Ex := (PartA.endsCCW_congr_coalesce_aux hqh).1 ho
    exact ((PartA.endsCCW_congr_coalesce_aux hExE).1 hhkEx.rotate.rotate)
  have hkr := mem_rays_of_prefixLimit hk
  have hncEa : ¬ Coalesce E a :=
    PartA.not_coalesce_of_endsCCW (Glue.isRay_planar hω.1 hE.2)
      (Glue.isRay_planar hω.1 ha.2) hext.rotate
  have hfEk := PartA.finite_range_inter_of_not_coalesce hω
    (by simpa only [hE.1] using hE) (by simpa only [hkr.1] using hkr)
    (fun hc => hkE (PartA.coalesce_symmetric hc))
  have hfka := PartA.finite_range_inter_of_not_coalesce hω
    (by simpa only [hkr.1] using hkr) (by simpa only [ha.1] using ha) hka
  have hfEa := PartA.finite_range_inter_of_not_coalesce hω
    (by simpa only [hE.1] using hE) (by simpa only [ha.1] using ha) hncEa
  rcases PartA.endsCCW_or_endsCCW_of_finite_intersections
    (Glue.isRay_planar hω.1 hE.2) (Glue.isRay_planar hω.1 hkr.2)
    (Glue.isRay_planar hω.1 ha.2) hfEk hfka hfEa with hbad | hgood
  · exact (hexclude (endsCCW_trans_at_cut hEhk hbad)).elim
  · exact Or.inr (Or.inr hgood)

end AhlbergHoffman.A2.PartB.Transfer
