/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.TransferAux.Resample.Data
public import AhlbergHoffman.A2.PartB.TransferAux.Lowering
public import AhlbergHoffman.A2.PartB.TransferAux.Output
public import AhlbergHoffman.A2.PartB.TransferAux.Select
public import AhlbergHoffman.A2.PartB.Obligations.Count
public import AhlbergHoffman.A2.Surface.IsCoalescingFamily

/-!
# Assembly of minimum root transfer from the resampling count

The lowering inequality is applied to the output enlarged by the null
exceptional set. Removing that set gives exactly the conditional input of the resampling count.
The resulting statement concerns every minimum of each fixed finite cylinder.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped NNReal Topology

namespace AhlbergHoffman.A2.PartB.Transfer

open AhlbergHoffman.Planar

theorem ae_minimum_transfer_of_selection
    (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {h E Ex : Config → ℕ → ℤ × ℤ} (hh : Measurable h) (hE : Measurable E)
    {G : Set Config} (hG : MeasurableSet G) (hGae : ∀ᵐ ω ∂P, ω ∈ G)
    {v x : ℤ × ℤ} {p : ℕ → ℤ × ℤ} {m : ℕ}
    (hgood : ∀ ω ∈ G, IsMetricConfig ω ∧ E ω ∈ rays ω v ∧ Ex ω ∈ rays ω x ∧
      Coalesce (Ex ω) (E ω))
    (hsel : ∀ ω, IsMetricConfig ω → (∃ b ∈ rays ω v, AgreeUpTo b p m) →
      h ω ∈ rays ω v ∧ AgreeUpTo (h ω) p m ∧
      ∀ b ∈ rays ω v, AgreeUpTo b p m → rayCode (h ω) ≤ rayCode b) :
    ∀ᵐ ω ∂P, ω ∈ minimumDomain h E G v p m →
      ∀ k, IsGeodesicPrefixLimit ω x (h ω) k →
        Coalesce k (h ω) ∨ Coalesce k (E ω) ∨ EndsCCW (E ω) k (h ω) := by
  have hnull : P (minimumDomain h E G v p m ∩ badMinimumLimits h E x) = 0 := by
    by_contra hbad
    obtain ⟨t, δ, a, b, A, C, elig, R, hδ, ha, hb, hlow, hA, hApos,
      hC, hClim, helig, hR, hRA, hcount, hsum, hmap⟩ :=
      exists_resampling_data_of_selected_minimum_failure P hP hh hE hG hgood hsel hbad
    have hcond (n : ℕ) (e : Edge) (he : ¬ IsBoxEdge n e) :
        (fun ω => δ * P[(A ∩ C n ∩ elig n e).indicator (fun _ => (1 : ℝ)) | otherEdges e] ω) ≤ᵐ[P]
          P[(R n e).indicator (fun _ => (1 : ℝ)) | otherEdges e] := by
      have h := condExp_indicator_le_of_lower P e (hlow e)
        ((hA.inter (hC n)).inter (helig n e)) ((hR n e).union hG.compl) (hmap n e he)
      filter_upwards [h, condExp_indicator_union_compl_ae_eq P e (R := R n e) hGae] with ω hω heq
      simpa only [heq] using hω
    exact hApos (measure_eq_zero_of_resampling_count P hA hC hClim ha hb hδ
      elig helig R hR hRA hcount hsum hcond)
  have hnot : ∀ᵐ ω ∂P, ω ∉ minimumDomain h E G v p m ∩ badMinimumLimits h E x := by
    apply ae_iff.2
    simpa only [not_not, ofPred_mem_eq] using hnull
  filter_upwards [hnot] with ω hω hD k hk
  by_contra hbad
  exact hω ⟨hD, k, hk, hbad⟩

/-- Extending a finite vertex prefix to a total sequence merely fixes the
argument of the cylinder selector; the values after `m` are unused. -/
def extendPrefix (m : ℕ) (p : Fin (m + 1) → ℤ × ℤ) : ℕ → ℤ × ℤ :=
  fun i => if hi : i < m + 1 then p ⟨i, hi⟩ else 0

theorem ae_transfer_min_for_prefix (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {FE : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hFE : IsCoalescingFamily P FE) (v x : ℤ × ℤ) (m : ℕ)
    (p : Fin (m + 1) → ℤ × ℤ) :
    ∀ᵐ ω ∂P, ∀ h : ℕ → ℤ × ℤ, h ∈ rays ω v → AgreeUpTo h (extendPrefix m p) m →
      ¬ AgreeUpTo h (FE ω v) m →
      (∀ b ∈ rays ω v, AgreeUpTo b h m → b = h ∨ EndsCCW (FE ω v) h b) →
      ∀ k, IsGeodesicPrefixLimit ω x h k →
        Coalesce k h ∨ Coalesce k (FE ω v) ∨ EndsCCW (FE ω v) k h := by
  classical
  obtain ⟨a, ham, hasel⟩ := exists_measurable_cylinder_extremum false v (extendPrefix m p) m
  have hsel : ∀ ω, IsMetricConfig ω → (∃ b ∈ rays ω v, AgreeUpTo b (extendPrefix m p) m) →
      a ω ∈ rays ω v ∧ AgreeUpTo (a ω) (extendPrefix m p) m ∧
      ∀ b ∈ rays ω v, AgreeUpTo b (extendPrefix m p) m → rayCode (a ω) ≤ rayCode b := by
    simpa only [Bool.false_eq_true, ↓reduceIte] using hasel
  have hfull : ∀ᵐ ω ∂P, IsMetricConfig ω ∧ FE ω v ∈ rays ω v ∧ FE ω x ∈ rays ω x ∧
      Coalesce (FE ω x) (FE ω v) := by
    filter_upwards [ae_isMetricConfig P hP, hFE.2.1, hFE.2.2.2] with ω hm hr hc
    exact ⟨hm, hr v, hr x, hc x v⟩
  obtain ⟨G, hG, hGsub, hGae⟩ := exists_measurable_full_subset P hfull
  have hgood : ∀ ω ∈ G, IsMetricConfig ω ∧ FE ω v ∈ rays ω v ∧ FE ω x ∈ rays ω x ∧
      Coalesce (FE ω x) (FE ω v) := hGsub
  have hEmeas : Measurable (fun ω => FE ω v) := (measurable_pi_apply v).comp hFE.1
  have hae := ae_minimum_transfer_of_selection P hP ham hEmeas hG hGae hgood hsel
  filter_upwards [hae, hGae] with ω hω hωG h hh hhp hcut hmin k hk
  have hg := hgood ω hωG
  obtain ⟨ha, hap, hamin⟩ := hsel ω hg.1 ⟨h, hh, hhp⟩
  have hah : AgreeUpTo (a ω) h m := fun j hj => (hap j hj).trans (hhp j hj).symm
  have heq : a ω = h := by
    rcases hmin (a ω) ha hah with heq | hord
    · exact heq
    · have hlt : rayCode h < rayCode (a ω) :=
        (endsCCW_cylinder_iff_rayCode_lt hg.1 hg.2.1 hh ha
          (fun j hj => (hah j hj).symm) hcut).1 hord
      exact (not_lt_of_ge (hamin h hh hhp) hlt).elim
  have hD : ω ∈ minimumDomain a (fun ω => FE ω v) G v (extendPrefix m p) m := by
    refine ⟨hωG, ha, hap, ?_⟩
    simpa only [heq] using hcut
  simpa only [heq] using hω hD k (by simpa only [heq] using hk)

end AhlbergHoffman.A2.PartB.Transfer
