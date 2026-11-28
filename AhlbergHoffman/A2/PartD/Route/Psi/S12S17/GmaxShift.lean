/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartD.Route.Psi.S3S4

/-!
# Covariance of the Borel cylinder maxima
-/

@[expose] public section

open Set MeasureTheory

namespace AhlbergHoffman.A2.PartD

private theorem s12_pathPrefix_of_mem_cyl {ω : Config} {v : ℤ × ℤ} {Q : List (ℤ × ℤ)}
    {g : ℕ → ℤ × ℤ} (hg : g ∈ cyl ω v Q) : pathPrefix g Q.length = Q := by
  apply List.ext_getElem (by simp [pathPrefix])
  intro i h1 h2
  rw [getElem_pathPrefix]
  exact hg.2 i h2

theorem ae_gmax_latticeShift (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {r : Plane →L[ℝ] ℝ} {Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hGm : IsCanonicalFamily P Gm r)
    (gmax : ℤ × ℤ → List (ℤ × ℤ) → Config → ℕ → ℤ × ℤ)
    (hgmax : ∀ᵐ ω ∂P, ∀ (v : ℤ × ℤ) (Q : List (ℤ × ℤ)), (cyl ω v Q).Nonempty →
      Q ≠ pathPrefix (Gm ω v) Q.length →
      gmax v Q ω ∈ cyl ω v Q ∧ ∀ g ∈ cyl ω v Q, EndsLE (Gm ω v) g (gmax v Q ω)) :
    ∀ᵐ ω ∂P, ∀ (z v : ℤ × ℤ) (Q : List (ℤ × ℤ)), (cyl (latticeShift z ω) v Q).Nonempty →
      Q ≠ pathPrefix (Gm (latticeShift z ω) v) Q.length →
      (fun k => gmax v Q (latticeShift z ω) k + z) = gmax (v + z) (Q.map (· + z)) ω := by
  have hall : ∀ z : ℤ × ℤ, ∀ᵐ ω ∂P, ∀ (v : ℤ × ℤ) (Q : List (ℤ × ℤ)),
      (cyl (latticeShift z ω) v Q).Nonempty →
      Q ≠ pathPrefix (Gm (latticeShift z ω) v) Q.length →
      gmax v Q (latticeShift z ω) ∈ cyl (latticeShift z ω) v Q ∧
        ∀ g ∈ cyl (latticeShift z ω) v Q,
          EndsLE (Gm (latticeShift z ω) v) g (gmax v Q (latticeShift z ω)) :=
    fun z => (hP.1.1 z).quasiMeasurePreserving.ae hgmax
  filter_upwards [ae_all_iff.2 hall, hgmax, ae_isMetricConfig P hP,
    ae_isGoodRay_latticeShift_iff P hP hGm] with ω hz h0 hω hgood
  intro z v Q hne hQ
  obtain ⟨hmem, hmax⟩ := hz z v Q hne hQ
  have hg1 := isGoodRay_of_isMax hQ hmem hmax
  have hg2 := (hgood z v Q.length _).1 hg1
  have hmem' : (fun k => gmax v Q (latticeShift z ω) k + z) ∈ cyl ω (v + z) (Q.map (· + z)) :=
    (mem_cyl_latticeShift_iff z ω v Q _).1 hmem
  have hpre := s12_pathPrefix_of_mem_cyl hmem'
  have hlen : (Q.map (· + z)).length = Q.length := by simp
  rw [hlen] at hpre
  have hne' : (cyl ω (v + z) (Q.map (· + z))).Nonempty := ⟨_, hmem'⟩
  have hQ' : Q.map (· + z) ≠ pathPrefix (Gm ω (v + z)) (Q.map (· + z)).length := by
    rw [hlen, ← hpre]
    exact hg2.2.1
  obtain ⟨hm0, hmax0⟩ := h0 (v + z) (Q.map (· + z)) hne' hQ'
  have hm0' : gmax (v + z) (Q.map (· + z)) ω ∈ cyl ω (v + z)
      (pathPrefix (fun k => gmax v Q (latticeShift z ω) k + z) Q.length) := by
    rw [hpre]; exact hm0
  exact (eq_of_isGoodRay_of_isMax hω hg2 hm0' (fun g' hg' => by
    rw [hpre] at hg'; exact hmax0 g' hg')).symm

end AhlbergHoffman.A2.PartD
