/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartD.Route.Psi.CutOrder
public import AhlbergHoffman.A2.PartD.Route.Psi.S3S4
public import AhlbergHoffman.A2.PartD.Route.CodedRays
public import AhlbergHoffman.A2.PartD.Route.FusionRoute.InteriorCylinder
public import AhlbergHoffman.A2.PartB.Obligations.GapSet
public import AhlbergHoffman.A2.PartB.CornerFlux.Tight.Barrier

/-!
# Strict bracketing by cylinder maxima

The finite prefix is chosen to avoid the cut and both endpoints of the smaller interval.
In particular the lower bracket's prefix is chosen past its fork with the prescribed ray.
The rooted prefix comparison proves that the whole cylinder stays in that smaller interval.
-/

@[expose] public section

open MeasureTheory Filter Set

namespace AhlbergHoffman.A2.PartD

theorem endsCCW_cut_of_between {E A B g : ℕ → ℤ × ℤ} (hEAB : EndsCCW E A B)
    (hAgB : EndsCCW A g B) : EndsCCW E A g ∧ EndsCCW E g B := by
  exact ⟨PartB.B10.outer hEAB hAgB,
    (PartA.endsCCW_trans hEAB.rotate.rotate hAgB.rotate.rotate).rotate⟩

private theorem bracketing_prefix_ne_mono {g h : ℕ → ℤ × ℤ} {k n : ℕ}
    (hne : pathPrefix g k ≠ pathPrefix h k) (hkn : k ≤ n) :
    pathPrefix g n ≠ pathPrefix h n :=
  fun heq => hne (codedRays_pathPrefix_take hkn heq)

private theorem bracketing_exists_interval_code {ω : Config} (hω : IsMetricConfig ω) {x : ℤ × ℤ}
    {E A B f : ℕ → ℤ × ℤ} (hE : E ∈ rays ω x) (hA : A ∈ rays ω x)
    (hB : B ∈ rays ω x) (hf : f ∈ rays ω x) (hAfB : EndsCCW A f B) (hfE : f ≠ E) :
    ∃ Q : List (ℤ × ℤ), 1 ≤ Q.length ∧ (cyl ω x Q).Nonempty ∧
      Q ≠ pathPrefix E Q.length ∧ ∀ g ∈ cyl ω x Q, EndsCCW A g B := by
  classical
  obtain ⟨k, hkA, hkB⟩ := exists_pathPrefix_ne_of_endsCCW
    (hA.1.trans hf.1.symm) (hB.1.trans hf.1.symm) hAfB
  obtain ⟨j, hj⟩ : ∃ j, f j ≠ E j := Function.ne_iff.1 hfE
  have hj0 : j ≠ 0 := by
    intro heq
    exact hj (heq ▸ hf.1.trans hE.1.symm)
  let n := k + j + 1
  have hnA : pathPrefix f n ≠ pathPrefix A n := bracketing_prefix_ne_mono hkA (by omega)
  have hnB : pathPrefix f n ≠ pathPrefix B n := bracketing_prefix_ne_mono hkB (by omega)
  have hnE : pathPrefix f n ≠ pathPrefix E n := by
    intro heq
    have hi : j - 1 < (pathPrefix f n).length := by rw [length_pathPrefix]; dsimp [n]; omega
    have he := List.getElem_of_eq heq hi
    simp only [getElem_pathPrefix] at he
    rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at he
    exact hj he
  refine ⟨pathPrefix f n, by rw [length_pathPrefix]; dsimp [n]; omega,
    ⟨f, mem_cyl_pathPrefix hf n⟩, ?_, ?_⟩
  · simpa only [length_pathPrefix] using hnE
  · exact forall_endsCCW_of_mem_cyl hω hA hB hAfB (mem_cyl_pathPrefix hf n)
      (by simpa only [length_pathPrefix] using hnA)
      (by simpa only [length_pathPrefix] using hnB)

theorem ae_exists_code_bracket (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Ga Gb Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hGa : IsCanonicalFamily P Ga a) (hGb : IsCanonicalFamily P Gb b)
    (hGm : IsCanonicalFamily P Gm (-a)) (gmax : ℤ × ℤ → List (ℤ × ℤ) → Config → ℕ → ℤ × ℤ)
    (hgmax : ∀ᵐ ω ∂P, ∀ (v : ℤ × ℤ) (Q : List (ℤ × ℤ)), (cyl ω v Q).Nonempty →
      Q ≠ pathPrefix (Gm ω v) Q.length →
      gmax v Q ω ∈ cyl ω v Q ∧ ∀ g ∈ cyl ω v Q, EndsLE (Gm ω v) g (gmax v Q ω)) :
    ∀ᵐ ω ∂P, ∀ (x : ℤ × ℤ) (h : ℕ → ℤ × ℤ), h ∈ rays ω x → EndsCCW (Ga ω x) h (Gb ω x) →
      (∃ Q : List (ℤ × ℤ), 1 ≤ Q.length ∧ (cyl ω x Q).Nonempty ∧
        Q ≠ pathPrefix (Gm ω x) Q.length ∧ EndsCCW (Ga ω x) (gmax x Q ω) (Gb ω x) ∧
        EndsCCW (Ga ω x) h (gmax x Q ω)) ∧
      (∃ Q : List (ℤ × ℤ), 1 ≤ Q.length ∧ (cyl ω x Q).Nonempty ∧
        Q ≠ pathPrefix (Gm ω x) Q.length ∧ EndsCCW (Ga ω x) (gmax x Q ω) (Gb ω x) ∧
        EndsCCW (Ga ω x) (gmax x Q ω) h) := by
  filter_upwards [ae_isMetricConfig P hP, hGa.1.2.1, hGb.1.2.1, hGm.1.2.1,
    ae_endsCCW_neg_left_gap P hP hab hGa hGb hGm,
    PartB.ae_gap_approach P hP hab hGa hGb,
    PartB.ae_gap_cofinal P hP hab hGa hGb, hgmax] with ω hω hA hB hE hord hin hcof hmax x h hh hJh
  have hh0 : h ∈ rays ω (h 0) := by rw [hh.1]; exact hh
  have hJh0 : EndsCCW (Ga ω (h 0)) h (Gb ω (h 0)) := by rw [hh.1]; exact hJh
  have hin' : PartB.CornerFlux.InwardAt ω Ga Gb := hin ⟨x, h, hh, hJh⟩
  obtain ⟨fp, hfp, hJfp, hhfpB⟩ := PartB.CornerFlux.exists_upper_barrier hin' hcof x hh0 hJh0
  obtain ⟨fm, hfm, hJfm, hAfmh⟩ := PartB.CornerFlux.exists_lower_barrier hin' hcof x hh0 hJh0
  have hcut : ∀ f, EndsCCW (Ga ω x) f (Gb ω x) → f ≠ Gm ω x := by
    intro f hJ heq
    have hc := (endsCCW_cut_of_between (hord x) hJ).1
    exact hc.distinct.2.2 heq.symm
  constructor
  · obtain ⟨Q, hQ1, hQne, hQE, hQord⟩ := bracketing_exists_interval_code hω (hE x) hh (hB x)
      hfp hhfpB (hcut fp hJfp)
    have hm := (hmax x Q hQne hQE).1
    have hHmaxB := hQord _ hm
    have hAmaxB := PartA.endsCCW_trans hJh.rotate.rotate hHmaxB.rotate.rotate
    exact ⟨Q, hQ1, hQne, hQE, hAmaxB.rotate,
      (endsCCW_cut_of_between hJh hHmaxB).1⟩
  · obtain ⟨Q, hQ1, hQne, hQE, hQord⟩ := bracketing_exists_interval_code hω (hE x) (hA x) hh
      hfm hAfmh (hcut fm hJfm)
    have hAmaxH := hQord _ (hmax x Q hQne hQE).1
    exact ⟨Q, hQ1, hQne, hQE, PartA.endsCCW_trans hAmaxH hJh, hAmaxH⟩

theorem ae_exists_goodRays_bracketing (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Ga Gb Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hGa : IsCanonicalFamily P Ga a) (hGb : IsCanonicalFamily P Gb b) (hGm : IsCanonicalFamily P Gm (-a))
    (H : Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (hH : ∀ᵐ ω ∂P, IsAllRootFamily ω (H ω) ∧ EndsCCW (Ga ω 0) (H ω 0) (Gb ω 0)) :
    ∀ᵐ ω ∂P, ∃ (g₁ g₂ : ℕ → ℤ × ℤ) (k₁ k₂ : ℕ), IsGoodRay (Gm ω 0) ω 0 k₁ g₁ ∧
      IsGoodRay (Gm ω 0) ω 0 k₂ g₂ ∧ EndsCCW (Ga ω 0) g₁ (H ω 0) ∧ EndsCCW (H ω 0) g₂ (Gb ω 0) := by
  obtain ⟨gmax, -, hgmax⟩ := exists_measurable_cylMax_proof P hP hGm
  filter_upwards [ae_exists_code_bracket P hP hab hGa hGb hGm gmax hgmax, hgmax, hH]
    with ω hbr hmax hHH
  obtain ⟨⟨Qp, -, hnp, hep, hJp, hHp⟩, ⟨Qm, -, hnm, hem, -, hmH⟩⟩ :=
    hbr 0 (H ω 0) (hHH.1.1 0) hHH.2
  exact ⟨gmax 0 Qm ω, gmax 0 Qp ω, Qm.length, Qp.length,
    isGoodRay_of_isMax hem (hmax 0 Qm hnm hem).1 (hmax 0 Qm hnm hem).2,
    isGoodRay_of_isMax hep (hmax 0 Qp hnp hep).1 (hmax 0 Qp hnp hep).2,
    hmH, PartB.Transfer.endsCCW_trans_at_cut hHp hJp⟩

end AhlbergHoffman.A2.PartD
