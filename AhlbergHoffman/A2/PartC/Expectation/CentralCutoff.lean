/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.Expectation.Central
public import AhlbergHoffman.A2.PartC.Expectation.InnerPrefixes
public import AhlbergHoffman.A2.PartC.Barrier.FiniteUnion
public import AhlbergHoffman.A2.PartC.Expectation.CentralDepth

/-! # Deterministic prefix depth and inner index for the central estimate

The depth is chosen before the approximation index. Four canonical-prefix
events, two exterior-prefix events and two approximation events account
for the probability error. The remote-endpoint cutoffs are used only
after these deterministic choices.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace AhlbergHoffman.A2.PartC

theorem expectation_exists_central_cutoffs (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P)
    (hA20 : ∀ {G H : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {r : Plane →L[ℝ] ℝ},
      IsCanonicalFamily P G r → IsCanonicalFamily P H r →
      ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, G ω x = H ω x)
    {rm rp : Plane →L[ℝ] ℝ} {Gm Gp : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hGm : IsCanonicalFamily P Gm rm) (hGp : IsCanonicalFamily P Gp rp)
    (Km Kp : ℕ → Config → ℕ → ℤ × ℤ) (E : Config → ℕ → ℤ × ℤ)
    (hKm : ∀ n k, Measurable fun ω => Km n ω k)
    (hKp : ∀ n k, Measurable fun ω => Kp n ω k)
    (hE : ∀ k, Measurable fun ω => E ω k)
    (hgood : ∀ᵐ ω ∂P, E ω ∈ rays ω 0 ∧ EndsCCW (Gp ω 0) (E ω) (Gm ω 0) ∧
      ∀ n, Km n ω ∈ rays ω 0 ∧ Kp n ω ∈ rays ω 0 ∧
        EndsCCW (Gm ω 0) (Km n ω) (Kp n ω) ∧ EndsCCW (Gm ω 0) (Kp n ω) (Gp ω 0))
    (hleft : (∀ᵐ ω ∂P, Tendsto (fun n => Km n ω) atTop (𝓝 (Gm ω 0))) ∨
      ∃ (b : Plane →L[ℝ] ℝ) (F : Config → ℤ × ℤ → ℕ → ℤ × ℤ),
        IsCanonicalFamily P F b ∧ GapEmpty P rm b ∧ ∀ n ω, Km n ω = F ω 0)
    (hright : (∀ᵐ ω ∂P, Tendsto (fun n => Kp n ω) atTop (𝓝 (Gp ω 0))) ∨
      ∃ (a : Plane →L[ℝ] ℝ) (F : Config → ℤ × ℤ → ℕ → ℤ × ℤ),
        IsCanonicalFamily P F a ∧ GapEmpty P a rp ∧ ∀ n ω, Kp n ω = F ω 0)
    (u v : ℕ → ℤ × ℤ)
    (huv : Tendsto (fun k => min (max |(u k).1| |(u k).2|)
      (max |(v k).1| |(v k).2|)) atTop atTop) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, ∃ B : Set Config, MeasurableSet B ∧ P B ≤ ENNReal.ofReal ε ∧
      ∀ᵐ ω ∂P, ∀ᶠ k in atTop, 0 ∈ geoSet ω (u k) (v k) →
        ω ∈ Barrier.wedgeByWalkEvent (fun ω => Gm ω 0) (fun ω => Gp ω 0) (v k) →
        ω ∈ B ∨ ω ∈ Barrier.wedgeByWalkEvent (Km n) (Kp n) (v k) := by
  classical
  obtain ⟨fm, Fm, Bm, hFm, hBmm, hBmlim, hBmcase⟩ :=
    expectation_lower_inner_prefix_cases P hA20 hGm Km hKm hleft
  obtain ⟨fp, Fp, Bp, hFp, hBpm, hBplim, hBpcase⟩ :=
    expectation_upper_inner_prefix_cases P hA20 hGp Kp hKp hright
  have hgm (k : ℕ) : Measurable fun ω => Gm ω 0 k :=
    (measurable_pi_apply k).comp ((measurable_pi_apply 0).comp hGm.1.1)
  have hgp (k : ℕ) : Measurable fun ω => Gp ω 0 k :=
    (measurable_pi_apply k).comp ((measurable_pi_apply 0).comp hGp.1.1)
  have hsepM := Barrier.tendsto_measure_agreeUpTo P E (fun ω => Gm ω 0) hE hgm
    (hgood.mono fun _ h => h.2.1.rotate.rotate.left_ne_right.symm)
  have hsepP := Barrier.tendsto_measure_agreeUpTo P E (fun ω => Gp ω 0) hE hgp
    (hgood.mono fun _ h => h.2.1.rotate.left_ne_right)
  let δ := ε / 8
  have hδ : 0 < δ := div_pos hε (by norm_num)
  have hδe : 0 < ENNReal.ofReal δ := ENNReal.ofReal_pos.mpr hδ
  let C : Fin 4 → Config → ℤ × ℤ → ℕ → ℤ × ℤ := ![Gm, Gp, Fm, Fp]
  let r : Fin 4 → Plane →L[ℝ] ℝ := ![rm, rp, fm, fp]
  have hC (i : Fin 4) : IsCanonicalFamily P (C i) (r i) := by
    fin_cases i
    · exact hGm
    · exact hGp
    · exact hFm
    · exact hFp
  obtain ⟨m, R, hm, hbad, hsm', hsp'⟩ := expectation_central_prefix_depth P hP C r hC
    E (fun ω => Gm ω 0) (fun ω => Gp ω 0) hsepM hsepP hδ
  obtain ⟨n, hnM, hnP⟩ := ((ENNReal.tendsto_nhds_zero.mp (hBmlim m) _ hδe).and
    (ENNReal.tendsto_nhds_zero.mp (hBplim m) _ hδe)).exists
  let Bad : Fin 8 → Set Config := ![
    canonicalPrefixBadEvent (C 0) m R, canonicalPrefixBadEvent (C 1) m R,
    canonicalPrefixBadEvent (C 2) m R, canonicalPrefixBadEvent (C 3) m R,
    {ω | AgreeUpTo (E ω) (Gm ω 0) m}, {ω | AgreeUpTo (E ω) (Gp ω 0) m}, Bm m n, Bp m n]
  have hBadMeas (i : Fin 8) : MeasurableSet (Bad i) := by
    fin_cases i
    · exact measurableSet_canonicalPrefixBadEvent (C 0) m R (hC 0).1.1
    · exact measurableSet_canonicalPrefixBadEvent (C 1) m R (hC 1).1.1
    · exact measurableSet_canonicalPrefixBadEvent (C 2) m R (hC 2).1.1
    · exact measurableSet_canonicalPrefixBadEvent (C 3) m R (hC 3).1.1
    · exact Barrier.measurableSet_agreeUpTo _ _ hE hgm m
    · exact Barrier.measurableSet_agreeUpTo _ _ hE hgp m
    · exact hBmm m n
    · exact hBpm m n
  have hBadBound (i : Fin 8) : P (Bad i) ≤ ENNReal.ofReal δ := by
    fin_cases i
    · exact hbad 0
    · exact hbad 1
    · exact hbad 2
    · exact hbad 3
    · exact hsm'
    · exact hsp'
    · exact hnM
    · exact hnP
  let B := ⋃ i, Bad i
  have hPB : P B ≤ ENNReal.ofReal ε := calc
    P B ≤ ENNReal.ofReal ((8 : ℝ) * δ) := Barrier.measure_iUnion_fin_le_ofReal P Bad hBadBound
    _ = ENNReal.ofReal ε := by congr 1; dsimp only [δ]; ring
  have hBmeas : MeasurableSet B := MeasurableSet.iUnion hBadMeas
  have hBdef : B = ⋃ i, Bad i := rfl
  clear_value B
  refine ⟨n, B, ?_⟩
  constructor
  · exact hBmeas
  constructor
  · exact hPB
  filter_upwards [ae_isMetricConfig P hP, hGm.1.2.1, hGp.1.2.1, hFm.1.2.1,
    hFp.1.2.1, hgood, hBmcase, hBpcase] with ω hω hgm' hgp' hfm' hfp' hg hmc hpc
  by_cases hωB : ω ∈ B
  · exact Eventually.of_forall fun _ _ _ => Or.inl hωB
  have hnot (i : Fin 8) : ω ∉ Bad i := fun hi =>
    hωB (hBdef.symm ▸ mem_iUnion.mpr ⟨i, hi⟩)
  have hi := hg.2.2 n
  obtain ⟨hext, hev⟩ := expectation_eventually_mem_main_of_prefix_exclusion
    (Gm := Gm) (Gp := Gp) (Fm := Fm) (Fp := Fp) (u := u) (v := v)
    hω (hgm' 0) (hgp' 0) (hfm' 0) (hfp' 0) hi.1 hi.2.1 hg.1 hg.2.1 hi.2.2.1 hi.2.2.2 hm
    (hnot 0) (hnot 1) (hnot 2) (hnot 3) (hnot 4) (hnot 5)
    (hmc m n (hnot 6)) (hpc m n (hnot 7)) huv
  filter_upwards [hev] with k hk hthrough hcorner
  have hc := (Barrier.mem_wedgeByWalkEvent_iff
    (a := fun ω => Gm ω 0) (b := fun ω => Gp ω 0)
    hω (hgm' 0) (hgp' 0) hg.1 hg.2.1 (v k)).mp hcorner
  exact Or.inr ((Barrier.mem_wedgeByWalkEvent_iff (a := Km n) (b := Kp n)
    hω hi.1 hi.2.1 hg.1 hext (v k)).mpr
    (hk hthrough hc))

end AhlbergHoffman.A2.PartC
