/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.EndBoundary.Obligations.Count.ZeroAreaClassesAuxProbability
public import AhlbergHoffman.A2.EndBoundary.Obligations.Count.ClassSumBound

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.EndBoundary

@[expose] def zeroClassesCommon (H : ℕ → Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (ω : Config) (i j : ℕ) : Prop :=
  ∃ r : Plane →L[ℝ] ℝ, BusemannLinearTo ω (H i ω 0) r ∧ BusemannLinearTo ω (H j ω 0) r

@[expose] noncomputable def zeroClassesFace (H : ℕ → Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (B : ℕ → Config → ℤ × ℤ → ℤ × ℤ → ℝ) (ω : Config) (i : ℕ) (c : ℤ × ℤ) : ENNReal :=
  faceSup ω (fun j : {j : ℕ // zeroClassesCommon H ω i j} => H j.1 ω)
    (fun j => B j.1 ω) (unitFace c)

@[expose] noncomputable def zeroClassesSum (H : ℕ → Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (B : ℕ → Config → ℤ × ℤ → ℤ × ℤ → ℝ) (ω : Config) (c : ℤ × ℤ) : ENNReal :=
  ∑' i : ℕ, Set.indicator {i : ℕ | ∀ m < i, ¬ zeroClassesCommon H ω i m}
    (fun i => zeroClassesFace H B ω i c) i

theorem zeroClassesCommon_trans {H : ℕ → Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    {B : ℕ → Config → ℤ × ℤ → ℤ × ℤ → ℝ} {ω : Config}
    (hB : ∀ i, IsBusemann ω (H i ω 0) (B i ω))
    (hlin : ∀ i, ∃ r : Plane →L[ℝ] ℝ, BusemannLinearTo ω (H i ω 0) r)
    {i j k : ℕ} (hij : zeroClassesCommon H ω i j) (hjk : zeroClassesCommon H ω j k) :
    zeroClassesCommon H ω i k := by
  have hji : zeroClassesCommon H ω j i := by
    obtain ⟨r, hi, hj⟩ := hij
    exact ⟨r, hj, hi⟩
  exact (zeroClassesSame_iff_common hB hlin i k).mp
    (zeroClassesSame_between (zeroClassesSame_of_common hB hji) (zeroClassesSame_of_common hB hjk))

theorem zeroClassesFace_congr {H : ℕ → Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    {B : ℕ → Config → ℤ × ℤ → ℤ × ℤ → ℝ} {ω : Config}
    (hB : ∀ i, IsBusemann ω (H i ω 0) (B i ω))
    (hlin : ∀ i, ∃ r : Plane →L[ℝ] ℝ, BusemannLinearTo ω (H i ω 0) r)
    {i j : ℕ} (hij : zeroClassesCommon H ω i j) (c : ℤ × ℤ) :
    zeroClassesFace H B ω i c = zeroClassesFace H B ω j c := by
  have hji : zeroClassesCommon H ω j i := by
    obtain ⟨r, hi, hj⟩ := hij
    exact ⟨r, hj, hi⟩
  have heq : zeroClassesCommon H ω i = zeroClassesCommon H ω j := by
    funext k
    exact propext ⟨zeroClassesCommon_trans hB hlin hji, zeroClassesCommon_trans hB hlin hij⟩
  unfold zeroClassesFace
  rw [heq]

theorem zeroClassesFace_le_sum {H : ℕ → Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    {B : ℕ → Config → ℤ × ℤ → ℤ × ℤ → ℝ} {ω : Config}
    (hB : ∀ i, IsBusemann ω (H i ω 0) (B i ω))
    (hlin : ∀ i, ∃ r : Plane →L[ℝ] ℝ, BusemannLinearTo ω (H i ω 0) r) (i : ℕ) (c : ℤ × ℤ) :
    zeroClassesFace H B ω i c ≤ zeroClassesSum H B ω c := by
  classical
  have hne : ∃ j, zeroClassesCommon H ω i j := by
    obtain ⟨r, hr⟩ := hlin i
    exact ⟨i, r, hr, hr⟩
  let j := Nat.find hne
  have hij : zeroClassesCommon H ω i j := Nat.find_spec hne
  have hfirst : ∀ m < j, ¬ zeroClassesCommon H ω j m := by
    intro m hm hjm
    exact Nat.find_min hne hm (zeroClassesCommon_trans hB hlin hij hjm)
  rw [zeroClassesFace_congr hB hlin hij c]
  calc zeroClassesFace H B ω j c =
      Set.indicator {i : ℕ | ∀ m < i, ¬ zeroClassesCommon H ω i m}
        (fun i => zeroClassesFace H B ω i c) j := by
          rw [Set.indicator_of_mem (show j ∈ {i : ℕ | ∀ m < i, ¬ zeroClassesCommon H ω i m} from hfirst)]
    _ ≤ zeroClassesSum H B ω c := ENNReal.le_tsum j

theorem zeroClasses_class_range_le {H : ℕ → Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    {B : ℕ → Config → ℤ × ℤ → ℤ × ℤ → ℝ} {ω : Config}
    (hB : ∀ i, IsBusemann ω (H i ω 0) (B i ω)) (N : ℕ) (i : ℕ) (x : ℤ × ℤ)
    (hx : x ∈ squarePerimeter (1, 0) N) :
    busemannRange (fun l : {l : ℕ // zeroClassesCommon H ω i l} => B l.1 ω)
      (columnProj (1, 0) 0 x) x ≤ zeroClassesRange B N ω := by
  classical
  refine iSup₂_le fun j k => ?_
  have h := zeroClassesSame_between (zeroClassesSame_of_common hB j.2)
    (zeroClassesSame_of_common hB k.2)
  calc ENNReal.ofReal (B j.1 ω (columnProj (1, 0) 0 x) x - B k.1 ω (columnProj (1, 0) 0 x) x) =
      (if zeroClassesSame B j.1 k.1 ω then
        ENNReal.ofReal (B j.1 ω (columnProj (1, 0) 0 x) x - B k.1 ω (columnProj (1, 0) 0 x) x)
       else 0) := by rw [ite_eq_left h]
    _ ≤ zeroClassesRange B N ω :=
      le_iSup_of_le x (le_iSup_of_le hx (le_iSup_of_le j.1 (le_iSup_of_le k.1 le_rfl)))

/-- Factoring the class perimeter bound into a maximum and a perimeter sum. -/
theorem zeroClasses_sum_bound (μ : PlaneNorm) (ω : Config) (hω : IsMetricConfig ω)
    (H : ℕ → Config → ℤ × ℤ → ℕ → ℤ × ℤ) (B : ℕ → Config → ℤ × ℤ → ℤ × ℤ → ℝ)
    (hH : ∀ i, IsRepresentedEnd ω (H i ω)) (hB : ∀ i, IsBusemann ω (H i ω 0) (B i ω))
    (hlin : ∀ i, ∃ r ∈ extremeSlopes μ, BusemannLinearTo ω (H i ω 0) r) (N : ℕ) :
    ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, zeroClassesSum H B ω ((j : ℤ), (k : ℤ)) ≤
      8 * (zeroClassesRange B N ω + 2 * zeroClassesMax N ω) * zeroClassesTotal N ω := by
  have h := sum_slopeClass_faceSup_le μ ω hω (fun i => H i ω) (fun i => B i ω) hH hB hlin N
  refine h.trans ?_
  change 8 * ((zeroClassesSteps N).map fun p =>
    ((⨆ i : ℕ, busemannRange (fun l : {l : ℕ // zeroClassesCommon H ω i l} => B l.1 ω)
      (columnProj (1, 0) 0 p.1) p.1) + 2 * zeroClassesWeight p ω) * zeroClassesWeight p ω).sum ≤ _
  rw [mul_assoc]
  apply mul_le_mul_right
  unfold zeroClassesTotal
  rw [← List.sum_map_mul_left]
  apply List.sum_le_sum
  intro p hp
  apply mul_le_mul_left
  apply add_le_add
  · apply iSup_le
    intro i
    exact zeroClasses_class_range_le hB N i p.1 ((List.of_mem_zip hp).1)
  · exact mul_le_mul_right (le_iSup₂ (f := fun p (_ : p ∈ zeroClassesSteps N) => zeroClassesWeight p ω) p hp) 2

end AhlbergHoffman.A2.EndBoundary
