/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.References.ThreeRaysAux

/-! # Separated recurrent pairs on the periodic cut -/

@[expose] public section

open MeasureTheory Filter Set

namespace AhlbergHoffman.A2.PartA

local notation "Z2" => (ℤ × ℤ)

private theorem threeRays2_measurableSet_disjoint_arrowPath {Ω : Type*} [MeasurableSpace Ω]
    {d : Ω → Z2 → Z2} (hd : ∀ x, Measurable fun w => d w x) (x y : Z2) :
    MeasurableSet {w | Disjoint (Set.range (arrowPath (d w) x))
      (Set.range (arrowPath (d w) y))} := by
  have hm : ∀ a k, Measurable fun w => arrowPath (d w) a k := fun a k =>
    measurable_arrowPath hd a k
  have heq : {w | Disjoint (Set.range (arrowPath (d w) x))
      (Set.range (arrowPath (d w) y))} =
      ⋂ i, ⋂ j, {w | arrowPath (d w) x i ≠ arrowPath (d w) y j} := by
    ext w
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    change Disjoint (Set.range (arrowPath (d w) x)) (Set.range (arrowPath (d w) y)) ↔
      ∀ i j, arrowPath (d w) x i ≠ arrowPath (d w) y j
    rw [Set.disjoint_left]
    constructor
    · intro h i j hij
      have hnot : arrowPath (d w) x i ∉ Set.range (arrowPath (d w) y) := h ⟨i, rfl⟩
      exact hnot ⟨j, hij.symm⟩
    · intro h a ha hb
      obtain ⟨i, rfl⟩ := ha
      obtain ⟨j, hj⟩ := hb
      exact h i j hj.symm
  rw [heq]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    (measurableSet_eq_fun (hm x i) (hm y j)).compl


private theorem threeRays2_measurable_normalCoord_arrowPath {Ω : Type*} [MeasurableSpace Ω]
    {d : Ω → Z2 → Z2} (hd : ∀ x, Measurable fun w => d w x) (n x : Z2) (k : ℕ) :
    Measurable fun w => normalCoord n (arrowPath (d w) x k) := by
  have hm := measurable_arrowPath hd x k
  have hm1 := measurable_fst.comp hm
  have hm2 := measurable_snd.comp hm
  change Measurable (fun w => n.1 * (arrowPath (d w) x k).1 +
    n.2 * (arrowPath (d w) x k).2)
  exact (measurable_const.mul hm1).add (measurable_const.mul hm2)

private theorem threeRays2_measurableSet_tailAbove {Ω : Type*} [MeasurableSpace Ω]
    {d : Ω → Z2 → Z2} (hd : ∀ x, Measurable fun w => d w x) (n x : Z2) (t : ℤ) :
    MeasurableSet {w | ∀ m : ℕ, 0 < m → t < normalCoord n (arrowPath (d w) x m)} := by
  have heq : {w | ∀ m : ℕ, 0 < m → t < normalCoord n (arrowPath (d w) x m)} =
      ⋂ m : ℕ, if 0 < m then
        {w | t < normalCoord n (arrowPath (d w) x m)} else Set.univ := by
    ext w
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · intro h m
      by_cases hm : 0 < m
      · simpa [hm] using h m hm
      · simp [hm]
    · intro h m hm
      have hm' := h m
      simpa [hm] using hm'
  rw [heq]
  exact MeasurableSet.iInter fun m => by
    split_ifs with hm
    · exact measurableSet_Ioi.preimage (threeRays2_measurable_normalCoord_arrowPath hd n x m)
    · exact MeasurableSet.univ

private theorem threeRays2_measurableSet_forwardPairEvent {Ω : Type*} [MeasurableSpace Ω]
    {d : Ω → Z2 → Z2} (hd : ∀ x, Measurable fun w => d w x) (n : Z2) (t : ℤ)
    (c : ℤ → ℤ → Z2) (j k : ℤ) : MeasurableSet (forwardPairEvent d n t c j k) := by
  exact (threeRays2_measurableSet_disjoint_arrowPath hd (c 0 j) (c 0 k)).inter
    ((threeRays2_measurableSet_tailAbove hd n (c 0 j) t).inter
      (threeRays2_measurableSet_tailAbove hd n (c 0 k) t))

private theorem threeRays2_normalCoord_sub (n x y : Z2) :
    normalCoord n (x - y) = normalCoord n x - normalCoord n y := by
  simp [normalCoord, Prod.fst_sub, Prod.snd_sub]
  ring


private theorem threeRays2_cut_period_iterate {n : Z2} {c : ℤ → ℤ → Z2} {ell : ℤ}
    (hperiod : ∀ m j, c m (j + ell) = c m j + (-n.2, n.1))
    (m : ℕ) (j : ℤ) :
    c 0 (j + ell * (m : ℤ)) = c 0 j + (m : ℤ) • (-n.2, n.1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hidx : j + ell * ((m + 1 : ℕ) : ℤ) = (j + ell * (m : ℤ)) + ell := by
      push_cast
      ring
    rw [hidx, hperiod 0 (j + ell * (m : ℤ)), ih]
    simp only [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul]
    abel

private theorem threeRays2_forwardPairEvent_shift_of_covariant
    {Ω : Type*} {w : Ω} {τ : Z2 → Ω → Ω} {d : Ω → Z2 → Z2}
    {n : Z2} {t : ℤ} {c : ℤ → ℤ → Z2} {ell : ℤ} {m : ℕ} {j k : ℤ}
    (hcov : ∀ z x, d (τ z w) x = d w (x + z))
    (hperiod : ∀ m j, c m (j + ell) = c m j + (-n.2, n.1))
    (hnz : normalCoord n ((m : ℤ) • (-n.2, n.1)) = 0) :
    τ ((m : ℤ) • (-n.2, n.1)) w ∈ forwardPairEvent d n t c j k →
      w ∈ forwardPairEvent d n t c (j + ell * (m : ℤ)) (k + ell * (m : ℤ)) := by
  intro h
  rcases h with ⟨hdis, htailj, htailk⟩
  let z : Z2 := (m : ℤ) • (-n.2, n.1)
  have hrootj : c 0 (j + ell * (m : ℤ)) = c 0 j + z := by
    simpa [z] using threeRays2_cut_period_iterate hperiod m j
  have hrootk : c 0 (k + ell * (m : ℤ)) = c 0 k + z := by
    simpa [z] using threeRays2_cut_period_iterate hperiod m k
  have hpathj : ∀ q, arrowPath (d (τ z w)) (c 0 j) q =
      arrowPath (d w) (c 0 (j + ell * (m : ℤ))) q - z := by
    intro q
    have h := arrowPath_covariant (d := d w) (e := d (τ z w)) (z := z)
      (fun x => hcov z x) (c 0 j) q
    rw [hrootj]
    simpa [z] using h
  have hpathk : ∀ q, arrowPath (d (τ z w)) (c 0 k) q =
      arrowPath (d w) (c 0 (k + ell * (m : ℤ))) q - z := by
    intro q
    have h := arrowPath_covariant (d := d w) (e := d (τ z w)) (z := z)
      (fun x => hcov z x) (c 0 k) q
    rw [hrootk]
    simpa [z] using h
  refine ⟨?_, ?_, ?_⟩
  · rw [Set.disjoint_left]
    intro q hq1 hq2
    obtain ⟨a, ha⟩ := hq1
    obtain ⟨b, hb⟩ := hq2
    have hqa : arrowPath (d (τ z w)) (c 0 j) a = q - z := by
      rw [hpathj a, ha]
    have hqb : arrowPath (d (τ z w)) (c 0 k) b = q - z := by
      rw [hpathk b, hb]
    exact (Set.disjoint_left.1 hdis) ⟨a, hqa⟩ ⟨b, hqb⟩
  · intro q hq
    have hq' := htailj q hq
    rw [hpathj q] at hq'
    rw [threeRays2_normalCoord_sub, hnz] at hq'
    simpa using hq'
  · intro q hq
    have hq' := htailk q hq
    rw [hpathk q] at hq'
    rw [threeRays2_normalCoord_sub, hnz] at hq'
    simpa using hq'

/-- A transverse return can be chosen beyond both roots of the original pair. -/
theorem exists_separated_recurrent_forwardPairEvents
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Config} {Q : Measure Ω}
    [IsProbabilityMeasure Q] {τ : Z2 → Ω → Ω} {π : Ω → Config}
    (hE : R418.IsStationaryExtension P Q τ π)
    {d : Ω → Z2 → Z2} (hd : ∀ x, Measurable fun w => d w x)
    (hcov : ∀ᵐ w ∂Q, ∀ z x, d (τ z w) x = d w (x + z))
    {n : Z2} {t : ℤ} {c : ℤ → ℤ → Z2} {ell : ℤ}
    (hperiod : ∀ m j, c m (j + ell) = c m j + (-n.2, n.1))
    (hell : 1 ≤ ell)
    {j k : ℤ} (hjk : j < k)
    (hpos : 0 < Q (forwardPairEvent d n t c j k)) :
    ∃ m : ℕ, k < j + ell * (m : ℤ) ∧ 0 < Q {w | w ∈ forwardPairEvent d n t c j k ∧
      w ∈ forwardPairEvent d n t c (j + ell * (m : ℤ)) (k + ell * (m : ℤ))} := by
  classical
  let v : Z2 := (-n.2, n.1)
  let T : Ω → Ω := τ v
  let A : Set Ω := forwardPairEvent d n t c j k
  have hMP : MeasurePreserving T Q Q := by simpa [T] using hE.measurePreserving_act v
  have hA : MeasurableSet A := by
    simpa [A] using threeRays2_measurableSet_forwardPairEvent hd n t c j k
  have hrecPos : Q A ≠ 0 := ne_of_gt (by simpa [A] using hpos)
  have hfrequent := (MeasurePreserving.conservative hMP).frequently_measure_inter_ne_zero
    hA.nullMeasurableSet hrecPos
  obtain ⟨m, hrec, hm⟩ :=
    (hfrequent.and_eventually (eventually_gt_atTop (k - j).toNat)).exists
  have hmZ : k - j < (m : ℤ) := by omega
  have hsep : k < j + ell * (m : ℤ) := by
    have hmul := mul_le_mul_of_nonneg_right hell (Int.natCast_nonneg m)
    omega
  let z : Z2 := (m : ℤ) • v
  have hvnormal : normalCoord n v = 0 := by
    simp [v, normalCoord]
    ring
  have hznormal : normalCoord n z = 0 := by
    change normalCoord n ((m : ℤ) • v) = 0
    simp [normalCoord, v, Prod.smul_mk]
    ring
  let B : Set Ω := {w | w ∈ A ∧
    w ∈ forwardPairEvent d n t c (j + ell * (m : ℤ)) (k + ell * (m : ℤ))}
  let Rec : Set Ω := A ∩ (T^[m]) ⁻¹' A
  let Cov : Set Ω := {w | ∀ z x, d (τ z w) x = d w (x + z)}
  have hCov : ∀ᵐ w ∂Q, w ∈ Cov := by simpa [Cov] using hcov
  have hsubset : Rec ∩ Cov ⊆ B := by
    intro w hw
    rcases hw with ⟨⟨hwA, hwReturn⟩, hwCov⟩
    have hwT : T^[m] w ∈ A := hwReturn
    have hwτ : τ z w ∈ A := by
      simpa [T, z, v, hE.iterate_act] using hwT
    have hwshift := threeRays2_forwardPairEvent_shift_of_covariant
      (w := w) (hcov := fun z' x => hwCov z' x) hperiod hznormal hwτ
    exact ⟨hwA, by simpa [A, B] using hwshift⟩
  have hrecGood : Q (Rec ∩ Cov) = Q Rec := by
    have h := Measure.measure_inter_eq_of_ae hCov (s := Rec)
    simpa [Set.inter_comm] using h
  have hBzero : Q B ≠ 0 := by
    intro hz
    have hzero : Q B = 0 := hz
    have hzeroRec : Q (Rec ∩ Cov) = 0 := measure_mono_null hsubset hzero
    apply hrec
    rw [← hrecGood]
    exact hzeroRec
  have hBpos : 0 < Q B := pos_iff_ne_zero.mpr hBzero
  refine ⟨m, hsep, ?_⟩
  simpa [B, A] using hBpos


end AhlbergHoffman.A2.PartA
