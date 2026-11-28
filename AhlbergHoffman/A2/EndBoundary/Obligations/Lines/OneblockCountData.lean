/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Statements.LatticeShift
public import AhlbergHoffman.A2.Surface.EndsCCW
public import AhlbergHoffman.A2.Surface.Coalesce
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Statements.IsBigeodesic
public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.Core.Dual
public import AhlbergHoffman.A2.Faces.Core.Calibration
public import AhlbergHoffman.A2.Faces.Core.ShapeEvent
public import AhlbergHoffman.A2.Faces.Core.Collection
public import AhlbergHoffman.A2.EndBoundary.Core.Blocks
public import AhlbergHoffman.A2.Statements.OtherEdges
public import AhlbergHoffman.A2.PartB.Defs
public import AhlbergHoffman.Statements.ToPlane
public import AhlbergHoffman.Statements.UnitDir
public import AhlbergHoffman.A2.PartB.TransferAux.Heavy
public import AhlbergHoffman.A2.PartB.TransferAux.Resample.Probability
public import AhlbergHoffman.A2.PartB.TransferAux.Resample.Count
public import AhlbergHoffman.A2.PartA.FiniteAncestryAux
public import AhlbergHoffman.A2.EndBoundary.Obligations.Lines.OneblockMeasurable
public import AhlbergHoffman.A2.EndBoundary.Obligations.Lines.OneblockWitness
public import AhlbergHoffman.A2.EndBoundary.Obligations.Lines.OneblockCountDataAux

/-!
# Resampling data for the single-edge inequality of `lem:oneblock`
Part IV, Section 2.1 (lem:oneblock: counting against A2(vii)(b), the output multiplicity 2 s_n, the sum of the fixed-edge redraw inequalities).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.A2.EndBoundary

/-- **Resampling data for the single-edge inequality of `lem:oneblock`** (Part IV, Section 2.1). For the constants `(t, δ, γ)` of A2 (vii) (the same `δ` appears in the level events `J h`
with bound `h δ`), every prescription, sign, `k` and level `h`, and every measurable event `G` of metric
configurations: there are measurable input cutoff events `Cn`, eligibility events `elig`, output events `R` and a
constant `b` such that (count) on `A ∩ Cn n`, `A = G ∩ (J h ∖ J (h + 1))`, at least `γ n` eligible edges lie outside the
box `E(K_n)`; (charge) at most `b n` edges outside `E(K_n)` have their output event occurring at any configuration;
(map) lowering an eligible edge of an input of `A ∩ Cn n` below `t - δ` lands in `R n e ∪ Gᶜ`, with `R n e ⊆ Aᶜ`. -/
theorem exists_oneblock_resampling_data (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) :
    ∃ t δ γ : ℝ, 0 < t ∧ 0 < δ ∧ 0 < γ ∧
      (∀ e : Edge, ∀ᵐ ω ∂P, δ < condExp (otherEdges e) P
        ({ω' : Config | (ω' e : ℝ) < t - δ}.indicator fun _ => (1 : ℝ)) ω) ∧
      ∀ (o : ℤ × ℤ) (S : Finset (ℤ × (ℤ × ℤ))) (Bs : List (ℤ × ℤ × ℕ)), (∀ b ∈ Bs, b.1 ≤ b.2.1) →
        ∀ (pos : Bool) (k : ℕ) (J : ℕ → Set Config),
        (∀ h : ℕ, J h = {ω | ∃ m : ℕ, k ≤ m ∧ ∃ q : ℤ → ℤ × ℤ,
          ∃ hq : (∀ j : ℤ, grid.Adj (q j) (q (j + 1))),
          q 0 = o ∧ Function.Injective q ∧ IsBigeodesic ω q ∧ (∀ c ∈ S, q c.1 = c.2) ∧
            (∀ b ∈ Bs, BlockTest ω q hq b.1 b.2.1 (b.2.2 : ℝ)) ∧
            BlockTest ω q hq (if pos then (k : ℤ) else -(m : ℤ)) (if pos then (m : ℤ) else -(k : ℤ))
              ((h : ℝ) * δ)}) →
        ∀ (h : ℕ) (G A : Set Config), MeasurableSet G → (∀ ω ∈ G, IsMetricConfig ω) →
          A = G ∩ (J h \ J (h + 1)) →
          ∃ (b : ℝ) (Cn : ℕ → Set Config) (elig R : ℕ → Edge → Set Config),
            0 < b ∧ (∀ n, MeasurableSet (Cn n)) ∧ Tendsto (fun n => P (Cn n)) atTop (𝓝 1) ∧
            (∀ n e, MeasurableSet (elig n e)) ∧ (∀ n e, MeasurableSet (R n e)) ∧
            (∀ n e, R n e ⊆ Aᶜ) ∧
            (∀ n, ∀ ω ∈ A ∩ Cn n, ∃ Q : Finset Edge,
              (∀ e ∈ Q, ¬ PartB.IsBoxEdge n e ∧ ω ∈ elig n e) ∧ γ * n ≤ Q.card) ∧
            (∀ n ω, ∀ Q : Finset Edge, (∀ e ∈ Q, ¬ PartB.IsBoxEdge n e ∧ ω ∈ R n e) →
              (Q.card : ℝ) ≤ b * n) ∧
            ∀ n e, ¬ PartB.IsBoxEdge n e → ∀ ω ∈ A ∩ Cn n ∩ elig n e,
              ∀ s : ℝ≥0, (s : ℝ) < t - δ → Function.update ω e s ∈ R n e ∪ Gᶜ := by

  classical
  obtain ⟨t, δ, γ, ht, hδ, hγ, hlow, hheavy⟩ := hP.downwardFiniteEnergy
  obtain ⟨L₀, hlength⟩ := hP.linearGeodesicLength
  let L : ℝ := max L₀ 0
  have hL : 0 ≤ L := le_max_right _ _
  let kc : ℕ := ⌈4 * L + 1⌉₊
  refine ⟨t, δ, γ, ht, hδ, hγ, hlow, ?_⟩
  intro o S Bs hBsab pos k J hJ h G A hG hGm hA
  have hJm : ∀ h' : ℕ, MeasurableSet (J h') := fun h' =>
    (measurableSet_oneblockLevel o S Bs pos k ((h' : ℝ) * δ) _ (J h') rfl (hJ h')).2
  obtain ⟨m, q, hmm, hqm, hqw⟩ :=
    exists_measurable_oneblockWitness o S Bs pos k ((h : ℝ) * δ) (J h) (hJ h)
  obtain ⟨m', q', hm'm, hq'm, hq'w⟩ :=
    exists_measurable_oneblockWitness o S Bs pos k (((h + 1 : ℕ) : ℝ) * δ) (J (h + 1)) (hJ (h + 1))
  have hJdef (h' : ℕ) : J h' = oneblockCountDataLevel o S Bs pos k ((h' : ℝ) * δ) := hJ h'
  have hqw' : ∀ ω ∈ oneblockCountDataLevel o S Bs pos k ((h : ℝ) * δ),
      oneblockCountDataWitness o S Bs pos k ((h : ℝ) * δ) m q ω := by
    intro ω hω
    exact hqw ω (by rw [hJdef h]; exact hω)
  have hq'w' : ∀ ω ∈ oneblockCountDataLevel o S Bs pos k (((h + 1 : ℕ) : ℝ) * δ),
      oneblockCountDataWitness o S Bs pos k (((h + 1 : ℕ) : ℝ) * δ) m' q' ω := by
    intro ω hω
    exact hq'w ω (by rw [hJdef (h + 1)]; exact hω)
  have hAm : MeasurableSet A := by
    rw [hA]
    exact hG.inter ((hJm h).diff (hJm (h + 1)))
  have hAmem (ω : Config) (hω : ω ∈ A) : ω ∈ G ∧ ω ∈ J h ∧ ω ∉ J (h + 1) := by
    rw [hA] at hω
    exact ⟨hω.1, hω.2.1, hω.2.2⟩
  -- the tested arm of the input line and the two output arms
  let g : Config → ℕ → ℤ × ℤ := fun ω j => oneblockCountDataArm pos (q ω) j
  have hgm : Measurable g := by
    refine measurable_pi_iff.2 fun j => ?_
    cases pos
    · exact (hqm _)
    · exact (hqm _)
  let out : Bool → Config → ℕ → ℤ × ℤ := fun b ω j => oneblockCountDataArm b (q' ω) j
  have houtm (b : Bool) : Measurable (out b) := by
    refine measurable_pi_iff.2 fun j => ?_
    cases b
    · exact (hq'm _)
    · exact (hq'm _)
  have hmetric (ω : Config) (hω : ω ∈ A) : IsMetricConfig ω := hGm ω (hAmem ω hω).1
  have hray (ω : Config) (hω : ω ∈ A) : g ω ∈ rays ω o := by
    obtain ⟨-, hωJ, -⟩ := hAmem ω hω
    obtain ⟨-, hq, hq0, -, hbi, -⟩ := hqw ω hωJ
    exact oneblockCountData_arm_mem_rays hbi hq0 pos
  obtain ⟨Cut, hCut, hCutlim, hCutcount⟩ := PartB.Transfer.exists_inputCutoff_events P hgm hAm
    (v := o) (x := o) (t := t) hmetric hray k hδ hγ.le
  let B : ℕ := (max |o.1| |o.2|).toNat
  have hroot (n : ℕ) (hBn : B ≤ n) : max |o.1| |o.2| ≤ ((2 * n : ℕ) : ℤ) := by
    have := Int.self_le_toNat (max |o.1| |o.2|)
    have h2 : B ≤ n := hBn
    omega
  let K : ℕ → ℕ := fun n => n * kc
  let C₀ : ℕ → Set Config := fun n =>
    PartB.Transfer.heavyEvent t γ n ∩ PartA.BoxLengthEvent L₀ (2 * n) ∩ Cut n
  let Cn : ℕ → Set Config := fun n => if 0 < n ∧ B ≤ n then C₀ n else ∅
  have hC₀ (n : ℕ) : MeasurableSet (C₀ n) :=
    ((PartB.Transfer.measurableSet_heavyEvent t γ n).inter
      (PartA.measurableSet_boxLengthEvent L₀ (2 * n))).inter (hCut n)
  have hCn (n : ℕ) : MeasurableSet (Cn n) := by
    dsimp only [Cn]
    split_ifs
    · exact hC₀ n
    · exact MeasurableSet.empty
  have hCnmem (n : ℕ) (ω : Config) (hω : ω ∈ Cn n) : ω ∈ C₀ n ∧ 0 < n ∧ B ≤ n := by
    dsimp only [Cn] at hω
    split_ifs at hω with hn
    · exact ⟨hω, hn⟩
    · exact hω.elim
  have htwon : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
    tendsto_atTop_mono (fun n => (by omega : n ≤ 2 * n))
      (tendsto_id : Tendsto (fun n : ℕ => n) atTop atTop)
  have hC₀lim : Tendsto (fun n => P (C₀ n)) atTop (𝓝 1) :=
    PartB.Transfer.tendsto_measure_inter_one P (fun n => (PartB.Transfer.measurableSet_heavyEvent t γ n).inter
      (PartA.measurableSet_boxLengthEvent L₀ (2 * n))) hCut
      (PartB.Transfer.tendsto_measure_inter_one P (PartB.Transfer.measurableSet_heavyEvent t γ)
        (fun n => PartA.measurableSet_boxLengthEvent L₀ (2 * n)) hheavy (hlength.comp htwon)) hCutlim
  have hCnlim : Tendsto (fun n => P (Cn n)) atTop (𝓝 1) := by
    apply hC₀lim.congr'
    filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop B] with n hn hBn
    simp only [Cn, show 0 < n by omega, hBn, and_self, ite_true]
  let R : ℕ → Edge → Set Config := fun n e =>
    Aᶜ ∩ ⋃ b : Bool, PartB.Transfer.prefixEdgeEvent (out b) (K n) e
  have hb : 0 < 2 * (kc : ℝ) + 1 := by positivity
  refine ⟨2 * (kc : ℝ) + 1, Cn, PartB.Transfer.eligibleEvent g o o k t δ, R, hb, hCn, hCnlim,
    PartB.Transfer.measurableSet_eligibleEvent hgm o o k t δ, fun n e =>
      hAm.compl.inter (MeasurableSet.iUnion fun b =>
        PartB.Transfer.measurableSet_prefixEdgeEvent (houtm b) (K n) e),
    fun _ _ _ hω => hω.1, ?_, ?_, ?_⟩
  · intro n ω hω
    have hc := (hCnmem n ω hω.2).1
    exact hCutcount n ω ⟨⟨hω.1, hc.2⟩, hc.1.1⟩
  · intro n ω F hF
    have hcard := oneblockCountData_card_le out (K n) ω F fun e he =>
      mem_iUnion.1 (hF e he).2.2
    have hcard' : (F.card : ℝ) ≤ 2 * (K n : ℝ) := by exact_mod_cast hcard
    dsimp only [K] at hcard' ⊢
    push_cast at hcard' ⊢
    nlinarith only [hcard', (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  · intro n e _ ω hω s hs
    by_cases hω'G : Function.update ω e s ∈ G
    · left
      obtain ⟨hωG, hωJ, hωnot⟩ := hAmem ω hω.1.1
      have hω' := hGm _ hω'G
      obtain ⟨hboxe, hweight, N, i, hmi, hNi, hedge, -⟩ := hω.2
      have hsle : s ≤ ω e := by
        exact_mod_cast (hs.trans ((sub_lt_self t hδ).trans hweight)).le
      have hr : (s : ℝ) + δ < (ω e : ℝ) := by linarith only [hs, hweight]
      obtain ⟨hbi', hmem, b, hb'⟩ := oneblockCountData_point o S Bs hBsab pos k hδ h m q
        (fun ω hω => hqw' ω hω) m' q' (fun ω hω => hq'w' ω hω) ω
        (by rw [← hJdef h]; exact hωJ) (by rw [← hJdef (h + 1)]; exact hωnot) e s hr hω' i hmi hedge
      have hc := hCnmem n ω hω.1.2
      have hbound : ∀ x y : ℤ × ℤ, max |x.1| |x.2| ≤ ((2 * n : ℕ) : ℤ) →
          max |y.1| |y.2| ≤ ((2 * n : ℕ) : ℤ) → ∀ p : grid.Walk x y, p.IsPath → IsGeodesic ω p →
            (p.length : ℝ) ≤ L * ((2 * n : ℕ) : ℝ) := by
        intro u z hu hz p hp hgeo
        exact (hc.1.1.2 u z hu hz p hp hgeo).trans
          (mul_le_mul_of_nonneg_right (le_max_left L₀ 0) (Nat.cast_nonneg (2 * n)))
      obtain ⟨-, hq, hq0, -⟩ := hqw ω hωJ
      have hlen := oneblockCountData_index_le hsle hω' hL hbound hboxe (hroot n hc.2.2) pos
        hbi' hq0 hedge
      push_cast at hlen
      have hceil : 4 * L + 1 ≤ (kc : ℝ) := Nat.le_ceil _
      have hin : i < K n := by
        have hn : (1 : ℝ) ≤ n := by exact_mod_cast hc.2.1
        have hlK : (i + 1 : ℕ) ≤ (K n : ℝ) := by
          dsimp only [K]
          push_cast
          nlinarith only [hlen, mul_le_mul_of_nonneg_right hceil (Nat.cast_nonneg n), hn]
        have : i + 1 ≤ K n := by exact_mod_cast hlK
        omega
      refine ⟨fun ha => ?_, mem_iUnion.2 ⟨b, i, hin, hb'⟩⟩
      have := (hAmem _ ha).2.2
      rw [hJdef (h + 1)] at this
      exact this hmem
    · exact Or.inr hω'G

end AhlbergHoffman.A2.EndBoundary
