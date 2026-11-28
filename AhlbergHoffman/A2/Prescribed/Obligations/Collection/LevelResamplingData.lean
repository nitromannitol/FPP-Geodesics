/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.IsCoalescingFamily
public import AhlbergHoffman.A2.Surface.Coalesce
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Statements.UnitDir
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.Core.Cocycle
public import AhlbergHoffman.A2.Prescribed.Core.Terminal
public import AhlbergHoffman.A2.Prescribed.Core.DeletedDistance
public import AhlbergHoffman.A2.Faces.Core.Calibration
public import AhlbergHoffman.A2.Faces.Core.Collection
public import AhlbergHoffman.A2.Faces.Core.ShapeEvent
public import AhlbergHoffman.A2.PartB.Defs
public import AhlbergHoffman.A2.Statements.OtherEdges
public import AhlbergHoffman.A2.Statements.LatticeShift
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.A2.PartA.FiniteAncestryAux
public import AhlbergHoffman.A2.Prescribed.Obligations.Collection.LevelMeasurable
public import AhlbergHoffman.A2.Prescribed.Obligations.Collection.LevelWitness
public import AhlbergHoffman.A2.Prescribed.Obligations.Collection.LevelLowered
public import AhlbergHoffman.A2.Prescribed.Obligations.Collection.LevelRestored
public import AhlbergHoffman.A2.Prescribed.Obligations.Collection.LevelResamplingDataAux
public import AhlbergHoffman.A2.Prescribed.Obligations.Collection.LevelResamplingDataAuxGeometry

/-!
# Resampling data for the single-edge inequality
Part III, Section 2 (lem:collection: counting against (vii)(b), sum of the redraw inequalities).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.A2.Prescribed

/-- **Resampling data for the single-edge inequality** (Part III, Section 2). For the constants
`(t, δ, γ)` of A2 (vii) (the same `δ` appears in `J_h`), every prescription `L` (with the trivial path at `a`), site
`v` and level `h`, and every measurable event `G` of metric configurations: there are measurable input
cutoff events `Cn`, eligibility events `elig`, output events `R` and a constant `b` with
(count) at least `γ n` eligible edges outside the box `E(K_n)` on `A ∩ Cn n`, `A = G ∩ (J_h ∖ J_{h+1})`;
(charge) at most `b n` edges outside `E(K_n)` have their output event occurring at any configuration;
(map) lowering an eligible edge of an input of `A ∩ Cn n` below `t - δ` lands in `R n e ∪ Gᶜ`, with `R n e ⊆ Aᶜ`. -/
theorem exists_level_resampling_data (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (F : Filter (ℤ × ℤ)) (T : ℕ → Set (ℤ × ℤ))
    (hT : F.HasBasis (fun _ : ℕ => True) T) (hTmono : Antitone T) (hF : F ≤ cofinite) :
    ∃ t δ γ : ℝ, 0 < t ∧ 0 < δ ∧ 0 < γ ∧
      (∀ e : Edge, ∀ᵐ ω ∂P, δ < condExp (otherEdges e) P
        ({ω' : Config | (ω' e : ℝ) < t - δ}.indicator fun _ => (1 : ℝ)) ω) ∧
      ∀ (a : ℤ × ℤ) (L : List (Σ u : ℤ × ℤ, grid.Walk u a)),
        (⟨a, SimpleGraph.Walk.nil⟩ : Σ u : ℤ × ℤ, grid.Walk u a) ∈ L →
        ∀ (v : ℤ × ℤ) (J : ℤ → Set Config),
          (∀ h : ℤ, J h = {ω | ∃ (a' : ℤ × ℤ) (W : grid.Walk a a'), ∃ᶠ z in F,
            (∀ x ∈ L, ∃ p : grid.Walk x.1 z, IsGeodesic ω p ∧ (x.2.append W).length < p.length ∧
              ∀ l ≤ (x.2.append W).length, p.getVert l = (x.2.append W).getVert l) ∧
            ENNReal.ofReal ((passageTime ω a z : ℝ) + (h : ℝ) * δ) ≤
              deletedPassageTime ω {f | f ∈ W.edges} v z}) →
        ∀ (h : ℤ) (G A : Set Config), MeasurableSet G → (∀ ω ∈ G, IsMetricConfig ω) →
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
  refine ⟨t, δ, γ, ht, hδ, hγ, hlow, ?_⟩
  intro a L hL v J hJ h G A hG hGm hA
  -- measurability of `A`
  have hAm : MeasurableSet A := by
    rw [hA]
    exact hG.inter ((measurableSet_level F T hT δ a L v J hJ h).1.diff
      (measurableSet_level F T hT δ a L v J hJ (h + 1)).1)
  have hAmem (ω : Config) (hω : ω ∈ A) : ω ∈ G ∧ ω ∈ J h ∧ ω ∉ J (h + 1) := by
    rw [hA] at hω
    exact ⟨hω.1, hω.2.1, hω.2.2⟩
  -- input and output witnesses
  obtain ⟨W, z, g, hWm, -, hgm, hwit⟩ :=
    exists_borel_level_witness F T hT hTmono hF δ a L hL v J hJ h
  obtain ⟨W', z', g', -, -, hgm', hwit'⟩ :=
    exists_borel_level_witness F T hT hTmono hF δ a L hL v J hJ (h + 1)
  have hg : Measurable g := Measurable.of_eval hgm
  have hg' : Measurable g' := Measurable.of_eval hgm'
  have hℓ : Measurable fun ω => (W ω).2.length := measurable_levelRes_length hWm
  have hmetric (ω : Config) (hω : ω ∈ A) : IsMetricConfig ω := hGm ω (hAmem ω hω).1
  have hray (ω : Config) (hω : ω ∈ A) : g ω ∈ rays ω a := (hwit ω (hAmem ω hω).2.1).2.2.1
  -- constants
  let L₁ : ℝ := max L₀ 0
  have hL₁ : 0 ≤ L₁ := le_max_right _ _
  let k : ℕ := ⌈4 * L₁ + 1⌉₊
  let K : ℕ → ℕ := fun n => n * k
  obtain ⟨B, haB, hB⟩ := exists_levelRes_boxBound a L
  obtain ⟨Cut, hCut, hCutlim, hCutcount⟩ := exists_levelResCutoff_events P
    (ℓ := fun ω => (W ω).2.length) hℓ hg hAm hmetric hray (t := t) hγ.le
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
    PartB.Transfer.tendsto_measure_inter_one P
      (fun n => (PartB.Transfer.measurableSet_heavyEvent t γ n).inter
        (PartA.measurableSet_boxLengthEvent L₀ (2 * n))) hCut
      (PartB.Transfer.tendsto_measure_inter_one P (PartB.Transfer.measurableSet_heavyEvent t γ)
        (fun n => PartA.measurableSet_boxLengthEvent L₀ (2 * n)) hheavy
        (hlength.comp htwon)) hCutlim
  have hCnlim : Tendsto (fun n => P (Cn n)) atTop (𝓝 1) := by
    apply hC₀lim.congr'
    filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop B] with n hn hBn
    simp only [Cn, show 0 < n by omega, hBn, and_self, ite_true]
  let R : ℕ → Edge → Set Config := fun n e => Aᶜ ∩ PartB.Transfer.prefixEdgeEvent g' (K n) e
  refine ⟨(k : ℝ) + 1, Cn, levelResElig (fun ω => (W ω).2.length) g t, R,
    add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) zero_lt_one, hCn, hCnlim,
    fun n e => measurableSet_levelResElig hℓ hg t n e,
    fun n e => hAm.compl.inter (PartB.Transfer.measurableSet_prefixEdgeEvent hg' (K n) e),
    fun _ _ _ hω => hω.1, ?_, ?_, ?_⟩
  · intro n ω hω
    have hc := (hCnmem n ω hω.2).1
    exact hCutcount n ω ⟨⟨hω.1, hc.2⟩, hc.1.1⟩
  · intro n ω Q hQ
    have hcard := PartB.Transfer.card_le_of_prefixEdgeEvent g' (K n) ω Q fun e he => (hQ e he).2.2
    have hcard' : (Q.card : ℝ) ≤ (K n : ℝ) := by exact_mod_cast hcard
    dsimp only [K] at hcard'
    push_cast at hcard'
    nlinarith only [hcard', (Nat.cast_nonneg n : (0 : ℝ) ≤ n), (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  · intro n e hebox ω hω s hs
    by_cases hω'G : Function.update ω e s ∈ G
    · left
      obtain ⟨⟨hωA, hωC⟩, hel⟩ := hω
      have hc := hCnmem n ω hωC
      obtain ⟨hbox2, hweight, i, hi, hei⟩ := hel
      obtain ⟨hωG, hωJ, hωJ'⟩ := hAmem ω hωA
      obtain ⟨hzT, hzW, hgray, hgW, hgz⟩ := hwit ω hωJ
      have hωm := hGm ω hωG
      have hω'm := hGm _ hω'G
      have hsle : s ≤ ω e := by
        exact_mod_cast (hs.trans ((sub_lt_self t hδ).trans hweight)).le
      have heL := levelRes_not_mem_edges hB hc.2.2 hebox
      have hz : Tendsto (z ω) atTop F :=
        hT.tendsto_right_iff.2 fun j _ =>
          eventually_atTop.2 ⟨j, fun m hm => hTmono hm (hzT m)⟩
      have hmem : Function.update ω e s ∈ J (h + 1) :=
        update_mem_level_succ ω hωm F δ t hδ a L v J hJ h (W ω).1 (W ω).2 (z ω) hz hzW (g ω)
          hgray hgW hgz e s hweight hs i hi hei
      obtain ⟨hzT', hzW', hgray', hgW', hgz'⟩ := hwit' _ hmem
      have hz' : Tendsto (z' (Function.update ω e s)) atTop F :=
        hT.tendsto_right_iff.2 fun j _ =>
          eventually_atTop.2 ⟨j, fun m hm => hTmono hm (hzT' m)⟩
      have hprefix := prefix_eq_of_level_witness_update ω hωm F δ a L v J hJ h hωJ' e s hsle
        hω'm heL (g ω) hgray i hei (W' (Function.update ω e s)).1 (W' (Function.update ω e s)).2
        (z' (Function.update ω e s)) hz' hzW' (g' (Function.update ω e s)) hgray' hgz'
      have hei' : s(g' (Function.update ω e s) i, g' (Function.update ω e s) (i + 1)) =
          (e : Sym2 (ℤ × ℤ)) := by
        rw [hprefix i (by omega), hprefix (i + 1) le_rfl]
        exact hei
      have hbound : ∀ x y : ℤ × ℤ, max |x.1| |x.2| ≤ ((2 * n : ℕ) : ℤ) →
          max |y.1| |y.2| ≤ ((2 * n : ℕ) : ℤ) → ∀ p : grid.Walk x y,
            p.IsPath → IsGeodesic ω p → (p.length : ℝ) ≤ L₁ * ((2 * n : ℕ) : ℝ) := by
        intro x y hx hy p hp hgeo
        exact (hc.1.1.2 x y hx hy p hp hgeo).trans
          (mul_le_mul_of_nonneg_right (le_max_left L₀ 0) (Nat.cast_nonneg (2 * n)))
      have haB2 : max |a.1| |a.2| ≤ ((2 * n : ℕ) : ℤ) := by
        have := haB
        have hBn : (B : ℤ) ≤ n := by exact_mod_cast hc.2.2
        push_cast
        omega
      have hlt := levelRes_index_lt hsle hω'm hc.2.1 hL₁ (Nat.le_ceil _) hbound hbox2 haB2
        hgray' hei'
      exact ⟨fun ha => (hAmem _ ha).2.2 hmem, i, hlt, hei'⟩
    · exact Or.inr hω'G

end AhlbergHoffman.A2.Prescribed
