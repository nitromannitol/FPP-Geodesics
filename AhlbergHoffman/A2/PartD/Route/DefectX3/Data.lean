/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartD.Route.DefectX3.EditGood
public import AhlbergHoffman.A2.PartD.Route.DefectX3.Lowering
public import AhlbergHoffman.A2.PartD.Route.DefectX3.Counting
public import AhlbergHoffman.A2.PartB.TransferAux.Resample.Probability
public import AhlbergHoffman.A2.PartB.TransferAux.Resample.Count

/-!
# Resampling data for divergent competing defects

The proof establishes the data for positive-length finite witnesses first, and then deduces the statement for
the exact finite-walk events. The extra inclusion is also used to prove the divergence of the competing defect.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology

namespace AhlbergHoffman.A2.PartD

/-- The resampling data for the positive-length event. -/
theorem defectX3_exists_positive_resampling_data (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {r : Plane →L[ℝ] ℝ}
    (hG : IsCanonicalFamily P G r) {t δ γ : ℝ} (hδ : 0 < δ) (hγ : 0 < γ)
    (hheavy : Tendsto (fun n => P (PartB.Transfer.heavyEvent t γ n)) atTop (𝓝 1))
    (v y : ℤ × ℤ) :
    ∃ (b : ℝ) (Gfull A : Set Config) (C : ℕ → Set Config) (elig R : ℕ → Edge → Set Config),
      0 < b ∧ MeasurableSet Gfull ∧ (∀ᵐ ω ∂P, ω ∈ Gfull) ∧
      MeasurableSet A ∧ defectX3PositiveFailure G δ v y ∩ Gfull ⊆ A ∧
      (∀ n, MeasurableSet (C n)) ∧ Tendsto (fun n => P (C n)) atTop (𝓝 1) ∧
      (∀ n e, MeasurableSet (elig n e)) ∧ (∀ n e, MeasurableSet (R n e)) ∧
      (∀ n e, R n e ⊆ Aᶜ) ∧
      (∀ n, ∀ ω ∈ A ∩ C n, ∃ F : Finset Edge,
        (∀ e ∈ F, ¬ PartB.IsBoxEdge n e ∧ ω ∈ elig n e) ∧ γ * n ≤ F.card) ∧
      (∀ n ω, ∀ F : Finset Edge,
        (∀ e ∈ F, ¬ PartB.IsBoxEdge n e ∧ ω ∈ R n e) → (F.card : ℝ) ≤ b * n) ∧
      ∀ n e, ¬ PartB.IsBoxEdge n e → ∀ ω ∈ A ∩ C n ∩ elig n e,
        ∀ s : ℝ≥0, (s : ℝ) < t - δ → Function.update ω e s ∈ R n e ∪ Gfullᶜ := by
  classical
  obtain ⟨Gfull, hGfull, hGae, hgood, hedit⟩ := exists_finite_edit_good_set P hP hG
  let A := Gfull ∩ defectX3PositiveFailure G δ v y
  have hA : MeasurableSet A := hGfull.inter (defectX3_measurableSet_positiveFailure hG.1.1 δ v y)
  obtain ⟨L₀, hlength⟩ := hP.linearGeodesicLength
  let L := max L₀ 0
  have hL : 0 ≤ L := le_max_right _ _
  let k : ℕ := ⌈4 * L + 1⌉₊
  let K : ℕ → ℕ := fun n => n * k
  let b : ℝ := (k : ℝ) + 1
  have hb : 0 < b := add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) zero_lt_one
  let C₀ : ℕ → Set Config := fun n =>
    PartB.Transfer.heavyEvent t γ n ∩ PartA.BoxLengthEvent L₀ (2 * n)
  let C : ℕ → Set Config := fun n => if 0 < n ∧ max |v.1| |v.2| ≤ (n : ℤ) then C₀ n else ∅
  have hC₀ (n : ℕ) : MeasurableSet (C₀ n) :=
    (PartB.Transfer.measurableSet_heavyEvent t γ n).inter (PartA.measurableSet_boxLengthEvent L₀ (2 * n))
  have hC (n : ℕ) : MeasurableSet (C n) := by
    dsimp only [C]
    split_ifs
    · exact hC₀ n
    · exact MeasurableSet.empty
  have hCmem (n : ℕ) (ω : Config) (hω : ω ∈ C n) :
      ω ∈ C₀ n ∧ 0 < n ∧ max |v.1| |v.2| ≤ (n : ℤ) := by
    dsimp only [C] at hω
    split_ifs at hω with hn
    · exact ⟨hω, hn⟩
    · exact hω.elim
  have htwon : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
    tendsto_atTop_mono (fun n => (by omega : n ≤ 2 * n))
      (tendsto_id : Tendsto (fun n : ℕ => n) atTop atTop)
  have hC₀lim : Tendsto (fun n => P (C₀ n)) atTop (𝓝 1) :=
    PartB.Transfer.tendsto_measure_inter_one P (PartB.Transfer.measurableSet_heavyEvent t γ)
      (fun n => PartA.measurableSet_boxLengthEvent L₀ (2 * n)) hheavy (hlength.comp htwon)
  have hClim : Tendsto (fun n => P (C n)) atTop (𝓝 1) := by
    apply hC₀lim.congr'
    filter_upwards [eventually_ge_atTop 1,
      eventually_ge_atTop (max |v.1| |v.2|).toNat] with n hn hvn
    have hvn' : max |v.1| |v.2| ≤ (n : ℤ) := by
      have := Int.self_le_toNat (max |v.1| |v.2|)
      omega
    simp only [C, show 0 < n by omega, hvn', and_self, ite_true]
  have hGv : Measurable (fun ω => G ω v) := (measurable_pi_apply v).comp hG.1.1
  let R : ℕ → Edge → Set Config := fun n e =>
    {ω | G ω v 1 = y} ∩ PartB.Transfer.prefixEdgeEvent (fun ω => G ω v) (K n) e
  have hR (n : ℕ) (e : Edge) : MeasurableSet (R n e) :=
    (measurableSet_eq_fun ((measurable_pi_apply 1).comp hGv) measurable_const).inter
      (PartB.Transfer.measurableSet_prefixEdgeEvent hGv (K n) e)
  refine ⟨b, Gfull, A, C, defectEligible G t δ v y, R, hb, hGfull, hGae, hA,
    (fun _ hω => ⟨hω.2, hω.1⟩), hC, hClim,
    measurableSet_defectEligible hG.1.1 t δ v y, hR, ?_, ?_, ?_, ?_⟩
  · intro n e ω hω hωA
    exact hωA.2.1 hω.1
  · intro n ω hω
    have hc := hCmem n ω hω.2
    exact defectX3_count_eligible_of_positiveFailure (hgood ω hω.1.1).1 hδ hγ.le hc.2.1
      hc.2.2 hω.1.2 hc.1.1 hc.1.2
  · intro n ω H hH
    have hcard := PartB.Transfer.card_le_of_prefixEdgeEvent (fun ω => G ω v) (K n) ω H
      (fun e he => (hH e he).2.2)
    have hcard' : (H.card : ℝ) ≤ K n := by exact_mod_cast hcard
    dsimp only [K, b] at hcard' ⊢
    push_cast at hcard' ⊢
    nlinarith only [hcard', (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  · intro n e _ ω hω s hs
    by_cases hω'G : Function.update ω e s ∈ Gfull
    · left
      have hωG : ω ∈ Gfull := hω.1.1.1
      obtain ⟨hin, hweight, w, p, hp, hlen, hy, hlast, hdef⟩ := hω.2
      have hsle : s ≤ ω e := by
        exact_mod_cast (hs.trans ((sub_lt_self t hδ).trans hweight)).le
      have hω' := hgood _ hω'G
      have hg := hgood ω hωG
      have hB := R418.isBusemann_familyBusemann hg.2.1 hg.2.2 v
      have hcoal : Coalesce (G (Function.update ω e s) v) (G ω v) :=
        PartA.coalesce_symmetric (hedit ω hωG _ hω'G {e}
          (fun f hf => by rw [Function.update_of_ne (by simpa only [Finset.mem_singleton] using hf)]) v v)
      obtain ⟨hfirst, l, hl⟩ := update_canonical_through_edge hg.1 (by linarith only [hweight, hs])
        hω'.1 hp hlen hy hlast hB hdef (hω'.2.1 v) hcoal
      have hc := hCmem n ω hω.1.2
      have hbound : ∀ u z : ℤ × ℤ, max |u.1| |u.2| ≤ (2 * n : ℕ) →
          max |z.1| |z.2| ≤ (2 * n : ℕ) → ∀ q : grid.Walk u z,
            q.IsPath → IsGeodesic ω q → (q.length : ℝ) ≤ L * ((2 * n : ℕ) : ℝ) := by
        intro u z hu hz q hq hgeo
        exact (hc.1.2 u z hu hz q hq hgeo).trans
          (mul_le_mul_of_nonneg_right (le_max_left L₀ 0) (Nat.cast_nonneg (2 * n)))
      have hv2 : max |v.1| |v.2| ≤ (2 * n : ℕ) := by
        push_cast
        have := hc.2.2
        omega
      have hlenbound := PartB.Transfer.edge_index_le_of_update hsle hω'.1 hbound hin hv2
        (hω'.2.1 v) hl hL
      push_cast at hlenbound
      have hceil : 4 * L + 1 ≤ (k : ℝ) := Nat.le_ceil _
      have hln : l < K n := by
        have hn : (1 : ℝ) ≤ n := by exact_mod_cast hc.2.1
        have hlK : (l + 1 : ℕ) ≤ (K n : ℝ) := by
          dsimp only [K]
          push_cast
          nlinarith only [hlenbound, mul_le_mul_of_nonneg_right hceil (Nat.cast_nonneg n), hn]
        have : l + 1 ≤ K n := by exact_mod_cast hlK
        omega
      exact ⟨hfirst, l, hln, hl⟩
    · exact Or.inr hω'G

end AhlbergHoffman.A2.PartD
