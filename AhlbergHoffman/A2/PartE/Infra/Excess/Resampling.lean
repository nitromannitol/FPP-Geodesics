/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartE.Infra.Excess.UpdateBound
public import AhlbergHoffman.A2.PartE.Infra.Excess.Measurable
public import AhlbergHoffman.A2.PartE.Infra.Excess.FixedSlope
public import AhlbergHoffman.A2.PartB.Obligations.Count
public import AhlbergHoffman.A2.PartB.TransferAux.Resample.Input
public import AhlbergHoffman.A2.PartB.TransferAux.Resample.Count
public import AhlbergHoffman.A2.PartB.TransferAux.Resample.Probability
public import AhlbergHoffman.A2.PartB.TransferAux.Resample.Events
public import AhlbergHoffman.A2.PartB.TransferAux.Lowering
public import AhlbergHoffman.A2.PartB.TransferAux.Output
public import AhlbergHoffman.A2.PartA.FiniteAncestryAux
public import AhlbergHoffman.A2.PartD.Obligations.EndpointFlow
import Mathlib.Tactic.Linarith.NNRealPreprocessor

/-!
# The resampling data and the null band of the divergent excess

Definitions and results for the proof that the excess over the canonical ray diverges.

* `excessNull_phi Ga x P₁ ω` is the `EReal` supremum `Φ_{x,P₁}(ω) = sup_m sup_{ρ ∈ Cyl_x(P₁; ω)} (T(x, g_m) -
  B_ρ(x, g_m))` over the canonical ray `g = G_a(x)`;
* `excessNull_eventPlus` is the event `E⁺_{x,P₁}`: metric, `G_a(x)` a ray, `P₁` not the prefix of `G_a(x)`,
  `Cyl_x(P₁) ≠ ∅`; it is Borel (`excessNull_measurableSet_eventPlus`);
* `excessNull_band Ga x P₁ r₀ δ` is `E⁺ ∩ {r₀ ≤ Φ ≤ r₀ + δ/2}`;
* `excessNull_exists_resampling_data` is the data of the input cutoff, the outputs `R_n(e) = Aᶜ ∩
  {e among the first κ_n edges of G_a(x)}` and the lowering map of the resampling count;
* `excessNull_measure_band_eq_zero`: the band is null (by the resampling inequality).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open AhlbergHoffman AhlbergHoffman.A2 AhlbergHoffman.A2.PartD

namespace AhlbergHoffman.A2.PartE

/-! ### The event `E⁺`, the excess `Φ` and the band -/

/-- The excess `Φ_{x,P₁}(ω)` of the canonical ray over the cylinder, in `EReal`. -/
noncomputable def excessNull_phi (Ga : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (x : ℤ × ℤ) (P₁ : List (ℤ × ℤ))
    (ω : Config) : EReal :=
  ⨆ (m : ℕ) (ρ : ℕ → ℤ × ℤ) (_ : ρ ∈ cyl ω x P₁), ((rayExcess ω x (Ga ω x m) ρ : ℝ) : EReal)

/-- The event `E⁺_{x,P₁}`. -/
def excessNull_eventPlus (Ga : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (x : ℤ × ℤ) (P₁ : List (ℤ × ℤ)) :
    Set Config :=
  {ω : Config | IsMetricConfig ω ∧ Ga ω x ∈ rays ω x ∧
    pathPrefix (Ga ω x) P₁.length ≠ P₁ ∧ (cyl ω x P₁).Nonempty}

/-- The band `E⁺ ∩ {r₀ ≤ Φ ≤ r₀ + δ / 2}`. -/
def excessNull_band (Ga : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (x : ℤ × ℤ) (P₁ : List (ℤ × ℤ)) (r₀ δ : ℝ) :
    Set Config :=
  {ω : Config | ω ∈ excessNull_eventPlus Ga x P₁ ∧ ((r₀ : ℝ) : EReal) ≤ excessNull_phi Ga x P₁ ω ∧
    excessNull_phi Ga x P₁ ω ≤ ((r₀ + δ / 2 : ℝ) : EReal)}

theorem excessNull_measurableSet_pathPrefix_eq {G : Config → ℕ → ℤ × ℤ} (hG : Measurable G) (n : ℕ)
    (P₁ : List (ℤ × ℤ)) : MeasurableSet {ω : Config | pathPrefix (G ω) n = P₁} := by
  have heq : {ω : Config | pathPrefix (G ω) n = P₁} =
      {ω : Config | n = P₁.length ∧ ∀ i : Fin P₁.length, G ω (i + 1) = P₁[i]} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro h
      rw [← h]
      exact ⟨by simp, fun i => (getElem_pathPrefix _ _ _ _).symm⟩
    · rintro ⟨hn, h⟩
      subst hn
      apply List.ext_getElem (by simp)
      intro i h1 h2
      rw [getElem_pathPrefix]
      exact h ⟨i, h2⟩
  rw [heq]
  refine (PartB.Transfer.measurableSet_const_pred _).inter ?_
  refine PartB.Transfer.measurableSet_all fun i => ?_
  exact measurableSet_eq_fun ((measurable_pi_apply _).comp hG) measurable_const

/-- **S4b**: the event `E⁺_{x,P₁}` is Borel. -/
theorem excessNull_measurableSet_eventPlus {Ga : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hGa : Measurable Ga)
    (x : ℤ × ℤ) (P₁ : List (ℤ × ℤ)) :
    MeasurableSet {ω : Config | IsMetricConfig ω ∧ Ga ω x ∈ rays ω x ∧
      pathPrefix (Ga ω x) P₁.length ≠ P₁ ∧ (cyl ω x P₁).Nonempty} := by
  have hGx : Measurable fun ω => Ga ω x := (measurable_pi_apply x).comp hGa
  exact measurableSet_isMetricConfig.inter
    ((PartB.Transfer.measurableSet_mem_rays measurable_id hGx x).inter
      ((excessNull_measurableSet_pathPrefix_eq hGx _ P₁).compl.inter (measurableSet_cyl_nonempty x P₁)))

theorem excessNull_measurable_phi {Ga : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hGa : Measurable Ga)
    (x : ℤ × ℤ) (P₁ : List (ℤ × ℤ)) : Measurable (excessNull_phi Ga x P₁) :=
  measurable_iSup_iSup_cyl_rayExcess hGa x P₁

theorem excessNull_measurableSet_band {Ga : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hGa : Measurable Ga)
    (x : ℤ × ℤ) (P₁ : List (ℤ × ℤ)) (r₀ δ : ℝ) : MeasurableSet (excessNull_band Ga x P₁ r₀ δ) := by
  have hΦ := excessNull_measurable_phi hGa x P₁
  exact (excessNull_measurableSet_eventPlus hGa x P₁).inter
    ((measurableSet_le measurable_const hΦ).inter (measurableSet_le hΦ measurable_const))

/-! ### The deterministic lowering step -/

/-- (P7) at the level of bands: if `Φ(ω) ≤ r₀ + δ/2`, the canonical ray of `ω` traverses the edge `e` after
the prefix of length `|P₁|`, and `e` is lowered by more than `δ`, then the lowered configuration is not in the
band (provided both configurations are fixed-slope good). -/
theorem excessNull_not_mem_band_update {Ga : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {a : Plane →L[ℝ] ℝ}
    {ω : Config} {e : Edge} {s : ℝ≥0} {x : ℤ × ℤ} {i : ℕ} {P₁ : List (ℤ × ℤ)} {r₀ δ : ℝ}
    (hω : IsFixedSlopeGood Ga a ω) (hω' : IsFixedSlopeGood Ga a (Function.update ω e s))
    (hs : s ≤ ω e) (hi : s(Ga ω x i, Ga ω x (i + 1)) = (e : Sym2 (ℤ × ℤ))) (hle : P₁.length ≤ i)
    (hne : pathPrefix (Ga ω x) P₁.length ≠ P₁) (hd : δ < (ω e : ℝ) - s)
    (hΦ : excessNull_phi Ga x P₁ ω ≤ ((r₀ + δ / 2 : ℝ) : EReal)) :
    Function.update ω e s ∉ excessNull_band Ga x P₁ r₀ δ := by
  intro hband
  obtain ⟨hE, hlo, -⟩ := hband
  have hcyl' : (cyl (Function.update ω e s) x P₁).Nonempty := hE.2.2.2
  have hc : ∀ ρ ∈ cyl ω x P₁, ∀ m, rayExcess ω x (Ga ω x m) ρ ≤ r₀ + δ / 2 := by
    intro ρ hρ m
    have h1 : ((rayExcess ω x (Ga ω x m) ρ : ℝ) : EReal) ≤ excessNull_phi Ga x P₁ ω :=
      le_iSup_of_le m (le_iSup_of_le ρ (le_iSup_of_le hρ le_rfl))
    exact EReal.coe_le_coe_iff.1 (h1.trans hΦ)
  have h0 := sub_nonneg_of_rayExcess_update_le hω hω' hs hi hle hne hc hcyl'
  have hb := rayExcess_update_le hω hω' hs hi hle hne hc
  have hΦ' : excessNull_phi Ga x P₁ (Function.update ω e s) ≤
      ((r₀ + δ / 2 - ((ω e : ℝ) - s) : ℝ) : EReal) := by
    refine iSup_le fun m => iSup_le fun ρ => iSup_le fun hρ => ?_
    exact EReal.coe_le_coe_iff.2 (hb ρ hρ m)
  have := EReal.coe_le_coe_iff.1 (hlo.trans hΦ')
  linarith

/-! ### The resampling data -/

/-- **The resampling data** for the band `E⁺ ∩ {r₀ ≤ Φ ≤ r₀ + δ / 2}`: the input cutoff, the output events
`R_n(e) = Aᶜ ∩ {e is among the first `κ_n` edges of G_a(x)}` and the lowering map. -/
theorem excessNull_exists_resampling_data (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {Ga : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {a : Plane →L[ℝ] ℝ}
    (hGa : IsCanonicalFamily P Ga a) {t δ γ : ℝ} (hδ : 0 < δ) (hγ : 0 < γ)
    (hheavy : Tendsto (fun n => P (PartB.Transfer.heavyEvent t γ n)) atTop (𝓝 1))
    (x : ℤ × ℤ) (P₁ : List (ℤ × ℤ)) (r₀ : ℝ) :
    ∃ (b : ℝ) (Gfull A : Set Config) (C : ℕ → Set Config) (elig R : ℕ → Edge → Set Config),
      0 < b ∧ MeasurableSet Gfull ∧ (∀ᵐ ω ∂P, ω ∈ Gfull) ∧
      MeasurableSet A ∧ excessNull_band Ga x P₁ r₀ δ ∩ Gfull ⊆ A ∧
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
  obtain ⟨Gfull, hGfull, hGae, hgood⟩ := exists_isFixedSlopeGood_set P hP hGa
  have hGx : Measurable fun ω => Ga ω x := (measurable_pi_apply x).comp hGa.1.1
  let A : Set Config := Gfull ∩ excessNull_band Ga x P₁ r₀ δ
  have hA : MeasurableSet A := hGfull.inter (excessNull_measurableSet_band hGa.1.1 x P₁ r₀ δ)
  have hmetric (ω : Config) (hω : ω ∈ A) : IsMetricConfig ω := hω.2.1.1
  have hray (ω : Config) (hω : ω ∈ A) : (fun ω => Ga ω x) ω ∈ rays ω x := hω.2.1.2.1
  obtain ⟨Cut, hCut, hCutlim, hCutcount⟩ := PartB.Transfer.exists_inputCutoff_events P
    (h := fun ω => Ga ω x) hGx (D := A) hA (v := x) (x := x) hmetric hray P₁.length
    (t := t) (δ := δ) (γ := γ) hδ hγ.le
  obtain ⟨L₀, hlength⟩ := hP.linearGeodesicLength
  let L := max L₀ 0
  have hL : 0 ≤ L := le_max_right _ _
  let k : ℕ := ⌈4 * L + 1⌉₊
  let K : ℕ → ℕ := fun n => n * k
  let b : ℝ := (k : ℝ) + 1
  have hb : 0 < b := add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) zero_lt_one
  let B : ℕ := (max |x.1| |x.2|).toNat
  let C₀ : ℕ → Set Config := fun n =>
    PartB.Transfer.heavyEvent t γ n ∩ PartA.BoxLengthEvent L₀ (2 * n) ∩ Cut n
  let C : ℕ → Set Config := fun n => if 0 < n ∧ B ≤ n then C₀ n else ∅
  have hC₀ (n : ℕ) : MeasurableSet (C₀ n) :=
    ((PartB.Transfer.measurableSet_heavyEvent t γ n).inter
      (PartA.measurableSet_boxLengthEvent L₀ (2 * n))).inter (hCut n)
  have hC (n : ℕ) : MeasurableSet (C n) := by
    dsimp only [C]
    split_ifs
    · exact hC₀ n
    · exact MeasurableSet.empty
  have hCmem (n : ℕ) (ω : Config) (hω : ω ∈ C n) : ω ∈ C₀ n ∧ 0 < n ∧ B ≤ n := by
    dsimp only [C] at hω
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
  have hClim : Tendsto (fun n => P (C n)) atTop (𝓝 1) := by
    apply hC₀lim.congr'
    filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop B] with n hn hBn
    simp only [C, show 0 < n by omega, hBn, and_self, ite_true]
  let R : ℕ → Edge → Set Config := fun n e =>
    Aᶜ ∩ PartB.Transfer.prefixEdgeEvent (fun ω => Ga ω x) (K n) e
  refine ⟨b, Gfull, A, C, PartB.Transfer.eligibleEvent (fun ω => Ga ω x) x x P₁.length t δ, R, hb, hGfull,
    hGae, hA, (fun _ hω => ⟨hω.2, hω.1⟩), hC, hClim,
    PartB.Transfer.measurableSet_eligibleEvent hGx x x P₁.length t δ,
    fun n e => hA.compl.inter (PartB.Transfer.measurableSet_prefixEdgeEvent hGx (K n) e),
    fun _ _ _ hω => hω.1, ?_, ?_, ?_⟩
  · intro n ω hω
    have hc := (hCmem n ω hω.2).1
    exact hCutcount n ω ⟨⟨hω.1, hc.2⟩, hc.1.1⟩
  · intro n ω F hF
    have hcard := PartB.Transfer.card_le_of_prefixEdgeEvent (fun ω => Ga ω x) (K n) ω F
      (fun e he => (hF e he).2.2)
    have hcard' : (F.card : ℝ) ≤ K n := by exact_mod_cast hcard
    dsimp only [K, b] at hcard' ⊢
    push_cast at hcard' ⊢
    nlinarith only [hcard', (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  · intro n e _ ω hω s hs
    by_cases hω'G : Function.update ω e s ∈ Gfull
    · left
      have hωA : ω ∈ A := hω.1.1
      have hωG : ω ∈ Gfull := hωA.1
      have hωE : ω ∈ excessNull_eventPlus Ga x P₁ := hωA.2.1
      have hωband : ω ∈ excessNull_band Ga x P₁ r₀ δ := hωA.2
      have hω₁ := hgood ω hωG
      have hω' := hgood _ hω'G
      obtain ⟨hin, hweight, N, i, hmi, hNi, he, -⟩ := hω.2
      have hsle : s ≤ ω e := by
        exact_mod_cast (hs.trans ((sub_lt_self t hδ).trans hweight)).le
      have hd : δ < (ω e : ℝ) - s := by linarith only [hweight, hs]
      have hnot := excessNull_not_mem_band_update hω₁ hω' hsle he hmi hωE.2.2.1 hd hωband.2.2
      have hG' : Ga (Function.update ω e s) x = Ga ω x := canonicalRay_update_eq hω₁ hω' hsle he
      have hc := hCmem n ω hω.1.2
      have hbound : ∀ u z : ℤ × ℤ, max |u.1| |u.2| ≤ (2 * n : ℕ) →
          max |z.1| |z.2| ≤ (2 * n : ℕ) → ∀ p : grid.Walk u z,
            p.IsPath → IsGeodesic ω p → (p.length : ℝ) ≤ L * ((2 * n : ℕ) : ℝ) := by
        intro u z hu hz p hp hgeo
        exact (hc.1.1.2 u z hu hz p hp hgeo).trans
          (mul_le_mul_of_nonneg_right (le_max_left L₀ 0) (Nat.cast_nonneg (2 * n)))
      have hx2 : max |x.1| |x.2| ≤ (2 * n : ℕ) := by
        push_cast
        have := hc.2.2
        have := Int.self_le_toNat (max |x.1| |x.2|)
        omega
      have hray' : Ga (Function.update ω e s) x ∈ rays (Function.update ω e s) x := hω'.2.1 x
      have he' : s(Ga (Function.update ω e s) x i, Ga (Function.update ω e s) x (i + 1)) =
          (e : Sym2 (ℤ × ℤ)) := by rw [hG']; exact he
      have hlen := PartB.Transfer.edge_index_le_of_update hsle hω'.1 hbound hin hx2 hray' he' hL
      push_cast at hlen
      have hceil : 4 * L + 1 ≤ (k : ℝ) := Nat.le_ceil _
      have hiK : i < K n := by
        have hn : (1 : ℝ) ≤ n := by exact_mod_cast hc.2.1
        have hlK : (i + 1 : ℕ) ≤ (K n : ℝ) := by
          dsimp only [K]
          push_cast
          nlinarith only [hlen, mul_le_mul_of_nonneg_right hceil (Nat.cast_nonneg n), hn]
        have : i + 1 ≤ K n := by exact_mod_cast hlK
        omega
      refine ⟨fun hA' => hnot hA'.2, i, hiK, ?_⟩
      show s(Ga (Function.update ω e s) x i, Ga (Function.update ω e s) x (i + 1)) = _
      exact he'
    · exact Or.inr hω'G

/-! ### The band is null -/

/-- **The band is null.** The band `E⁺ ∩ {r₀ ≤ Φ ≤ r₀ + δ / 2}` is null (by the resampling inequality and the conditional redraw inequality). -/
theorem excessNull_measure_band_eq_zero (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {Ga : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {a : Plane →L[ℝ] ℝ}
    (hGa : IsCanonicalFamily P Ga a) {t δ γ : ℝ} (hδ : 0 < δ) (hγ : 0 < γ)
    (hlow : ∀ e : Edge, ∀ᵐ ω ∂P, δ < condExp (otherEdges e) P
      ({ω' : Config | (ω' e : ℝ) < t - δ}.indicator fun _ => (1 : ℝ)) ω)
    (hheavy : Tendsto (fun n => P (PartB.Transfer.heavyEvent t γ n)) atTop (𝓝 1))
    (x : ℤ × ℤ) (P₁ : List (ℤ × ℤ)) (r₀ : ℝ) :
    P (excessNull_band Ga x P₁ r₀ δ) = 0 := by
  obtain ⟨b, Gfull, A, C, elig, R, hb, hGfull, hGae, hA, hsub, hC, hClim,
      helig, hR, hRA, hcount, hsum, hmap⟩ :=
    excessNull_exists_resampling_data P hP hGa hδ hγ hheavy x P₁ r₀
  have hcond (n : ℕ) (e : Edge) (he : ¬ PartB.IsBoxEdge n e) :
      (fun ω => δ * P[(A ∩ C n ∩ elig n e).indicator (fun _ => (1 : ℝ)) | otherEdges e] ω) ≤ᵐ[P]
        P[(R n e).indicator (fun _ => (1 : ℝ)) | otherEdges e] := by
    have h := PartB.condExp_indicator_le_of_lower P e (hlow e)
      ((hA.inter (hC n)).inter (helig n e)) ((hR n e).union hGfull.compl) (hmap n e he)
    filter_upwards [h, PartB.Transfer.condExp_indicator_union_compl_ae_eq P e (R := R n e) hGae]
      with ω hω heq
    simpa only [heq] using hω
  have hA0 := PartB.measure_eq_zero_of_resampling_count P hA hC hClim hγ hb hδ
    elig helig R hR hRA hcount hsum hcond
  have hnull : P (excessNull_band Ga x P₁ r₀ δ ∩ Gfull) = 0 := measure_mono_null hsub hA0
  have hnullG : P Gfullᶜ = 0 := ae_iff.mp hGae
  apply measure_mono_null (show excessNull_band Ga x P₁ r₀ δ ⊆
    (excessNull_band Ga x P₁ r₀ δ ∩ Gfull) ∪ Gfullᶜ from fun ω hω => by
      by_cases hωG : ω ∈ Gfull
      · exact Or.inl ⟨hω, hωG⟩
      · exact Or.inr hωG)
  exact measure_union_null hnull hnullG

end AhlbergHoffman.A2.PartE
