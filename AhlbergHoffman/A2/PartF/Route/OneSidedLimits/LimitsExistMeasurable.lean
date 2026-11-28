/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.OneSidedLimits.LimitsExistCalibration
public import Mathlib.Topology.Algebra.Group.Order
public import AhlbergHoffman.A2.PartC.LinesAux.Calibration.Busemann
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-!
# Joint measurability from a countable approximating set

Select the first point of a fixed enumeration in
each shrinking one-sided interval. On isolated sides select the slope itself.
-/

@[expose] public section
open MeasureTheory Filter Set TopologicalSpace
open scoped Topology

namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace OneSidedLimitsAux

theorem measurable_countable_side_limit {Ω β : Type*}
    [MeasurableSpace Ω] [MeasurableSpace β] [TopologicalSpace β]
    [PseudoMetrizableSpace β] [BorelSpace β]
    {A U acc : Set Slope} (hU : U.Countable) (hne : U.Nonempty)
    (ha : MeasurableSet acc) {t : Slope → ℝ} (ht : Continuous t)
    (hacc : ∀ ρ ∈ A ∩ acc, ∀ ε > 0, ∃ q ∈ U, t ρ < t q ∧ t q < t ρ + ε)
    (hiso : A \ acc ⊆ U)
    {f : Slope → Ω → β} (hf : ∀ q ∈ U, Measurable (f q)) {g : Ω × A → β}
    (hlim : ∀ p : Ω × A, (p.2 : Slope) ∈ acc →
      Tendsto (fun q => f q p.1) (comap t (𝓝[>] t p.2) ⊓ 𝓟 U) (𝓝 (g p)))
    (heq : ∀ p : Ω × A, (p.2 : Slope) ∉ acc → g p = f p.2 p.1) :
    Measurable g := by
  classical
  obtain ⟨e, he⟩ := hU.exists_eq_range hne
  have heU (k : ℕ) : e k ∈ U := he ▸ mem_range_self k
  let pred (n : ℕ) (ρ : A) (k : ℕ) : Prop :=
    if (ρ : Slope) ∈ acc then
      t ρ < t (e k) ∧ t (e k) < t ρ + 1 / ((n : ℝ) + 1)
    else e k = ρ
  have hex (n : ℕ) (ρ : A) : ∃ k, pred n ρ k := by
    dsimp only [pred]
    split_ifs with hρ
    · obtain ⟨q, hq, hq'⟩ := hacc ρ ⟨ρ.2, hρ⟩ (1 / ((n : ℝ) + 1)) (by positivity)
      obtain ⟨k, rfl⟩ := he ▸ hq
      exact ⟨k, hq'⟩
    · obtain ⟨k, hk⟩ := he ▸ hiso ⟨ρ.2, hρ⟩
      exact ⟨k, hk⟩
  have hm (n k : ℕ) : MeasurableSet {ρ : A | pred n ρ k} := by
    have hma : MeasurableSet {ρ : A | (ρ : Slope) ∈ acc} := ha.preimage measurable_subtype_coe
    have hmt : Measurable (fun ρ : A => t ρ) := ht.measurable.comp measurable_subtype_coe
    have hme : MeasurableSet {ρ : A | e k = (ρ : Slope)} :=
      measurableSet_eq_fun measurable_const measurable_subtype_coe
    simp only [pred, ite_prop_iff_or]
    exact (hma.inter ((measurableSet_lt hmt measurable_const).inter
      (measurableSet_lt measurable_const (hmt.add_const _)))).union (hma.compl.inter hme)
  let s (n : ℕ) (ρ : A) : Slope := e (Nat.find (hex n ρ))
  have hs (n : ℕ) (ρ : A) : pred n ρ (Nat.find (hex n ρ)) := Nat.find_spec (hex n ρ)
  have hfm (n : ℕ) : Measurable (fun p : Ω × A => f (s n p.2) p.1) := by
    exact Measurable.find (fun k => (hf (e k) (heU k)).comp measurable_fst)
      (fun k => (hm n k).preimage measurable_snd) (fun p => hex n p.2)
  apply measurable_of_tendsto_metrizable hfm
  rw [tendsto_pi_nhds]
  intro p
  by_cases hp : (p.2 : Slope) ∈ acc
  · apply (hlim p hp).comp
    apply tendsto_inf.mpr
    constructor
    · apply tendsto_comap_iff.mpr
      have hwin (n : ℕ) : t p.2 < t (s n p.2) ∧
          t (s n p.2) < t p.2 + 1 / ((n : ℝ) + 1) := by
        simpa only [s, pred, ite_eq_left hp] using hs n p.2
      have hsmall : Tendsto (fun n => t (s n p.2)) atTop (𝓝 (t p.2)) := by
        have hu := (tendsto_const_nhds : Tendsto (fun _ : ℕ => t p.2) atTop
          (𝓝 (t p.2))).add tendsto_one_div_add_atTop_nhds_zero_nat
        rw [add_zero] at hu
        apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
        · exact fun n => (hwin n).1.le
        · exact fun n => (hwin n).2.le
      exact tendsto_nhdsWithin_iff.mpr
        ⟨hsmall, Eventually.of_forall fun n => (hwin n).1⟩
    · exact tendsto_principal.mpr (Eventually.of_forall fun n => heU _)
  · have hconst (n : ℕ) : s n p.2 = p.2 := by
      simpa only [s, pred, ite_eq_right hp] using hs n p.2
    simpa only [hconst, heq p hp] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => f p.2 p.1) atTop (𝓝 (f p.2 p.1)))

theorem leftFilter_eq_neg_coordinate {μ : PlaneNorm} {Q : Set Slope} {J : Chart} {ρ : Slope} :
    leftFilter μ Q J ρ =
      comap (fun q => -Chart.r q) (𝓝[>] (-Chart.r ρ)) ⊓ 𝓟 (Q ∩ J.arc μ) := by
  unfold leftFilter
  congr 1
  have hneg : comap (fun t : ℝ => -t) (𝓝[>] (-Chart.r ρ)) = 𝓝[<] Chart.r ρ := by
    rw [← Filter.neg_nhdsLT]
    change comap Neg.neg (map Neg.neg (𝓝[<] Chart.r ρ)) = _
    exact comap_map neg_injective
  rw [← hneg, comap_comap]
  rfl

end OneSidedLimitsAux

open OneSidedLimitsAux in
 theorem Route.F222 (hF213 : Stmt.F213) (hF214 : Stmt.F214) : Stmt.F222 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO
  classical
  have hB : ∀ᵐ ω ∂P, ∀ q ∈ Q, ∀ x, IsBusemann ω (C.G q ω x) (C.B q ω) :=
    (ae_ball_iff hQ.2.1).mpr fun q hq => (hC q (hQ.1 hq)).2
  have hevent := hO.and hB
  obtain ⟨Z, hZsub, hZm, hZ⟩ := exists_measurable_superset_of_null (ae_iff.mp hevent)
  let E := Zᶜ
  have hE : ∀ ω ∈ E, (∀ ρ ∈ slopeSet P ∩ J.int μ, ∀ x y,
      OneSideSpec C (ρ ∈ accRight μ (slopeSet P) Q J) (rightFilter μ Q J ρ) ρ ω x y
        (O.Gp ρ ω x) (O.Gnp ρ ω x) (O.Bp ρ ω x y) (O.Bnp ρ ω x y) ∧
      OneSideSpec C (ρ ∈ accLeft μ (slopeSet P) Q J) (leftFilter μ Q J ρ) ρ ω x y
        (O.Gm ρ ω x) (O.Gnm ρ ω x) (O.Bm ρ ω x y) (O.Bnm ρ ω x y)) ∧
      ∀ q ∈ Q, ∀ x, IsBusemann ω (C.G q ω x) (C.B q ω) := by
    intro ω hω
    by_contra hh
    exact hω (hZsub hh)
  have hGm (q : Slope) (hq : q ∈ Q) (x : Vertex) :
      Measurable (fun ω : E => C.G q ω x) :=
    (((measurable_pi_apply x).comp (hC q (hQ.1 hq)).1.1.1).comp measurable_subtype_coe)
  have hBm (q : Slope) (hq : q ∈ Q) (x y : Vertex) :
      Measurable (fun ω : E => C.B q ω x y) := by
    have hm := (PartC.Calibration.measurable_familyBusemann (hC q (hQ.1 hq)).1.1.1 x y).comp
      (measurable_subtype_coe : Measurable (fun ω : E => (ω : Config)))
    convert hm using 1
    funext ω
    exact ((hE ω ω.2).2 q hq 0 x y).limUnder_eq.symm
  have haccm := hF214 P hP hμ hQ hJ
  have hiso := hF213 P hP hμ hQ hJ.isChartArc
  have hU : (Q ∩ J.arc μ).Nonempty :=
    ⟨J.ρl, hJ.1, hJ.2.2.2.1, Or.inl rfl⟩
  have hside {β : Type} [MeasurableSpace β] [TopologicalSpace β]
      [PseudoMetrizableSpace β] [BorelSpace β]
      (acc : Set Slope) (t : Slope → ℝ) (ht : Continuous t) (ham : MeasurableSet acc)
      (happrox : ∀ ρ ∈ slopeSet P ∩ J.int μ ∩ acc, ∀ ε > 0,
        ∃ q ∈ Q ∩ J.arc μ, t ρ < t q ∧ t q < t ρ + ε)
      (hi : (slopeSet P ∩ J.int μ) \ acc ⊆ Q ∩ J.arc μ)
      (f : Slope → E → β) (hf : ∀ q ∈ Q, Measurable (f q))
      (g : E × ↥(slopeSet P ∩ J.int μ) → β)
      (hl : ∀ p, (p.2 : Slope) ∈ acc →
        Tendsto (fun q => f q p.1)
          (comap t (𝓝[>] t p.2) ⊓ 𝓟 (Q ∩ J.arc μ)) (𝓝 (g p)))
      (he : ∀ p, (p.2 : Slope) ∉ acc → g p = f p.2 p.1) : Measurable g :=
    measurable_countable_side_limit (hQ.2.1.mono inter_subset_left) hU ham ht happrox hi
      (fun q hq => hf q hq.1) hl he
  have hright {β : Type} [MeasurableSpace β] [TopologicalSpace β]
      [PseudoMetrizableSpace β] [BorelSpace β] := hside (β := β) (accRight μ (slopeSet P) Q J) Chart.r
    (by unfold Chart.r; fun_prop) haccm.2
    (fun ρ hρ ε hε => hρ.2.2.2 ε hε)
    (fun ρ hρ => ⟨(hiso.2.2 hρ).1, J.int_subset_arc μ hρ.1.2⟩)
  have hleft {β : Type} [MeasurableSpace β] [TopologicalSpace β]
      [PseudoMetrizableSpace β] [BorelSpace β] := hside (β := β) (accLeft μ (slopeSet P) Q J) (fun q => -Chart.r q)
    (by unfold Chart.r; fun_prop) haccm.1
    (by
      intro ρ hρ ε hε
      obtain ⟨q, hq, hq₁, hq₂⟩ := hρ.2.2.2 ε hε
      exact ⟨q, hq, by linarith, by linarith⟩)
    (fun ρ hρ => ⟨(hiso.2.1 hρ).1, J.int_subset_arc μ hρ.1.2⟩)
  refine ⟨E, hZm.compl, by simpa only [E, compl_compl] using hZ, ?_⟩
  intro x y
  have hp (p : E × ↥(slopeSet P ∩ J.int μ)) := ((hE p.1 p.1.2).1 p.2 p.2.2 x y).1
  have hm (p : E × ↥(slopeSet P ∩ J.int μ)) := ((hE p.1 p.1.2).1 p.2 p.2.2 x y).2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hright (fun q ω => C.G q ω x) (fun q hq => hGm q hq x) _
      (fun p ha => ((hp p).1 ha).1) (fun p ha => ((hp p).2 ha).1)
  · exact hleft (fun q ω => C.G q ω x) (fun q hq => hGm q hq x) _
      (fun p ha => by rw [← leftFilter_eq_neg_coordinate]; exact ((hm p).1 ha).1)
      (fun p ha => ((hm p).2 ha).1)
  · exact hright (fun q ω => C.B q ω x y) (fun q hq => hBm q hq x y) _
      (fun p ha => ((hp p).1 ha).2.1) (fun p ha => ((hp p).2 ha).2.1)
  · exact hleft (fun q ω => C.B q ω x y) (fun q hq => hBm q hq x y) _
      (fun p ha => by rw [← leftFilter_eq_neg_coordinate]; exact ((hm p).1 ha).2.1)
      (fun p ha => ((hm p).2 ha).2.1)
  · exact hright (fun q ω => C.G (-q) ω x)
      (fun q hq => hGm (-q) (net_neg_closed_for_limits hQ hq) x) _
      (fun p ha => ((hp p).1 ha).2.2.1) (fun p ha => ((hp p).2 ha).2.2.1)
  · exact hleft (fun q ω => C.G (-q) ω x)
      (fun q hq => hGm (-q) (net_neg_closed_for_limits hQ hq) x) _
      (fun p ha => by rw [← leftFilter_eq_neg_coordinate]; exact ((hm p).1 ha).2.2.1)
      (fun p ha => ((hm p).2 ha).2.2.1)
  · exact hright (fun q ω => C.B (-q) ω x y)
      (fun q hq => hBm (-q) (net_neg_closed_for_limits hQ hq) x y) _
      (fun p ha => ((hp p).1 ha).2.2.2) (fun p ha => ((hp p).2 ha).2.2.2)
  · exact hleft (fun q ω => C.B (-q) ω x y)
      (fun q hq => hBm (-q) (net_neg_closed_for_limits hQ hq) x y) _
      (fun p ha => by rw [← leftFilter_eq_neg_coordinate]; exact ((hm p).1 ha).2.2.2)
      (fun p ha => ((hm p).2 ha).2.2.2)

end AhlbergHoffman.A2.PartF
