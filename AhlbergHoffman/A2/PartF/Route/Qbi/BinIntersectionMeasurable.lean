/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.Qbi.BinIntersectionCompact
public import AhlbergHoffman.A2.PartD.Route.EndOrderMeasurable
public import AhlbergHoffman.Bigeo.Part1.Meas.Rays

/-!
# Borel graphs of the bin family

Choose one measurable full event for the bin interval description over the
countable net. The interval description is a Borel predicate on environment
and path: the cut relation is a finite union of the Borel end relations.
-/

@[expose] public section
open MeasureTheory Set
open scoped Topology
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace QbiAux

theorem measurableSet_cut_order {e : Config → Ray} (he : Measurable e)
    {a b : Config × (ℤ → Vertex) → Ray} (ha : Measurable a) (hb : Measurable b) :
    MeasurableSet {t | PartD.EndsLE (e t.1) (a t) (b t)} := by
  have hrel := PartD.measurableSet_draft_endsLE (Gm := fun ω _ => e ω)
    (fun _ k => (measurable_pi_apply k).comp he)
  exact hrel.preimage (measurable_fst.prodMk (ha.prodMk hb))

end QbiAux

theorem Route.F302 (hF300 : Stmt.F300) (hF208 : Stmt.F208) : Stmt.F302 := by
  intro P _ hP μ hμ Q hQ C hC J hJ
  have heD := hQ.1 (hF208 P hP hμ hQ hJ).1
  have hG (r : Slope) (hr : r ∈ slopeSet P) : Measurable (C.G r) := (hC r hr).1.1.1
  have hall : ∀ᵐ ω ∂P, ∀ α ∈ Q, ∀ β ∈ Q, IsRationalBin μ Q J α β →
      ∀ x pfx, IsSimplePathFrom x pfx → ∀ q : ℤ → Vertex,
        q ∈ Qbi ω x (J.openBin μ α β) pfx ↔
          q 0 = x ∧ Function.Injective q ∧ IsBigeodesic ω q ∧
          PartD.pathPrefix (fun n : ℕ => q n) pfx.length = pfx ∧
          (cutLE C J ω x (C.G β ω x) (fun n : ℕ => q n) ∧
            cutLE C J ω x (fun n : ℕ => q n) (C.G α ω x)) ∧
          (cutLE C J ω x (C.G (-β) ω x) (fun n : ℕ => q (-(n : ℤ))) ∧
            cutLE C J ω x (fun n : ℕ => q (-(n : ℤ))) (C.G (-α) ω x)) := by
    apply (ae_ball_iff hQ.2.1).mpr
    intro α hα
    apply (ae_ball_iff hQ.2.1).mpr
    intro β hβ
    apply ae_all_iff.mpr
    intro hab
    filter_upwards [hF300 P hP hμ hQ hC hJ hab] with ω hh x pfx hp q
    exact (hh x).2.2 pfx hp q
  obtain ⟨Ω, hΩae, hΩm, hΩ⟩ := hall.exists_measurable_mem
  refine ⟨Ω, hΩm, hΩae, ?_⟩
  intro x α β hab pfx hpfx
  have hcanon (r : Slope) (hr : r ∈ slopeSet P) :
      Measurable (fun p : Config × (ℤ → Vertex) => C.G r p.1 x) :=
    ((measurable_pi_apply x).comp (hG r hr)).comp measurable_fst
  have hf : Measurable (fun p : Config × (ℤ → Vertex) => fun n : ℕ => p.2 n) :=
    Measurable.of_eval fun n : ℕ => (measurable_pi_apply (n : ℤ)).comp measurable_snd
  have hb : Measurable (fun p : Config × (ℤ → Vertex) => fun n : ℕ => p.2 (-(n : ℤ))) :=
    Measurable.of_eval fun n : ℕ => (measurable_pi_apply (-(n : ℤ))).comp measurable_snd
  have he : Measurable (fun ω => C.G J.rStar ω x) :=
    (measurable_pi_apply x).comp (hG _ heD)
  have ha := hcanon α (hQ.1 hab.1)
  have hβ := hcanon β (hQ.1 hab.2.2.1)
  have hna := hcanon (-α) (hQ.1 (ConeConfinementAux.neg_mem_slopeNet hQ hab.1))
  have hnb := hcanon (-β) (hQ.1 (ConeConfinementAux.neg_mem_slopeNet hQ hab.2.2.1))
  have h0 : MeasurableSet {p : Config × (ℤ → Vertex) | p.2 0 = x} :=
    measurableSet_eq_fun ((measurable_pi_apply 0).comp measurable_snd) measurable_const
  have hi : MeasurableSet {p : Config × (ℤ → Vertex) | Function.Injective p.2} :=
    QbiAux.isClosed_injective_bipath.measurableSet.preimage measurable_snd
  have hpre : MeasurableSet {p : Config × (ℤ → Vertex) |
      PartD.pathPrefix (fun n : ℕ => p.2 n) pfx.length = pfx} :=
    (isClosed_eq (QbiAux.continuous_bipath_prefix _) continuous_const).measurableSet.preimage measurable_snd
  have hm := (hΩm.preimage measurable_fst).inter (h0.inter (hi.inter
    (Bigeo.Part1.measurableSet_isBigeodesic.inter (hpre.inter
    ((QbiAux.measurableSet_cut_order he hβ hf).inter (QbiAux.measurableSet_cut_order he hf ha) |>.inter
    ((QbiAux.measurableSet_cut_order he hnb hb).inter (QbiAux.measurableSet_cut_order he hb hna)))))))
  convert hm using 1
  ext p
  simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage]
  constructor
  · rintro ⟨hω, hq⟩
    exact ⟨hω, (hΩ p.1 hω α hab.1 β hab.2.2.1 hab x pfx hpfx p.2).mp hq⟩
  · rintro ⟨hω, hq⟩
    exact ⟨hω, (hΩ p.1 hω α hab.1 β hab.2.2.1 hab x pfx hpfx p.2).mpr hq⟩

end AhlbergHoffman.A2.PartF
