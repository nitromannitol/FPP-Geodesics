/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.Topology.List
public import AhlbergHoffman.A2.PartF.Stmt.Qbi
public import AhlbergHoffman.A2.PartF.Stmt.Chart
public import AhlbergHoffman.A2.PartF.Route.ConeConfinement.Basic
public import AhlbergHoffman.A2.PartC.CompactnessAux
public import AhlbergHoffman.A2.PartA.Obligations.RayBasics
public import AhlbergHoffman.A2.PartD.Route.CutCylinder.Closed
public import AhlbergHoffman.A2.PartD.Route.FlowMeasurableOrder
public import AhlbergHoffman.Bigeo.Core.Paths

/-!
# Compact sections of the bin family

The interval description is closed in the compact
coordinate box of two-sided paths. All integer shifts satisfy closed ray
conditions; injectivity and finite prefixes are closed in the discrete coordinates.
-/

@[expose] public section
open MeasureTheory Set
open scoped Topology
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace QbiAux

theorem isClosed_bigeodesic (ω : Config) : IsClosed {q : ℤ → Vertex | IsBigeodesic ω q} := by
  have heq : {q : ℤ → Vertex | IsBigeodesic ω q} =
      ⋂ i : ℤ, ⋂ x : Vertex,
        ({q | q i ≠ x} ∪ {q | (fun n : ℕ => q (i + n)) ∈ rays ω x}) := by
    ext q
    simp only [mem_ofPred_eq, mem_iInter, mem_union]
    constructor
    · intro h i x
      by_cases hh : q i = x
      · exact Or.inr ⟨by simpa using hh, h i⟩
      · exact Or.inl hh
    · intro h i
      exact ((h i (q i)).resolve_left (not_not.mpr rfl)).2
  rw [heq]
  refine isClosed_iInter fun i => isClosed_iInter fun x => ?_
  exact ((isClosed_discrete {y : Vertex | y ≠ x}).preimage (continuous_apply i)).union
    ((PartA.isCompact_rays ω x).isClosed.preimage (by fun_prop : Continuous (fun q : ℤ → Vertex => fun n : ℕ => q (i + n))))

theorem isClosed_injective_bipath : IsClosed {q : ℤ → Vertex | Function.Injective q} := by
  have heq : {q : ℤ → Vertex | Function.Injective q} =
      ⋂ i : ℤ, ⋂ j : ℤ, {q | q i = q j → i = j} := by
    ext q
    simp [Function.Injective]
  rw [heq]
  exact isClosed_iInter fun i => isClosed_iInter fun j =>
    (isClosed_discrete {p : Vertex × Vertex | p.1 = p.2 → i = j}).preimage
      (by fun_prop : Continuous (fun q : ℤ → Vertex => (q i, q j)))

theorem continuous_bipath_prefix (k : ℕ) :
    Continuous (fun q : ℤ → Vertex => PartD.pathPrefix (fun n : ℕ => q n) k) := by
  have heq (q : ℤ → Vertex) : PartD.pathPrefix (fun n : ℕ => q n) k =
      List.ofFn (fun i : Fin k => q ((i : ℕ) + 1)) := by
    apply List.ext_getElem
    · simp [PartD.pathPrefix]
    · intro i h₁ h₂
      simp [PartD.pathPrefix] at h₁ ⊢
  simp_rw [heq]
  exact (continuous_of_discreteTopology (f := fun f : Fin k → Vertex => List.ofFn f)).comp
    (by fun_prop : Continuous (fun q : ℤ → Vertex => fun i : Fin k => q ((i : ℕ) + 1)))

end QbiAux

theorem Route.F301 (hF300 : Stmt.F300) (hF208 : Stmt.F208) : Stmt.F301 := by
  intro P _ hP μ hμ Q hQ C hC J hJ α β hαβ
  have hαD := hQ.1 hαβ.1
  have hβD := hQ.1 hαβ.2.2.1
  have hnaD := hQ.1 (ConeConfinementAux.neg_mem_slopeNet hQ hαβ.1)
  have hnbD := hQ.1 (ConeConfinementAux.neg_mem_slopeNet hQ hαβ.2.2.1)
  have heD := hQ.1 (hF208 P hP hμ hQ hJ).1
  filter_upwards [hF300 P hP hμ hQ hC hJ hαβ, ae_isMetricConfig P hP,
    (hC α hαD).1.1.2.1, (hC β hβD).1.1.2.1,
    (hC (-α) hnaD).1.1.2.1, (hC (-β) hnbD).1.1.2.1,
    (hC _ heD).1.1.2.1] with ω hf hω ha hb hna hnb he x pfx hpfx
  by_cases hne : (Qbi ω x (J.openBin μ α β) pfx).Nonempty
  · obtain ⟨q, hq⟩ := hne
    have hdesc := (hf x).2.2 pfx hpfx
    have hq' := (hdesc q).mp hq
    have hE := he x
    have hclosedPos := PartD.isClosed_rootedInterval_proof hω hE (hb x) (ha x)
      (PartD.flowOrd_endsLE_trans hq'.2.2.2.2.1.1 hq'.2.2.2.2.1.2)
      (fun hh => (hf x).1 (⟨0, 0, fun n => by simpa only [zero_add] using congrFun hh n⟩))
    have hclosedNeg := PartD.isClosed_rootedInterval_proof hω hE (hnb x) (hna x)
      (PartD.flowOrd_endsLE_trans hq'.2.2.2.2.2.1 hq'.2.2.2.2.2.2)
      (fun hh => (hf x).2.1 (⟨0, 0, fun n => by simpa only [zero_add] using congrFun hh n⟩))
    have heq : Qbi ω x (J.openBin μ α β) pfx =
        {q : ℤ → Vertex | q 0 = x} ∩ {q | Function.Injective q} ∩
        {q | IsBigeodesic ω q} ∩
        {q | PartD.pathPrefix (fun n : ℕ => q n) pfx.length = pfx} ∩
        {q | (fun n : ℕ => q n) ∈ rays ω x ∧
          cutLE C J ω x (C.G β ω x) (fun n : ℕ => q n) ∧
          cutLE C J ω x (fun n : ℕ => q n) (C.G α ω x)} ∩
        {q | (fun n : ℕ => q (-(n : ℤ))) ∈ rays ω x ∧
          cutLE C J ω x (C.G (-β) ω x) (fun n : ℕ => q (-(n : ℤ))) ∧
          cutLE C J ω x (fun n : ℕ => q (-(n : ℤ))) (C.G (-α) ω x)} := by
      ext q
      rw [hdesc q]
      simp only [mem_inter_iff, mem_ofPred_eq]
      constructor
      · rintro ⟨h0, hi, hbi, hpre, hpos, hneg⟩
        exact ⟨⟨⟨⟨⟨h0, hi⟩, hbi⟩, hpre⟩,
          ⟨h0, Bigeo.isRay_upperArm hbi⟩, hpos⟩,
          ⟨by simpa using h0, Bigeo.isRay_lowerArm hbi⟩, hneg⟩
      · rintro ⟨⟨⟨⟨⟨h0, hi⟩, hbi⟩, hpre⟩, -, hpos⟩, -, hneg⟩
        exact ⟨h0, hi, hbi, hpre, hpos, hneg⟩
    apply (PartC.isCompact_biPathBox x).of_isClosed_subset
    · rw [heq]
      exact (((((isClosed_eq (continuous_apply 0) continuous_const).inter
        QbiAux.isClosed_injective_bipath).inter (QbiAux.isClosed_bigeodesic ω)).inter
        (isClosed_eq (QbiAux.continuous_bipath_prefix _) continuous_const)).inter
        (hclosedPos.preimage (by fun_prop : Continuous (fun q : ℤ → Vertex => fun n : ℕ => q n)))).inter
        (hclosedNeg.preimage (by fun_prop : Continuous (fun q : ℤ → Vertex => fun n : ℕ => q (-(n : ℤ)))))
    · intro q hq
      exact PartC.mem_biPathBox_of_isBigeodesic hq.1 hq.2.2.1
  · rw [not_nonempty_iff_eq_empty.mp hne]
    exact isCompact_empty

end AhlbergHoffman.A2.PartF
