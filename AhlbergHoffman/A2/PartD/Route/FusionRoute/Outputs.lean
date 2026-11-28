/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartD.Route.FusionOutput

/-!
# The finite family of measurable output paths for fusion

A successful extension supplies the selected cylinder ray, its new connector ray, and the old
connector rays. The paths are selected independently of the edge that will be charged.
-/

@[expose] public section

open MeasureTheory Set

namespace AhlbergHoffman.A2.PartD



private theorem fusionRoute_measurable_connector (c : Connector) (k : ℕ) :
    Measurable fun g : ℕ → ℤ × ℤ => connectorRay c.1 c.2.1 g c.2.2 k := by
  unfold connectorRay
  split_ifs
  · exact measurable_const
  · exact measurable_const
  · exact measurable_pi_apply _

/-- A fixed finite output family realizes every forced edge occurrence. -/
theorem exists_fusion_output_paths (v : ℤ × ℤ) (Q : List (ℤ × ℤ)) (C : List Connector) (x : ℤ × ℤ) :
    ∃ out : Fin (C.length + 2) → Config → ℕ → ℤ × ℤ,
      (∀ j k, Measurable fun ω => out j ω k) ∧
      ∀ ω, (∃ c : Connector, c.1 = x ∧ (fusionClass ω v Q (c :: C)).Nonempty) →
        (∀ j, ∃ u : ℤ × ℤ, (u = v ∨ u = x ∨ ∃ c ∈ C, c.1 = u) ∧ out j ω ∈ rays ω u) ∧
        ∀ e : Edge, (∀ c : Connector, c.1 = x → ∀ h' ∈ fusionClass ω v Q (c :: C),
          RayUsesEdge h' e ∨ ∃ c' ∈ c :: C, RayUsesEdge (connectorRay c'.1 c'.2.1 h' c'.2.2) e) →
            ∃ j, RayUsesEdge (out j ω) e := by
  classical
  let : MeasurableSpace Connector := ⊤
  let : MeasurableSingletonClass Connector := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  obtain ⟨code, sel, hcode, hsel, hspec⟩ := exists_output_rule_proof v Q C x
  have hmcode : Measurable code := measurable_to_countable' hcode
  have hmsel : Measurable sel := Measurable.of_eval hsel
  let out : Fin (C.length + 2) → Config → ℕ → ℤ × ℤ := fun j ω =>
    if h0 : j.val = 0 then sel ω else if h1 : j.val = 1 then
      connectorRay (code ω).1 (code ω).2.1 (sel ω) (code ω).2.2 else
      let c := C[j.val - 2]'(by omega)
      connectorRay c.1 c.2.1 (sel ω) c.2.2
  have hout0 (ω : Config) : out ⟨0, by omega⟩ ω = sel ω := rfl
  have hout1 (ω : Config) : out ⟨1, by omega⟩ ω =
      connectorRay (code ω).1 (code ω).2.1 (sel ω) (code ω).2.2 := by
    simp only [out, one_ne_zero, ↓reduceDIte]
  have houtC (ω : Config) (i : ℕ) (hi : i < C.length) :
      out ⟨i + 2, by omega⟩ ω = connectorRay C[i].1 C[i].2.1 (sel ω) C[i].2.2 := by
    simp only [out, show i + 2 ≠ 0 by omega, show i + 2 ≠ 1 by omega,
      ↓reduceDIte, Nat.add_sub_cancel]
  refine ⟨out, fun j k => ?_, fun ω hex => ?_⟩
  · dsimp only [out]
    split_ifs
    · exact hsel k
    · have hm : Measurable fun p : Connector × (ℕ → ℤ × ℤ) =>
          connectorRay p.1.1 p.1.2.1 p.2 p.1.2.2 k :=
        measurable_from_prod_countable_right (f := fun p : Connector × (ℕ → ℤ × ℤ) =>
          connectorRay p.1.1 p.1.2.1 p.2 p.1.2.2 k) fun c => fusionRoute_measurable_connector c k
      exact hm.comp (hmcode.prodMk hmsel)
    · exact (fusionRoute_measurable_connector _ k).comp hmsel
  · obtain ⟨hsrc, hmem, -, -⟩ := hspec ω hex
    constructor
    · intro j
      by_cases h0 : j.val = 0
      · have hj : j = ⟨0, by omega⟩ := Fin.ext h0
        rw [hj, hout0]
        exact ⟨v, Or.inl rfl, hmem.1.1⟩
      · by_cases h1 : j.val = 1
        · have hj : j = ⟨1, by omega⟩ := Fin.ext h1
          rw [hj, hout1]
          exact ⟨(code ω).1, Or.inr (Or.inl hsrc), (hmem.2 _ List.mem_cons_self).2⟩
        · have hi : j.val - 2 < C.length := by omega
          have hjout : out j ω = connectorRay C[j.val - 2].1 C[j.val - 2].2.1
              (sel ω) C[j.val - 2].2.2 := by
            simp only [out, h0, h1, ↓reduceDIte]
          rw [hjout]
          have hc := List.getElem_mem hi
          exact ⟨_, Or.inr (Or.inr ⟨_, hc, rfl⟩), (hmem.2 _ (List.mem_cons_of_mem _ hc)).2⟩
    · intro e hforce
      rcases hforce (code ω) hsrc (sel ω) hmem with h | ⟨c, hc, h⟩
      · exact ⟨⟨0, by omega⟩, (hout0 ω).symm ▸ h⟩
      · rcases List.mem_cons.1 hc with rfl | hc
        · exact ⟨⟨1, by omega⟩, (hout1 ω).symm ▸ h⟩
        · obtain ⟨i, hi, hci⟩ := List.mem_iff_getElem.1 hc
          refine ⟨⟨i + 2, by omega⟩, ?_⟩
          rw [houtC ω i hi, hci]
          exact h

end AhlbergHoffman.A2.PartD
