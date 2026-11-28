/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.Coalesce
public import AhlbergHoffman.A2.PartE.Core
public import AhlbergHoffman.A2.PartE.Core.CappedFusion
public import AhlbergHoffman.A2.PartE.Route.CappedClassBorel

/-!
# Proofs of the output rule and the output paths of the capped fusion step

These concern the fusion proposition with caps. The selection is: in `ω'` the first added connector code for `x` with nonempty class, its least ray, and its `N₀ = 2 + |C|`
source rays. The proofs are those of the
corresponding results for the uncapped classes in `PartD` (`PartD/Route/FusionOutput.lean`, `PartD/Route/FusionRoute/Outputs.lean`), for the capped classes.

* `exists_cappedOutput_rule_route`: the first connector code for `x` (in the enumeration `Encodable.encode`)
  whose capped class is nonempty is a Borel choice (the nonemptiness events are the prefix events of
  `measurableSet_cappedClass_prefix_route` at `n = 0`), and the least rays of the countably many classes
  (`exists_borel_lexLeast_cappedClass_route`) compose with the code into a Borel selection;
* `exists_cappedOutput_paths_route`: the paths are the selected ray, its new connector ray and its old connector
  rays, all measurable coordinatewise (a connector ray reads one coordinate of the ray, or is constant).
-/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal NNReal

namespace AhlbergHoffman.A2.PartE

open PartB.CornerFlux PartB.CornerFlux.Contour PartD

/-! ### The first connector code satisfying a predicate -/

/-- First connector code (in the encoding order) satisfying `P`, or the default code. -/
private noncomputable def capOut_code (P : Config → Connector → Prop) (ω : Config) : Connector := by
  classical
  exact if hex : ∃ n, ∃ c : Connector, Encodable.encode c = n ∧ P ω c then
    Classical.choose (Nat.find_spec hex) else (0, [], 0)

private theorem capOut_code_spec (P : Config → Connector → Prop) (ω : Config) (h : ∃ c, P ω c) :
    P ω (capOut_code P ω) ∧ ∀ y, P ω y → Encodable.encode (capOut_code P ω) ≤ Encodable.encode y := by
  classical
  have hex : ∃ n, ∃ c : Connector, Encodable.encode c = n ∧ P ω c := by
    obtain ⟨a, ha⟩ := h
    exact ⟨_, a, rfl, ha⟩
  have hp : capOut_code P ω = Classical.choose (Nat.find_spec hex) := by
    unfold capOut_code; simp only [hex, ↓reduceDIte]
  obtain ⟨he, hext⟩ := Classical.choose_spec (Nat.find_spec hex)
  rw [← hp] at he hext
  refine ⟨hext, fun y hy => ?_⟩
  rw [he]
  exact Nat.find_min' hex ⟨y, rfl, hy⟩

private theorem capOut_code_of_not (P : Config → Connector → Prop) (ω : Config) (h : ¬ ∃ c, P ω c) :
    capOut_code P ω = (0, [], 0) := by
  classical
  unfold capOut_code
  have : ¬ ∃ n, ∃ c : Connector, Encodable.encode c = n ∧ P ω c := by
    rintro ⟨n, a, -, ha⟩
    exact h ⟨a, ha⟩
  simp only [this, ↓reduceDIte]

private theorem capOut_code_measurable (P : Config → Connector → Prop)
    (hP : ∀ c, MeasurableSet {ω | P ω c}) (c : Connector) :
    MeasurableSet {ω | capOut_code P ω = c} := by
  have heq : {ω | capOut_code P ω = c} =
      ({ω | P ω c} ∩ ⋂ y : Connector, ⋂ (_ : Encodable.encode y < Encodable.encode c),
          {ω | P ω y}ᶜ) ∪
      ((⋂ y : Connector, {ω | P ω y}ᶜ) ∩ {_ω | c = (0, [], 0)}) := by
    ext ω
    simp only [mem_union, mem_inter_iff, mem_iInter, mem_compl_iff, mem_ofPred_eq]
    constructor
    · intro hx
      by_cases hex : ∃ a, P ω a
      · obtain ⟨h1, h2⟩ := capOut_code_spec P ω hex
        left
        rw [hx] at h1 h2
        exact ⟨h1, fun y hy hy' => absurd (h2 y hy') (by omega)⟩
      · right
        push Not at hex
        exact ⟨hex, hx.symm.trans (capOut_code_of_not P ω (by push Not; exact hex))⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · obtain ⟨p1, p2⟩ := capOut_code_spec P ω ⟨c, h1⟩
        have : Encodable.encode c ≤ Encodable.encode (capOut_code P ω) := by
          by_contra hlt
          exact h2 _ (by omega) p1
        exact Encodable.encode_injective (le_antisymm (p2 c h1) this)
      · rw [capOut_code_of_not P ω (by push Not; exact h1)]
        exact h2.symm
  rw [heq]
  refine MeasurableSet.union ((hP c).inter (MeasurableSet.iInter fun y =>
    MeasurableSet.iInter fun _ => (hP y).compl)) ?_
  exact (MeasurableSet.iInter fun y => (hP y).compl).inter (MeasurableSet.const _)

/-- The nonemptiness test of the capped class is Borel (the prefix event for `n = 0`). -/
private theorem capOut_measurableSet_nonempty (v : Vertex) (Q : List Vertex) (caps : List (Vertex × ℚ))
    (C : List Connector) : MeasurableSet {ω : Config | (cappedClass ω v Q caps C).Nonempty} := by
  have h := measurableSet_cappedClass_prefix_route v Q caps C (fun _ => (0, 0)) 0
  simpa only [Set.Nonempty, Nat.not_lt_zero, false_imp_iff, implies_true, and_true] using h

/-! ### The output rule -/

/-- **The Borel output rule of the capped class.**  For fixed
`(v, Q, caps, C)` and source `x` there are a Borel rule `code` choosing the first connector code with source `x` whose
capped class is nonempty and a Borel selection `sel` of the lexicographically least ray of that class. -/
theorem exists_cappedOutput_rule_route (v : Vertex) (Q : List Vertex) (caps : List (Vertex × ℚ)) (C : List Connector)
    (x : Vertex) :
    ∃ (code : Config → Connector) (sel : Config → Ray),
      (∀ c, MeasurableSet {ω | code ω = c}) ∧ (∀ k, Measurable fun ω => sel ω k) ∧
      ∀ ω, (∃ c : Connector, c.1 = x ∧ (cappedClass ω v Q caps (c :: C)).Nonempty) →
        (code ω).1 = x ∧ sel ω ∈ cappedClass ω v Q caps (code ω :: C) ∧
        (∀ g ∈ cappedClass ω v Q caps (code ω :: C), LexLE (sel ω) g) ∧
        ∀ c : Connector, c.1 = x → Encodable.encode c < Encodable.encode (code ω) →
          cappedClass ω v Q caps (c :: C) = ∅ := by
  classical
  let P : Config → Connector → Prop := fun ω c => c.1 = x ∧ (cappedClass ω v Q caps (c :: C)).Nonempty
  have hP : ∀ c, MeasurableSet {ω | P ω c} := by
    intro c
    by_cases hc : c.1 = x
    · have : {ω | P ω c} = {ω : Config | (cappedClass ω v Q caps (c :: C)).Nonempty} := by
        ext ω; simp [P, hc]
      rw [this]
      exact capOut_measurableSet_nonempty v Q caps (c :: C)
    · have : {ω | P ω c} = ∅ := by ext ω; simp [P, hc]
      rw [this]; exact MeasurableSet.empty
  let code := capOut_code P
  have hcode : ∀ c, MeasurableSet {ω | code ω = c} := capOut_code_measurable P hP
  choose selC hselCm hselC using fun c : Connector =>
    exists_borel_lexLeast_cappedClass_route v Q caps (c :: C)
  refine ⟨code, fun ω => selC (code ω) ω, hcode, fun k => ?_, fun ω hω => ?_⟩
  · intro s hs
    have : (fun ω => selC (code ω) ω k) ⁻¹' s =
        ⋃ c : Connector, {ω | code ω = c} ∩ (fun ω => selC c ω k) ⁻¹' s := by
      ext ω
      simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
      constructor
      · intro h; exact ⟨code ω, rfl, h⟩
      · rintro ⟨c, hc, h⟩; rw [← hc] at h; exact h
    rw [this]
    exact MeasurableSet.iUnion fun c => (hcode c).inter (hselCm c k hs)
  · obtain ⟨c, hc1, hc2⟩ := hω
    obtain ⟨h1, h2⟩ := capOut_code_spec P ω ⟨c, hc1, hc2⟩
    obtain ⟨hs1, hs2⟩ := hselC (code ω) ω h1.2
    refine ⟨h1.1, hs1, hs2, fun c' hc' hlt => ?_⟩
    by_contra hne'
    have hle := h2 c' ⟨hc', Set.nonempty_iff_ne_empty.2 hne'⟩
    exact absurd hlt (by change ¬ Encodable.encode c' < Encodable.encode (capOut_code P ω); omega)

/-! ### The output paths -/

private theorem capOut_measurable_connector (c : Connector) (k : ℕ) :
    Measurable fun g : Ray => connectorRay c.1 c.2.1 g c.2.2 k := by
  unfold connectorRay
  split_ifs
  · exact measurable_const
  · exact measurable_const
  · exact measurable_pi_apply _

/-- **The output paths.** A fixed finite family of Borel output paths (the selected ray, its new
connector ray and its old connector rays) realizes every edge charged by all extensions of the capped class. -/
theorem exists_cappedOutput_paths_route (v : Vertex) (Q : List Vertex) (caps : List (Vertex × ℚ)) (C : List Connector)
    (x : Vertex) :
    ∃ out : Fin (C.length + 2) → Config → Ray, (∀ j k, Measurable fun ω => out j ω k) ∧
      ∀ ω, (∃ c : Connector, c.1 = x ∧ (cappedClass ω v Q caps (c :: C)).Nonempty) →
        (∀ j, ∃ u : Vertex, (u = v ∨ u = x ∨ ∃ c ∈ C, c.1 = u) ∧ out j ω ∈ rays ω u) ∧
        ∀ e : Edge, (∀ c : Connector, c.1 = x → ∀ h' ∈ cappedClass ω v Q caps (c :: C),
          RayUsesEdge h' e ∨ ∃ c' ∈ c :: C, RayUsesEdge (connectorRay c'.1 c'.2.1 h' c'.2.2) e) →
            ∃ j, RayUsesEdge (out j ω) e := by
  classical
  let : MeasurableSpace Connector := ⊤
  let : MeasurableSingletonClass Connector := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  obtain ⟨code, sel, hcode, hsel, hspec⟩ := exists_cappedOutput_rule_route v Q caps C x
  have hmcode : Measurable code := measurable_to_countable' hcode
  have hmsel : Measurable sel := Measurable.of_eval hsel
  let out : Fin (C.length + 2) → Config → Ray := fun j ω =>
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
    · have hm : Measurable fun p : Connector × Ray =>
          connectorRay p.1.1 p.1.2.1 p.2 p.1.2.2 k :=
        measurable_from_prod_countable_right (f := fun p : Connector × Ray =>
          connectorRay p.1.1 p.1.2.1 p.2 p.1.2.2 k) fun c => capOut_measurable_connector c k
      exact hm.comp (hmcode.prodMk hmsel)
    · exact (capOut_measurable_connector _ k).comp hmsel
  · obtain ⟨hsrc, hmem, -, -⟩ := hspec ω hex
    constructor
    · intro j
      by_cases h0 : j.val = 0
      · have hj : j = ⟨0, by omega⟩ := Fin.ext h0
        rw [hj, hout0]
        exact ⟨v, Or.inl rfl, hmem.1.1.1⟩
      · by_cases h1 : j.val = 1
        · have hj : j = ⟨1, by omega⟩ := Fin.ext h1
          rw [hj, hout1]
          exact ⟨(code ω).1, Or.inr (Or.inl hsrc), (hmem.1.2 _ List.mem_cons_self).2⟩
        · have hi : j.val - 2 < C.length := by omega
          have hjout : out j ω = connectorRay C[j.val - 2].1 C[j.val - 2].2.1
              (sel ω) C[j.val - 2].2.2 := by
            simp only [out, h0, h1, ↓reduceDIte]
          rw [hjout]
          have hc := List.getElem_mem hi
          exact ⟨_, Or.inr (Or.inr ⟨_, hc, rfl⟩), (hmem.1.2 _ (List.mem_cons_of_mem _ hc)).2⟩
    · intro e hforce
      rcases hforce (code ω) hsrc (sel ω) hmem with h | ⟨c, hc, h⟩
      · exact ⟨⟨0, by omega⟩, (hout0 ω).symm ▸ h⟩
      · rcases List.mem_cons.1 hc with rfl | hc
        · exact ⟨⟨1, by omega⟩, (hout1 ω).symm ▸ h⟩
        · obtain ⟨i, hi, hci⟩ := List.mem_iff_getElem.1 hc
          refine ⟨⟨i + 2, by omega⟩, ?_⟩
          rw [houtC ω i hi, hci]
          exact h

end AhlbergHoffman.A2.PartE
