/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.Qbi
public import AhlbergHoffman.Infra.Analytic.NullMeasurable

/-!
# Borel nonemptiness on one common full event

Lusin's projection theorem gives null-measurability
of each Borel graph projection. There are only countably many roots, bins,
prefixes, edge tests and finite coordinate tests. Choose Borel representatives
and restrict to one Borel full event where every representative agrees.
The conclusion permits this further restriction, so compactness and
Arsenin–Kunugui are unnecessary for this argument.
-/

@[expose] public section
open MeasureTheory Set
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace QbiAux

theorem exists_common_measurable_restriction {K : Type*} [Countable K]
    (P : Measure Config) (E : K → Set Config) (hE : ∀ k, NullMeasurableSet (E k) P) :
    ∃ Ω : Set Config, MeasurableSet Ω ∧ (∀ᵐ ω ∂P, ω ∈ Ω) ∧
      ∀ k, MeasurableSet (Ω ∩ E k) := by
  choose M hsub hM heq using fun k => (hE k).exists_measurable_superset_ae_eq
  have hall : ∀ᵐ ω ∂P, ∀ k, (ω ∈ E k ↔ ω ∈ M k) := by
    apply ae_all_iff.mpr
    intro k
    filter_upwards [heq k] with ω hh
    exact hh.to_iff.symm
  obtain ⟨Ω, hΩae, hΩm, hΩ⟩ := hall.exists_measurable_mem
  refine ⟨Ω, hΩm, hΩae, fun k => ?_⟩
  have hh : Ω ∩ E k = Ω ∩ M k := by
    ext ω
    exact and_congr_right fun hω => hΩ ω hω k
  rw [hh]
  exact hΩm.inter (hM k)

theorem measurableSet_usesEdge (e : Edge) :
    MeasurableSet {p : Config × (ℤ → Vertex) | UsesEdge p.2 e} := by
  have heq : {p : Config × (ℤ → Vertex) | UsesEdge p.2 e} =
      ⋃ n : ℤ, {p | s(p.2 n, p.2 (n + 1)) = (e : Sym2 Vertex)} := by
    ext p
    simp [UsesEdge]
  rw [heq]
  apply MeasurableSet.iUnion
  intro n
  have hm : Measurable (fun p : Config × (ℤ → Vertex) => (p.2 n, p.2 (n + 1))) :=
    ((measurable_pi_apply n).comp measurable_snd).prodMk
      ((measurable_pi_apply (n + 1)).comp measurable_snd)
  exact (MeasurableSet.of_discrete (s := {v : Vertex × Vertex | s(v.1, v.2) = (e : Sym2 Vertex)})).preimage hm

theorem measurableSet_coordinate_tests (L : List (ℤ × Vertex)) :
    MeasurableSet {p : Config × (ℤ → Vertex) | ∀ jv ∈ L, p.2 jv.1 = jv.2} := by
  simp only [ofPred_forall]
  exact MeasurableSet.iInter fun jv => MeasurableSet.iInter fun _ =>
    measurableSet_eq_fun ((measurable_pi_apply jv.1).comp measurable_snd) measurable_const

end QbiAux

theorem Route.F303 (hF302 : Stmt.F302) : Stmt.F303 := by
  intro P _ hP μ hμ Q hQ C hC J hJ
  classical
  obtain ⟨Ω₀, hΩ₀m, hΩ₀ae, hgraph⟩ := hF302 P hP hμ hQ hC hJ
  let B := {ab : Slope × Slope // IsRationalBin μ Q J ab.1 ab.2}
  have hBsub : {ab : Slope × Slope | IsRationalBin μ Q J ab.1 ab.2} ⊆ Q ×ˢ Q := by
    intro ab hab
    exact ⟨hab.1, hab.2.2.1⟩
  have hBc := (hQ.2.1.prod hQ.2.1).mono hBsub
  have : Countable B := hBc.to_subtype
  let D := {xp : Vertex × List Vertex // IsSimplePathFrom xp.1 xp.2}
  let K := D × B × List (ℤ × Vertex) × Option Edge
  let H (k : K) : Set (Config × (ℤ → Vertex)) :=
    {p | p.1 ∈ Ω₀ ∧ p.2 ∈ Qbi p.1 k.1.1.1 (J.openBin μ k.2.1.1.1 k.2.1.1.2) k.1.1.2 ∧
      (∀ jv ∈ k.2.2.1, p.2 jv.1 = jv.2) ∧ k.2.2.2.elim True (UsesEdge p.2)}
  have hH (k : K) : MeasurableSet (H k) := by
    have hg := hgraph k.1.1.1 k.2.1.1.1 k.2.1.1.2 k.2.1.2 k.1.1.2 k.1.2
    have he : MeasurableSet {p : Config × (ℤ → Vertex) | k.2.2.2.elim True (UsesEdge p.2)} := by
      cases hh : k.2.2.2 with
      | none => simp only [Option.elim_none, ofPred_true]; exact MeasurableSet.univ
      | some e => simpa only [Option.elim_some] using QbiAux.measurableSet_usesEdge e
    convert hg.inter ((QbiAux.measurableSet_coordinate_tests k.2.2.1).inter he) using 1
    ext p
    simp only [H, mem_ofPred_eq, mem_inter_iff]
    tauto
  let E (k : K) : Set Config := Prod.fst '' H k
  have hE (k : K) : NullMeasurableSet (E k) P := nullMeasurableSet_image_fst (hH k) P
  obtain ⟨Ω, hΩm, hΩae, hproj⟩ := QbiAux.exists_common_measurable_restriction P E hE
  refine ⟨Ω₀ ∩ Ω, hΩ₀m.inter hΩm, hΩ₀ae.and hΩae, ?_⟩
  intro x α β hab pfx hpfx
  let d : D := ⟨(x, pfx), hpfx⟩
  let b : B := ⟨(α, β), hab⟩
  have htest (L : List (ℤ × Vertex)) (o : Option Edge) :
      MeasurableSet {ω | ω ∈ Ω₀ ∩ Ω ∧ ∃ q ∈ Qbi ω x (J.openBin μ α β) pfx,
        (∀ jv ∈ L, q jv.1 = jv.2) ∧ o.elim True (UsesEdge q)} := by
    have hm := hΩ₀m.inter (hproj (d, b, L, o))
    convert hm using 1
    ext ω
    simp only [mem_ofPred_eq, mem_inter_iff, E, H, mem_image, Prod.exists,
      exists_and_right, exists_eq_right, d, b]
    tauto
  refine ⟨?_, ?_, ?_⟩
  · simpa only [List.not_mem_nil, false_implies, implies_true, forall_const, Option.elim_none,
      and_true, Set.Nonempty] using htest [] none
  · intro e he
    simpa only [List.not_mem_nil, false_implies, implies_true, forall_const, Option.elim_some,
      true_and] using htest [] (some e)
  · intro S w
    have hm := htest (S.toList.map fun j => (j, w j)) none
    simpa only [Option.elim_none, and_true, List.forall_mem_map, Finset.mem_toList] using hm

end AhlbergHoffman.A2.PartF
