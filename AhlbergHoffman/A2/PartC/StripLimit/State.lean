/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.CompactnessAuxFinite
public import AhlbergHoffman.A2.PartC.StripAux
public import AhlbergHoffman.A2.PartC.PackingAux.Sublinear.State

/-! # Compact records of finite paths rooted on the transverse line -/

@[expose] public noncomputable section

open Set SimpleGraph MeasureTheory Filter
open scoped Topology ENNReal

namespace AhlbergHoffman.A2.PartC.StripLimit

abbrev Vertex := ℤ × ℤ

/-- Relative vertex coordinates, bounded at each integer time. -/
abbrev PathRecord := {g : ℤ → Vertex // g ∈ biPathBox 0}

instance : CompactSpace PathRecord := isCompact_iff_compactSpace.1 (isCompact_biPathBox 0)

instance : BorelSpace PathRecord := inferInstance

instance : SecondCountableTopology PathRecord := inferInstance

abbrev Record := Bool × PathRecord

instance : BorelSpace Record := inferInstance

instance : SecondCountableTopology Record := inferInstance

abbrev State := Config × (ℤ → Record)

def active (w : State) : Set ℤ := {i | (w.2 i).1 = true}

def path (η : Vertex) (w : State) (i n : ℤ) : Vertex :=
  i • η + (w.2 i).2.1 n

def shift (η : Vertex) (w : State) : State :=
  (latticeShift η w.1, fun i => w.2 (i + 1))

theorem continuous_shift (η : Vertex) : Continuous (shift η) := by
  apply Continuous.prodMk
  · exact continuous_pi fun e => (continuous_apply (edgeTranslate η e)).comp continuous_fst
  · exact continuous_pi fun i => (continuous_apply (i + 1)).comp continuous_snd

theorem continuous_path (η : Vertex) (i n : ℤ) : Continuous fun w : State => path η w i n := by
  exact continuous_const.add ((continuous_apply n).comp
    (continuous_subtype_val.comp (continuous_snd.comp
      ((continuous_apply i).comp continuous_snd))))

theorem isClopen_active (i : ℤ) : IsClopen {w : State | i ∈ active w} :=
  (isClopen_discrete {true}).preimage
    (continuous_fst.comp ((continuous_apply i).comp continuous_snd))

theorem path_zero (η : Vertex) (w : State) (i : ℤ) : path η w i 0 = i • η := by
  have hb : |((w.2 i).2.1 0).1| ≤ 0 ∧ |((w.2 i).2.1 0).2| ≤ 0 := by
    simpa only [Set.mem_ofPred_eq, Int.natAbs_zero, Nat.cast_zero, Prod.fst_zero, Prod.snd_zero, sub_zero]
      using (w.2 i).2.2 0 (mem_univ 0)
  have hz : (w.2 i).2.1 0 = 0 := by
    exact Prod.ext (abs_nonpos_iff.1 hb.1) (abs_nonpos_iff.1 hb.2)
  rw [path, hz, add_zero]

theorem active_shift (η : Vertex) (w : State) (i : ℤ) :
    i ∈ active (shift η w) ↔ i + 1 ∈ active w := Iff.rfl

theorem path_shift (η : Vertex) (w : State) (i n : ℤ) :
    path η (shift η w) i n = path η w (i + 1) n - η := by
  simp only [path, shift, add_smul, one_smul]
  abel

/-- The undirected graph consisting exactly of edges traversed by active paths. -/
def graph (η : Vertex) (w : State) : SimpleGraph Vertex where
  Adj x y := x ≠ y ∧ ∃ i ∈ active w, ∃ n : ℤ,
    (path η w i n = x ∧ path η w i (n + 1) = y) ∨
      (path η w i n = y ∧ path η w i (n + 1) = x)
  symm := ⟨by
    rintro x y ⟨hne, i, hi, n, h⟩
    exact ⟨hne.symm, i, hi, n, h.symm⟩⟩
  loopless := ⟨by
    intro x h
    exact h.1 rfl⟩

theorem measurableSet_graph_adj (η x y : Vertex) :
    MeasurableSet {w : State | (graph η w).Adj x y} := by
  simp only [graph, Set.ofPred_and, Set.ofPred_exists]
  refine (MeasurableSet.const _).inter (MeasurableSet.iUnion fun i => ?_)
  refine (isClopen_active i).isClosed.measurableSet.inter
    (MeasurableSet.iUnion fun n => ?_)
  exact ((measurableSet_eq_fun (continuous_path η i n).measurable measurable_const).inter
    (measurableSet_eq_fun (continuous_path η i (n + 1)).measurable measurable_const)).union
    ((measurableSet_eq_fun (continuous_path η i n).measurable measurable_const).inter
      (measurableSet_eq_fun (continuous_path η i (n + 1)).measurable measurable_const))

theorem graph_shift (η : Vertex) (w : State) (x y : Vertex) :
    (graph η (shift η w)).Adj x y ↔ (graph η w).Adj (x + η) (y + η) := by
  simp only [graph, active_shift, path_shift]
  constructor
  · rintro ⟨hne, i, hi, n, h⟩
    refine ⟨fun h => hne (add_right_cancel h), i + 1, hi, n, ?_⟩
    simpa only [sub_eq_iff_eq_add] using h
  · rintro ⟨hne, i, hi, n, h⟩
    refine ⟨fun h => hne (congrArg (fun z => z + η) h), i - 1, ?_, n, ?_⟩
    · simpa only [sub_add_cancel] using hi
    · simpa only [sub_add_cancel, sub_eq_iff_eq_add] using h

theorem graph_covers (η : Vertex) (w : State) (x y : Vertex)
    (h : (graph η w).Adj x y) :
    ∃ i ∈ active w, ∃ n : ℤ,
      (path η w i n = x ∧ path η w i (n + 1) = y) ∨
        (path η w i n = y ∧ path η w i (n + 1) = x) := h.2

/-- Fixed environment marginal and compact records imply uniform tightness. -/
theorem tight_of_fst (P : Measure Config) [IsProbabilityMeasure P]
    (μ : ℕ → ProbabilityMeasure State)
    (hm : ∀ n, (μ n : Measure State).map Prod.fst = P) :
    IsTightMeasureSet (range fun n => (μ n : Measure State)) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨K, hK, hPK⟩ :=
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1
      (isTightMeasureSet_singleton (μ := P)) ε hε
  refine ⟨K ×ˢ univ, hK.prod isCompact_univ, ?_⟩
  rintro _ ⟨n, rfl⟩
  have he : (K ×ˢ (univ : Set (ℤ → Record)))ᶜ = Prod.fst ⁻¹' Kᶜ := by
    ext w
    simp only [mem_compl_iff, mem_prod, mem_univ, and_true, mem_preimage]
  rw [he, ← Measure.map_apply measurable_fst hK.isClosed.measurableSet.compl, hm]
  exact hPK P (mem_singleton P)

end AhlbergHoffman.A2.PartC.StripLimit
