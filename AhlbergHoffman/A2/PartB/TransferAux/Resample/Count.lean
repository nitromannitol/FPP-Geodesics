/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.TransferAux.Length
public import AhlbergHoffman.A2.PartB.Defs
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Counting edges charged to one selected prefix

The output selection is fixed independently of the resampled edge. Charging
only its first `K` edges gives a measurable output event and a pointwise
count at most `K`, including configurations where the selection is not a ray.
The modified-geodesic length bound places every eligible changed edge in
this fixed prefix.
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal

namespace AhlbergHoffman.A2.PartB.Transfer

def prefixEdgeEvent (a : Config → ℕ → ℤ × ℤ) (K : ℕ) (e : Edge) : Set Config :=
  {ω | ∃ i < K, s(a ω i, a ω (i + 1)) = (e : Sym2 (ℤ × ℤ))}

theorem measurableSet_prefixEdgeEvent {a : Config → ℕ → ℤ × ℤ} (ha : Measurable a)
    (K : ℕ) (e : Edge) : MeasurableSet (prefixEdgeEvent a K e) := by
  simp only [prefixEdgeEvent, ofPred_exists, ofPred_and]
  apply MeasurableSet.iUnion
  intro i
  by_cases hi : i < K
  · simp only [hi, ofPred_true, univ_inter]
    let S : Set ((ℤ × ℤ) × (ℤ × ℤ)) := {z | s(z.1, z.2) = (e : Sym2 (ℤ × ℤ))}
    exact (Set.to_countable S).measurableSet.preimage
      (((measurable_pi_apply i).comp ha).prodMk ((measurable_pi_apply (i + 1)).comp ha))
  · simp only [hi, ofPred_false, empty_inter, MeasurableSet.empty]

theorem card_le_of_prefixEdgeEvent (a : Config → ℕ → ℤ × ℤ) (K : ℕ) (ω : Config)
    (F : Finset Edge) (hF : ∀ e ∈ F, ω ∈ prefixEdgeEvent a K e) : F.card ≤ K := by
  classical
  choose i hiK hi using fun e : F => hF e.1 e.2
  have hinj : Function.Injective i := by
    intro e f hef
    apply Subtype.ext
    apply Subtype.ext
    exact (hi e).symm.trans (hef ▸ hi f)
  calc
    F.card = Fintype.card F := (Fintype.card_coe F).symm
    _ ≤ Fintype.card (Fin K) := Fintype.card_le_of_injective
      (fun e => (⟨i e, hiK e⟩ : Fin K)) (fun e f hef => hinj (congrArg Fin.val hef))
    _ = K := Fintype.card_fin K

/-- If the changed edge occurs on a selected output ray inside the box, its
index is controlled by the length bound in the original configuration. -/
theorem edge_index_le_of_update {ω : Config} {e : Edge} {s : NNReal}
    (hs : s ≤ ω e) (hω' : IsMetricConfig (Function.update ω e s))
    {n : ℕ} {L : ℝ}
    (hbound : ∀ x y : ℤ × ℤ, max |x.1| |x.2| ≤ n → max |y.1| |y.2| ≤ n →
      ∀ p : grid.Walk x y, p.IsPath → IsGeodesic ω p → (p.length : ℝ) ≤ L * n)
    (hebox : IsBoxEdge n e) {v : ℤ × ℤ} (hv : max |v.1| |v.2| ≤ n)
    {a : ℕ → ℤ × ℤ} (ha : a ∈ rays (Function.update ω e s) v)
    {i : ℕ} (he : s(a i, a (i + 1)) = (e : Sym2 (ℤ × ℤ)))
    (hL : 0 ≤ L) : (i + 1 : ℕ) ≤ 2 * L * n + 1 := by
  obtain ⟨p, hp, hlen, -⟩ := R418.Trap.exists_walk_of_ray ha (i + 1)
  have hy : max |(a (i + 1)).1| |(a (i + 1)).2| ≤ (n : ℤ) :=
    hebox _ (he ▸ Sym2.mem_mk_right _ _)
  have hlenBound := length_le_update hs hbound hebox hv hy
    (Glue.isPath_of_isGeodesic hω'.1 hp) hp hL
  simpa only [hlen] using hlenBound

end AhlbergHoffman.A2.PartB.Transfer
