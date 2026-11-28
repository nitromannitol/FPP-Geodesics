/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Output.WorldRoads
public import AhlbergHoffman.Strict.R415.Recipes.Output.Replacement
public import AhlbergHoffman.Strict.R415.Recipes.Output.Accounting
public import AhlbergHoffman.Strict.R415.Deterministic.Replacement.Pieces
public import AhlbergHoffman.Strict.R415.Deterministic.Replacement.ChainClock
import Mathlib.Tactic

/-! # Recipes for the improvement fields `output` and `charge` (H6–H8)

**Field `charge`** is `Recipes.Output.charge` (`Output/Charge.lean`): the stationary charge
of the finite replacement rule, from the primary minima `Z`, the transition costs and the
normalized corrected spare periods.

**Field `output`** is the improved road for one cap and direction:
the actual block paths (the retained primary piece of each uncovered slot, chosen by the tie
rule retaining the baseline, or the merged replacement of each accepted cluster) concatenated
along the replacement partition (`Deterministic.Replacement.ReplacementPieces.outputChain`),
with the physical clock glued from piece clocks that hit the old-slot levels at the block
endpoints (`WalkChain.chainClock`), normalized at the first cut (`WalkChain.withClock`).
The actual pieces and piece clocks at a world point form an `OutputCarrier`: this is the
pathwise output (primary vertices `c_i`, primary walks, spare road, transition records
queried only under their tests, piece clocks). The recipe takes this family as an outside
input, as the H5 recipes take the label gauges; it is constructed from the world roads
of `Recipes/Primary` in `Carrier.lean`.

`OutputCarrier.whole_cost` proves the whole-block identity of the output in original physical
units for EVERY world point (from `outputChain_whole_cost`), and `h8_of_carrier` derives H8
from it with `h8_of_blockAccounting`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.R415.Recipes.Output

open Integrator Deterministic.Replacement

theorem one_le_transitionLength : 1 ≤ transitionLength := by
  unfold transitionLength
  norm_num

theorem transitionLength_lt_clusterMargin {R : ℕ} (hR : 64 ≤ R) :
    transitionLength < clusterMargin R := by
  unfold transitionLength clusterMargin
  omega

/-- The partition of the replacement rule at one world point. -/
abbrev outputPartition (R : ℕ) (F Um Up : ℤ → Prop) : SlotPartition :=
  replacementPartition F Um Up (clusterGap R) (clusterLength R) (clusterMargin R)
    (clusterGap_ge R) (clusterMargin_pos R).le (clusterLength_nonneg R)

/-- The two-sided chain of actual block paths along the replacement partition. -/
abbrev outputChainOf (R : ℕ) (hR : 64 ≤ R) {F Um Up : ℤ → Prop}
    (pieces : ReplacementPieces Um Up transitionLength) (hv : Function.Injective pieces.vertex) :
    WalkChain :=
  pieces.outputChain (F := F) (L := clusterLength R) (clusterGap_ge R) one_le_transitionLength
    (transitionLength_lt_clusterMargin hR) (clusterMargin_pos R).le (clusterLength_nonneg R) hv

/-- The pathwise `OutputCarrier` of one direction and cap at one world point: the actual
pieces with distinct primary vertices, and piece clocks hitting the old-slot levels at the
block endpoints, monotone on each block. -/
structure OutputCarrier (R : ℕ) (hR : 64 ≤ R) (F Um Up : ℤ → Prop) where
  pieces : ReplacementPieces Um Up transitionLength
  injective : Function.Injective pieces.vertex
  clock : ℤ → C(ℝ, ℝ)
  clock_start : ∀ k, clock k ((outputChainOf R hR (F := F) pieces injective).starts k) =
    ((outputPartition R F Um Up).boundary k : ℝ)
  clock_end : ∀ k, clock k ((outputChainOf R hR (F := F) pieces injective).starts (k + 1)) =
    ((outputPartition R F Um Up).boundary (k + 1) : ℝ)
  clock_mono : ∀ k, MonotoneOn (clock k)
    (Icc ((outputChainOf R hR (F := F) pieces injective).starts k)
      ((outputChainOf R hR (F := F) pieces injective).starts (k + 1)))

namespace OutputCarrier

variable {R : ℕ} {hR : 64 ≤ R} {F Um Up : ℤ → Prop} (D : OutputCarrier R hR F Um Up)

/-- The chain of actual block paths. -/
abbrev chain : WalkChain := outputChainOf R hR (F := F) D.pieces D.injective

/-- The physical clock glued from the piece clocks. -/
def physicalClock : C(ℝ, ℝ) :=
  D.chain.chainClock (outputPartition R F Um Up) D.clock D.clock_start D.clock_end

theorem physicalClock_monotone : Monotone D.physicalClock :=
  D.chain.chainClock_monotone _ _ _ _ D.clock_mono

theorem physicalClock_proper :
    Tendsto D.physicalClock atBot atBot ∧ Tendsto D.physicalClock atTop atTop :=
  D.chain.chainClock_proper _ _ _ _ D.clock_mono

/-- The improved road at this world point. -/
def walk : ParametrizedWalk :=
  D.chain.withClock D.physicalClock D.physicalClock_monotone D.physicalClock_proper.1
    D.physicalClock_proper.2

/-- The occurrence coordinate of the start of block `k` on the normalized road. -/
def anchor (k : ℤ) : ℝ :=
  (Roads.blockStart D.chain.lengths k : ℝ) -
    D.chain.origin D.physicalClock D.physicalClock_monotone D.physicalClock_proper.1
      D.physicalClock_proper.2

/-- The actual output charge of the paths of the pieces, with endpoint gauges `g`. -/
def localCharge (h : Plane →L[ℝ] ℝ) (ω : Config) (g : ℤ → ℝ) (β : ℝ) (j : ℤ) : ℝ :=
  D.pieces.localCharge (F := F) (G := clusterGap R) (L := clusterLength R)
    one_le_transitionLength (transitionLength_lt_clusterMargin hR) h ω g β j

/-- The whole-block identity of the improved road in original physical units: the raw signed
cost of block `k`, corrected by the endpoint gauges, is `β` times the block's charges. -/
theorem whole_cost (h : Plane →L[ℝ] ℝ) (ω : Config) (g : ℤ → ℝ) (β : ℝ) (hβ : β ≠ 0)
    (k : ℤ) :
    P2.rawOccurrenceCost h ω D.walk (D.anchor k) (D.anchor (k + 1)) -
        g ((outputPartition R F Um Up).boundary (k + 1)) +
        g ((outputPartition R F Um Up).boundary k) =
      β * ∑ j ∈ Finset.Ico ((outputPartition R F Um Up).boundary k)
          ((outputPartition R F Um Up).boundary (k + 1)), D.localCharge h ω g β j :=
  D.pieces.outputChain_whole_cost (F := F) (L := clusterLength R) (clusterGap_ge R)
    one_le_transitionLength (transitionLength_lt_clusterMargin hR) (clusterMargin_pos R).le
    (clusterLength_nonneg R) D.injective D.physicalClock D.physicalClock_monotone
    D.physicalClock_proper.1 D.physicalClock_proper.2 h ω g β hβ k

/-- The old-slot level of block `k` is attained at its anchor. -/
theorem clock_anchor (k : ℤ) :
    D.walk.1.2 (D.anchor k) = ((outputPartition R F Um Up).boundary k : ℝ) :=
  D.chain.withClock_slot_levels (outputPartition R F Um Up) D.physicalClock
    D.physicalClock_monotone D.physicalClock_proper.1 D.physicalClock_proper.2
    (D.chain.chainClock_start _ _ D.clock_start D.clock_end) k

end OutputCarrier

/-- Blocks of the replacement partition span at most `L + 2B + 1` old slots. -/
theorem outputPartition_span (R : ℕ) (F Um Up : ℤ → Prop) (j : ℤ) :
    ((outputPartition R F Um Up).block j).2 - ((outputPartition R F Um Up).block j).1 ≤
      clusterLength R + 2 * clusterMargin R + 1 :=
  (replacementBlock_bounds F Um Up _ _ _ j (clusterGap_ge R) (clusterMargin_pos R).le
    (clusterLength_nonneg R)).2.2

/-- A family of pieces together with its own flag and test predicates. A concrete family may
refine the tests of the charge recipe by local route-existence checks; the a.s. comparison of
the resulting charges is the `hlocal` input of `h8_of_carrier`. -/
structure BundledCarrier (R : ℕ) (hR : 64 ≤ R) where
  flag : ℤ → Prop
  incomingTest : ℤ → Prop
  outgoingTest : ℤ → Prop
  carrier : OutputCarrier R hR flag incomingTest outgoingTest

namespace BundledCarrier

variable {R : ℕ} {hR : 64 ≤ R} (D : BundledCarrier R hR)

abbrev partition : SlotPartition := outputPartition R D.flag D.incomingTest D.outgoingTest
abbrev walk : ParametrizedWalk := D.carrier.walk
abbrev anchor (k : ℤ) : ℝ := D.carrier.anchor k
abbrev localCharge (h : Plane →L[ℝ] ℝ) (ω : Config) (g : ℤ → ℝ) (β : ℝ) (j : ℤ) : ℝ :=
  D.carrier.localCharge h ω g β j

end BundledCarrier

variable {P : Measure Config} [IsProbabilityMeasure P]
  {F : Measure ℝ≥0} [IsProbabilityMeasure F] {p : ℝ} {μ : PlaneNorm}

/-- **Field `output`.** The improved road of direction `o` at cap `M`, read from the
actual pieces and piece clocks at each world point. -/
def output {S : Schedule μ} (I : Run P p S) (R : ℕ) (hR : 64 ≤ R)
    (carrier : ℝ → Fin 2 → I.Ω → BundledCarrier R hR) :
    ℝ → Fin 2 → I.Ω → ParametrizedWalk := fun M o ω => (carrier M o ω).walk

/-- H8 for the recipes: the whole-block identity is proved for every world point; the
remaining inputs are that the actual charges of the pieces are the charge recipe almost surely
(the selected primary path realizes `Z = min(B, L)` and the merged replacement realizes
`C^- + ∑ σ + C^+`), integrable charges and gauges, measurable endpoint remainders, an
almost-sure bound on the displacement within one block (from tracking), and joint covariance
under measure-preserving slot shifts. Integrability of the remainders is then proved from
the window bound. -/
theorem h8_of_carrier (S : Construction P p μ) (R : Run P p S.schedule → ℕ)
    (hR : ∀ I, 64 ≤ R I)
    (carrier : (I : Run P p S.schedule) → ℝ → Fin 2 → I.Ω → BundledCarrier (R I) (hR I))
    (gauge : (I : Run P p S.schedule) → Fin 2 → ℤ → I.Ω → ℝ)
    (houtput : ∀ I, (S.fields I).output = output I (R I) (hR I) (carrier I))
    (hlocal : ∀ I, ∀ M ∈ P7.dyadicMenu I.plan.M₀ I.plan.J, ∀ o, ∀ᵐ ω ∂I.Q F, ∀ j,
      (carrier I M o ω).localCharge I.f.h (World.weights ω) (fun i => gauge I o i ω) I.β j =
        (S.fields I).charge M o j ω)
    (shift : (I : Run P p S.schedule) → Fin 2 → ℤ → I.Ω → I.Ω)
    (hshift : ∀ I o k, MeasurePreserving (shift I o k) (I.Q F) (I.Q F))
    (hcharge : ∀ I, ∀ M ∈ P7.dyadicMenu I.plan.M₀ I.plan.J, ∀ o i,
      Integrable ((S.fields I).charge M o i) (I.Q F))
    (hEm : ∀ I : Run P p S.schedule, ∀ M ∈ P7.dyadicMenu I.plan.M₀ I.plan.J, ∀ o i,
      AEStronglyMeasurable (fun ω => endpointRemainder I.f.h (World.weights ω)
        ((S.fields I).output M o ω) (carrier I M o ω).partition
        (fun k => (carrier I M o ω).anchor k) (fun j => gauge I o j ω)
        (fun j => (S.fields I).charge M o j ω) I.β i) (I.Q F))
    (hgauge : ∀ I o j, Integrable (gauge I o j) (I.Q F))
    (hdisp : ∀ I : Run P p S.schedule, ∀ M ∈ P7.dyadicMenu I.plan.M₀ I.plan.J, ∀ o,
      ∃ H : ℝ, ∀ᵐ ω ∂I.Q F, ∀ i,
      |I.f.h (walkPoint ((S.fields I).output M o ω) ((carrier I M o ω).anchor
          (cutBlock (carrier I M o ω).partition i + 1)) -
        walkPoint ((S.fields I).output M o ω) ((carrier I M o ω).anchor
          (cutBlock (carrier I M o ω).partition i)))| ≤ H ∧
      |I.f.h (walkPoint ((S.fields I).output M o ω)
          (cutParameter ((S.fields I).output M o ω) i) -
        walkPoint ((S.fields I).output M o ω) ((carrier I M o ω).anchor
          (cutBlock (carrier I M o ω).partition i)))| ≤ H)
    (hcov : ∀ I, ∀ M ∈ P7.dyadicMenu I.plan.M₀ I.plan.J, ∀ o k, ∀ᵐ ω ∂I.Q F,
      ∃ l : ℤ, ∃ z : ℤ × ℤ,
        World.weights (shift I o k ω) = Shape.shift z (World.weights ω) ∧
        (∀ j, (carrier I M o (shift I o k ω)).partition.block j =
          (((carrier I M o ω).partition.block (j + k)).1 - k,
            ((carrier I M o ω).partition.block (j + k)).2 - k)) ∧
        (∀ j, (carrier I M o ω).anchor (j + (carrier I M o ω).partition.index k) =
          (carrier I M o (shift I o k ω)).anchor j + l) ∧
        (∀ j, ((S.fields I).output M o ω).1.1 (j + l) =
          ((S.fields I).output M o (shift I o k ω)).1.1 j + z) ∧
        (∀ u : ℝ, ((S.fields I).output M o ω).1.2 (u + l) =
          ((S.fields I).output M o (shift I o k ω)).1.2 u + (k : ℝ)) ∧
        (∀ j, gauge I o (j + k) ω = gauge I o j (shift I o k ω)) ∧
        (∀ j, (S.fields I).charge M o (j + k) ω = (S.fields I).charge M o j (shift I o k ω))) :
    H8 (F := F) S := by
  have hwhole : ∀ I, ∀ M ∈ P7.dyadicMenu I.plan.M₀ I.plan.J, ∀ o, ∀ᵐ ω ∂I.Q F, ∀ k,
      P2.rawOccurrenceCost I.f.h (World.weights ω) ((S.fields I).output M o ω)
          ((carrier I M o ω).anchor k) ((carrier I M o ω).anchor (k + 1)) -
        gauge I o ((carrier I M o ω).partition.boundary (k + 1)) ω +
        gauge I o ((carrier I M o ω).partition.boundary k) ω =
        I.β * ∑ j ∈ Finset.Ico ((carrier I M o ω).partition.boundary k)
          ((carrier I M o ω).partition.boundary (k + 1)), (S.fields I).charge M o j ω := by
    intro I M hM o
    filter_upwards [hlocal I M hM o] with ω hω k
    have hw := (carrier I M o ω).carrier.whole_cost I.f.h (World.weights ω)
      (fun i => gauge I o i ω) I.β I.β_pos.ne' k
    rw [houtput I]
    simp only [output] at hw ⊢
    rw [hw]
    congr 1
    exact Finset.sum_congr rfl fun j _ => hω j
  have hE : ∀ I, ∀ M ∈ P7.dyadicMenu I.plan.M₀ I.plan.J, ∀ o i,
      Integrable (fun ω => endpointRemainder I.f.h (World.weights ω) ((S.fields I).output M o ω)
        (carrier I M o ω).partition (fun k => (carrier I M o ω).anchor k)
        (fun j => gauge I o j ω) (fun j => (S.fields I).charge M o j ω) I.β i) (I.Q F) := by
    intro I M hM o i
    obtain ⟨H, hH⟩ := hdisp I M hM o
    set D := clusterLength (R I) + 2 * clusterMargin (R I) + 1
    have hg : Integrable (fun ω => 2 * |I.β| * (∑ j ∈ Finset.Icc (i - D) (i + D),
        |(S.fields I).charge M o j ω|) + 3 * (∑ j ∈ Finset.Icc (i - D) (i + D),
        |gauge I o j ω|) + 2 * H) (I.Q F) :=
      (((integrable_finsetSum _ fun j _ => (hcharge I M hM o j).abs).const_mul (2 * |I.β|)).add
        ((integrable_finsetSum _ fun j _ => (hgauge I o j).abs).const_mul 3)).add
        (integrable_const (2 * H))
    refine Integrable.mono' hg (hEm I M hM o i) ?_
    filter_upwards [hwhole I M hM o, hH] with ω hω hHω
    rw [Real.norm_eq_abs]
    have hclock : ∀ k, ((S.fields I).output M o ω).1.2 ((carrier I M o ω).anchor k) =
        ((carrier I M o ω).partition.boundary k : ℝ) := by
      intro k
      rw [houtput I]
      exact (carrier I M o ω).carrier.clock_anchor k
    exact abs_endpointRemainder_le_window I.f.h (World.weights ω) ((S.fields I).output M o ω)
      _ _ _ _ I.β H D hclock hω (outputPartition_span (R I) _ _ _) i (hHω i)
  refine h8_of_blockAccounting S (fun I M o ω => (carrier I M o ω).partition)
    (fun I M o k ω => (carrier I M o ω).anchor k) (fun I _ o j ω => gauge I o j ω)
    shift hshift hcharge hE hwhole hcov

end AhlbergHoffman.Strict.R415.Recipes.Output
