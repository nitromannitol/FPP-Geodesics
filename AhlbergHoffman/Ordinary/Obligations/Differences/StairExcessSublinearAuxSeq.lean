/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Ordinary.Core.Staircase
public import AhlbergHoffman.Infra.Shape.Cylinder
public import AhlbergHoffman.Ordinary.Obligations.Differences.StairExcessSublinearAuxDist
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.Topology.Order.MonotoneConvergence

/-!
# The tail gaps `V_{0,m}` of the decreasing family `b_0`

Auxiliary lemmas for the sublinear excess (7.2) (`ae_passageTimeIn_stair_excess_le`): for a configuration `ω` the
function `b_0(h) = D(0, h) - D(w_1, h)` is nonincreasing and bounded in absolute value by `D_0 = D(0, w_1)`, and
`V_{0,m} = b_0(w_m) - inf_{h ≥ w_m} b_0(h)` is measurable in `ω`, nonnegative, at most `2 D_0`, nonincreasing in `m`
and tends to `0`.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal

namespace AhlbergHoffman.Ordinary.StairExcessSublinearAux

/-! ### Tails of a nonincreasing bounded sequence -/

/-- The infimum of a tail of a nonincreasing bounded sequence is the infimum of the sequence. -/
theorem ciInf_add_eq_of_antitone {g : ℕ → ℝ} (hg : Antitone g) (hb : BddBelow (Set.range g)) (c : ℕ) :
    ⨅ n : ℕ, g (c + n) = ⨅ n : ℕ, g n := by
  have hb' : BddBelow (Set.range fun n : ℕ => g (c + n)) := by
    obtain ⟨l, hl⟩ := hb
    exact ⟨l, by rintro _ ⟨n, rfl⟩; exact hl ⟨c + n, rfl⟩⟩
  refine le_antisymm (le_ciInf fun n => ?_) (le_ciInf fun n => ciInf_le hb (c + n))
  exact (ciInf_le hb' n).trans (hg (Nat.le_add_left n c))

/-- The tail gap `g c - inf_{n ≥ c} g n` of a sequence. -/
noncomputable def tailGap (g : ℕ → ℝ) (c : ℕ) : ℝ := g c - ⨅ n : ℕ, g (c + n)

theorem tailGap_eq {g : ℕ → ℝ} (hg : Antitone g) (hb : BddBelow (Set.range g)) (c : ℕ) :
    tailGap g c = g c - ⨅ n : ℕ, g n := by
  rw [tailGap, ciInf_add_eq_of_antitone hg hb]

theorem tailGap_nonneg {g : ℕ → ℝ} (hg : Antitone g) (hb : BddBelow (Set.range g)) (c : ℕ) :
    0 ≤ tailGap g c := by
  rw [tailGap_eq hg hb, sub_nonneg]
  exact ciInf_le hb c

theorem tailGap_le {g : ℕ → ℝ} (hg : Antitone g) (hb : BddBelow (Set.range g)) {B : ℝ} (hgB : ∀ n, g n ≤ B)
    (hgl : ∀ n, -B ≤ g n) (c : ℕ) : tailGap g c ≤ 2 * B := by
  rw [tailGap_eq hg hb]
  have h1 : -B ≤ ⨅ n : ℕ, g n := le_ciInf hgl
  linarith [hgB c]

/-! ### The function `b_0` -/

/-- The function `b_0(w_1 + n) = D(0, w_1 + n) - D(w_1, w_1 + n)`, `n ∈ ℕ`. -/
noncomputable def gseq (ω : Config) (a : ℕ+) (b : ℕ) (H : Set (ℤ × ℤ)) (n : ℕ) : ℝ :=
  stairD ω a b H 0 (4 * a + 4 * b + n) - stairD ω a b H (4 * a + 4 * b) (4 * a + 4 * b + n)

theorem gseq_antitone (ω : Config) (a : ℕ+) (b : ℕ) (hb : b ≤ a) {H : Set (ℤ × ℤ)}
    (hH : H = stairUpper a b ∨ H = stairLower a b) : Antitone (gseq ω a b H) := by
  refine antitone_nat_of_succ_le fun n => ?_
  have hN : (0 : ℤ) ≤ 4 * a + 4 * b := by positivity
  have h := stairD_quad ω a b hb hH 0 (4 * a + 4 * b) (4 * a + 4 * b + n) (4 * a + 4 * b + (n + 1 : ℕ)) hN
    (by omega) (by push_cast; omega)
  unfold gseq
  linarith

theorem gseq_le (ω : Config) (a : ℕ+) (b : ℕ) {H : Set (ℤ × ℤ)} (hH : H = stairUpper a b ∨ H = stairLower a b)
    (n : ℕ) : gseq ω a b H n ≤ stairD ω a b H 0 (4 * a + 4 * b) := by
  have h := stairD_triangle ω a b hH 0 (4 * a + 4 * b) (4 * a + 4 * b + n)
  have h2 := stairD_nonneg ω a b H (4 * a + 4 * b) (4 * a + 4 * b + n)
  unfold gseq
  linarith

theorem neg_le_gseq (ω : Config) (a : ℕ+) (b : ℕ) {H : Set (ℤ × ℤ)} (hH : H = stairUpper a b ∨ H = stairLower a b)
    (n : ℕ) : -stairD ω a b H 0 (4 * a + 4 * b) ≤ gseq ω a b H n := by
  have h := stairD_triangle ω a b hH (4 * a + 4 * b) 0 (4 * a + 4 * b + n)
  have h2 := stairD_nonneg ω a b H 0 (4 * a + 4 * b + n)
  have h3 := stairD_comm ω a b H (4 * a + 4 * b) 0
  unfold gseq
  linarith

theorem gseq_bddBelow (ω : Config) (a : ℕ+) (b : ℕ) {H : Set (ℤ × ℤ)}
    (hH : H = stairUpper a b ∨ H = stairLower a b) : BddBelow (Set.range (gseq ω a b H)) :=
  ⟨-stairD ω a b H 0 (4 * a + 4 * b), by rintro _ ⟨n, rfl⟩; exact neg_le_gseq ω a b hH n⟩

/-! ### The sequence `V_{0,m}` -/

/-- The tail gap `V_{0,m+1}(ω)`. -/
noncomputable def Vseq (a : ℕ+) (b : ℕ) (H : Set (ℤ × ℤ)) (m : ℕ) (ω : Config) : ℝ :=
  Vterm (stairD ω a b H) (4 * a + 4 * b) 0 (m + 1)

theorem Vseq_eq_tailGap (a : ℕ+) (b : ℕ) (H : Set (ℤ × ℤ)) (m : ℕ) (ω : Config) :
    Vseq a b H m ω = tailGap (gseq ω a b H) (m * (4 * a + 4 * b)) := by
  unfold Vseq Vterm tailGap gseq
  have e1 : ((m + 1 : ℕ) : ℤ) * (4 * a + 4 * b) = 4 * a + 4 * b + ((m * (4 * a + 4 * b) : ℕ) : ℤ) := by
    push_cast; ring
  simp only [zero_mul, zero_add, one_mul]
  rw [e1]
  simp only [Nat.cast_add, add_assoc]

theorem Vseq_nonneg (ω : Config) (a : ℕ+) (b : ℕ) (hb : b ≤ a) {H : Set (ℤ × ℤ)}
    (hH : H = stairUpper a b ∨ H = stairLower a b) (m : ℕ) : 0 ≤ Vseq a b H m ω := by
  rw [Vseq_eq_tailGap]
  exact tailGap_nonneg (gseq_antitone ω a b hb hH) (gseq_bddBelow ω a b hH) _

theorem Vseq_le (ω : Config) (a : ℕ+) (b : ℕ) (hb : b ≤ a) {H : Set (ℤ × ℤ)}
    (hH : H = stairUpper a b ∨ H = stairLower a b) (m : ℕ) :
    Vseq a b H m ω ≤ 2 * stairD ω a b H 0 (4 * a + 4 * b) := by
  rw [Vseq_eq_tailGap]
  exact tailGap_le (gseq_antitone ω a b hb hH) (gseq_bddBelow ω a b hH) (gseq_le ω a b hH)
    (neg_le_gseq ω a b hH) _

theorem Vseq_antitone (ω : Config) (a : ℕ+) (b : ℕ) (hb : b ≤ a) {H : Set (ℤ × ℤ)}
    (hH : H = stairUpper a b ∨ H = stairLower a b) : Antitone fun m => Vseq a b H m ω := by
  intro m n hmn
  simp only [Vseq_eq_tailGap, tailGap_eq (gseq_antitone ω a b hb hH) (gseq_bddBelow ω a b hH)]
  exact sub_le_sub_right (gseq_antitone ω a b hb hH (Nat.mul_le_mul_right _ hmn)) _

theorem Vseq_tendsto (ω : Config) (a : ℕ+) (b : ℕ) (hb : b ≤ a) {H : Set (ℤ × ℤ)}
    (hH : H = stairUpper a b ∨ H = stairLower a b) : Tendsto (fun m => Vseq a b H m ω) atTop (𝓝 0) := by
  have hN : 0 < 4 * (a : ℕ) + 4 * b := by have := a.pos; omega
  have h1 : Tendsto (fun m : ℕ => m * (4 * (a : ℕ) + 4 * b)) atTop atTop :=
    tendsto_atTop_mono (fun m => Nat.le_mul_of_pos_right m hN) tendsto_id
  have h2 := (tendsto_atTop_ciInf (gseq_antitone ω a b hb hH) (gseq_bddBelow ω a b hH)).comp h1
  simp only [Vseq_eq_tailGap, tailGap_eq (gseq_antitone ω a b hb hH) (gseq_bddBelow ω a b hH)]
  exact tendsto_sub_nhds_zero_iff.2 h2

/-! ### Measurability -/

/-- The internal passage time between two fixed sites is a measurable function of the configuration. -/
theorem measurable_passageTimeIn (H : Set (ℤ × ℤ)) (x y : ℤ × ℤ) :
    Measurable fun ω : Config => passageTimeIn ω H x y := by
  have : Countable (grid.Walk x y) := SimpleGraph.Walk.support_injective.countable
  unfold passageTimeIn
  refine Measurable.iInf fun p => Measurable.iInf_Prop _ ?_
  exact (Shape.measurable_walkCost p).coe_nnreal_ennreal

theorem measurable_stairD (a : ℕ+) (b : ℕ) (H : Set (ℤ × ℤ)) (s t : ℤ) :
    Measurable fun ω : Config => stairD ω a b H s t :=
  (measurable_passageTimeIn H _ _).ennreal_toReal

theorem measurable_gseq (a : ℕ+) (b : ℕ) (H : Set (ℤ × ℤ)) (n : ℕ) :
    Measurable fun ω : Config => gseq ω a b H n :=
  (measurable_stairD a b H _ _).sub (measurable_stairD a b H _ _)

theorem measurable_Vseq (a : ℕ+) (b : ℕ) (hb : b ≤ a) {H : Set (ℤ × ℤ)}
    (hH : H = stairUpper a b ∨ H = stairLower a b) (m : ℕ) : Measurable (Vseq a b H m) := by
  have hL : Measurable fun ω : Config => ⨅ n : ℕ, gseq ω a b H n :=
    measurable_of_tendsto_metrizable (fun n => measurable_gseq a b H n)
      (tendsto_pi_nhds.2 fun ω => tendsto_atTop_ciInf (gseq_antitone ω a b hb hH) (gseq_bddBelow ω a b hH))
  have h : Vseq a b H m = fun ω : Config => gseq ω a b H (m * (4 * a + 4 * b)) - ⨅ n : ℕ, gseq ω a b H n :=
    funext fun ω => by
      rw [Vseq_eq_tailGap, tailGap_eq (gseq_antitone ω a b hb hH) (gseq_bddBelow ω a b hH)]
  rw [h]
  exact (measurable_gseq a b H _).sub hL

end AhlbergHoffman.Ordinary.StairExcessSublinearAux
