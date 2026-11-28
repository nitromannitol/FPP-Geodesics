/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Ordinary.Core.Excess
public import AhlbergHoffman.Infra.Shape.Cylinder
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

@[expose] public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.Ordinary.MarkedMeasureFatouAux

noncomputable def excess (k : ℕ) (qs : Config → ℤ → ℤ × ℤ) (ω : Config) (j : ℕ) : ℝ :=
  ⨅ N : ℕ, passExcess ω (((j : ℤ) * (k : ℤ), 0)) (qs ω (-(N : ℤ))) (qs ω N)

theorem measurable_passExcess (x b z : ℤ × ℤ) :
    Measurable fun ω : Config => passExcess ω x b z :=
  ((Shape.measurable_passageTime_real b x).add (Shape.measurable_passageTime_real x z)).sub
    (Shape.measurable_passageTime_real b z)

theorem measurable_excess (k : ℕ) (qs : Config → ℤ → ℤ × ℤ)
    (hqs : ∀ i, Measurable fun ω => qs ω i) (j : ℕ) :
    Measurable fun ω => excess k qs ω j := by
  apply Measurable.iInf
  intro N
  have hm : Measurable (fun p : Config × ((ℤ × ℤ) × (ℤ × ℤ)) =>
      passExcess p.1 (((j : ℤ) * (k : ℤ), 0)) p.2.1 p.2.2) :=
    measurable_from_prod_countable_left fun p => measurable_passExcess _ p.1 p.2
  exact hm.comp (measurable_id.prodMk ((hqs (-(N : ℤ))).prodMk (hqs N)))

theorem excess_nonneg (k : ℕ) (qs : Config → ℤ → ℤ × ℤ) (ω : Config) (j : ℕ) :
    0 ≤ excess k qs ω j :=
  le_ciInf fun _ => passExcess_nonneg _ _ _ _

theorem le_excess (k : ℕ) (qs : Config → ℤ → ℤ × ℤ) (ω : Config) (j : ℕ) (c : ℝ)
    (hc : ∀ N : ℕ, c ≤ passExcess ω (((j : ℤ) * (k : ℤ), 0)) (qs ω (-(N : ℤ))) (qs ω N)) :
    c ≤ excess k qs ω j := le_ciInf hc

theorem shift_iterate (k i : ℕ) (ω : Config) :
    (Shape.shift ((k : ℤ), 0))^[i] ω = Shape.shift (((i : ℤ) * (k : ℤ), 0)) ω := by
  induction i with
  | zero =>
    rw [Function.iterate_zero_apply, Nat.cast_zero, zero_mul]
    exact (Shape.shift_zero ω).symm
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih, Shape.shift_shift]
    congr 1
    ext; simp [Nat.cast_add, add_mul]

end AhlbergHoffman.Ordinary.MarkedMeasureFatouAux
