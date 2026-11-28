/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Ordinary.Obligations.Contact.ContactLimitOrderAuxGeometry
public import AhlbergHoffman.Ordinary.Obligations.BothArms.JointBorelFormTestAuxGeometry
public import AhlbergHoffman.Infra.Shape.Cylinder
public import AhlbergHoffman.Infra.Shape.Lattice
public import AhlbergHoffman.Bigeo.Part1.RayEventAux

@[expose] public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.Ordinary.AdditiveBoundOnMarksAux

/-- The sites on the row, spaced by `k`. -/
def row (k i : ℕ) : ℤ × ℤ := ((i : ℤ) * (k : ℤ), 0)

theorem shift_iterate (k i : ℕ) (ω : Config) :
    (Shape.shift ((k : ℤ), 0))^[i] ω = Shape.shift (row k i) ω := by
  induction i with
  | zero =>
    rw [Function.iterate_zero_apply]
    rw [show row k 0 = 0 by ext <;> simp [row]]
    exact (Shape.shift_zero ω).symm
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih, Shape.shift_shift]
    congr 1
    ext; simp [row, Nat.cast_add, add_mul]

theorem row_supNorm (k i : ℕ) : Shape.supNorm (row k i) = i * k := by
  simp [Shape.supNorm, row, Int.natAbs_mul]

theorem row_form (k i j : ℕ) (hij : i ≤ j) (f : Plane →L[ℝ] ℝ) :
    f (toPlane (row k j - row k i)) = ((j - i : ℕ) : ℝ) * (k : ℝ) * f (!₂[1, 0]) := by
  have he : toPlane (row k j - row k i) = (((j - i : ℕ) : ℝ) * (k : ℝ)) • (!₂[1, 0] : Plane) := by
    ext d
    fin_cases d <;> simp [row, toPlane, Nat.cast_sub hij, sub_mul]
  rw [he, map_smul, smul_eq_mul]

theorem row_gap (k i j : ℕ) (hk : 0 < k) (hij : i < j) :
    (row k i).1 + ((k - 1) / 2 : ℕ) + ((k - 1) / 2 : ℕ) < (row k j).1 := by
  have hh : 2 * ((k - 1) / 2) ≤ k - 1 := Nat.mul_div_le _ _
  have hstep : i * k + k ≤ j * k := by
    simpa [Nat.add_mul] using Nat.mul_le_mul_right k hij
  dsimp [row]
  have hk' : (0 : ℤ) < k := by exact_mod_cast hk
  have hh' : (2 : ℤ) * (((k - 1) / 2 : ℕ) : ℤ) ≤ (k : ℤ) - 1 := by
    have hhcast : (2 : ℤ) * (((k - 1) / 2 : ℕ) : ℤ) ≤ ((k - 1 : ℕ) : ℤ) := by exact_mod_cast hh
    simpa [Nat.cast_sub hk] using hhcast
  have hstep' : (i : ℤ) * k + k ≤ (j : ℤ) * k := by exact_mod_cast hstep
  omega

theorem contact_neg {μ : PlaneNorm} {f : Plane →L[ℝ] ℝ} {u : Plane} :
    u ∈ contactArc μ (-f) ↔ -u ∈ contactArc μ f := by
  simp only [contactArc, mem_ofPred_eq, norm_neg, map_neg_eq_map, map_neg,
    neg_apply]

/-- A finite maximum converts a uniform little-oh estimate into a single error sequence. -/
theorem exists_error (a : ℕ → ℕ → ℝ) (c : ℝ) (ha : a 0 0 = 0)
    (h : ∀ δ : ℝ, 0 < δ → ∀ᶠ R : ℕ in atTop,
      ∀ i j : ℕ, i ≤ j → j ≤ R → a i j ≤ ((j - i : ℕ) : ℝ) * c + R * δ) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ R i j : ℕ, i ≤ j → j ≤ R → a i j ≤ ((j - i : ℕ) : ℝ) * c + R * ε R := by
  classical
  let b (R : ℕ) (p : Fin (R + 1) × Fin (R + 1)) : ℝ :=
    if p.1 ≤ p.2 then max 0 (a p.1 p.2 - ((p.2.val - p.1.val : ℕ) : ℝ) * c) else 0
  let m (R : ℕ) : ℝ := Finset.univ.sup' Finset.univ_nonempty (b R)
  have hm0 (R : ℕ) : 0 ≤ m R := by
    apply le_trans _ (Finset.le_sup' (b R) (Finset.mem_univ (0, 0)))
    simp [b]
  have hm (R i j : ℕ) (hij : i ≤ j) (hj : j ≤ R) :
      a i j - ((j - i : ℕ) : ℝ) * c ≤ m R := by
    let p : Fin (R + 1) × Fin (R + 1) := (⟨i, by omega⟩, ⟨j, by omega⟩)
    have hp : b R p = max 0 (a i j - ((j - i : ℕ) : ℝ) * c) := by
      simp [b, p, hij]
    exact (le_max_right _ _).trans (hp ▸ Finset.le_sup' (b R) (Finset.mem_univ p))
  have hme : ∀ δ : ℝ, 0 < δ → ∀ᶠ R : ℕ in atTop, m R ≤ R * δ := by
    intro δ hδ
    filter_upwards [h δ hδ] with R hR
    apply Finset.sup'_le
    intro p _
    dsimp [b]
    split_ifs with hp
    · apply max_le (mul_nonneg (Nat.cast_nonneg _) hδ.le)
      have ht := hR p.1 p.2 hp (by omega)
      linarith only [ht]
    · exact mul_nonneg (Nat.cast_nonneg _) hδ.le
  refine ⟨fun R => m R / R, ?_, ?_⟩
  · apply tendsto_order.2
    constructor
    · intro x hx
      exact Eventually.of_forall fun R => hx.trans_le (div_nonneg (hm0 R) (Nat.cast_nonneg _))
    · intro x hx
      filter_upwards [hme (x / 2) (by linarith), eventually_gt_atTop 0] with R hR hR0
      have hRp : (0 : ℝ) < R := by exact_mod_cast hR0
      exact ( (div_le_iff₀ hRp).2 (by nlinarith only [hR])).trans_lt (by linarith : x / 2 < x)
  · intro R i j hij hj
    by_cases hR : R = 0
    · subst R
      have hj0 : j = 0 := by omega
      have hi0 : i = 0 := by omega
      subst i; subst j
      simp [ha]
    · have hRp : (R : ℝ) ≠ 0 := by exact_mod_cast hR
      have he : (R : ℝ) * (m R / R) = m R := by field_simp
      rw [he]
      linarith only [hm R i j hij hj]

end AhlbergHoffman.Ordinary.AdditiveBoundOnMarksAux
