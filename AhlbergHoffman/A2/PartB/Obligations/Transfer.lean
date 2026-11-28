/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily
public import AhlbergHoffman.A2.Surface.SlopeCCW
public import AhlbergHoffman.A2.Statements.LatticeSymmetry

public import AhlbergHoffman.A2.PartB.Obligations.Count
public import AhlbergHoffman.A2.PartB.TransferAux.AssemblyMin
public import AhlbergHoffman.A2.PartB.TransferAux.AssemblyMax

/-!
# One-sided root transfer

The steps are: encoding of a bad limit, lowering a heavy edge by A2 (vii)(a), the recomputed
cylinder minimum, the output length bound by A2 (vi) and (vii)(b), and the resampling count lemma.

Conventions. A closed canonical reference sector `[L, U]` (consecutive quarter-turn rotations of a canonical
reference: slopes `q` and `q_U = q ∘ Rot³`, as in the late-witness lemma) is cut at an exterior canonical end `E`
(canonical families `FL, FU, FE` with `E` strictly counterclockwise between `U` and `L`); the order of rays from `v` in the cut
chart is `h ≤ h'` iff `h = h'` or `E, h, h'` are in counterclockwise order; the end of `E` itself sits at
both ends of the chart, so "at or below `h`" is read as: the end of `h`, the end of `E`, or strictly
between them. A refined prefix cylinder at `v`
avoiding the cut and both boundaries is the set of rays from `v` sharing the first `m + 1` vertices of a ray
`h`, where these differ from those of `G_L(v)`, `G_U(v)` and `G_E(v)`; `h` is its counterclockwise minimum
(maximum). The conclusion concerns every subsequential prefix limit `k` of `Geo(x, h_j)`.
-/

@[expose] public section

open MeasureTheory Filter Set

namespace AhlbergHoffman.A2.PartB

/-- **One-sided root transfer, minimum case**: under A2, almost surely, for all roots `v, x`,
every subsequential prefix limit of `Geo(x, h_j)` lies at or below `h` when `h` is the counterclockwise
minimum ray of a refined prefix cylinder at `v` inside the sector. -/
theorem ae_transfer_min (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {q qU rE : Plane →L[ℝ] ℝ} (_hqU : ∀ x : Plane, qU x = q (planeRot (planeRot (planeRot x))))
    {FL FU FE : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (_hL : IsCanonicalFamily P FL q)
    (_hU : IsCanonicalFamily P FU qU) (hEx : IsCanonicalFamily P FE rE) (_hsect : SlopeCCW qU rE q) :
    ∀ᵐ ω ∂P, ∀ (v x : ℤ × ℤ) (m : ℕ) (h : ℕ → ℤ × ℤ), h ∈ rays ω v →
      ¬ AgreeUpTo h (FL ω v) m → ¬ AgreeUpTo h (FU ω v) m → ¬ AgreeUpTo h (FE ω v) m →
      EndsIcc (FL ω v) (FU ω v) h →
      (∀ h' ∈ rays ω v, AgreeUpTo h' h m → h' = h ∨ EndsCCW (FE ω v) h h') →
      ∀ k : ℕ → ℤ × ℤ, IsGeodesicPrefixLimit ω x h k →
        Coalesce k h ∨ Coalesce k (FE ω v) ∨ EndsCCW (FE ω v) k h := by
  classical
  have hprefix : ∀ᵐ ω ∂P, ∀ (v x : ℤ × ℤ) (m : ℕ) (p : Fin (m + 1) → ℤ × ℤ),
      ∀ h : ℕ → ℤ × ℤ, h ∈ rays ω v → AgreeUpTo h (Transfer.extendPrefix m p) m →
        ¬ AgreeUpTo h (FE ω v) m →
        (∀ b ∈ rays ω v, AgreeUpTo b h m → b = h ∨ EndsCCW (FE ω v) h b) →
        ∀ k, IsGeodesicPrefixLimit ω x h k →
          Coalesce k h ∨ Coalesce k (FE ω v) ∨ EndsCCW (FE ω v) k h := by
    simp only [ae_all_iff]
    intro v x m p
    exact Transfer.ae_transfer_min_for_prefix P hP hEx.1 v x m p
  filter_upwards [hprefix] with ω hω
  intro v x m h hh _ _ hcut _ hmin k hk
  let p : Fin (m + 1) → ℤ × ℤ := fun i => h i
  have hagree : AgreeUpTo h (Transfer.extendPrefix m p) m := by
    intro i hi
    simp only [Transfer.extendPrefix, show i < m + 1 by omega, ↓reduceDIte, p]
  exact hω v x m p h hh hagree hcut hmin k hk

/-- **One-sided root transfer, maximum case**: the same with `h` the counterclockwise
maximum of the cylinder: every subsequential prefix limit of `Geo(x, h_j)` lies at or above `h`. -/
theorem ae_transfer_max (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {q qU rE : Plane →L[ℝ] ℝ} (_hqU : ∀ x : Plane, qU x = q (planeRot (planeRot (planeRot x))))
    {FL FU FE : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (_hL : IsCanonicalFamily P FL q)
    (_hU : IsCanonicalFamily P FU qU) (hEx : IsCanonicalFamily P FE rE) (_hsect : SlopeCCW qU rE q) :
    ∀ᵐ ω ∂P, ∀ (v x : ℤ × ℤ) (m : ℕ) (h : ℕ → ℤ × ℤ), h ∈ rays ω v →
      ¬ AgreeUpTo h (FL ω v) m → ¬ AgreeUpTo h (FU ω v) m → ¬ AgreeUpTo h (FE ω v) m →
      EndsIcc (FL ω v) (FU ω v) h →
      (∀ h' ∈ rays ω v, AgreeUpTo h' h m → h' = h ∨ EndsCCW (FE ω v) h' h) →
      ∀ k : ℕ → ℤ × ℤ, IsGeodesicPrefixLimit ω x h k →
        Coalesce k h ∨ Coalesce k (FE ω v) ∨ EndsCCW (FE ω v) h k := by
  classical
  have hprefix : ∀ᵐ ω ∂P, ∀ (v x : ℤ × ℤ) (m : ℕ) (p : Fin (m + 1) → ℤ × ℤ),
      ∀ h : ℕ → ℤ × ℤ, h ∈ rays ω v → AgreeUpTo h (Transfer.extendPrefix m p) m →
        ¬ AgreeUpTo h (FE ω v) m →
        (∀ b ∈ rays ω v, AgreeUpTo b h m → b = h ∨ EndsCCW (FE ω v) b h) →
        ∀ k, IsGeodesicPrefixLimit ω x h k →
          Coalesce k h ∨ Coalesce k (FE ω v) ∨ EndsCCW (FE ω v) h k := by
    simp only [ae_all_iff]
    intro v x m p
    exact Transfer.ae_transfer_max_for_prefix P hP hEx.1 v x m p
  filter_upwards [hprefix] with ω hω
  intro v x m h hh _ _ hcut _ hmin k hk
  let p : Fin (m + 1) → ℤ × ℤ := fun i => h i
  have hagree : AgreeUpTo h (Transfer.extendPrefix m p) m := by
    intro i hi
    simp only [Transfer.extendPrefix, show i < m + 1 by omega, ↓reduceDIte, p]
  exact hω v x m p h hh hagree hcut hmin k hk

end AhlbergHoffman.A2.PartB
