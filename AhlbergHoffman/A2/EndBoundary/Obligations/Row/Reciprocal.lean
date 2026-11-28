/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Statements.LatticeShift
public import AhlbergHoffman.A2.Surface.EndsCCW
public import AhlbergHoffman.A2.Surface.Coalesce
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Statements.IsBigeodesic
public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.Core.Dual
public import AhlbergHoffman.A2.Faces.Core.Calibration
public import AhlbergHoffman.A2.Faces.Core.ShapeEvent
public import AhlbergHoffman.A2.Faces.Core.Collection
public import AhlbergHoffman.A2.EndBoundary.Core.Blocks
public import AhlbergHoffman.A2.Statements.OtherEdges
public import AhlbergHoffman.A2.PartB.Defs
public import AhlbergHoffman.Statements.ToPlane
public import AhlbergHoffman.Statements.UnitDir
public import AhlbergHoffman.R418.Rayb.Busemann
public import AhlbergHoffman.A2.EndBoundary.Obligations.Row.Excess

/-!
# The reciprocal identity and the link variation bound
Part IV, (6.3) and Section 6 (eq:reciprocal and X_d(i) >= d_{q_i}(x_{j_d(i)})).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.A2.EndBoundary

/-- **The reciprocal identity and the link variation bound** (Part IV, (6.3) and Section 6).
Let `q` and `q'` be bigeodesics through the row sites `iτ` and `jτ`, `i < j`, with Busemann functions of their arms.
Then `d_q(x_j) + d_{q'}(x_i) = Σ_σ (B_{q'^σ} - B_{q^σ})(x_i, x_j)` (`eq:reciprocal`) and consequently
`d_q(x_j) ≤ Σ_{t=i}^{j-1} Σ_σ |B_{q'^σ} - B_{q^σ}|(x_t, x_{t+1})`. -/
theorem excess_le_link_variation (ω : Config) (τ : ℤ × ℤ) (i j : ℤ) (hij : i < j)
    (q q' : ℤ → ℤ × ℤ) (_hbi : IsBigeodesic ω q) (hbi' : IsBigeodesic ω q')
    (_h0 : q 0 = i • τ) (h0' : q' 0 = j • τ)
    (Bp Bm Bp' Bm' : ℤ × ℤ → ℤ × ℤ → ℝ)
    (hBp : IsBusemann ω (fun k : ℕ => q (k : ℤ)) Bp)
    (hBm : IsBusemann ω (fun k : ℕ => q (-(k : ℤ))) Bm)
    (hBp' : IsBusemann ω (fun k : ℕ => q' (k : ℤ)) Bp')
    (hBm' : IsBusemann ω (fun k : ℕ => q' (-(k : ℤ))) Bm') :
    (Bp (j • τ) (i • τ) + Bm (j • τ) (i • τ)) + (Bp' (i • τ) (j • τ) + Bm' (i • τ) (j • τ)) =
        (Bp' (i • τ) (j • τ) - Bp (i • τ) (j • τ)) + (Bm' (i • τ) (j • τ) - Bm (i • τ) (j • τ)) ∧
      Bp (j • τ) (i • τ) + Bm (j • τ) (i • τ) ≤
        ∑ t ∈ Finset.Ico i j,
          (|Bp' (t • τ) ((t + 1) • τ) - Bp (t • τ) ((t + 1) • τ)| +
            |Bm' (t • τ) ((t + 1) • τ) - Bm (t • τ) ((t + 1) • τ)|) := by
  have hanti : ∀ {g : ℕ → ℤ × ℤ} {B : ℤ × ℤ → ℤ × ℤ → ℝ}, IsBusemann ω g B →
      ∀ x y : ℤ × ℤ, B y x = -B x y := by
    intro g B hB x y
    have hxx := AhlbergHoffman.R418.isBusemann_add hB x x x
    have hxy := AhlbergHoffman.R418.isBusemann_add hB x y x
    linarith
  have htel : ∀ {g : ℕ → ℤ × ℤ} {B : ℤ × ℤ → ℤ × ℤ → ℝ}, IsBusemann ω g B →
      ∀ n : ℤ, i ≤ n →
        B (i • τ) (n • τ) = ∑ t ∈ Finset.Ico i n, B (t • τ) ((t + 1) • τ) := by
    intro g B hB n hn
    induction n, hn using Int.leInduction with
    | base =>
        have h := AhlbergHoffman.R418.isBusemann_add hB (i • τ) (i • τ) (i • τ)
        simp only [Finset.Ico_self, Finset.sum_empty]
        linarith
    | succ n hn ih =>
        have hI : Finset.Ico i (n + 1) = insert n (Finset.Ico i n) := by
          ext x
          simp only [Finset.mem_Ico, Finset.mem_insert]
          omega
        have hnot : n ∉ Finset.Ico i n := by simp
        rw [hI, Finset.sum_insert hnot, ← ih]
        have h := AhlbergHoffman.R418.isBusemann_add hB (i • τ) (n • τ) ((n + 1) • τ)
        linarith
  have hanti1 := hanti hBp (i • τ) (j • τ)
  have hanti2 := hanti hBm (i • τ) (j • τ)
  have hnn : 0 ≤ Bp' (i • τ) (q' 0) + Bm' (i • τ) (q' 0) := by
    have h := (excess_eq_busemann_sum ω q' hbi' Bp' Bm' hBp' hBm' (i • τ)).2.2
    exact ge_of_tendsto' h fun N => (excess_eq_busemann_sum ω q' hbi' Bp' Bm' hBp' hBm' (i • τ)).1 N
  rw [h0'] at hnn
  have hsp := htel hBp j hij.le
  have hsp' := htel hBp' j hij.le
  have hsm := htel hBm j hij.le
  have hsm' := htel hBm' j hij.le
  refine ⟨by rw [hanti1, hanti2]; ring, ?_⟩
  have hsum : (Bp' (i • τ) (j • τ) - Bp (i • τ) (j • τ)) + (Bm' (i • τ) (j • τ) - Bm (i • τ) (j • τ)) =
      ∑ t ∈ Finset.Ico i j, ((Bp' (t • τ) ((t + 1) • τ) - Bp (t • τ) ((t + 1) • τ)) +
        (Bm' (t • τ) ((t + 1) • τ) - Bm (t • τ) ((t + 1) • τ))) := by
    rw [hsp, hsp', hsm, hsm', ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
  have hle : (Bp' (i • τ) (j • τ) - Bp (i • τ) (j • τ)) + (Bm' (i • τ) (j • τ) - Bm (i • τ) (j • τ)) ≤
      ∑ t ∈ Finset.Ico i j,
          (|Bp' (t • τ) ((t + 1) • τ) - Bp (t • τ) ((t + 1) • τ)| +
            |Bm' (t • τ) ((t + 1) • τ) - Bm (t • τ) ((t + 1) • τ)|) := by
    rw [hsum]
    exact Finset.sum_le_sum fun t _ => add_le_add (le_abs_self _) (le_abs_self _)
  have hfirst : (Bp (j • τ) (i • τ) + Bm (j • τ) (i • τ)) + (Bp' (i • τ) (j • τ) + Bm' (i • τ) (j • τ)) =
      (Bp' (i • τ) (j • τ) - Bp (i • τ) (j • τ)) + (Bm' (i • τ) (j • τ) - Bm (i • τ) (j • τ)) := by
    rw [hanti1, hanti2]; ring
  linarith

end AhlbergHoffman.A2.EndBoundary
