/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.Selector
public import AhlbergHoffman.A2.PartB.TransferAux.Heavy

/-! # Bounded heavy edges in an annular ray segment -/

@[expose] public section

open MeasureTheory Filter Set
open scoped NNReal

namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux

namespace SelectorAux

/-- Discarding weights above a cutoff loses at most half of a heavy-edge count. -/
theorem card_filter_weight_gt_half {F : Finset Edge} {ω : Config} {a M : ℝ}
    (hM : 0 < M) (hcard : 2 * a < (F.card : ℝ))
    (hsum : (∑ e ∈ F, (ω e : ℝ)) ≤ M * a) :
    a < ((F.filter fun e => (ω e : ℝ) ≤ M).card : ℝ) := by
  classical
  let H := F.filter fun e => M < (ω e : ℝ)
  let L := F.filter fun e => (ω e : ℝ) ≤ M
  have hsumH : M * (H.card : ℝ) ≤ ∑ e ∈ F, (ω e : ℝ) := by
    calc
      M * (H.card : ℝ) = ∑ e ∈ H, M := by simp [mul_comm]
      _ ≤ ∑ e ∈ H, (ω e : ℝ) := Finset.sum_le_sum fun e he =>
        (Finset.mem_filter.mp he).2.le
      _ ≤ ∑ e ∈ F, (ω e : ℝ) := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _) (fun e _ _ => (ω e).coe_nonneg)
  have hH : (H.card : ℝ) ≤ a := (mul_le_mul_iff_right₀ hM).mp (hsumH.trans hsum)
  have heq : L.card + H.card = F.card := by
    simpa only [L, H, not_le] using Finset.card_filter_add_card_filter_not
      (s := F) (p := fun e => (ω e : ℝ) ≤ M)
  have heqR : (L.card : ℝ) + (H.card : ℝ) = F.card := by exact_mod_cast heq
  change a < (L.card : ℝ)
  linarith

end SelectorAux

theorem Route.F610 : Stmt.F610 := by
  classical
  intro ω hω t γ A ht hγ _ M hM n hheavy hT x hx g hg
  have hn : 0 < n := by
    have hpos : (0 : ℤ) ≤ max |x.1| |x.2| := (abs_nonneg _).trans (le_max_left _ _)
    omega
  obtain ⟨i, j, hi, hij, hj, hbox⟩ := PartB.Transfer.exists_annular_ray_segment hω hg hn hx.le
  obtain ⟨p, hp, hlen, hagree⟩ := PartB.Transfer.exists_segment_of_ray hg hij.le
  have hpath := Glue.isPath_of_isGeodesic hω.1 hp
  have hadj : ∀ k, Planar.squareLattice.Adj (g k) (g (k + 1)) := by
    simpa only [← Glue.grid_eq_squareLattice] using hg.2.1
  have hib := hi.max_abs_eq hadj
  have hjb : max |(g j).1| |(g j).2| = ((2 * n : ℕ) : ℤ) := by simpa using hj
  obtain ⟨F, hF, hcard⟩ := PartB.Transfer.exists_heavy_finset (ω := ω) hpath t
  have hcount : γ * n < (F.card : ℝ) := by
    rw [hcard]
    exact hheavy _ _ hib hjb p hpath hp
  have hcost : (∑ e ∈ F, (ω e : ℝ)) ≤ A * n := by
    have hsub : F ⊆ (R418.edgeList p).toFinset := by
      intro e he
      have he' := ((hF e).mp he).1
      obtain ⟨d, hd, heq⟩ := List.mem_map.mp he'
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨d, hd, Subtype.ext heq⟩)
    calc
      (∑ e ∈ F, (ω e : ℝ)) ≤ ∑ e ∈ (R418.edgeList p).toFinset, (ω e : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun e _ _ => (ω e).coe_nonneg)
      _ = (walkCost ω p : ℝ) := by rw [R418.walkCost_eq_sum_toFinset ω hpath, NNReal.coe_sum]
      _ ≤ A * n := by rw [hp]; exact hT _ _ hib hjb
  have hMpos : 0 < M := by rw [hM, Mstar]; linarith [le_max_left t (4 * A / γ)]
  have hAM : A * n ≤ M * (γ * n / 2) := by
    have hAM' : 4 * A / γ < M := by rw [hM, Mstar]; linarith [le_max_right t (4 * A / γ)]
    have hAM'' : 4 * A < M * γ := (div_lt_iff₀ hγ).mp hAM'
    have hnR : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    nlinarith
  have hsize := SelectorAux.card_filter_weight_gt_half hMpos
    (by linarith : 2 * (γ * n / 2) < (F.card : ℝ)) (hcost.trans hAM)
  refine ⟨F.filter (fun e => (ω e : ℝ) ≤ M), hsize, ?_⟩
  intro e he
  obtain ⟨heF, heM⟩ := Finset.mem_filter.mp he
  obtain ⟨hemem, het⟩ := (hF e).mp heF
  obtain ⟨l, hl, he⟩ := R418.Trap.exists_getVert_of_mem_edges p hemem
  rw [hagree l (by omega), hagree (l + 1) (by omega)] at he
  have he' : s(g (i + l), g (i + l + 1)) = (e : Sym2 Vertex) := by
    simpa only [Nat.add_assoc] using he
  obtain ⟨hout, hin⟩ := hbox (i + l) (by omega) (by omega) e he'
  exact ⟨hout, hin, het, heM, i + l, he'⟩

end AhlbergHoffman.A2.PartF
