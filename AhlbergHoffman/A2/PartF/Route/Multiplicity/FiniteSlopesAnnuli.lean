/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.Multiplicity
public import AhlbergHoffman.A2.PartB.TransferAux.Heavy
public import AhlbergHoffman.A2.PartB.TransferAux.Resample.Input
public import AhlbergHoffman.A2.PartD.Route.HeavyEdgesProb
public import AhlbergHoffman.A2.PartE.Infra.BoxWeight.Basic

/-!
# Heavy annuli and finite slope sets

Helpers for the finiteness of vertex slope sets. A good annulus supplies a heavy edge
on every ray starting in its inner box. All helper implications are proved.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace AhlbergHoffman.A2.PartF.MultiplicityAux

open PartB.CornerFlux

/-- Events with probability tending to one occur at arbitrarily large indices
almost surely. No independence is required. -/
theorem ae_exists_mem_after {P : Measure Config} [IsProbabilityMeasure P]
    {E : ℕ → Set Config} (hE : ∀ n, MeasurableSet (E n))
    (hlim : Tendsto (fun n => P (E n)) atTop (𝓝 1)) :
    ∀ᵐ ω ∂P, ∀ k : ℕ, ∃ n ≥ k, ω ∈ E n := by
  rw [ae_all_iff]
  intro k
  rw [ae_iff]
  apply le_antisymm _ zero_le
  apply ge_of_tendsto (PartD.heavy_tendsto_compl hE hlim)
  filter_upwards [eventually_ge_atTop k] with n hn
  apply measure_mono
  intro ω hω
  change ¬ (∃ m ≥ k, ω ∈ E m) at hω
  exact fun hm => hω ⟨n, hn, hm⟩

/-- Every bigeodesic from the inner box crosses a heavy edge in the outer box. -/
theorem exists_heavy_box_edge {ω : Config} (hω : IsMetricConfig ω)
    {t γ : ℝ} (hγ : 0 < γ) {n : ℕ} (hn : 0 < n)
    (hheavy : ω ∈ PartB.Transfer.heavyEvent t γ n)
    {q : ℤ → Vertex} (hq : IsBigeodesic ω q)
    (hx : max |(q 0).1| |(q 0).2| ≤ (n : ℤ)) :
    ∃ e : Edge, PartB.IsBoxEdge (2 * n) e ∧ t < (ω e : ℝ) ∧ UsesEdge q e := by
  let g : ℕ → Vertex := fun k => q k
  have hg : g ∈ rays ω (q 0) := by
    refine ⟨rfl, ?_⟩
    simpa only [zero_add] using hq 0
  obtain ⟨i, j, hi, hij, hj, hbox⟩ :=
    PartB.Transfer.exists_annular_ray_segment hω hg hn hx
  obtain ⟨p, hp, hlen, hagree⟩ := PartB.Transfer.exists_segment_of_ray hg hij.le
  have hpath := Glue.isPath_of_isGeodesic hω.1 hp
  have hadj : ∀ k, Planar.squareLattice.Adj (g k) (g (k + 1)) := by
    simpa only [← Glue.grid_eq_squareLattice] using hg.2.1
  obtain ⟨F, hF, hcard⟩ := PartB.Transfer.exists_heavy_finset (ω := ω) hpath t
  have hpos : (0 : ℝ) < F.card := by
    rw [hcard]
    have hb := hheavy _ _ (hi.max_abs_eq hadj) hj p hpath hp
    exact lt_of_le_of_lt (mul_nonneg hγ.le (Nat.cast_nonneg _)) hb
  have hnonempty : F.Nonempty := Finset.card_pos.mp (by exact_mod_cast hpos)
  obtain ⟨e, he⟩ := hnonempty
  obtain ⟨hemem, het⟩ := (hF e).mp he
  obtain ⟨l, hl, hedge⟩ := R418.Trap.exists_getVert_of_mem_edges p hemem
  rw [hagree l (by omega), hagree (l + 1) (by omega)] at hedge
  have hedge' : s(g (i + l), g (i + l + 1)) = (e : Sym2 Vertex) := by
    simpa only [Nat.add_assoc] using hedge
  refine ⟨e, (hbox (i + l) (by omega) (by omega) e hedge').2, het, ?_⟩
  refine ⟨((i + l : ℕ) : ℤ), ?_⟩
  simpa only [g, Nat.cast_add, Nat.cast_one] using hedge'

/-- The heavy edges of the finite outer box cover all slopes at an inner vertex. -/
theorem finite_slopes_in_annulus {ω : Config} (hω : IsMetricConfig ω)
    {μ : PlaneNorm} {J : Chart} {t γ : ℝ} (hγ : 0 < γ)
    (hfin : ∀ e : Edge, t < (ω e : ℝ) → (slopesThroughEdge μ J ω e).Finite)
    {n : ℕ} (hn : 0 < n) (hheavy : ω ∈ PartB.Transfer.heavyEvent t γ n)
    {x : Vertex} (hx : max |x.1| |x.2| ≤ (n : ℤ)) :
    (bigeoSlopes ω x ∩ J.int μ).Finite := by
  have hbox := (PartE.finite_isBoxEdge (2 * n)).subset
    (show {e : Edge | PartB.IsBoxEdge (2 * n) e ∧ t < (ω e : ℝ)} ⊆
      {e : Edge | PartB.IsBoxEdge (2 * n) e} from fun _ he => he.1)
  apply (hbox.biUnion (fun e he => hfin e he.2)).subset
  rintro ρ ⟨⟨q, hinj, hq, hqx, hρ⟩, hJ⟩
  obtain ⟨e, hebox, het, heq⟩ := exists_heavy_box_edge hω hγ hn hheavy hq
    (by simpa only [hqx] using hx)
  exact mem_biUnion ⟨hebox, het⟩ ⟨hJ, q, hinj, hq, heq, hρ⟩

end AhlbergHoffman.A2.PartF.MultiplicityAux
