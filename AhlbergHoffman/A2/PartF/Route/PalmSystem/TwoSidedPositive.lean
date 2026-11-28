/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.PalmSystem.TwoSidedCovariance
public import AhlbergHoffman.A2.PartF.Route.Detour.BasicEvents
public import AhlbergHoffman.Bigeo.Part2.BinBoundAux3

/-!
# Positivity of a horizontal Palm event

The annular heavy-edge events cover almost every
configuration; reroot a bigeodesic at a heavy edge and bound finitely many cone heights.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux

namespace PalmSystemAux

private theorem ae_exists_positive_event {P : Measure Config} [IsProbabilityMeasure P]
    {E : ℕ → Set Config} (hm : ∀ n, MeasurableSet (E n))
    (ht : Tendsto (fun n => P (E n)) atTop (𝓝 1)) :
    ∀ᵐ ω ∂P, ∃ n : ℕ, 0 < n ∧ ω ∈ E n := by
  let U := ⋃ n : ℕ, ⋃ (_ : 0 < n), E n
  have hU : MeasurableSet U := MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ => hm n
  have hp : P U = 1 := by
    apply le_antisymm (prob_le_one)
    apply le_of_tendsto ht
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact measure_mono (subset_iUnion_of_subset n (subset_iUnion_of_subset hn Subset.rfl))
  have := (mem_ae_iff_prob_eq_one hU).mpr hp
  change ∀ᵐ ω ∂P, ω ∈ U at this
  simpa only [U, mem_iUnion, exists_prop] using this

private theorem finite_box_one (x : Vertex) : (boxK 1 x).Finite := by
  apply (Set.finite_Icc (x - (1, 1)) (x + (1, 1))).subset
  intro u hu
  change u - x ∈ cubeK 1 at hu
  rcases hu with ⟨h₁, h₂, h₃, h₄⟩
  simp only [Prod.fst_sub, Prod.snd_sub, Int.cast_sub] at h₁ h₂ h₃ h₄
  simp only [mem_Icc, Prod.le_def, Prod.fst_sub, Prod.snd_sub,
    Prod.fst_add, Prod.snd_add]
  constructor
  · constructor
    · exact_mod_cast (show (x.1 : ℝ) - 1 ≤ u.1 by linarith)
    · exact_mod_cast (show (x.2 : ℝ) - 1 ≤ u.2 by linarith)
  · constructor
    · exact_mod_cast (show (u.1 : ℝ) ≤ x.1 + 1 by linarith)
    · exact_mod_cast (show (u.2 : ℝ) ≤ x.2 + 1 by linarith)

private theorem exists_nat_bound_cone {C : Canon} {J : Chart} {ω : Config} (x : Vertex)
    (hh : ∀ u, coneHeight C J ω u < ⊤) :
    ∃ H : ℕ, 1 ≤ H ∧ ∀ u ∈ boxK 1 x, coneHeight C J ω u ≤ ((H : ℝ) : EReal) := by
  classical
  have hb : ∀ u, ∃ N : ℕ, coneHeight C J ω u ≤ ((N : ℝ) : EReal) := by
    intro u
    obtain ⟨r, hr, -⟩ := EReal.lt_iff_exists_real_btwn.mp (hh u)
    obtain ⟨N, hN⟩ := exists_nat_gt r
    exact ⟨N, le_trans hr.le (EReal.coe_le_coe_iff.mpr hN.le)⟩
  choose N hN using hb
  let F := (finite_box_one x).toFinset
  refine ⟨max 1 (F.sup N), le_max_left _ _, ?_⟩
  intro u hu
  apply (hN u).trans
  apply EReal.coe_le_coe_iff.mpr
  exact_mod_cast (Finset.le_sup (f := N) ((finite_box_one x).mem_toFinset.mpr hu)).trans
    (le_max_right 1 (F.sup N))

private theorem heavy_of_edge_on_Qbi {μ : PlaneNorm} {J : Chart} {ω : Config} {ρ : Slope}
    {q : ℤ → Vertex} {t₀ : ℝ} {e : Edge} {j : ℕ}
    (hq : q ∈ Qbi₀ ω 0 (J.int μ)) (hl : BusemannLinearTo ω (fun n : ℕ => q n) ρ)
    (hr : ρ ∈ J.int μ) (ht : t₀ < (ω e : ℝ))
    (he : s(q j, q (j + 1)) = (e : Sym2 Vertex)) :
    ρ ∈ heavyBigeoSlopes μ J t₀ ω (q j) := by
  let p : ℤ → Vertex := fun i => q (i + j)
  have hp : IsBigeodesic ω p := by
    intro i
    simpa only [p, add_assoc, add_comm (j : ℤ), add_left_comm] using
      Qbi.isBigeodesic hq (i + j)
  have hlin : BusemannLinearTo ω (fun n : ℕ => p n) ρ := by
    simpa only [p, Nat.cast_add] using (Bigeo.Part2.busemannLinearTo_tail_iff j).mpr hl
  refine ⟨hr, e, ?_, ht, p, ⟨by simp [p], ?_, hp, ⟨ρ, hr, hlin⟩, by simp [PartD.pathPrefix]⟩,
    hlin, 0, ?_⟩
  · rw [← he]
    simp
  · exact (Qbi.injective hq).comp (add_left_injective (j : ℤ))
  · simpa only [p, zero_add, zero_add, add_comm (1 : ℤ) (j : ℤ)] using he

end PalmSystemAux

theorem Route.F501 (hF500 : Stmt.F500) (hF232 : Stmt.F232) (hF414 : Stmt.F414) : Stmt.F501 := by
  classical
  intro P _ hP μ hμ Q hQ C hC J hJ t₀ δ₀ γ hc
  have he : ∀ᵐ ω ∂P, ∃ n : ℕ, 0 < n ∧ ω ∈ PartD.heavyEventHeavy t₀ γ n :=
    PalmSystemAux.ae_exists_positive_event (PartD.measurableSet_heavyEventHeavy _ _) hc.2.2.2.2
  have hes : ∀ᵐ ω ∂P, ∀ x : Vertex, ∃ n : ℕ, 0 < n ∧
      latticeShift x ω ∈ PartD.heavyEventHeavy t₀ γ n := by
    apply ae_all_iff.mpr
    intro x
    have hm : MeasurePreserving (latticeShift x) P P := by
      rw [latticeShift_eq_shift]
      exact hP.ergodic.1.measurePreserving_shift x
    exact hm.quasiMeasurePreserving.ae he
  have hex : ∀ᵐ ω ∂P, ∃ x : Vertex, ∃ H : ℕ, 1 ≤ H ∧
      ω ∈ heavyEventA μ C J t₀ (H : ℝ) x := by
    filter_upwards [hes, hJ.2.2.2.2.2.2, hF232 P hP hμ hQ hC hJ] with ω hs hj hh
    obtain ⟨x, ρ, ⟨q, hqi, hqb, hq0, hql⟩, hρ⟩ := hj
    have hqt : (fun i => q i - x) ∈ Qbi₀ (latticeShift x ω) 0 (J.int μ) := by
      have hr : q ∈ Qbi₀ ω x (J.int μ) :=
        ⟨hq0, hqi, hqb, ⟨ρ, hρ, hql⟩, by simp [PartD.pathPrefix]⟩
      have ht := DetourCostAux.Qbi_translate (latticeShift x ω) (-x) x q (J.int μ) []
        (by simpa only [latticeShift_latticeShift, add_neg_cancel, latticeShift_zero, Qbi₀] using hr)
      simpa only [Qbi₀, add_neg_cancel, List.map_nil, sub_eq_add_neg] using ht
    obtain ⟨n, hn, hheavy⟩ := hs x
    have hhcount : ∀ a b : Vertex, max |a.1| |a.2| = (n : ℤ) →
        max |b.1| |b.2| = ((2 * n : ℕ) : ℤ) → ∀ p : grid.Walk a b,
        p.IsPath → IsGeodesic (latticeShift x ω) p →
        γ * n < (p.darts.countP fun d => t₀ < (latticeShift x ω ⟨d.edge, d.edge_mem⟩ : ℝ) : ℕ) := by
      intro a b ha hb p hp hg
      have hlen := DetourAux.norm_le_norm_add_length p
      have hnl : n ≤ p.length := by unfold PartD.heavyNorm at hlen; omega
      have hv := hheavy a b ha (by simpa using hb) p hp hg
      exact (mul_le_mul_of_nonneg_left (by exact_mod_cast hnl) hc.2.2.1.le).trans_lt hv
    obtain ⟨F, hF, hedge⟩ := hF414 (latticeShift x ω) n hn hhcount hqt
    have hpos : 0 < F.card := by
      have hnon : (0 : ℝ) ≤ γ * n := mul_nonneg hc.2.2.1.le (Nat.cast_nonneg n)
      exact_mod_cast hnon.trans_lt hF
    obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
    obtain ⟨-, -, ht, j, -, hj⟩ := hedge e he
    have hlin : BusemannLinearTo (latticeShift x ω) (fun k : ℕ => q k - x) ρ := by
      have h := PartA.fixed_busemannLinearTo_shift (z := -x)
        (ω := latticeShift x ω) (g := fun k : ℕ => q k) (by
          simpa only [latticeShift_latticeShift, add_neg_cancel, latticeShift_zero] using hql)
      simpa only [sub_eq_add_neg] using h
    have hm := PalmSystemAux.heavy_of_edge_on_Qbi hqt hlin hρ ht hj
    have hm' := PalmSystemAux.heavy_translate ω x (q j - x) hm
    obtain ⟨H, hH, hb⟩ := PalmSystemAux.exists_nat_bound_cone (C := C) (J := J) (ω := ω)
      (q j) (fun u => (hh u).2)
    exact ⟨q j, H, hH, hb, ρ, by simpa only [sub_add_cancel] using hm'⟩
  by_contra hnone
  have hzero : ∀ H : ℕ, 1 ≤ H → P (heavyEventA μ C J t₀ (H : ℝ) 0) = 0 := by
    intro H hH
    exact nonpos_iff_eq_zero.mp (not_lt.mp (fun h => hnone ⟨H, hH, h⟩))
  have hn : ∀ᵐ ω ∂P, ∀ H : ℕ, 1 ≤ H → ω ∉ heavyEventA μ C J t₀ (H : ℝ) 0 := by
    apply ae_all_iff.mpr
    intro H
    by_cases hH : 1 ≤ H
    · exact (show ∀ᵐ ω ∂P, ω ∉ heavyEventA μ C J t₀ (H : ℝ) 0 from
        ae_iff.mpr (by simpa using hzero H hH)).mono fun ω h _ => h
    · exact Filter.Eventually.of_forall fun _ h => (hH h).elim
  have hns : ∀ᵐ ω ∂P, ∀ x : Vertex, ∀ H : ℕ, 1 ≤ H →
      latticeShift x ω ∉ heavyEventA μ C J t₀ (H : ℝ) 0 := by
    apply ae_all_iff.mpr
    intro x
    have hm : MeasurePreserving (latticeShift x) P P := by
      rw [latticeShift_eq_shift]
      exact hP.ergodic.1.measurePreserving_shift x
    exact hm.quasiMeasurePreserving.ae hn
  have hf : ∀ᵐ ω ∂P, False := by
    filter_upwards [hex, hns, (hF500 P hP hμ hQ hC hJ (t₀ := t₀)).2] with ω hex hn hc
    obtain ⟨x, H, hH, ha⟩ := hex
    exact hn x H hH ((hc H x).1.mp ha)
  simpa using (ae_iff.mp hf)

end AhlbergHoffman.A2.PartF
