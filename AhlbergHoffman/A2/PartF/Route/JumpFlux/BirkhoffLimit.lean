/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.JumpFlux
public import AhlbergHoffman.A2.PartF.Stmt.ConeConfinement
public import AhlbergHoffman.A2.PartF.Route.JumpFlux.BirkhoffLimitAverages

/-!
# Conditional expectation comparison for the jump flux

Compare the Birkhoff limits along recurrent height
sublevels, deleting fixed numbers of terms from the truncated observable.
Finiteness of the height at the origin comes from the finiteness of the cone height.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
open TelescopingAux JumpFluxAux

theorem Route.F541 (hF535 : Stmt.F535) (hF536 : Stmt.F536) (hF537 : Stmt.F537)
    (hF539 : Stmt.F539) (hF540 : Stmt.F540) (hF232 : Stmt.F232) : Stmt.F541 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc H₀ hH₀ hA X hX R hR Q₀ hQ₀
    J' hJ' ξ hξ gK hgK K hK
  have hξi : Integrable ξ P := by
    simpa only [funext hξ] using (hF535 P hP hμ hQ hC hJ hO hJ').2.2
  have hg := hF536 P hP hμ hQ hC hJ hO hc H₀ hH₀ hA hX hR hQ₀ hJ' gK hgK K hK
  have hxlim := ae_tendsto_birkhoffAverage_condExp
    (hP.ergodic.1 (((1 : ℤ), (0 : ℤ)) : Vertex)) hξi
  have hglim := ae_tendsto_birkhoffAverage_condExp
    (hP.ergodic.1 (((ell (H₀ : ℝ) : ℤ), (0 : ℤ)) : Vertex)) hg.2.1
  have hgn : ∀ᵐ ω ∂P, ∀ m : ℕ,
      0 ≤ gK K (latticeShift (((ell (H₀ : ℝ) : ℤ) * m, 0) : Vertex) ω) :=
    ae_all_iff.mpr fun m => (hP.ergodic.1
      (((ell (H₀ : ℝ) : ℤ) * m, 0) : Vertex)).quasiMeasurePreserving.ae (hg.1.mono fun _ h => h.1)
  filter_upwards [hxlim, hglim, hgn, hF537 P hP hμ hQ hC hJ H₀,
    hF539 P hP hμ hQ hC hJ hO hJ' ξ hξ,
    hF540 P hP hμ hQ hC hJ hO hc H₀ hH₀ hX hJ' gK hgK,
    hF232 P hP hμ hQ hC hJ] with ω hxlim hglim hgn hrec hsum hbound hheight
  have hepos : 0 < ell (H₀ : ℝ) := lt_of_lt_of_le (by omega) (two_le_ell _)
  have herpos : (0 : ℝ) < ell (H₀ : ℝ) := by exact_mod_cast hepos
  have hh := hheight 0
  have hbot : coneHeight C J ω 0 ≠ ⊥ := by
    intro he
    rw [he] at hh
    exact (not_le_of_gt EReal.bot_lt_zero) hh.1
  let H₁ := max H₀ ⌈(coneHeight C J ω 0).toReal⌉₊
  have hH₁ : H₀ ≤ H₁ := le_max_left ..
  have hheight₁ : coneHeight C J ω 0 ≤ ((H₁ : ℝ) : EReal) := by
    rw [← EReal.coe_toReal hh.2.ne hbot]
    exact EReal.coe_le_coe_iff.mpr ((Nat.le_ceil _).trans (by exact_mod_cast (le_max_right H₀ _)))
  let a := ⌈(ell (H₁ : ℝ) : ℝ) / (ell (H₀ : ℝ) : ℝ)⌉₊
  let b := ⌈((ell (H₁ : ℝ) : ℝ) + K) / (ell (H₀ : ℝ) : ℝ)⌉₊
  have hglim' : Tendsto (fun n : ℕ =>
      (∑ m ∈ Finset.range n, gK K (latticeShift
        (((ell (H₀ : ℝ) : ℤ) * m, 0) : Vertex) ω)) / (n : ℝ)) atTop
      (𝓝 (P[gK K | MeasurableSpace.invariants
        (latticeShift (((ell (H₀ : ℝ) : ℤ), 0) : Vertex))] ω)) := by
    simpa only [birkhoffAverage, birkhoffSum, smul_eq_mul,
      iterate_ell_latticeShift_apply, div_eq_inv_mul] using hglim
  have htrim := (tendsto_trimmed_average hglim' a b).const_mul (ell (H₀ : ℝ) : ℝ)⁻¹
  have hnatlim : Tendsto (fun n : ℕ => ell (H₀ : ℝ) * n) atTop atTop :=
    tendsto_atTop.mpr fun n => (eventually_ge_atTop n).mono fun m hm => hm.trans (Nat.le_mul_of_pos_left m hepos)
  have hxlim' := hxlim.comp hnatlim
  apply le_of_frequently_le_of_tendsto htrim hxlim'
  have hf := (hrec H₁ hheight₁).and_eventually
    (eventually_gt_atTop (2 * ell (H₁ : ℝ) + K + 1))
  apply hf.mono
  intro M hM
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hlarge : 2 * ell (H₁ : ℝ) + K < ell (H₀ : ℝ) * M := by
    have : M ≤ ell (H₀ : ℝ) * M := Nat.le_mul_of_pos_left M hepos
    omega
  have hb := hbound K hK H₁ hH₁ hheight₁ M hlarge hM.1
  have hsub : (∑ m ∈ Finset.Ico a (M - b), gK K (latticeShift
      (((ell (H₀ : ℝ) : ℤ) * m, 0) : Vertex) ω)) ≤
      ∑ m ∈ Finset.Icc a (M - b), gK K (latticeShift
        (((ell (H₀ : ℝ) : ℤ) * m, 0) : Vertex) ω) :=
    Finset.sum_le_sum_of_subset_of_nonneg (by
      intro m hm
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hm).1, (Finset.mem_Ico.mp hm).2.le⟩)
      (fun m _ _ => hgn m)
  have hsum' := hsum (ell (H₀ : ℝ) * M)
  have hvertex : ((((ell (H₀ : ℝ) * M : ℕ) : ℤ), 0) : Vertex) =
      (((ell (H₀ : ℝ) : ℤ) * M, 0) : Vertex) := by simp only [Nat.cast_mul]
  rw [hvertex] at hsum'
  have htotal := hsub.trans (hb.trans_eq hsum'.symm)
  dsimp only [Function.comp_apply]
  simp only [birkhoffAverage, birkhoffSum, smul_eq_mul]
  have hiter (j : ℕ) : (latticeShift (((1 : ℤ), 0) : Vertex))^[j] ω =
      latticeShift (((j : ℤ), 0) : Vertex) ω := by
    rw [iterate_latticeShift]
    congr 1
    ext <;> simp
  simp only [hiter, Nat.cast_mul]
  convert mul_le_mul_of_nonneg_left htotal (inv_nonneg.mpr (mul_nonneg herpos.le hMpos.le)) using 1
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

end AhlbergHoffman.A2.PartF
