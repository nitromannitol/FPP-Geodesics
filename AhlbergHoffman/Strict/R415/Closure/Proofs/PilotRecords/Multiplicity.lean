/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotRecords.Thin
import Mathlib.Tactic

/-! # Multiplicity of the retained sites from the source h-progress

The multiplicity bound applies the same density argument to `h`. It gives
`h(x_j − x_i) ≥ cK(j − i)` on the relevant intervals, where `c` is independent of the cone
enlargement. Only boundedly many retained centers can therefore lie in any fixed-radius ball.
A good piece has scaled displacement in `Ub`, where `h ≥ ‖·‖/4`, and length at least `K/2`, so it
gains at least `K/8` in `h`; every piece moves by at most `2K`, so it loses at most `2AK` with
`A = |h(e_o)| + |h(e_{o'})|`. Two retained pieces with the same site have `h`-difference at most
`2A`, hence are fewer than `32A/K` apart, and the source clause `4 + 64A(ρs + 1)/K ≤ m₀` bounds the
count. The inverse-width condition is not used.
-/

@[expose] public noncomputable section

open MeasureTheory Set Finset Matrix
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotRecords

open AhlbergHoffman.Strict.R415.Integrator AhlbergHoffman.Strict.R415.Recipes
  AhlbergHoffman.Strict.R415.Recipes.Extraction

/-- **A count bound from the progress of a scalar potential along the retained pieces.** -/
theorem retained_count_le (M : ℕ) (v : ℕ → ℝ) (site : ℕ → Access.Site) (B R : Finset ℕ)
    {κ C θh D : ℝ} (hκ : 0 < κ) (hC : 0 ≤ C) {m : ℕ} (hm : 0 < m)
    (hgood : ∀ k < M, k ∉ B → κ ≤ v (k + 1) - v k)
    (hbad : ∀ k < M, -C ≤ v (k + 1) - v k)
    (hdens : ∀ i ∈ range M \ R, ∀ a b, b ≤ M → a ≤ i → i < b →
      ((Finset.Ico a b ∩ B).card : ℝ) ≤ θh * (Finset.Ico a b).card)
    (hθh : (C + κ) * θh ≤ κ / 2)
    (hsame : ∀ i ∈ range M \ R, ∀ j ∈ range M \ R, site i = site j → v j - v i ≤ D)
    (hDm : 2 * D < κ * m) (z : Access.Site) :
    (((range M \ R).sort (· ≤ ·)).map site).count z ≤ m := by
  refine count_map_sort_le (range M \ R) site z hm ?_
  intro i hi j hj hiz hjz hij
  have hjM : j < M := by
    rw [Finset.mem_sdiff, Finset.mem_range] at hj; exact hj.1
  have h := interval_progress B v hκ.le hC zero_le_one hij.le
    (fun k hk hkB => by
      rw [mul_one]
      exact hgood k (by rw [Finset.mem_Ico] at hk; omega) hkB)
    (fun k hk => by
      rw [mul_one]
      exact hbad k (by rw [Finset.mem_Ico] at hk; omega))
    (hdens i hi i j hjM.le le_rfl hij) hθh
  have hs := hsame i hi j hj (hiz.trans hjz.symm)
  have hji : ((j - i : ℕ) : ℝ) < m := by
    by_contra hc
    push Not at hc
    have := mul_le_mul_of_nonneg_left hc hκ.le
    nlinarith
  have : j - i < m := by exact_mod_cast hji
  omega

/-- **`|h v|` is at most `A` times the frame norm of `v`**, `A = |h(e_o)| + |h(e_{o'})|`. -/
theorem abs_h_le_frame {μ : PlaneNorm} {f : FlatFace μ} (g : RoadGeometry f) (o : Fin 2)
    (h : Plane →L[ℝ] ℝ) (x : Plane) :
    |h x| ≤ (|h (Recipes.Output.outputDirection g o)| +
      |h (Recipes.Output.outputDirection g (Gauges.transverse o))|) * ‖orientedFrame g o x‖ := by
  have hdec : x = (abFrame g x 0) • Roads.directionA g + (abFrame g x 1) • Roads.directionB g := by
    apply (abFrame g).injective
    rw [map_add, map_smul, map_smul, abFrame_directionA, abFrame_directionB]
    funext i
    fin_cases i <;> simp
  have h01 : |abFrame g x 0| ≤ ‖orientedFrame g o x‖ ∧ |abFrame g x 1| ≤ ‖orientedFrame g o x‖ := by
    have n0 := norm_le_pi_norm (orientedFrame g o x) 0
    have n1 := norm_le_pi_norm (orientedFrame g o x) 1
    rw [Real.norm_eq_abs, orientedFrame_zero] at n0
    rw [Real.norm_eq_abs, orientedFrame_one] at n1
    fin_cases o
    · exact ⟨n0, n1⟩
    · exact ⟨n1, n0⟩
  have hA : |h (Recipes.Output.outputDirection g o)| +
      |h (Recipes.Output.outputDirection g (Gauges.transverse o))| =
      |h (Roads.directionA g)| + |h (Roads.directionB g)| := by
    fin_cases o
    · rfl
    · exact add_comm _ _
  rw [hA]
  conv_lhs => rw [hdec]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have e1 := abs_add_le (abFrame g x 0 * h (Roads.directionA g))
    (abFrame g x 1 * h (Roads.directionB g))
  rw [abs_mul, abs_mul] at e1
  have p0 := mul_le_mul_of_nonneg_right h01.1 (abs_nonneg (h (Roads.directionA g)))
  have p1 := mul_le_mul_of_nonneg_right h01.2 (abs_nonneg (h (Roads.directionB g)))
  nlinarith

section Cuts

variable {φ : Plane ≃L[ℝ] (Fin 2 → ℝ)} {n : ℝ} {z : ℤ × ℤ} {γ : grid.Walk 0 z} {K H : ℝ}
  {N : ℕ}

/-- **The multiplicity bound for the retained sites of a cut chain**, from the h-progress. -/
theorem cuts_count
    (p : Geometry.OccurrenceCuts (Geometry.walkCoordinates φ n γ) K H 0 γ.length N)
    (hH10 : H < K / 10) (hN : 0 < N) (Ub : Set Plane) (h : Plane →L[ℝ] ℝ) {A θh : ℝ}
    (hA : 0 ≤ A) (hθh0 : 0 ≤ θh)
    (hgoodh : ∀ x ∈ Ub, ‖φ x‖ / 4 ≤ h x) (hbound : ∀ x, |h x| ≤ A * ‖φ x‖)
    (hθh : (8 * A + 1) * θh ≤ 1 / 8) {m : ℕ} (hm : 32 * A / K < m) (hm0 : 0 < m)
    (R : Finset ℕ)
    (hdens : ∀ i ∈ range (N - 1) \ R, ∀ a b, b ≤ N - 1 → a ≤ i → i < b →
      ((Finset.Ico a b ∩ (range (N - 1)).filter fun i =>
        IsBadPiece Ub h n γ (cutVisit p i) (cutVisit p (i + 1))).card : ℝ) ≤
        θh * (Finset.Ico a b).card) (w : Access.Site) :
    (((range (N - 1) \ R).sort (· ≤ ·)).map
      (fun i => siteOf (φ ((1 / n) • toPlane (γ.getVert (cutVisit p i)))))).count w ≤ m := by
  have hH0 : 0 ≤ H := le_trans dist_nonneg (p.near_mark ⟨0, hN⟩)
  have hK : 0 < K := by linarith
  have hHK : H ≤ K := by linarith
  set v : ℕ → ℝ := fun k => h ((1 / n) • toPlane (γ.getVert (cutVisit p k))) with hv
  have hdv : ∀ k, v (k + 1) - v k =
      h ((1 / n) • (toPlane (γ.getVert (cutVisit p (k + 1))) -
        toPlane (γ.getVert (cutVisit p k)))) := by
    intro k
    simp only [hv, smul_sub, map_sub]
  have hwc : ∀ k, Geometry.walkCoordinates φ n γ (cutVisit p (k + 1)) -
      Geometry.walkCoordinates φ n γ (cutVisit p k) =
      φ ((1 / n) • (toPlane (γ.getVert (cutVisit p (k + 1))) -
        toPlane (γ.getVert (cutVisit p k)))) := by
    intro k
    rw [Geometry.walkCoordinates_natCast, Geometry.walkCoordinates_natCast, ← map_sub,
      ← smul_sub]
  have hstep : ∀ k < N - 1, ‖φ ((1 / n) • (toPlane (γ.getVert (cutVisit p (k + 1))) -
      toPlane (γ.getVert (cutVisit p k))))‖ ≤ 2 * K := by
    intro k hk
    rw [← hwc, ← dist_eq_norm]
    exact dist_cutVisit_succ_le p hHK (h := k) (by omega)
  refine retained_count_le (N - 1) v _ _ R (κ := K / 8) (C := 2 * A * K) (D := 2 * A)
    (by positivity) (by positivity) hm0 ?_ ?_ hdens ?_ ?_ ?_ w
  · intro k hk hkB
    have hnb : ¬ IsBadPiece Ub h n γ (cutVisit p k) (cutVisit p (k + 1)) := fun hb =>
      hkB (mem_filter.2 ⟨mem_range.2 hk, hb⟩)
    have hx : (1 / n) • (toPlane (γ.getVert (cutVisit p (k + 1))) -
        toPlane (γ.getVert (cutVisit p k))) ∈ Ub := by
      by_contra hx
      exact hnb (Or.inl hx)
    have hdisp := (p.displacement hH10 ⟨k, by omega⟩ ⟨k + 1, by omega⟩ rfl).1
    rw [← cutVisit_cast p (show k < N by omega), ← cutVisit_cast p (show k + 1 < N by omega),
      dist_comm, dist_eq_norm, hwc] at hdisp
    rw [hdv]
    have := hgoodh _ hx
    linarith
  · intro k hk
    rw [hdv]
    have h1 := (abs_le.1 (hbound ((1 / n) • (toPlane (γ.getVert (cutVisit p (k + 1))) -
      toPlane (γ.getVert (cutVisit p k)))))).1
    have h2 := mul_le_mul_of_nonneg_left (hstep k hk) hA
    linarith
  · have e : (2 * A * K + K / 8) * θh = K / 16 * ((32 * A + 2) * θh) := by ring
    rw [e]
    have : (32 * A + 2) * θh ≤ 1 := by nlinarith
    have hK16 : 0 ≤ K / 16 := by positivity
    calc K / 16 * ((32 * A + 2) * θh) ≤ K / 16 * 1 := mul_le_mul_of_nonneg_left this hK16
      _ = K / 8 / 2 := by ring
  · intro i _ j _ hij
    have hpos : ∀ k, ‖((siteOf (φ ((1 / n) • toPlane (γ.getVert (cutVisit p k)))) : Access.Site) :
        Fin 2 → ℝ) - φ ((1 / n) • toPlane (γ.getVert (cutVisit p k)))‖ ≤ 1 :=
      fun k => norm_siteOf_sub_le _
    have hdiff : ‖φ ((1 / n) • toPlane (γ.getVert (cutVisit p j))) -
        φ ((1 / n) • toPlane (γ.getVert (cutVisit p i)))‖ ≤ 2 := by
      have e : φ ((1 / n) • toPlane (γ.getVert (cutVisit p j))) -
          φ ((1 / n) • toPlane (γ.getVert (cutVisit p i))) =
          (φ ((1 / n) • toPlane (γ.getVert (cutVisit p j))) -
            ((siteOf (φ ((1 / n) • toPlane (γ.getVert (cutVisit p j)))) : Access.Site) :
              Fin 2 → ℝ)) +
          (((siteOf (φ ((1 / n) • toPlane (γ.getVert (cutVisit p i)))) : Access.Site) :
              Fin 2 → ℝ) - φ ((1 / n) • toPlane (γ.getVert (cutVisit p i)))) := by
        have hij' : siteOf (φ ((1 / n) • toPlane (γ.getVert (cutVisit p i)))) =
            siteOf (φ ((1 / n) • toPlane (γ.getVert (cutVisit p j)))) := hij
        rw [hij']
        abel
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_sub_rev]
      linarith [hpos i, hpos j]
    have hvji : v j - v i = h ((1 / n) • toPlane (γ.getVert (cutVisit p j)) -
        (1 / n) • toPlane (γ.getVert (cutVisit p i))) := by
      simp only [hv, map_sub]
    rw [hvji]
    have hb := (abs_le.1 (hbound ((1 / n) • toPlane (γ.getVert (cutVisit p j)) -
      (1 / n) • toPlane (γ.getVert (cutVisit p i))))).2
    rw [map_sub φ] at hb
    have := mul_le_mul_of_nonneg_left hdiff hA
    linarith
  · rw [div_lt_iff₀ hK] at hm
    linarith

end Cuts

section Source

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞)
  (hAtom : F {weightEssInf F} < (1/2 : ℝ≥0∞)) (hμ : IsShapeNorm P μ)
  {t : ThresholdFamily (orderedData hPF hp hMoment hμ).schedule.constants}

/-- **Every site occurs at most `m₀` times among the retained sites of the source record.** -/
theorem retainedSites_count
    (hnum : OrderedNumeric hPF hp hMoment hμ (orderedData hPF hp hMoment hμ))
    (I : Run P p (sourceSchedule hPF hp hMoment hμ t))
    (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ))
    (hfine : 100*(1+‖(I.plan.g.frame : Plane →L[ℝ] (Fin 2 → ℝ))‖) ≤ (I.n : ℝ))
    (o : Fin 2) {z : ℤ × ℤ} (γ : grid.Walk 0 z) {Mf N : ℕ} (hN : 0 < N)
    (fp : Geometry.FinePartition (Geometry.walkCoordinates (sourceFrame I o) I.n γ)
      (fineAt hPF hp hMoment hμ I o).ϱ 0 γ.length Mf)
    (marks : Geometry.ExitChain (Geometry.walkCoordinates (sourceFrame I o) I.n γ)
      (fineAt hPF hp hMoment hμ I o).K 0 γ.length N)
    (ω : I.Ω) (hω : ω ∈ regular hPF hp hMoment hμ I) (w : Access.Site) :
    (retainedSitesAt hPF hp hMoment hμ I o γ
        (cutsAt hPF hp hMoment hAtom hμ I hdiv hfine o γ fp marks ω hω) ω).count w ≤
      (shapeAt hPF hp hMoment hμ I o).m₀ := by
  have hg := sourceGeometry_run hPF hp hMoment hμ hnum I o
  obtain ⟨-, -, hH10, -, -, -, -, -, hgoodh, hρs, hθh, hm₀⟩ := sourceGeometry_facts hg
  obtain ⟨-, -, -, -, -, c6, -, c8, -⟩ := hg
  set A := |I.f.h (Recipes.Output.outputDirection I.plan.g o)| +
    |I.f.h (Recipes.Output.outputDirection I.plan.g (Gauges.transverse o))| with hAdef
  have hA : 0 ≤ A := by positivity
  have hK : 0 < (fineAt hPF hp hMoment hμ I o).K := c6
  have hgoodh' : ∀ x ∈ (fineAt hPF hp hMoment hμ I o).Ub, ‖sourceFrame I o x‖ / 4 ≤ I.f.h x := by
    intro x hx
    rw [sourceFrame_apply]
    exact hgoodh x hx
  have hbound : ∀ x, |I.f.h x| ≤ A * ‖sourceFrame I o x‖ := by
    intro x
    rw [sourceFrame_apply]
    exact abs_h_le_frame I.plan.g o I.f.h x
  have hm : 32 * A / (fineAt hPF hp hMoment hμ I o).K < (shapeAt hPF hp hMoment hμ I o).m₀ := by
    have h1 : 32 * A / (fineAt hPF hp hMoment hμ I o).K ≤
        64 * A * ((fineAt hPF hp hMoment hμ I o).ρs + 1) / (fineAt hPF hp hMoment hμ I o).K := by
      apply div_le_div_of_nonneg_right _ hK.le
      nlinarith
    linarith
  have hm0 : 0 < (shapeAt hPF hp hMoment hμ I o).m₀ := by
    have h1 : 0 ≤ 64 * A * ((fineAt hPF hp hMoment hμ I o).ρs + 1) /
        (fineAt hPF hp hMoment hμ I o).K := by positivity
    have : (0 : ℝ) < (shapeAt hPF hp hMoment hμ I o).m₀ := by linarith
    exact_mod_cast this
  generalize cutsAt hPF hp hMoment hAtom hμ I hdiv hfine o γ fp marks ω hω = cuts
  have hcount := cuts_count cuts hH10 hN (fineAt hPF hp hMoment hμ I o).Ub I.f.h hA c8.le
    hgoodh' hbound hθh hm hm0
    (Geometry.densityHalo (N - 1) ((range (N - 1)).filter fun i =>
      IsBadPiece (fineAt hPF hp hMoment hμ I o).Ub I.f.h I.n γ
        (cutVisit cuts i) (cutVisit cuts (i + 1))) (fineAt hPF hp hMoment hμ I o).θh)
    (fun i hi a b hb hai hib => Geometry.retained_interval_density _ _ _
      (mem_sdiff.1 hi).2 hb hai hib) w
  unfold retainedSitesAt
  exact hcount

end Source

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotRecords
