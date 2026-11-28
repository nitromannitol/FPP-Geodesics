/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.References.BasicAux
public import AhlbergHoffman.A2.PartA.References.BarrierAuxAssemble

/-! # Endpoint slopes: a measurable positive event carrying a finite polygon barrier -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.A2.PartA

local notation "Z2" => (ℤ × ℤ)

/-- The finite barrier event. The construction works with axial and staircase cuts and
with every compatible output field satisfying the displayed preservation hypotheses. -/
theorem exists_finite_barrier_event
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Config} [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    {Q : Measure Ω} {τ : Z2 → Ω → Ω} {π : Ω → Config}
    (hE : R418.IsStationaryExtension P Q τ π)
    {d : Ω → Z2 → Z2} (hd : ∀ x, Measurable fun w => d w x)
    (hcov : ∀ᵐ w ∂Q, ∀ z x, d (τ z w) x = d w (x + z))
    (hgeo : ∀ᵐ w ∂Q, ∀ x, arrowPath (d w) x ∈ rays (π w) x)
    (r : Plane →L[ℝ] ℝ) (hr : IsSupporting μ r)
    (hdir : ∀ᵐ w ∂Q, ∀ x, dir (arrowPath (d w) x) ⊆ contactArc μ r)
    (n : Z2) (hn : n ∈ eightNormals)
    (hcone : ∀ u ∈ contactArc μ r, 0 < (n.1 : ℝ) * u 0 + (n.2 : ℝ) * u 1)
    (hnc : ¬ (∀ᵐ w ∂Q, ∀ x y, Coalesce (arrowPath (d w) x) (arrowPath (d w) y))) :
    ∃ (N : ℤ) (K : Finset Z2) (o v x : Z2) (F : Finset Edge) (lam : ℝ) (E : Set Ω),
      MeasurableSet E ∧ 0 < Q E ∧ 0 < lam ∧
      (∀ e ∈ F, 0 < P {ω | lam < (ω e : ℝ)}) ∧ normalCoord n x ≤ N ∧
      ∀ w ∈ E,
        (∀ a ∈ ({o, v, x} : Set Z2), avoidsEdges (arrowPath (d w)) F a) ∧
        ∀ (ω' : Config) (d' : Z2 → Z2), IsMetricConfig ω' →
          (∀ a, arrowPath d' a ∈ rays ω' a) →
          (∀ e, π w e ≤ ω' e) → (∀ e, e ∉ F → ω' e = π w e) →
          (∀ e ∈ F, lam ≤ (ω' e : ℝ)) →
          (∀ a ∈ ({o, v, x} : Set Z2), arrowPath d' a = arrowPath (d w) a) →
          ∀ k : ℕ, ∀ z ∈ ancestors (arrowPath d') (arrowPath d' x k),
            normalCoord n z ≤ N → z ∈ K := by
  classical
  have : IsProbabilityMeasure Q := hE.isProbabilityMeasure
  obtain ⟨o, u, v, hroots, hou, huv, hpos⟩ := exists_three_disjoint_forward_roots
    hP μ hE hd hcov hgeo r hr hdir n hn hcone hnc
  obtain ⟨c, ell, hell0, hell1, hc0, hline, hrange, hperiod, hdist⟩ :=
    exists_periodic_minimal_cut n hn
  have hstep := barrier_cut_transverse_step n hn c ell ⟨hell0, hell1⟩ hperiod hdist hline
  have hcoord := barrier_cut_transverse_coord n c hstep
  have hoBand : o ∈ range (c 0) := by
    rw [hrange]
    simpa only [zero_add, mem_ofPred_eq] using hroots o (by simp)
  have hvBand : v ∈ range (c 0) := by
    rw [hrange]
    simpa only [zero_add, mem_ofPred_eq] using hroots v (by simp)
  obtain ⟨a, rfl⟩ := hoBand
  obtain ⟨b, rfl⟩ := hvBand
  change 0 < Q (barrierTripleEvent d n (c 0 a) u (c 0 b)) at hpos
  have hposGeo : 0 < Q ({w | ∀ z, arrowPath (d w) z ∈ rays (π w) z} ∩
      barrierTripleEvent d n (c 0 a) u (c 0 b)) := by
    have hgeoSet : ∀ᵐ w ∂Q, w ∈ ({w | ∀ z, arrowPath (d w) z ∈ rays (π w) z} : Set Ω) := hgeo
    rw [Measure.measure_inter_eq_of_ae hgeoSet]
    exact hpos
  obtain ⟨w₀, hgeo₀, htrip₀⟩ := nonempty_of_measure_ne_zero hposGeo.ne'
  have hrootEq (z : Z2) (hz : z ∈ ({c 0 a, u, c 0 b} : Set Z2)) :
      normalCoord n z = cutThickness n := by
    have hadj : Planar.squareLattice.Adj (arrowPath (d w₀) z 0) (arrowPath (d w₀) z 1) :=
      Glue.grid_eq_squareLattice ▸ (hgeo₀ z).2.1 0
    have he := barrier_root_normal_eq hn hadj (hroots z hz).2
      (htrip₀.2.2.2 z hz 1 (by omega))
    simpa only [arrowPath_zero] using he
  have hrootA := hrootEq (c 0 a) (by simp)
  have hrootB := hrootEq u (by simp)
  have hrootC := hrootEq (c 0 b) (by simp)
  have hstay (w : Ω) (hw : w ∈ barrierTripleEvent d n (c 0 a) u (c 0 b))
      (z : Z2) (hz : z ∈ ({c 0 a, u, c 0 b} : Set Z2)) (l : ℕ) :
      cutThickness n ≤ normalCoord n (arrowPath (d w) z l) := by
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · exact (hrootEq z hz).ge
    · exact (hw.2.2.2 z hz l hl).le
  have hACdisj (w : Ω) (hw : w ∈ barrierTripleEvent d n (c 0 a) u (c 0 b)) :
      ∀ i j, arrowPath (d w) (c 0 a) i ≠ arrowPath (d w) (c 0 b) j := by
    intro i j hij
    exact (Set.disjoint_left.1 hw.2.2.1) ⟨i, rfl⟩ ⟨j, hij.symm⟩
  have hab : a < b := by
    have horder := hou.trans huv
    have ha := hcoord 0 a
    have hb := hcoord 0 b
    omega
  have ht : ∀ᵐ w ∂Q, ∀ z, Tendsto (fun l => normalCoord n (arrowPath (d w) z l)) atTop atTop := by
    filter_upwards [hE.ae_factor (AhlbergHoffman.A2.ae_isMetricConfig P hP), hgeo, hdir]
      with w hw hg hwd z
    exact barrier_normal_tendsto μ r hr n w z hw (hg z) (hwd z) hcone
  have hrootTwo : ∀ z ∈ ({c 0 a, c 0 b} : Set Z2),
      0 ≤ normalCoord n z ∧ normalCoord n z ≤ cutThickness n := by
    intro z hz
    simp only [mem_insert_iff, mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact hroots _ (by simp)
    · exact hroots _ (by simp)
  rcases barrier_weight_alternatives hP with hunbounded | ⟨M, c₀, lam, hc₀, hcl, hlM, hmc, htail, hM⟩
  · let lam : ℕ → ℝ := fun t => ((t + 1 : ℕ) : ℝ)
    have hlam (t : ℕ) : 0 < lam t := by dsimp only [lam]; positivity
    apply barrier_exists_finite_event_of_ae_levels P Q hd hE.measurable_factor n hn c hline hrange hcoord
      a b u hrootA hrootB hrootC hou huv hgeo ht hpos lam hlam
      (fun t e => hunbounded (lam t) (hlam t) e)
    filter_upwards [hgeo, ht] with w hg htw hw
    have hadj (z : Z2) (l : ℕ) :
        Planar.squareLattice.Adj (arrowPath (d w) z l) (arrowPath (d w) z (l + 1)) :=
      Glue.grid_eq_squareLattice ▸ (hg z).2.1 l
    let m : ℕ := (cutThickness n + 1).toNat
    have hm : cutThickness n < (m : ℤ) := by
      have hb := (barrier_thickness_bounds n).1
      have hmcast : (m : ℤ) = cutThickness n + 1 := Int.toNat_of_nonneg (by omega)
      omega
    obtain ⟨j, k, hjk, hj, hk⟩ := barrier_first_hit_indices hn c hrange hcoord
      (hadj (c 0 a)) (hadj (c 0 b)) hrootA hrootC
      (hstay w hw _ (by simp)) (hstay w hw _ (by simp)) (htw _) (htw _)
      (hou.trans huv) (hACdisj w hw) hm
    obtain ⟨K, hK, hcheap⟩ := barrierCheap_exists_large_threshold hn c (π w) hrange m a b j k hm
    refine ⟨K - 1, m, j, k, hm, hj, hk, ?_⟩
    have hK' : K - 1 + 1 = K := by omega
    simpa only [lam, hK'] using hcheap
  · have hNarrow := ae_narrow_first_hits hP μ hE hd hcov hgeo r hr hdir n hn hcone
      (c 0 a) (c 0 b) hrootTwo (hou.trans huv)
    have hfast := hE.ae_factor (barrier_ae_fast hP hμ)
    have hbound := hE.ae_factor hM
    have hlam : 0 < lam := hc₀.trans hcl
    apply barrier_exists_finite_event_of_ae_levels P Q hd hE.measurable_factor n hn c hline hrange hcoord
      a b u hrootA hrootB hrootC hou huv hgeo ht hpos (fun _ => lam) (fun _ => hlam)
      (fun _ e => htail e)
    filter_upwards [hgeo, ht, hNarrow, hfast, hbound] with w hg htw hnarw hfastw hMw hw
    have hadj (z : Z2) (l : ℕ) :
        Planar.squareLattice.Adj (arrowPath (d w) z l) (arrowPath (d w) z (l + 1)) :=
      Glue.grid_eq_squareLattice ▸ (hg z).2.1 l
    have htwo : Disjoint (range (arrowPath (d w) (c 0 a))) (range (arrowPath (d w) (c 0 b))) ∧
        ∀ z ∈ ({c 0 a, c 0 b} : Set Z2), ∀ l : ℕ, 0 < l →
          cutThickness n < normalCoord n (arrowPath (d w) z l) := by
      refine ⟨hw.2.2.1, ?_⟩
      intro z hz l hl
      apply hw.2.2.2 z ?_ l hl
      simp only [mem_insert_iff, mem_singleton_iff] at hz ⊢
      rcases hz with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inr rfl)
    have hnarrow : ∀ ε : ℝ, 0 < ε → ∃ᶠ m : ℕ in atTop,
        (barrierL1 (barrierHit n (arrowPath (d w) (c 0 a)) m)
          (barrierHit n (arrowPath (d w) (c 0 b)) m) : ℝ) ≤ ε * m := by
      intro ε hε
      simpa only [barrierHit, barrierL1] using hnarw htwo ε hε
    obtain ⟨m, j, k, hm, hjk, hj, hk, hcheap⟩ := barrier_exists_bounded_cheap_level hn c (π w)
      hline hrange hdist hcoord (hadj (c 0 a)) (hadj (c 0 b)) hrootA hrootC
      (hstay w hw _ (by simp)) (hstay w hw _ (by simp)) (htw _) (htw _) (hACdisj w hw)
      hab rfl rfl hc₀ hcl hlM hMw (hfastw (c 0 a) c₀ hmc) hnarrow
    exact ⟨0, m, j, k, hm, hj, hk, hcheap⟩

end AhlbergHoffman.A2.PartA
