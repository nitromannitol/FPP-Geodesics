/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Part1.CutUpperAux
public import AhlbergHoffman.R418.Metric.Box
public import AhlbergHoffman.R418.Deductions.Basic
public import AhlbergHoffman.R418.Rayb.Supporting
public import AhlbergHoffman.Statements.AssumptionA1
public import AhlbergHoffman.Statements.IsShapeNorm

/-!
# Upper rays survive the cut

Along a subsequence with the uniform shape bound, an upper ray of `U` is eventually a ray of
`V_{n_k}` with the same Busemann values on a finite set.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology RealInnerProductSpace

namespace AhlbergHoffman.Bigeo.Part1

variable {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)} (J : Chart μ D₀)

/-- Passage times above the cut agree once neither passage nor geodesic touches the row. -/
theorem cutUpper_passageTime_eq (n : ℕ) (U : Config) (Ξ : AuxConfig)
    {B : ℤ × ℤ → ℤ × ℤ → ℝ} (hadd : ∀ a b c, B a c = B a b + B b c)
    (hdom : ∀ a b, B a b ≤ (passageTime U a b : ℝ)) {y b : ℤ × ℤ} (m : ℝ)
    (hyn : -(n : ℤ) < J.x2 y) (hbn : -(n : ℤ) < J.x2 b)
    (hrowV : ∀ z, J.x2 z = -(n : ℤ) → B y z + m ≤ (passageTime (cutV J n U Ξ) y z : ℝ))
    (hrowU : ∀ z, J.x2 z = -(n : ℤ) → B y z + m ≤ (passageTime U y z : ℝ))
    (hdef : (passageTime U y b : ℝ) < B y b + m) :
    passageTime (cutV J n U Ξ) y b = passageTime U y b := by
  have hstep : ∀ u v, grid.Adj u v → (fun z => -J.x2 z) u ≤ (fun z => -J.x2 z) v + 1 :=
    fun u v h => by have := cutLower_height_step J v u h.symm; beta_reduce; omega
  have heq : ∀ u v (h : grid.Adj u v), (fun z => -J.x2 z) v < (n : ℤ) →
      cutV J n U Ξ ⟨s(u, v), h⟩ = U ⟨s(u, v), h⟩ :=
    fun u v h hv => cutUpper_edge_eq J n U Ξ u v h (by beta_reduce at hv; omega)
  have hnoV : ∀ p : grid.Walk y b, (∃ z ∈ p.support, J.x2 z = -(n : ℤ)) →
      B y b + m ≤ (walkCost (cutV J n U Ξ) p : ℝ) := fun p ht =>
    last_cut_touch U (cutV J n U Ξ) (fun z => -J.x2 z) (n : ℤ) hstep heq B hadd hdom m p
      (by omega) (fun z hz => hrowV z (by omega))
      (by omega) (by obtain ⟨z, hz, h⟩ := ht; exact ⟨z, hz, by omega⟩)
  have hnoU : ∀ p : grid.Walk y b, (∃ z ∈ p.support, J.x2 z = -(n : ℤ)) →
      B y b + m ≤ (walkCost U p : ℝ) := fun p ht =>
    last_cut_touch U U (fun z => -J.x2 z) (n : ℤ) hstep (fun _ _ _ _ => rfl) B hadd hdom m p
      (by omega) (fun z hz => hrowU z (by omega))
      (by omega) (by obtain ⟨z, hz, h⟩ := ht; exact ⟨z, hz, by omega⟩)
  have hall : ∀ p : grid.Walk y b, ¬ (∃ z ∈ p.support, J.x2 z = -(n : ℤ)) →
      ∀ z ∈ p.support, -(n : ℤ) ≤ J.x2 z := by
    intro p ht z hz
    by_contra hlt
    exact ht (exists_row_of_walk J n p hyn.le ⟨z, hz, by omega⟩)
  have := R418.Exist.nonempty_walk y b
  apply le_antisymm
  · by_contra hlt
    rw [not_le] at hlt
    have hlt2 : (passageTime U y b : ℝ) < B y b + m := hdef
    have hc : passageTime U y b < min (passageTime (cutV J n U Ξ) y b)
        (Real.toNNReal (B y b + m)) :=
      lt_min hlt (Real.lt_toNNReal_iff_coe_lt.2 hlt2)
    obtain ⟨c, hc1, hc2⟩ := exists_between hc
    obtain ⟨p, hp⟩ := exists_lt_of_ciInf_lt hc1
    have hcV : c < passageTime (cutV J n U Ξ) y b := hc2.trans_le (min_le_left _ _)
    have hcB : (c : ℝ) < B y b + m := by
      have := hc2.trans_le (min_le_right _ _)
      exact Real.lt_toNNReal_iff_coe_lt.1 this
    by_cases ht : ∃ z ∈ p.support, J.x2 z = -(n : ℤ)
    · have := hnoU p ht
      have hp' : (walkCost U p : ℝ) < c := by exact_mod_cast hp
      linarith
    · have := cutV_walkCost_eq J n U Ξ p (hall p ht)
      have h2 := Glue.passageTime_le (cutV J n U Ξ) p
      rw [this] at h2
      exact absurd (lt_of_lt_of_le (hp.trans hcV) h2) (lt_irrefl _)
  · apply le_ciInf
    intro p
    by_cases ht : ∃ z ∈ p.support, J.x2 z = -(n : ℤ)
    · have := hnoV p ht
      apply NNReal.coe_le_coe.mp
      linarith
    · rw [cutV_walkCost_eq J n U Ξ p (hall p ht)]
      exact Glue.passageTime_le U p

/-- A path directed in an upper chart sector eventually lies in a fixed upper cone. -/
theorem cutUpper_eventually_sector {ρ : Plane →L[ℝ] ℝ} (hρ : ρ ∈ J.arc)
    {q : ℕ → ℤ × ℤ} (hq : R418.IsDirectedIn (contactArc μ ρ) q) :
    ∀ᶠ k in atTop, (J.c / 2) * ‖toPlane (q k)‖ ≤ ⟪J.F.e₂, toPlane (q k)⟫ := by
  have hsub : contactArc μ ρ ⊆ {d | (J.c / 2) < ⟪J.F.e₂, d⟫} := by
    intro d hd
    have hh := (J.sector_mem hρ hd).1
    change (J.c / 2) < ⟪J.F.e₂, d⟫
    linarith [J.c_pos]
  have he := hq.2 ((isOpen_lt continuous_const (by fun_prop)).mem_nhdsSet.2 hsub)
  have hn := Shape.tendsto_norm_toPlane_cofinite.comp hq.1
  filter_upwards [he, hn.eventually_gt_atTop 0] with k hk hnorm
  change 0 < ‖toPlane (q k)‖ at hnorm
  change (J.c / 2) < ⟪J.F.e₂, unitDir (q k)⟫ at hk
  have heq : toPlane (q k) = ‖toPlane (q k)‖ • unitDir (q k) := by
    unfold unitDir
    rw [smul_inv_smul₀ hnorm.ne']
  have hi : ⟪J.F.e₂, toPlane (q k)⟫ =
      ‖toPlane (q k)‖ * ⟪J.F.e₂, unitDir (q k)⟫ := by
    rw [← inner_smul_right, ← heq]
  rw [hi]
  have hh := mul_le_mul_of_nonneg_left (le_of_lt hk) hnorm.le
  nlinarith only [hh]

/-- A sequence whose chart height is eventually nonnegative is bounded below. -/
theorem cutUpper_exists_bound {q : ℕ → ℤ × ℤ} (hs : ∀ᶠ k in atTop, 0 ≤ J.x2 (q k)) :
    ∃ M : ℕ, ∀ k, -(M : ℤ) ≤ J.x2 (q k) := by
  obtain ⟨L, hL⟩ := eventually_atTop.1 hs
  refine ⟨∑ i ∈ Finset.range L, (J.x2 (q i)).natAbs, fun k => ?_⟩
  by_cases hk : L ≤ k
  · have := hL k hk
    have : (0 : ℤ) ≤ ((∑ i ∈ Finset.range L, (J.x2 (q i)).natAbs : ℕ) : ℤ) := by positivity
    omega
  · have h1 := Finset.single_le_sum (f := fun i => (J.x2 (q i)).natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (not_le.1 hk))
    omega

/-- Along a subsequence with the uniform shape bound, an upper `U`-ray is eventually a
`V_{n_k}`-ray with the same Busemann values on a finite set. -/
theorem ae_cutV_ray_busemann (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA1 P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) {D₀ : Set (Plane →L[ℝ] ℝ)} (J : Chart μ D₀) (nk : ℕ → ℕ)
    (hnk : StrictMono nk)
    (hshape : ∀ᵐ p ∂(P.prod (auxLaw P)), ∀ ε > 0, ∀ᶠ k in atTop, ∀ x y : ℤ × ℤ,
      |(passageTime (cutV J (nk k) p.1 p.2) x y : ℝ) - μ.1 (toPlane (y - x))| ≤
        ε * (‖toPlane x‖ + ‖toPlane y‖ + nk k)) :
    ∀ᵐ p ∂(P.prod (auxLaw P)), ∀ (x : ℤ × ℤ), ∀ g ∈ rays p.1 x, IsUpperRay J p.1 g →
      ∀ K : Finset (ℤ × ℤ), ∀ᶠ k in atTop, IsRay (cutV J (nk k) p.1 p.2) g ∧
        ∀ B B' : ℤ × ℤ → ℤ × ℤ → ℝ, IsBusemann p.1 g B → IsBusemann (cutV J (nk k) p.1 p.2) g B' →
          ∀ a ∈ K, ∀ b ∈ K, B' a b = B a b := by
  classical
  obtain ⟨F, hF, hiid, -⟩ := hP
  let G : Config → Prop := fun ω => (∀ ε > 0, ∃ K, 0 ≤ K ∧ ∀ a b : ℤ × ℤ,
      |(passageTime ω a b : ℝ) - μ.1 (toPlane b - toPlane a)| ≤
        ε * (‖toPlane a‖ + ‖toPlane b‖) + K) ∧
      Tendsto (fun z : ℤ × ℤ => |(passageTime ω 0 z : ℝ) - μ.1 (toPlane z)| /
        ‖toPlane z‖) cofinite (𝓝 0)
  have hgood : ∀ᵐ ω ∂P, G ω := by
    filter_upwards [R418.ae_abs_passageTime_sub_le hiid hμ, hμ] with ω h1 h2
    exact ⟨h1, h2⟩
  have hU : ∀ᵐ p ∂(P.prod (auxLaw P)), G p.1 := by
    apply ae_of_ae_map (f := Prod.fst) measurable_fst.aemeasurable (p := G)
    simpa only [Measure.map_fst_prod, measure_univ, one_smul] using hgood
  filter_upwards [hU, hshape] with p hu hs
  intro x g hg hup K
  obtain ⟨hsU, hsh⟩ := hu
  obtain ⟨hinj, hray, ρ, hρ, hlin⟩ := hup
  obtain ⟨B0, hB0, hlim⟩ := hlin
  have hx0 : g 0 = x := hg.1
  have hdir : R418.IsDirectedIn (contactArc μ ρ) g := by
    apply R418.Deductions.isDirectedIn_of_dir_subset
    · rw [← Nat.cofinite_eq_atTop]; exact hinj.tendsto_cofinite
    · exact (R418.rayb_supporting_direction p.1 μ hsh hray hinj ⟨B0, hB0, hlim⟩).2
  obtain ⟨γ, hγ, hgap⟩ := cutLower_unit_gap J hρ
  have hε : 0 < γ / 12 := by positivity
  obtain ⟨Ks, hKs, hs'⟩ := hsU (γ / 12) hε
  obtain ⟨Kb, hKb, hb⟩ := R418.exists_bound_of_tendsto hlim hε
  have hx2 : ∀ᶠ k in atTop, 0 ≤ J.x2 (g k) := by
    filter_upwards [cutUpper_eventually_sector J hρ hdir] with k hk
    have he : (J.x2 (g k) : ℝ) = ⟪J.F.e₂, toPlane (g k)⟫ := J.F.snd_eq _
    have h0 : (0 : ℝ) ≤ J.x2 (g k) := by
      rw [he]
      exact le_trans (by have := J.c_pos; positivity) hk
    exact_mod_cast h0
  obtain ⟨M, hM⟩ := cutUpper_exists_bound J hx2
  have hnkr : Tendsto (fun k => (nk k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hnk.tendsto_atTop
  have hK : ∀ y ∈ insert x K, ∀ᶠ k in atTop, ‖toPlane y‖ ≤ (nk k : ℝ) / 4 := by
    intro y _
    filter_upwards [hnkr.eventually_ge_atTop (4 * ‖toPlane y‖)] with k hk
    linarith
  have hKall := (Filter.eventually_all_finset (insert x K)).2 hK
  have hcd : ∀ y, Tendsto (fun j => (passageTime p.1 y (g j) : ℝ) - B0 y (g j)) atTop (𝓝 0) := by
    intro y
    have h2 := (hB0 y (g 0)).sub_const (B0 y (g 0))
    rw [sub_self] at h2
    refine h2.congr fun j => ?_
    have e1 := R418.isBusemann_add hB0 y (g 0) (g j)
    have e2 := R418.isBusemann_calibration hB0 hray (Nat.zero_le j)
    rw [e1, e2]
    ring
  filter_upwards [hs (γ / 12) hε, hnk.tendsto_atTop.eventually_ge_atTop (M + 1), hKall,
    hnkr.eventually_ge_atTop (8 * (Ks + 2 * Kb) / γ)] with k hV hn hy hbig
  have hn8 : 8 * (Ks + 2 * Kb) ≤ γ * (nk k : ℝ) :=
    ((div_le_iff₀ hγ).1 hbig).trans_eq (mul_comm _ _)
  have hnpos : (0 : ℝ) < nk k := by
    have : (1 : ℝ) ≤ nk k := by exact_mod_cast (by omega : 1 ≤ nk k)
    linarith
  have habove : ∀ j, -((nk k : ℕ) : ℤ) < J.x2 (g j) := fun j => by
    have := hM j; omega
  have hadd := R418.isBusemann_add hB0
  have hdom : ∀ a b, B0 a b ≤ (passageTime p.1 a b : ℝ) :=
    fun a b => (le_abs_self _).trans (R418.isBusemann_abs_le hB0 a b)
  have hrowV : ∀ y ∈ insert x K, ∀ z, J.x2 z = -((nk k : ℕ) : ℤ) →
      B0 y z + γ * (nk k : ℝ) / 8 ≤ (passageTime (cutV J (nk k) p.1 p.2) y z : ℝ) := by
    intro y hyK
    refine cutUpper_row_margin J (nk k) hγ hgap hB0 hb (cutV J (nk k) p.1 p.2) (hy y hyK) hn8
      (fun z _ => ?_)
    have := (abs_le.1 (hV y z)).1
    rw [R418.toPlane_sub] at this
    linarith
  have hrowU : ∀ y ∈ insert x K, ∀ z, J.x2 z = -((nk k : ℕ) : ℤ) →
      B0 y z + γ * (nk k : ℝ) / 8 ≤ (passageTime p.1 y z : ℝ) := by
    intro y hyK
    refine cutUpper_row_margin J (nk k) hγ hgap hB0 hb p.1 (hy y hyK) hn8 (fun z _ => ?_)
    have := (abs_le.1 (hs' y z)).1
    have h0 : 0 ≤ γ / 12 * (nk k : ℝ) := by positivity
    linarith
  have hyn : ∀ y ∈ insert x K, -((nk k : ℕ) : ℤ) < J.x2 y := by
    intro y hyK
    have h1 := hy y hyK
    have he : (J.x2 y : ℝ) = ⟪J.F.e₂, toPlane y⟫ := J.F.snd_eq _
    have hi : |⟪J.F.e₂, toPlane y⟫| ≤ ‖toPlane y‖ := by
      simpa [J.F.norm_e₂] using abs_real_inner_le_norm J.F.e₂ (toPlane y)
    have h2 := (abs_le.1 hi).1
    have : (-((nk k : ℕ) : ℝ)) < J.x2 y := by rw [he]; linarith
    exact_mod_cast this
  refine ⟨?_, ?_⟩
  · refine cutUpper_ray_of_row_bound J (nk k) p.1 p.2 hray hB0 habove (fun z hz => ?_)
    have := hrowV (g 0) (by rw [hx0]; exact Finset.mem_insert_self _ _) z hz
    have h0 : 0 ≤ γ * (nk k : ℝ) / 8 := by positivity
    linarith
  · intro B B' hB hB' a ha b hbK
    have hBeq : B = B0 := R418.isBusemann_unique hB hB0
    subst hBeq
    have hev : ∀ y ∈ K, ∀ᶠ j in atTop,
        passageTime (cutV J (nk k) p.1 p.2) y (g j) = passageTime p.1 y (g j) := by
      intro y hyK
      have hyI : y ∈ insert x K := Finset.mem_insert_of_mem hyK
      have hm : (0 : ℝ) < γ * (nk k : ℝ) / 8 := by positivity
      filter_upwards [(hcd y).eventually (gt_mem_nhds hm)] with j hj
      exact cutUpper_passageTime_eq J (nk k) p.1 p.2 hadd hdom (γ * (nk k : ℝ) / 8)
        (hyn y hyI) (habove j) (hrowV y hyI) (hrowU y hyI) (by linarith)
    have hlim' : Tendsto (fun j => (passageTime (cutV J (nk k) p.1 p.2) a (g j) : ℝ) -
        passageTime (cutV J (nk k) p.1 p.2) b (g j)) atTop (𝓝 (B a b)) := by
      refine (hB a b).congr' ?_
      filter_upwards [hev a ha, hev b hbK] with j h1 h2
      rw [h1, h2]
    exact tendsto_nhds_unique (hB' a b) hlim'

end AhlbergHoffman.Bigeo.Part1
