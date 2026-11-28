/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Part2.LabelMeasAux

/-!
# Label measurability library, part 2: the label of a ray

The label `labelOf ω g` of a ray as a measurable function of `(ω, g)`, the characterization of
`BusemannLinearTo` by it, and the Borel set of rays with a linear Busemann function.
-/

@[expose] public section

open Filter Set MeasureTheory
open scoped Topology NNReal

namespace AhlbergHoffman.Bigeo.Part2

/-- The functional `x ↦ a x₀ + b x₁` on the plane. -/
noncomputable def fnl (ab : ℝ × ℝ) : Plane →L[ℝ] ℝ :=
  ab.1 • EuclideanSpace.proj (0 : Fin 2) + ab.2 • EuclideanSpace.proj (1 : Fin 2)

theorem continuous_fnl : Continuous fnl := by
  unfold fnl
  exact (continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const)

theorem fnl_toPlane (ab : ℝ × ℝ) (z : ℤ × ℤ) : fnl ab (toPlane z) = ab.1 * z.1 + ab.2 * z.2 := by
  simp [fnl, toPlane]

theorem eq_fnl (ρ : Plane →L[ℝ] ℝ) : ρ = fnl (ρ (toPlane (1, 0)), ρ (toPlane (0, 1))) := by
  ext x
  have hx : x = x 0 • toPlane (1, 0) + x 1 • toPlane (0, 1) := by
    ext i; fin_cases i <;> simp [toPlane]
  conv_lhs => rw [hx]
  simp [fnl, map_add, map_smul]
  ring

/-- The first coordinate of the label: `lim inf_n B(0, (n, 0)) / n`. -/
noncomputable def labelA (ω : Config) (g : ℕ → ℤ × ℤ) : ℝ :=
  Filter.liminf (fun n : ℕ => busLim ω g 0 ((n : ℤ), 0) / n) atTop

/-- The second coordinate of the label: `lim inf_n B(0, (0, n)) / n`. -/
noncomputable def labelB (ω : Config) (g : ℕ → ℤ × ℤ) : ℝ :=
  Filter.liminf (fun n : ℕ => busLim ω g 0 (0, (n : ℤ)) / n) atTop

/-- The label of a ray: the linear functional `ρ` with `ρ(toPlane (1,0)) = lim B(0,(n,0))/n` and
`ρ(toPlane (0,1)) = lim B(0,(0,n))/n` (when these limits exist). -/
noncomputable def labelOf (ω : Config) (g : ℕ → ℤ × ℤ) : Plane →L[ℝ] ℝ :=
  fnl (labelA ω g, labelB ω g)

theorem measurable_labelA : Measurable fun p : Config × (ℕ → ℤ × ℤ) => labelA p.1 p.2 :=
  Measurable.liminf fun n => (measurable_busLim 0 ((n : ℤ), 0)).div_const _

theorem measurable_labelB : Measurable fun p : Config × (ℕ → ℤ × ℤ) => labelB p.1 p.2 :=
  Measurable.liminf fun n => (measurable_busLim 0 (0, (n : ℤ))).div_const _

theorem measurable_labelOf : Measurable fun p : Config × (ℕ → ℤ × ℤ) => labelOf p.1 p.2 :=
  continuous_fnl.measurable.comp (measurable_labelA.prodMk measurable_labelB)

theorem labelOf_toPlane (ω : Config) (g : ℕ → ℤ × ℤ) (z : ℤ × ℤ) :
    labelOf ω g (toPlane z) = labelA ω g * z.1 + labelB ω g * z.2 :=
  fnl_toPlane _ _

theorem tendsto_div_of_blt {B : ℤ × ℤ → ℤ × ℤ → ℝ} {ρ : Plane →L[ℝ] ℝ}
    (hB : Tendsto (fun y : ℤ × ℤ => |B 0 y - ρ (toPlane y)| / ‖toPlane y‖) cofinite (𝓝 0))
    (v : ℕ → ℤ × ℤ) (hv : Function.Injective v) (hnorm : ∀ n : ℕ, ‖toPlane (v n)‖ = n) (r : ℝ)
    (hρ : ∀ n : ℕ, ρ (toPlane (v n)) = n * r) :
    Tendsto (fun n : ℕ => B 0 (v n) / n) atTop (𝓝 r) := by
  have h1 : Tendsto v atTop cofinite := by
    rw [← Nat.cofinite_eq_atTop]; exact hv.tendsto_cofinite
  have h2 := hB.comp h1
  rw [tendsto_iff_dist_tendsto_zero]
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [Function.comp, hρ, hnorm, Real.dist_eq]
  have : B 0 (v n) / n - r = (B 0 (v n) - n * r) / n := by field_simp
  rw [this, abs_div, abs_of_pos hn']

theorem coordTendsto {ω : Config} {g : ℕ → ℤ × ℤ} {ρ : Plane →L[ℝ] ℝ}
    (hg : IsRay ω g) (h : BusemannLinearTo ω g ρ) :
    ρ = labelOf ω g := by
  obtain ⟨B, hBus, hB⟩ := h
  have hBL : B = busLim ω g := R418.isBusemann_unique hBus (isBusemann_busLim hg)
  subst hBL
  have hA : Tendsto (fun n : ℕ => busLim ω g 0 ((n : ℤ), 0) / n) atTop (𝓝 (ρ (toPlane (1, 0)))) := by
    refine tendsto_div_of_blt hB (fun n : ℕ => ((n : ℤ), (0 : ℤ))) ?_ ?_ _ ?_
    · intro a b hab; simpa using hab
    · intro n
      simp [toPlane, EuclideanSpace.norm_eq]
    · intro n
      have : toPlane ((n : ℤ), (0 : ℤ)) = (n : ℝ) • toPlane (1, 0) := by
        ext i; fin_cases i <;> simp [toPlane]
      rw [this, map_smul, smul_eq_mul]
  have hB' : Tendsto (fun n : ℕ => busLim ω g 0 (0, (n : ℤ)) / n) atTop (𝓝 (ρ (toPlane (0, 1)))) := by
    refine tendsto_div_of_blt hB (fun n : ℕ => ((0 : ℤ), (n : ℤ))) ?_ ?_ _ ?_
    · intro a b hab; simpa using hab
    · intro n
      simp [toPlane, EuclideanSpace.norm_eq]
    · intro n
      have : toPlane ((0 : ℤ), (n : ℤ)) = (n : ℝ) • toPlane (0, 1) := by
        ext i; fin_cases i <;> simp [toPlane]
      rw [this, map_smul, smul_eq_mul]
  have e1 : labelA ω g = ρ (toPlane (1, 0)) := hA.liminf_eq
  have e2 : labelB ω g = ρ (toPlane (0, 1)) := hB'.liminf_eq
  rw [labelOf, e1, e2]
  exact eq_fnl ρ

theorem busemannLinearTo_iff_labelOf {ω : Config} {g : ℕ → ℤ × ℤ} (hg : IsRay ω g)
    {ρ : Plane →L[ℝ] ℝ} :
    BusemannLinearTo ω g ρ ↔ ρ = labelOf ω g ∧ BusemannLinearTo ω g (labelOf ω g) := by
  constructor
  · intro h
    have := coordTendsto hg h
    exact ⟨this, this ▸ h⟩
  · rintro ⟨h1, h2⟩
    rwa [h1]

/-! ### The set of rays with a linear Busemann function -/

theorem blt_iff_tendsto {ω : Config} {g : ℕ → ℤ × ℤ} (hg : IsRay ω g) {ρ : Plane →L[ℝ] ℝ} :
    BusemannLinearTo ω g ρ ↔
      Tendsto (fun y : ℤ × ℤ => |busLim ω g 0 y - ρ (toPlane y)| / ‖toPlane y‖) cofinite (𝓝 0) := by
  constructor
  · rintro ⟨B, hB, h⟩
    rwa [R418.isBusemann_unique hB (isBusemann_busLim hg)] at h
  · intro h
    exact ⟨busLim ω g 0 |> fun _ => busLim ω g, isBusemann_busLim hg, h⟩

theorem tendsto_cofinite_zero_iff (f : ℤ × ℤ → ℝ) :
    Tendsto f cofinite (𝓝 0) ↔
      ∀ m : ℕ, ∃ N : ℕ, ∀ y : ℤ × ℤ, N < y.1.natAbs + y.2.natAbs → |f y| < 1 / ((m : ℝ) + 1) := by
  rw [Metric.tendsto_nhds]
  constructor
  · intro h m
    have h1 := h (1 / ((m : ℝ) + 1)) (by positivity)
    rw [Filter.eventually_cofinite] at h1
    obtain ⟨N, hN⟩ := (h1.image fun y : ℤ × ℤ => y.1.natAbs + y.2.natAbs).bddAbove
    refine ⟨N, fun y hy => ?_⟩
    by_contra hc
    have : y.1.natAbs + y.2.natAbs ∈ (fun y : ℤ × ℤ => y.1.natAbs + y.2.natAbs) ''
        {y | ¬ dist (f y) 0 < 1 / ((m : ℝ) + 1)} :=
      ⟨y, by simpa [Real.dist_eq] using hc, rfl⟩
    have := hN this
    omega
  · intro h ε hε
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    obtain ⟨N, hN⟩ := h m
    rw [Filter.eventually_cofinite]
    refine (Set.Finite.prod (Set.finite_Icc (-(N : ℤ)) N) (Set.finite_Icc (-(N : ℤ)) N)).subset ?_
    intro y hy
    have hle : y.1.natAbs + y.2.natAbs ≤ N := by
      by_contra h'
      apply hy
      have := hN y (by omega)
      rw [Real.dist_eq, sub_zero]
      exact this.trans hm
    simp only [Set.mem_prod, Set.mem_Icc]
    omega

theorem measurableSet_rayLinear :
    MeasurableSet {p : Config × (ℕ → ℤ × ℤ) |
      IsRay p.1 p.2 ∧ BusemannLinearTo p.1 p.2 (labelOf p.1 p.2)} := by
  let f : Config × (ℕ → ℤ × ℤ) → ℤ × ℤ → ℝ := fun p y =>
    |busLim p.1 p.2 0 y - (labelA p.1 p.2 * y.1 + labelB p.1 p.2 * y.2)| / ‖toPlane y‖
  have hf : ∀ y, Measurable fun p => f p y := fun y =>
    (continuous_abs.measurable.comp ((measurable_busLim 0 y).sub ((measurable_labelA.mul_const _).add
      (measurable_labelB.mul_const _)))).div_const _
  have : {p : Config × (ℕ → ℤ × ℤ) | IsRay p.1 p.2 ∧ BusemannLinearTo p.1 p.2 (labelOf p.1 p.2)} =
      {p | IsRay p.1 p.2} ∩ ⋂ m : ℕ, ⋃ N : ℕ, ⋂ y : ℤ × ℤ,
        {p | N < y.1.natAbs + y.2.natAbs → |f p y| < 1 / ((m : ℝ) + 1)} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_iUnion]
    refine and_congr_right fun hr => ?_
    rw [blt_iff_tendsto hr, tendsto_cofinite_zero_iff]
    simp only [labelOf_toPlane, f]
  rw [this]
  refine measurableSet_isRay.inter (MeasurableSet.iInter fun m => MeasurableSet.iUnion fun N =>
    MeasurableSet.iInter fun y => ?_)
  by_cases hy : N < y.1.natAbs + y.2.natAbs
  · simp only [hy, true_implies]
    exact measurableSet_lt (continuous_abs.measurable.comp (hf y)) measurable_const
  · simp [hy]

end AhlbergHoffman.Bigeo.Part2
