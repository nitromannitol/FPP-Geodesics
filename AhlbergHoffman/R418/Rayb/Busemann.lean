/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Statements.IsRay
public import AhlbergHoffman.Infra.Shape.Radial
public import AhlbergHoffman.Infra.RayGlue

/-!
# Busemann functions of geodesic rays (deterministic part)

First part of the `rayb` lemma. For every configuration `ω` and every
ray `g` of `ω`, the limits `B x y = lim_n [T(x, g n) - T(y, g n)]` exist, and `B` is additive,
dominated by `T`, and calibrated along the ray. Everything is pathwise, so it applies to all
rays at once.
-/

@[expose] public section

open Filter Topology
open scoped NNReal

namespace AhlbergHoffman.R418

/-- Real-valued passage time. -/
private noncomputable abbrev T (ω : Config) (x y : ℤ × ℤ) : ℝ := (passageTime ω x y : ℝ)

private lemma T_tri (ω : Config) (x y z : ℤ × ℤ) : T ω x z ≤ T ω x y + T ω y z := by
  exact_mod_cast Shape.passageTime_triangle ω x y z

private lemma T_symm (ω : Config) (x y : ℤ × ℤ) : T ω x y = T ω y x := by
  simp [T, Shape.passageTime_symm ω x y]

private lemma abs_T_sub_le (ω : Config) (x y z : ℤ × ℤ) : |T ω x z - T ω y z| ≤ T ω x y := by
  rw [abs_le]
  have h1 := T_tri ω x y z
  have h2 := T_tri ω y x z
  rw [T_symm ω y x] at h2
  constructor <;> linarith

/-- Edge weight along a ray. -/
private noncomputable def stepW (ω : Config) (g : ℕ → ℤ × ℤ)
    (hg : ∀ k, grid.Adj (g k) (g (k + 1))) (k : ℕ) : ℝ≥0 :=
  ω ⟨s(g k, g (k + 1)), hg k⟩

private lemma cost_raySegment (ω : Config) (g : ℕ → ℤ × ℤ)
    (hg : ∀ k, grid.Adj (g k) (g (k + 1))) (i n : ℕ) :
    walkCost ω (raySegment g hg i n) = ∑ k ∈ Finset.range n, stepW ω g hg (i + k) := by
  induction n with
  | zero => simp [raySegment, walkCost]
  | succ n ih =>
    rw [raySegment, SimpleGraph.Walk.concat_eq_append, Glue.walkCost_append, ih,
      Finset.sum_range_succ]
    simp [walkCost, stepW]
    rfl

/-- Along a ray, `T(g i, g (i + n))` is the sum of the `n` edge weights from `i`. -/
private lemma T_ray (ω : Config) {g : ℕ → ℤ × ℤ} (hr : IsRay ω g) :
    ∃ w : ℕ → ℝ, ∀ i n, T ω (g i) (g (i + n)) = ∑ k ∈ Finset.range n, w (i + k) := by
  obtain ⟨hg, h⟩ := hr
  refine ⟨fun k => (stepW ω g hg k : ℝ), fun i n => ?_⟩
  have := h i n
  unfold IsGeodesic at this
  rw [cost_raySegment] at this
  simp only [T, ← this]
  push_cast
  rfl

/-- Calibration: for `i ≤ j ≤ n`, `T(g i, g n) = T(g i, g j) + T(g j, g n)`. -/
private lemma T_ray_add (ω : Config) {g : ℕ → ℤ × ℤ} (hr : IsRay ω g) {i j n : ℕ}
    (hij : i ≤ j) (hjn : j ≤ n) : T ω (g i) (g n) = T ω (g i) (g j) + T ω (g j) (g n) := by
  obtain ⟨w, hw⟩ := T_ray ω hr
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hij
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hjn
  have e : i + a + b = i + (a + b) := by omega
  have h3 := hw (i + a) b
  rw [e] at h3 ⊢
  rw [hw i (a + b), hw i a, h3, Finset.sum_range_add]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [add_assoc]

/-- The renormalised distances `T(x, g n) - T(g 0, g n)` are antitone in `n`. -/
private lemma antitone_normalized (ω : Config) {g : ℕ → ℤ × ℤ} (hr : IsRay ω g) (x : ℤ × ℤ) :
    Antitone fun n => T ω x (g n) - T ω (g 0) (g n) := by
  refine antitone_nat_of_succ_le fun n => ?_
  have h1 := T_tri ω x (g n) (g (n + 1))
  have h2 := T_ray_add ω hr (Nat.zero_le n) (Nat.le_succ n)
  linarith

private lemma bddBelow_normalized (ω : Config) (g : ℕ → ℤ × ℤ) (x : ℤ × ℤ) (n : ℕ) :
    -T ω (g 0) x ≤ T ω x (g n) - T ω (g 0) (g n) := by
  have := T_tri ω (g 0) x (g n)
  linarith

/-- The limit of the renormalised distances. -/
private noncomputable def normLim (ω : Config) (g : ℕ → ℤ × ℤ) (x : ℤ × ℤ) : ℝ :=
  ⨅ n, (T ω x (g n) - T ω (g 0) (g n))

private lemma tendsto_normLim (ω : Config) {g : ℕ → ℤ × ℤ} (hr : IsRay ω g) (x : ℤ × ℤ) :
    Tendsto (fun n => T ω x (g n) - T ω (g 0) (g n)) atTop (𝓝 (normLim ω g x)) :=
  tendsto_atTop_ciInf (antitone_normalized ω hr x)
    ⟨-T ω (g 0) x, by rintro _ ⟨n, rfl⟩; exact bddBelow_normalized ω g x n⟩

/-- **Existence of the Busemann function of a ray.** -/
theorem exists_isBusemann (ω : Config) {g : ℕ → ℤ × ℤ} (hr : IsRay ω g) :
    ∃ B, IsBusemann ω g B := by
  refine ⟨fun x y => normLim ω g x - normLim ω g y, fun x y => ?_⟩
  refine ((tendsto_normLim ω hr x).sub (tendsto_normLim ω hr y)).congr fun n => ?_
  ring

variable {ω : Config} {g : ℕ → ℤ × ℤ} {B : ℤ × ℤ → ℤ × ℤ → ℝ}

/-- The Busemann function of a ray is unique. -/
theorem isBusemann_unique (h : IsBusemann ω g B) {B' : ℤ × ℤ → ℤ × ℤ → ℝ} (h' : IsBusemann ω g B') :
    B = B' := by
  funext x y
  exact tendsto_nhds_unique (h x y) (h' x y)

/-- Additivity (needs no property of `g`). -/
theorem isBusemann_add (h : IsBusemann ω g B) (x y z : ℤ × ℤ) : B x z = B x y + B y z := by
  have := (h x y).add (h y z)
  refine tendsto_nhds_unique (h x z) (this.congr fun n => ?_)
  ring

/-- Domination by the passage time (needs no property of `g`). -/
theorem isBusemann_abs_le (h : IsBusemann ω g B) (x y : ℤ × ℤ) :
    |B x y| ≤ (passageTime ω x y : ℝ) := by
  refine le_of_tendsto ((h x y).abs) (Eventually.of_forall fun n => ?_)
  have := abs_T_sub_le ω x y (g n)
  simpa [T] using this

/-- Calibration along the ray. -/
theorem isBusemann_calibration (h : IsBusemann ω g B) (hr : IsRay ω g) {i j : ℕ} (hij : i ≤ j) :
    B (g i) (g j) = passageTime ω (g i) (g j) := by
  refine tendsto_nhds_unique (h (g i) (g j)) (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop j] with n hn
  have := T_ray_add ω hr hij hn
  simp only [T] at this ⊢
  linarith

/-- **Lemma `rayb`, deterministic part.** For every configuration and every ray, the Busemann
function exists, is additive, is dominated by `T`, and is calibrated along the ray. -/
theorem rayb_limits_additive (ω : Config) {g : ℕ → ℤ × ℤ} (hr : IsRay ω g) :
    ∃ B, IsBusemann ω g B ∧ (∀ x y z, B x z = B x y + B y z) ∧
      (∀ x y, |B x y| ≤ (passageTime ω x y : ℝ)) ∧
      ∀ i j, i ≤ j → B (g i) (g j) = passageTime ω (g i) (g j) := by
  obtain ⟨B, hB⟩ := exists_isBusemann ω hr
  exact ⟨B, hB, isBusemann_add hB, isBusemann_abs_le hB,
    fun _ _ hij => isBusemann_calibration hB hr hij⟩

/-- Simultaneous form: for every configuration, all rays at once. -/
theorem rayb_limits_additive_forall (ω : Config) :
    ∀ g, IsRay ω g → ∃ B, IsBusemann ω g B ∧ (∀ x y z, B x z = B x y + B y z) ∧
      (∀ x y, |B x y| ≤ (passageTime ω x y : ℝ)) ∧
      ∀ i j, i ≤ j → B (g i) (g j) = passageTime ω (g i) (g j) :=
  fun _ hr => rayb_limits_additive ω hr

end AhlbergHoffman.R418
