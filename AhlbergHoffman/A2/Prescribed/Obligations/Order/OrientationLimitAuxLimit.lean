/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.Statements.Grid
public import AhlbergHoffman.Statements.ToPlane
public import AhlbergHoffman.Infra.Shape.Radial
public import AhlbergHoffman.A2.Prescribed.Obligations.Order.OrientationLimitAuxGeometry

/-!
# Maxima over the box `[0, N]²` of sublinear functions

Helper for `det_nonneg_of_ae_endsCCW`: a function that is `o(|x|)` along the cofinite filter has maximum
`o(N)` over the box `[0, N]²`, and the maximal passage time of a unit step in the box, if it is at most
`ε N` for every `ε` and large `N`, is `o(N)`.
-/

@[expose] public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

/-- The box `[0, N]²` as a finite set of lattice points. -/
def orientBox (N : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc (0 : ℤ) N ×ˢ Finset.Icc (0 : ℤ) N

theorem mem_orientBox {N : ℕ} {x : ℤ × ℤ} : x ∈ orientBox N ↔ OrientInBox N x := by
  simp only [orientBox, Finset.mem_product, Finset.mem_Icc, OrientInBox]
  tauto

theorem orientBox_nonempty (N : ℕ) : (orientBox N).Nonempty :=
  ⟨0, mem_orientBox.2 ⟨le_rfl, by positivity, le_rfl, by positivity⟩⟩

/-- A real sequence that is eventually below every positive number and nonnegative tends to zero. -/
theorem tendsto_zero_of_forall_eventually_le {h : ℕ → ℝ} (h0 : ∀ N, 0 ≤ h N)
    (hε : ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, h N ≤ ε) : Tendsto h atTop (𝓝 0) :=
  tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun N => lt_of_lt_of_le ha (h0 N),
    fun a ha => (hε (a / 2) (by linarith)).mono fun N hN => lt_of_le_of_lt hN (by linarith)⟩

theorem norm_toPlane_pos {y : ℤ × ℤ} (hy : y ≠ 0) : 0 < ‖toPlane y‖ := by
  rw [norm_pos_iff]
  intro h
  apply hy
  have h0 := congrArg (fun v : Plane => v 0) h
  have h1 := congrArg (fun v : Plane => v 1) h
  simp [toPlane] at h0 h1
  exact Prod.ext h0 h1

/-- A function that is `o(|y|)` at infinity is bounded by `ε |y|` up to a constant, for each `ε`. -/
theorem exists_le_mul_norm_add {φ : ℤ × ℤ → ℝ}
    (h : Tendsto (fun y : ℤ × ℤ => |φ y| / ‖toPlane y‖) cofinite (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ y : ℤ × ℤ, |φ y| ≤ ε * ‖toPlane y‖ + K := by
  have hev : ∀ᶠ y in cofinite, |φ y| / ‖toPlane y‖ < ε := h.eventually (gt_mem_nhds hε)
  rw [Filter.eventually_cofinite] at hev
  classical
  refine ⟨∑ y ∈ hev.toFinset ∪ {0}, |φ y|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun y => ?_⟩
  by_cases hy : y ∈ hev.toFinset ∪ {0}
  · have : |φ y| ≤ ∑ y ∈ hev.toFinset ∪ {0}, |φ y| :=
      Finset.single_le_sum (f := fun y => |φ y|) (fun _ _ => abs_nonneg _) hy
    have h2 : 0 ≤ ε * ‖toPlane y‖ := by positivity
    linarith
  · have hy0 : y ≠ 0 := fun h0 => hy (by simp [h0])
    have h3 : |φ y| / ‖toPlane y‖ < ε := by
      by_contra h1
      exact hy (Finset.mem_union_left _ (hev.mem_toFinset.2 h1))
    rw [div_lt_iff₀ (norm_toPlane_pos hy0)] at h3
    have h4 : 0 ≤ ∑ y ∈ hev.toFinset ∪ {0}, |φ y| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith

/-- The sum over three components of the absolute deviations. -/
noncomputable def orientDev (ψ : Fin 3 → ℤ × ℤ → ℝ) (N : ℕ) : ℝ :=
  (orientBox N).sup' (orientBox_nonempty N) fun x => ∑ i, |ψ i x|

theorem le_orientDev (ψ : Fin 3 → ℤ × ℤ → ℝ) {N : ℕ} {x : ℤ × ℤ} (hx : OrientInBox N x) (i : Fin 3) :
    |ψ i x| ≤ orientDev ψ N := by
  refine le_trans ?_ (Finset.le_sup' (fun x => ∑ i, |ψ i x|) (mem_orientBox.2 hx))
  exact Finset.single_le_sum (f := fun i => |ψ i x|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)

theorem orientDev_nonneg (ψ : Fin 3 → ℤ × ℤ → ℝ) (N : ℕ) : 0 ≤ orientDev ψ N :=
  (abs_nonneg _).trans (le_orientDev ψ (x := 0) ⟨le_rfl, by positivity, le_rfl, by positivity⟩ 0)

theorem orientDev_le (ψ : Fin 3 → ℤ × ℤ → ℝ) {N : ℕ} {c : ℝ}
    (h : ∀ x, OrientInBox N x → ∑ i, |ψ i x| ≤ c) : orientDev ψ N ≤ c :=
  Finset.sup'_le _ _ fun x hx => h x (mem_orientBox.1 hx)

/-- The maximum over the box `[0, N]²` of functions that are `o(|y|)` is `o(N)`. -/
theorem tendsto_orientDev_div (ψ : Fin 3 → ℤ × ℤ → ℝ)
    (h : ∀ i, Tendsto (fun y : ℤ × ℤ => |ψ i y| / ‖toPlane y‖) cofinite (𝓝 0)) :
    Tendsto (fun N : ℕ => orientDev ψ N / N) atTop (𝓝 0) := by
  refine tendsto_zero_of_forall_eventually_le
    (fun N => div_nonneg (orientDev_nonneg ψ N) (Nat.cast_nonneg N)) fun ε hε => ?_
  have hε' : 0 < ε / 12 := by positivity
  choose K hK0 hK using fun i => exists_le_mul_norm_add (h i) hε'
  set K' : ℝ := ∑ i, K i with hK'
  have hK'0 : 0 ≤ K' := Finset.sum_nonneg fun i _ => hK0 i
  have hbound : ∀ N : ℕ, orientDev ψ N ≤ ε / 2 * N + K' := by
    intro N
    refine orientDev_le ψ fun x hx => ?_
    have hn : ‖toPlane x‖ ≤ 2 * N := by
      refine (norm_toPlane_le x).trans ?_
      have h1 : (x.1 : ℝ) ≤ N := by exact_mod_cast hx.2.1
      have h2 : (x.2 : ℝ) ≤ N := by exact_mod_cast hx.2.2.2
      have h3 : (0 : ℝ) ≤ x.1 := by exact_mod_cast hx.1
      have h4 : (0 : ℝ) ≤ x.2 := by exact_mod_cast hx.2.2.1
      rw [abs_of_nonneg h3, abs_of_nonneg h4]
      linarith
    calc ∑ i, |ψ i x| ≤ ∑ i, (ε / 12 * (2 * N) + K i) := by
          refine Finset.sum_le_sum fun i _ => (hK i x).trans ?_
          gcongr
      _ = ε / 2 * N + K' := by
          rw [Finset.sum_add_distrib]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
  filter_upwards [eventually_ge_atTop (⌈2 * K' / ε⌉₊ + 1)] with N hN
  have hN0 : (0 : ℝ) < N := by
    have : 0 < N := by omega
    exact_mod_cast this
  rw [div_le_iff₀ hN0]
  have h1 : 2 * K' / ε ≤ N := by
    have := Nat.le_ceil (2 * K' / ε)
    have h2 : ((⌈2 * K' / ε⌉₊ + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hN
    push_cast at h2
    linarith
  have h2 : 2 * K' ≤ N * ε := (div_le_iff₀ hε).1 h1
  have := hbound N
  nlinarith

/-- The maximal passage time of a unit step in the box `[0, N]²`. -/
noncomputable def orientDm (ω : Config) (N : ℕ) : ℝ :=
  (orientBox N ×ˢ orientBox N).sup'
    ((orientBox_nonempty N).product (orientBox_nonempty N))
    fun p => if OrientUnitStep p.1 p.2 then (passageTime ω p.1 p.2 : ℝ) else 0

theorem orientDm_nonneg (ω : Config) (N : ℕ) : 0 ≤ orientDm ω N := by
  obtain ⟨x, hx⟩ := orientBox_nonempty N
  refine le_trans ?_ (Finset.le_sup' (fun p : (ℤ × ℤ) × (ℤ × ℤ) =>
    if OrientUnitStep p.1 p.2 then (passageTime ω p.1 p.2 : ℝ) else 0)
    (show (x, x) ∈ orientBox N ×ˢ orientBox N from Finset.mem_product.2 ⟨hx, hx⟩))
  split_ifs
  · exact NNReal.coe_nonneg _
  · exact le_rfl

theorem passageTime_le_orientDm (ω : Config) {N : ℕ} {x y : ℤ × ℤ} (hx : OrientInBox N x)
    (hy : OrientInBox N y) (h : OrientUnitStep x y) : (passageTime ω x y : ℝ) ≤ orientDm ω N := by
  refine le_trans ?_ (Finset.le_sup' (fun p : (ℤ × ℤ) × (ℤ × ℤ) =>
    if OrientUnitStep p.1 p.2 then (passageTime ω p.1 p.2 : ℝ) else 0)
    (show (x, y) ∈ orientBox N ×ˢ orientBox N from
      Finset.mem_product.2 ⟨mem_orientBox.2 hx, mem_orientBox.2 hy⟩))
  simp [h]

theorem orientDm_le (ω : Config) {N : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x y, OrientInBox N x → OrientInBox N y → OrientUnitStep x y →
      (passageTime ω x y : ℝ) ≤ c) : orientDm ω N ≤ c := by
  refine Finset.sup'_le _ _ fun p hp => ?_
  obtain ⟨hx, hy⟩ := Finset.mem_product.1 hp
  split_ifs with hs
  · exact h _ _ (mem_orientBox.1 hx) (mem_orientBox.1 hy) hs
  · exact hc

theorem measurable_orientDm (N : ℕ) : Measurable fun ω : Config => orientDm ω N := by
  have : (fun ω : Config => orientDm ω N) =
      (orientBox N ×ˢ orientBox N).sup' ((orientBox_nonempty N).product (orientBox_nonempty N))
        (fun (p : (ℤ × ℤ) × (ℤ × ℤ)) (ω : Config) =>
          if OrientUnitStep p.1 p.2 then (passageTime ω p.1 p.2 : ℝ) else 0) := by
    funext ω
    rw [Finset.sup'_apply]
    rfl
  rw [this]
  refine Finset.measurable_sup' _ fun p _ => ?_
  by_cases hs : OrientUnitStep p.1 p.2
  · simp only [hs, ite_true]
    exact Shape.measurable_passageTime_real _ _
  · simp only [hs, ite_false]
    exact measurable_const

/-- If the passage times of unit steps in `K_N` are eventually at most `ε N` for every `ε`, the
maximal one in the box `[0, N]²` is `o(N)`. -/
theorem tendsto_orientDm_div (ω : Config)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ x y : ℤ × ℤ, grid.Adj x y →
        max |x.1| |x.2| ≤ (1 * N : ℕ) → max |y.1| |y.2| ≤ (1 * N : ℕ) →
          (passageTime ω x y : ℝ) ≤ ε * N) :
    Tendsto (fun N : ℕ => orientDm ω N / N) atTop (𝓝 0) := by
  refine tendsto_zero_of_forall_eventually_le
    (fun N => div_nonneg (orientDm_nonneg ω N) (Nat.cast_nonneg N)) fun ε hε => ?_
  filter_upwards [h ε hε, eventually_ge_atTop 1] with N hN hN1
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
  rw [div_le_iff₀ hN0]
  refine orientDm_le ω (by positivity) fun x y hx hy hs => hN x y hs.adj ?_ ?_
  · rw [one_mul]
    rw [max_le_iff]
    refine ⟨?_, ?_⟩
    · rw [abs_of_nonneg hx.1]; exact_mod_cast hx.2.1
    · rw [abs_of_nonneg hx.2.2.1]; exact_mod_cast hx.2.2.2
  · rw [one_mul]
    rw [max_le_iff]
    refine ⟨?_, ?_⟩
    · rw [abs_of_nonneg hy.1]; exact_mod_cast hy.2.1
    · rw [abs_of_nonneg hy.2.2.1]; exact_mod_cast hy.2.2.2

end AhlbergHoffman.A2.Prescribed
