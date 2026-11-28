/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R418.Trap.Compact
public import AhlbergHoffman.R418.Rayb.Busemann
public import AhlbergHoffman.Statements.BusemannLinearTo

/-!
# Part 1 calibrated-ray helpers (`exists_calibrated_ray`)

Deterministic parts of the construction of a calibrated ray from an arbitrary vertex as a prefix limit of
the finite geodesics to the points of a ray, and the identification of its label.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace AhlbergHoffman.Bigeo.Part1

/-- Along a geodesic walk, the calibration defect increases. -/
theorem calibration_defect_getVert_le {ω : Config} {x v : ℤ × ℤ} {W : grid.Walk x v}
    (hW : IsGeodesic ω W) {p : ℕ → ℤ × ℤ} {B : ℤ × ℤ → ℤ × ℤ → ℝ} (hB : IsBusemann ω p B) (j : ℕ) :
    (passageTime ω x (W.getVert j) : ℝ) - B x (W.getVert j) ≤ passageTime ω x v - B x v := by
  have h1 := R418.Trap.walkCost_take_add_drop ω W j
  have h2 : walkCost ω (W.take j) = passageTime ω x (W.getVert j) :=
    R418.Trap.isGeodesic_take hW j
  have h3 : walkCost ω (W.drop j) = passageTime ω (W.getVert j) v :=
    R418.Trap.isGeodesic_drop hW j
  have h4 : walkCost ω W = passageTime ω x v := hW
  rw [h2, h3, h4] at h1
  have h1' : (passageTime ω x v : ℝ) =
      passageTime ω x (W.getVert j) + passageTime ω (W.getVert j) v := by
    rw [← h1]; push_cast; ring
  have e := R418.isBusemann_add hB x (W.getVert j) v
  have b := (le_abs_self _).trans (R418.isBusemann_abs_le hB (W.getVert j) v)
  linarith

/-- **Calibrated rays** (deterministic part of `exists_calibrated_ray`): with positive weights and unique
finite geodesics, from every vertex `x` there is a ray `q` with `T(x, q_j) = B(x, q_j)` for all `j`. -/
theorem exists_calibrated_ray_of_pos {ω : Config} (hpos : ∀ e : Edge, 0 < ω e)
    (hu : ∀ u v : ℤ × ℤ, ∃! p : grid.Walk u v, IsGeodesic ω p) {y : ℤ × ℤ} {p : ℕ → ℤ × ℤ}
    (hp : p ∈ rays ω y) {B : ℤ × ℤ → ℤ × ℤ → ℝ} (hB : IsBusemann ω p B) (x : ℤ × ℤ) :
    ∃ q ∈ rays ω x, ∀ j, (passageTime ω x (q j) : ℝ) = B x (q j) := by
  choose W hW using fun k => (hu x (p k)).exists
  have hpath : ∃ᶠ k in atTop, (fun i => (W k).getVert i) ∈ R418.Trap.pathBox x :=
    Frequently.of_forall fun k => R418.Trap.getVert_mem_pathBox (W k)
  obtain ⟨q, -, hq⟩ := (R418.Trap.isCompact_pathBox x).exists_mapClusterPt_of_frequently
    (l := atTop) (f := fun k i => (W k).getVert i) hpath
  have hesc := R418.Trap.tendsto_cofinite_of_mem_rays hpos hp
  have hfreq : ∀ m, ∃ᶠ k in atTop, R418.Trap.Agree m (fun i => (W k).getVert i) q ∧
      m ≤ (W k).length := fun m =>
    (R418.Trap.frequently_agree_of_mapClusterPt hq m).and_eventually
      (R418.Trap.eventually_le_length hesc W m)
  have hqray : q ∈ rays ω x := R418.Trap.mem_rays_of_approx fun m => by
    obtain ⟨k, hk1, hk2⟩ := (hfreq m).exists
    exact ⟨_, W k, hW k, hk2, hk1⟩
  refine ⟨q, hqray, fun j => ?_⟩
  have hle : B x (q j) ≤ passageTime ω x (q j) :=
    (le_abs_self _).trans (R418.isBusemann_abs_le hB x _)
  have hd : Tendsto (fun k => (passageTime ω x (p k) : ℝ) - B x (p k)) atTop (𝓝 0) := by
    have h2 := (hB x (p 0)).sub_const (B x (p 0))
    rw [sub_self] at h2
    refine h2.congr fun k => ?_
    have e1 := R418.isBusemann_add hB x (p 0) (p k)
    have e2 := R418.isBusemann_calibration hB hp.2 (Nat.zero_le k)
    rw [e1, e2]
    ring
  by_contra hne
  have hc : 0 < (passageTime ω x (q j) : ℝ) - B x (q j) := by
    have := lt_of_le_of_ne hle (Ne.symm hne)
    linarith
  obtain ⟨k, ⟨hk1, -⟩, hk2⟩ := ((hfreq j).and_eventually (hd.eventually (gt_mem_nhds hc))).exists
  have hqj : q j = (W k).getVert j := (hk1 j le_rfl).symm
  have := calibration_defect_getVert_le (hW k) hB j
  rw [← hqj] at this
  linarith

private lemma toPlane_eq_zero {z : ℤ × ℤ} (h : toPlane z = 0) : z = 0 := by
  have h0 := congrArg (fun v : Plane => v 0) h
  have h1 := congrArg (fun v : Plane => v 1) h
  simp [toPlane] at h0 h1
  exact Prod.ext h0 h1

private lemma toPlane_nsmul' (n : ℕ) (z : ℤ × ℤ) : toPlane (n • z) = (n : ℝ) • toPlane z := by
  ext i
  fin_cases i <;> simp [toPlane]

private lemma toPlane_neg' (z : ℤ × ℤ) : toPlane (-z) = -toPlane z := by
  ext i
  fin_cases i <;> simp [toPlane]

/-- A continuous linear functional that is bounded above by `C + ε |z|` on the lattice for all large
`z` and every `ε > 0` is nonpositive on the lattice. -/
theorem clm_lattice_nonpos (φ : Plane →L[ℝ] ℝ) (C : ℝ)
    (h : ∀ ε > 0, ∀ᶠ z : ℤ × ℤ in cofinite, φ (toPlane z) ≤ C + ε * ‖toPlane z‖) (z : ℤ × ℤ) :
    φ (toPlane z) ≤ 0 := by
  by_contra hlt
  replace hlt := not_le.1 hlt
  have hz : z ≠ 0 := by
    rintro rfl
    have e : toPlane (0 : ℤ × ℤ) = 0 := by
      ext i
      fin_cases i <;> simp [toPlane]
    rw [e] at hlt
    simp at hlt
  have hn : 0 < ‖toPlane z‖ := norm_pos_iff.2 fun h0 => hz (toPlane_eq_zero h0)
  have hinj : Function.Injective fun n : ℕ => n • z := fun a b hab => by
    have h1 := congrArg Prod.fst hab
    have h2 := congrArg Prod.snd hab
    simp only [nsmul_eq_mul] at h1 h2
    have h1' : a = b ∨ z.1 = 0 := by simpa using h1
    have h2' : a = b ∨ z.2 = 0 := by simpa using h2
    rcases h1' with h | h
    · exact h
    rcases h2' with h' | h'
    · exact h'
    exact absurd (Prod.ext h h') hz
  set a := φ (toPlane z) with ha
  have hε : 0 < a / (2 * ‖toPlane z‖) := by positivity
  have hev := hinj.tendsto_cofinite.eventually (h _ hε)
  rw [Nat.cofinite_eq_atTop] at hev
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * C / a)
  obtain ⟨n, hn1, hn2⟩ := (hev.and (eventually_gt_atTop N)).exists
  simp only [toPlane_nsmul', map_smul, smul_eq_mul, norm_smul, Real.norm_natCast] at hn1
  have hn2' : (N : ℝ) < n := by exact_mod_cast hn2
  have hk : a / (2 * ‖toPlane z‖) * (n * ‖toPlane z‖) = n * a / 2 := by
    field_simp
  rw [hk] at hn1
  have : 2 * C < n * a := by
    have := (div_lt_iff₀ hlt).1 hN
    nlinarith
  linarith

/-- **The label of a calibrated ray**: if `T(x, q_j) = B(x, q_j)` for the Busemann function
`B` of `p`, and `p`, `q` have labels `ρ`, `σ`, then `σ = ρ`. -/
theorem eq_of_calibrated {ω : Config} {p q : ℕ → ℤ × ℤ} {B : ℤ × ℤ → ℤ × ℤ → ℝ}
    (hB : IsBusemann ω p B) {x : ℤ × ℤ} (hcal : ∀ j, (passageTime ω x (q j) : ℝ) = B x (q j))
    {ρ σ : Plane →L[ℝ] ℝ} (hρ : BusemannLinearTo ω p ρ) (hσ : BusemannLinearTo ω q σ) : σ = ρ := by
  obtain ⟨Bq, hBq, htq⟩ := hσ
  obtain ⟨B', hB', ht⟩ := hρ
  have hBB : B' = B := R418.isBusemann_unique hB' hB
  rw [hBB] at ht
  have hineq : ∀ w, Bq x w ≤ B x w := fun w =>
    le_of_tendsto (hBq x w) (Eventually.of_forall fun j => by
      have a := hcal j
      have b : B w (q j) ≤ passageTime ω w (q j) :=
        (le_abs_self _).trans (R418.isBusemann_abs_le hB w _)
      have c := R418.isBusemann_add hB x w (q j)
      linarith)
  set C := Bq 0 x + B x 0 with hC
  have hC' : ∀ w, Bq 0 w ≤ C + B 0 w := fun w => by
    have e1 := R418.isBusemann_add hBq 0 x w
    have e2 := R418.isBusemann_add hB x 0 w
    have := hineq w
    linarith
  have hnz : ∀ᶠ z : ℤ × ℤ in cofinite, 0 < ‖toPlane z‖ := by
    filter_upwards [eventually_cofinite_ne (0 : ℤ × ℤ)] with z hz
    exact norm_pos_iff.2 fun h0 => hz (toPlane_eq_zero h0)
  have hsmall : ∀ (F : ℤ × ℤ → ℝ) (τ : Plane →L[ℝ] ℝ),
      Tendsto (fun y : ℤ × ℤ => |F y - τ (toPlane y)| / ‖toPlane y‖) cofinite (𝓝 0) →
      ∀ ε > 0, ∀ᶠ z : ℤ × ℤ in cofinite, |F z - τ (toPlane z)| ≤ ε * ‖toPlane z‖ := by
    intro F τ hT ε hε
    filter_upwards [hT.eventually (gt_mem_nhds hε), hnz] with z h1 h2
    rw [div_lt_iff₀ h2] at h1
    exact h1.le
  have hφ : ∀ z, (σ - ρ) (toPlane z) ≤ 0 := fun z => by
    refine clm_lattice_nonpos (σ - ρ) C (fun ε hε => ?_) z
    filter_upwards [hsmall _ _ htq (ε / 2) (half_pos hε), hsmall _ _ ht (ε / 2) (half_pos hε)]
      with w h1 h2
    have := hC' w
    have h1' := (abs_le.1 h1).1
    have h2' := (abs_le.1 h2).2
    simp only [sub_apply]
    nlinarith
  have hz : ∀ z : ℤ × ℤ, (σ - ρ) (toPlane z) = 0 := fun z => by
    have h1 := hφ z
    have h2 := hφ (-z)
    rw [toPlane_neg', map_neg] at h2
    linarith
  have hdec : ∀ v : Plane, v = (v 0) • toPlane (1, 0) + (v 1) • toPlane (0, 1) := fun v => by
    ext i
    fin_cases i <;> simp [toPlane]
  have : σ - ρ = 0 := by
    ext v
    rw [hdec v]
    simp only [map_add, map_smul, hz, smul_zero, add_zero, zero_apply]
  exact sub_eq_zero.1 this

end AhlbergHoffman.Bigeo.Part1
