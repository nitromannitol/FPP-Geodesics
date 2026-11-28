/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Ordinary.Obligations.Differences.TwoTailsHitAuxGeometry
public import AhlbergHoffman.Statements.Grid
public import AhlbergHoffman.Statements.UnitDir
public import AhlbergHoffman.Statements.ToPlane
import all AhlbergHoffman.Infra.Convex.Chart

/-!
# Two tails in a lattice frame

A lattice frame `F` puts two unit directions `v₀, v₁` at an angle below `90°` in the open half-plane
`{⟪e₁, ·⟫ > 0}` (`exists_frame`); a positive combination of them has slope strictly between theirs
(`slope_between`). Remote sites in direction `±u` are then eventually left or right of the line of
the two tails (`eventually_fst_neg`, `eventually_right`), and a grid walk between them visits one
of the tails (`eventually_hit`).
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace AhlbergHoffman.Ordinary.TwoTailsHitAux

theorem sign_aux (a b c d : ℝ) (h1 : a ^ 2 + b ^ 2 = 1) (h2 : c ^ 2 + d ^ 2 = 1)
    (h3 : 0 < a * c + b * d) (hle : (b + d) ^ 2 ≤ (a + c) ^ 2) :
    (0 < a ∧ 0 < c) ∨ (a < 0 ∧ c < 0) := by
  have hsq : 1 < (a + c) ^ 2 := by nlinarith
  have ha1 : a ≤ 1 := by nlinarith
  have hc1 : c ≤ 1 := by nlinarith
  have ha1' : -1 ≤ a := by nlinarith
  have hc1' : -1 ≤ c := by nlinarith
  have hne : a + c ≠ 0 := by
    intro h
    rw [h] at hsq
    norm_num at hsq
  rcases lt_or_gt_of_ne hne with h | h
  · have hgt : 1 < -(a + c) := by nlinarith
    right
    constructor <;> linarith
  · have hgt : 1 < a + c := by nlinarith
    left
    constructor <;> linarith

/-- Two unit vectors at an angle below `90°` lie in the open half-plane `{⟪e₁, ·⟫ > 0}` of some
lattice frame. -/
theorem exists_frame {v₀ v₁ : Plane} (h0 : ‖v₀‖ = 1) (h1 : ‖v₁‖ = 1)
    (h : 0 < inner ℝ v₀ v₁) :
    ∃ F : R418.Frame, 0 < inner ℝ F.e₁ v₀ ∧ 0 < inner ℝ F.e₁ v₁ := by
  have e0 : v₀ 0 ^ 2 + v₀ 1 ^ 2 = 1 := by rw [← Convex.norm_sq_eq, h0]; norm_num
  have e1 : v₁ 0 ^ 2 + v₁ 1 ^ 2 = 1 := by rw [← Convex.norm_sq_eq, h1]; norm_num
  rw [Convex.inner_eq] at h
  have key : ∀ (i : Fin 2) (s : ℝ), (s = 1 ∨ s = -1) → 0 < s * v₀ i → 0 < s * v₁ i →
      ∃ F : R418.Frame, 0 < inner ℝ F.e₁ v₀ ∧ 0 < inner ℝ F.e₁ v₁ := by
    intro i s hs hi0 hi1
    obtain ⟨F, hF⟩ := R418.Frame.exists_pos_inner (S := {v₀, v₁}) i s hs
      (by rintro u (rfl | rfl) <;> assumption)
    exact ⟨F, hF v₀ (by simp), hF v₁ (by simp)⟩
  rcases le_total ((v₀ 1 + v₁ 1) ^ 2) ((v₀ 0 + v₁ 0) ^ 2) with hle | hle
  · rcases sign_aux _ _ _ _ e0 e1 h hle with ⟨ha, hc⟩ | ⟨ha, hc⟩
    · exact key 0 1 (Or.inl rfl) (by linarith) (by linarith)
    · exact key 0 (-1) (Or.inr rfl) (by linarith) (by linarith)
  · rcases sign_aux (v₀ 1) (v₀ 0) (v₁ 1) (v₁ 0) (by linarith) (by linarith) (by linarith)
      hle with ⟨ha, hc⟩ | ⟨ha, hc⟩
    · exact key 1 1 (Or.inl rfl) (by linarith) (by linarith)
    · exact key 1 (-1) (Or.inr rfl) (by linarith) (by linarith)

/-- A positive combination of two directions of the half-plane has slope strictly between theirs. -/
theorem slope_between (F : R418.Frame) {v₀ v₁ : Plane} (h0 : 0 < inner ℝ F.e₁ v₀)
    (h1 : 0 < inner ℝ F.e₁ v₁) (hs : F.slope v₀ < F.slope v₁) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (hc₂ : 0 < c₂) :
    0 < inner ℝ F.e₁ (c₁ • v₀ + c₂ • v₁) ∧ F.slope v₀ < F.slope (c₁ • v₀ + c₂ • v₁) ∧
      F.slope (c₁ • v₀ + c₂ • v₁) < F.slope v₁ := by
  have hslope : ∀ w, F.slope w = inner ℝ F.e₂ w / inner ℝ F.e₁ w := fun w => rfl
  simp only [hslope, inner_add_right, inner_smul_right] at hs ⊢
  set a₀ := inner ℝ F.e₁ v₀
  set a₁ := inner ℝ F.e₁ v₁
  set b₀ := inner ℝ F.e₂ v₀
  set b₁ := inner ℝ F.e₂ v₁
  rw [div_lt_div_iff₀ h0 h1] at hs
  have hA : 0 < c₁ * a₀ + c₂ * a₁ := by positivity
  refine ⟨hA, ?_, ?_⟩
  · rw [div_lt_div_iff₀ h0 hA]
    nlinarith [mul_pos hc₂ (sub_pos.2 hs)]
  · rw [div_lt_div_iff₀ hA h1]
    nlinarith [mul_pos hc₁ (sub_pos.2 hs)]

variable {F : R418.Frame}

theorem toPlane_eq_smul_unitDir {z : ℤ × ℤ} (hz : 0 < ‖toPlane z‖) :
    toPlane z = ‖toPlane z‖ • unitDir z := by
  rw [R418.Frame.unitDir_eq, smul_inv_smul₀ hz.ne']

theorem fst_eq_mul (F : R418.Frame) {z : ℤ × ℤ} (hz : 0 < ‖toPlane z‖) :
    ((F.R z).1 : ℝ) = ‖toPlane z‖ * inner ℝ F.e₁ (unitDir z) := by
  calc ((F.R z).1 : ℝ) = inner ℝ F.e₁ (toPlane z) := (F.inner_e₁_toPlane z).symm
    _ = inner ℝ F.e₁ (‖toPlane z‖ • unitDir z) := congrArg (inner ℝ F.e₁) (toPlane_eq_smul_unitDir hz)
    _ = ‖toPlane z‖ * inner ℝ F.e₁ (unitDir z) := inner_smul_right _ _ _

theorem slope_unitDir_eq (F : R418.Frame) {z : ℤ × ℤ} (hz : 0 < ‖toPlane z‖) :
    F.slope (unitDir z) = F.slope (toPlane z) := by
  rw [R418.Frame.unitDir_eq, F.slope_smul (inv_pos.2 hz).ne']

theorem tendsto_inner_unitDir (F : R418.Frame) {q : ℕ → ℤ × ℤ} {w : Plane}
    (hw : Tendsto (fun n => unitDir (q n)) atTop (𝓝 w)) :
    Tendsto (fun n => inner ℝ F.e₁ (unitDir (q n))) atTop (𝓝 (inner ℝ F.e₁ w)) :=
  (tendsto_const_nhds (x := F.e₁)).inner hw

/-- Remote sites in a direction of the left half-plane have a negative first coordinate, of
large modulus. -/
theorem eventually_fst_neg (F : R418.Frame) {q : ℕ → ℤ × ℤ}
    (hq : Tendsto (fun n => ‖toPlane (q n)‖) atTop atTop) {w : Plane}
    (hw : Tendsto (fun n => unitDir (q n)) atTop (𝓝 w)) (hw1 : inner ℝ F.e₁ w < 0) (R : ℝ) :
    ∀ᶠ n in atTop, (F.R (q n)).1 < 0 ∧ R ≤ -((F.R (q n)).1 : ℝ) := by
  set c : ℝ := -(inner ℝ F.e₁ w) / 2 with hc
  have hcpos : 0 < c := by rw [hc]; linarith
  have h1 := (tendsto_inner_unitDir F hw).eventually
    (gt_mem_nhds (show inner ℝ F.e₁ w < inner ℝ F.e₁ w / 2 by linarith))
  filter_upwards [h1, hq.eventually_ge_atTop (max (R / c) 1)] with n hn1 hn2
  have hpos : 0 < ‖toPlane (q n)‖ := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hn2)
  have hRc : R / c ≤ ‖toPlane (q n)‖ := (le_max_left _ _).trans hn2
  have hs := fst_eq_mul F hpos
  have hi : inner ℝ F.e₁ (unitDir (q n)) < -c := by rw [hc]; linarith
  have hneg : ((F.R (q n)).1 : ℝ) < 0 := by
    rw [hs]; exact mul_neg_of_pos_of_neg hpos (by linarith)
  refine ⟨by exact_mod_cast hneg, ?_⟩
  have hRc' : R ≤ ‖toPlane (q n)‖ * c := (div_le_iff₀ hcpos).1 hRc
  rw [hs]
  nlinarith

/-- Remote sites in a direction of the right half-plane with slope in `(α, β)` have a large first
coordinate and lie strictly between the slopes `α` and `β`. -/
theorem eventually_right (F : R418.Frame) {q : ℕ → ℤ × ℤ}
    (hq : Tendsto (fun n => ‖toPlane (q n)‖) atTop atTop) {w : Plane}
    (hw : Tendsto (fun n => unitDir (q n)) atTop (𝓝 w)) (hw1 : 0 < inner ℝ F.e₁ w) {α β : ℝ}
    (hα : α < F.slope w) (hβ : F.slope w < β) (R : ℤ) :
    ∀ᶠ n in atTop, R ≤ (F.R (q n)).1 ∧ α * (F.R (q n)).1 < (F.R (q n)).2 ∧
      ((F.R (q n)).2 : ℝ) < β * (F.R (q n)).1 := by
  set c : ℝ := (inner ℝ F.e₁ w) / 2 with hc
  have hcpos : 0 < c := by rw [hc]; linarith
  have h1 := (tendsto_inner_unitDir F hw).eventually
    (lt_mem_nhds (show c < inner ℝ F.e₁ w by rw [hc]; linarith))
  have hsl : Tendsto (fun n => F.slope (unitDir (q n))) atTop (𝓝 (F.slope w)) :=
    (F.continuousOn_slope.continuousAt (F.isOpen_halfPlane.mem_nhds hw1)).tendsto.comp hw
  have h2 := hsl.eventually (Ioo_mem_nhds hα hβ)
  filter_upwards [h1, h2, hq.eventually_ge_atTop (max ((R : ℝ) / c) 1)] with n hn1 hn2 hn3
  have hpos : 0 < ‖toPlane (q n)‖ := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hn3)
  have hRc : (R : ℝ) / c ≤ ‖toPlane (q n)‖ := (le_max_left _ _).trans hn3
  have hs := fst_eq_mul F hpos
  have hspos : (0 : ℝ) < (F.R (q n)).1 := by
    rw [hs]; exact mul_pos hpos (hcpos.trans hn1)
  have hRc' : (R : ℝ) ≤ ‖toPlane (q n)‖ * c := (div_le_iff₀ hcpos).1 hRc
  have hsl' : F.slope (unitDir (q n)) = ((F.R (q n)).2 : ℝ) / ((F.R (q n)).1 : ℝ) := by
    rw [slope_unitDir_eq F hpos, F.slope_toPlane]
  obtain ⟨hlo, hhi⟩ := hn2
  rw [hsl'] at hlo hhi
  refine ⟨?_, (lt_div_iff₀ hspos).1 hlo, (div_lt_iff₀ hspos).1 hhi⟩
  have hRs : (R : ℝ) ≤ ((F.R (q n)).1 : ℝ) := by
    rw [hs]
    nlinarith [mul_le_mul_of_nonneg_left hn1.le hpos.le]
  exact_mod_cast hRs

/-- A path directed in a direction of the half-plane is eventually in every slope cone whose open
slope interval contains that direction. -/
theorem eventually_mem_cone (F : R418.Frame) {g : ℕ → ℤ × ℤ} (hinj : Function.Injective g)
    {v : Plane} (hd : Tendsto (fun n => unitDir (g n)) atTop (𝓝 v)) (h1 : 0 < inner ℝ F.e₁ v)
    {α β : ℝ} (hα : α < F.slope v) (hβ : F.slope v < β) :
    ∀ᶠ n in atTop, F.R (g n) ∈ Planar.slopeCone α β := by
  refine F.eventually_mem_slopeCone (C := {v}) ?_ ⟨?_, ?_⟩
  · rintro u rfl
    exact ⟨h1, hα, hβ⟩
  · rw [← Nat.cofinite_eq_atTop]
    exact hinj.tendsto_cofinite
  · rw [nhdsSet_singleton]
    exact hd

/-- **Two tails in a frame.** Two injective grid paths from a common site, directed in `va`, `vb`
of the half-plane with `slope va < slope vb`, and sequences `p`, `z` escaping in the directions
`-u`, `u` for a positive combination `u` of `va`, `vb`: for large `n` every grid walk from `p n` to
`z n` visits a site of one of the two paths. -/
theorem eventually_hit (F : R418.Frame) {a b : ℕ → ℤ × ℤ}
    (hadj_a : ∀ n, grid.Adj (a n) (a (n + 1))) (hinj_a : Function.Injective a)
    (hadj_b : ∀ n, grid.Adj (b n) (b (n + 1))) (hinj_b : Function.Injective b) (h0 : a 0 = b 0)
    {va vb : Plane} (hda : Tendsto (fun n => unitDir (a n)) atTop (𝓝 va))
    (hdb : Tendsto (fun n => unitDir (b n)) atTop (𝓝 vb))
    (ha1 : 0 < inner ℝ F.e₁ va) (hb1 : 0 < inner ℝ F.e₁ vb) (hs : F.slope va < F.slope vb)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) {u : Plane} (hu : u = c₁ • va + c₂ • vb)
    {p z : ℕ → ℤ × ℤ} (hp : Tendsto (fun n => ‖toPlane (p n)‖) atTop atTop)
    (hpu : Tendsto (fun n => unitDir (p n)) atTop (𝓝 (-u)))
    (hz : Tendsto (fun n => ‖toPlane (z n)‖) atTop atTop)
    (hzu : Tendsto (fun n => unitDir (z n)) atTop (𝓝 u)) :
    ∀ᶠ n in atTop, ∀ W : grid.Walk (p n) (z n), ∃ k, a k ∈ W.support ∨ b k ∈ W.support := by
  obtain ⟨hu1, hlo, hhi⟩ := slope_between F ha1 hb1 hs hc₁ hc₂
  rw [← hu] at hu1 hlo hhi
  have hac := eventually_mem_cone F hinj_a hda ha1 (α := F.slope va - 1)
    (β := (F.slope va + F.slope u) / 2) (by linarith) (by linarith)
  have hbc := eventually_mem_cone F hinj_b hdb hb1 (α := (F.slope u + F.slope vb) / 2)
    (β := F.slope vb + 1) (by linarith) (by linarith)
  have hRa : Planar.IsRay Planar.squareLattice (F.R ∘ a) :=
    ⟨F.adj_comp hadj_a, F.injective.comp hinj_a⟩
  have hRb : Planar.IsRay Planar.squareLattice (F.R ∘ b) :=
    ⟨F.adj_comp hadj_b, F.injective.comp hinj_b⟩
  obtain ⟨R, hR⟩ := exists_mem_support_of_tails hRa hRb (by simp [h0])
    (θ₂ := (F.slope va + F.slope u) / 2) (θ₃ := (F.slope u + F.slope vb) / 2) (by linarith)
    hac hbc
  have hpl := eventually_fst_neg F hp hpu (by rw [inner_neg_right]; linarith) (R : ℝ)
  have hzr := eventually_right F hz hzu hu1 (α := (F.slope va + F.slope u) / 2)
    (β := (F.slope u + F.slope vb) / 2) (by linarith) (by linarith) R
  filter_upwards [hpl, hzr] with n hpn hzn W
  obtain ⟨hpn1, hpn2⟩ := hpn
  obtain ⟨hzn1, hzn2, hzn3⟩ := hzn
  have hpn3 : R ≤ -(F.R (p n)).1 := by exact_mod_cast hpn2
  have habs : R ≤ |(F.R (p n)).1| + |(F.R (p n)).2| := by
    rw [abs_of_neg hpn1]
    linarith [abs_nonneg (F.R (p n)).2]
  have hcone : F.R (p n) ∉ Planar.slopeCone (F.slope va - 1) (F.slope vb + 1) :=
    fun hx => by have := hx.1; omega
  obtain ⟨v, hv, hvr⟩ := hR (F.R (p n)) (F.R (z n)) habs hcone hzn1 hzn2 hzn3
    (W.map ⟨F.R, fun h => F.adj_grid h⟩)
  rw [SimpleGraph.Walk.support_map, List.mem_map] at hv
  obtain ⟨w, hw, rfl⟩ := hv
  rcases hvr with ⟨k, hk⟩ | ⟨k, hk⟩
  · have : a k = w := F.injective hk
    exact ⟨k, Or.inl (this ▸ hw)⟩
  · have : b k = w := F.injective hk
    exact ⟨k, Or.inr (this ▸ hw)⟩

end AhlbergHoffman.Ordinary.TwoTailsHitAux
