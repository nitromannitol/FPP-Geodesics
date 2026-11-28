/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Prescribed.Obligations.Wall.RadialSeparationFrameAux
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Helpers for the normalized radial separation: sides of the V-line and the far-field estimates

The V-line `m` of two staircases (`radialFrame_exists_vline`) has its backward end in the lower cone and its forward
end in the upper cone; remote points between the cones are on its right (`Planar.exists_isRightOf_of_slopeCone`), remote
points outside the span of both cones on its left (`Planar.exists_isLeftOf_of_slopeCone`). A walk from the left to the
right meets the line (`Planar.exists_mem_range_of_isLeftOf_of_isRightOf`). The direction conditions of the statement
are turned into these cone conditions with an explicit `ε`.
-/

public section

open Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

theorem radialFrame_slopeCone_mono {a b a' b' : ℝ} (ha : a' ≤ a) (hb : b ≤ b') :
    Planar.slopeCone a b ⊆ Planar.slopeCone a' b' := by
  rintro z ⟨h0, h1, h2⟩
  have h0' : (0 : ℝ) < z.1 := by exact_mod_cast h0
  exact ⟨h0, by nlinarith, by nlinarith⟩

/-- First hits far out lie in the tail. -/
theorem radialFrame_eventually_firstHit {f : ℕ → ℤ × ℤ}
    (hf : ∀ n, Planar.squareLattice.Adj (f n) (f (n + 1)))
    (hs : Tendsto (fun n => (f n).1) atTop atTop) {p : ℤ × ℤ → Prop}
    (hp : ∀ᶠ n in atTop, p (f n)) : ∀ᶠ M in atTop, p (Planar.firstHit f M) := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hp
  obtain ⟨M₀, hM₀⟩ := Planar.exists_bound_range (fun n => (f n).1) N₀
  filter_upwards [eventually_ge_atTop M₀, eventually_ge_atTop (f 0).1] with M hM hM'
  obtain ⟨m, hm, hm1, -⟩ := Planar.firstHit_spec hf hs hM'
  rw [hm]
  refine hN₀ m ?_
  by_contra hlt
  have := hM₀ m (by omega)
  omega

/-- Rays ending in disjoint slope cones are ordered. -/
theorem radialFrame_eventuallyBelow_of_slopeCone {f g : ℕ → ℤ × ℤ}
    (hf : Planar.IsRay Planar.squareLattice f) (hg : Planar.IsRay Planar.squareLattice g)
    {a b c d : ℝ} (hbc : b < c) (h1 : ∀ᶠ n in atTop, f n ∈ Planar.slopeCone a b)
    (h2 : ∀ᶠ n in atTop, g n ∈ Planar.slopeCone c d) : Planar.EventuallyBelow f g := by
  have hfs := Planar.tendsto_fst_of_eventually_mem_slopeCone hf.injective h1
  have hgs := Planar.tendsto_fst_of_eventually_mem_slopeCone hg.injective h2
  filter_upwards [radialFrame_eventually_firstHit hf.adj hfs h1,
    radialFrame_eventually_firstHit hg.adj hgs h2,
    eventually_ge_atTop (f 0).1, eventually_ge_atTop (g 0).1] with M hfM hgM hM1 hM2
  obtain ⟨m, hm, hm1, -⟩ := Planar.firstHit_spec hf.adj hfs hM1
  obtain ⟨m', hm', hm1', -⟩ := Planar.firstHit_spec hg.adj hgs hM2
  rw [hm] at hfM ⊢
  rw [hm'] at hgM ⊢
  obtain ⟨hs, -, hb⟩ := hfM
  obtain ⟨-, hc, -⟩ := hgM
  rw [hm1] at hs hb
  rw [hm1'] at hc
  have hs' : (0 : ℝ) < M := by exact_mod_cast hs
  have : ((f m).2 : ℝ) < (g m').2 := by nlinarith
  exact_mod_cast this

/-- The V-line has the far points between its cones on its right and the far points outside the
span of its cones on its left, and meets each column finitely often. -/
theorem radialFrame_sides {m : ℤ → ℤ × ℤ} (hm : Planar.IsLine Planar.squareLattice m)
    {θ₁ θ₂ θ₃ θ₄ : ℝ} (h12 : θ₁ ≤ θ₂) (h23 : θ₂ < θ₃) (h34 : θ₃ ≤ θ₄)
    (hlo : ∀ᶠ k in atBot, m k ∈ Planar.slopeCone θ₁ θ₂)
    (hhi : ∀ᶠ k in atTop, m k ∈ Planar.slopeCone θ₃ θ₄) :
    Planar.ColumnFinite m ∧
      (∃ R : ℤ, ∀ z : ℤ × ℤ, R ≤ z.1 → θ₂ * z.1 < z.2 → (z.2 : ℝ) < θ₃ * z.1 →
        Planar.IsRightOf m z) ∧
      (∃ R : ℤ, ∀ z : ℤ × ℤ, R ≤ |z.1| + |z.2| → z ∉ Planar.slopeCone θ₁ θ₄ →
        Planar.IsLeftOf m z) := by
  have hrayneg : Planar.IsRay Planar.squareLattice (fun n : ℕ => m (-(n : ℤ))) := by
    refine ⟨fun n => ?_, fun a b hab => ?_⟩
    · have := hm.adj (-((n : ℤ) + 1))
      rw [show -((n : ℤ) + 1) + 1 = -(n : ℤ) by ring] at this
      push_cast
      exact this.symm
    · have := hm.injective hab
      omega
  have hraypos : Planar.IsRay Planar.squareLattice (fun n : ℕ => m (n : ℤ)) := by
    refine ⟨fun n => by push_cast; exact hm.adj n, fun a b hab => ?_⟩
    have := hm.injective hab
    omega
  have hneg : ∀ᶠ n : ℕ in atTop, m (-(n : ℤ)) ∈ Planar.slopeCone θ₁ θ₂ := by
    obtain ⟨a, ha⟩ := eventually_atBot.1 hlo
    exact eventually_atTop.2 ⟨(-a).toNat, fun n hn => ha _ (by omega)⟩
  have hpos : ∀ᶠ n : ℕ in atTop, m (n : ℤ) ∈ Planar.slopeCone θ₃ θ₄ := by
    obtain ⟨a, ha⟩ := eventually_atTop.1 hhi
    exact eventually_atTop.2 ⟨a.toNat, fun n hn => ha _ (by omega)⟩
  have hcf := Planar.columnFinite_of_tendsto
    (Planar.tendsto_fst_of_eventually_mem_slopeCone hrayneg.injective hneg)
    (Planar.tendsto_fst_of_eventually_mem_slopeCone hraypos.injective hpos)
  refine ⟨hcf, Planar.exists_isRightOf_of_slopeCone hm hlo hhi, ?_⟩
  have hlo' : ∀ᶠ k in atBot, m k ∈ Planar.slopeCone θ₁ θ₄ :=
    hlo.mono fun k hk => radialFrame_slopeCone_mono le_rfl (by linarith) hk
  have hhi' : ∀ᶠ k in atTop, m k ∈ Planar.slopeCone θ₁ θ₄ :=
    hhi.mono fun k hk => radialFrame_slopeCone_mono (by linarith) le_rfl hk
  exact Planar.exists_isLeftOf_of_slopeCone hm hlo' hhi'
    (radialFrame_eventuallyBelow_of_slopeCone hrayneg hraypos h23 hneg hpos)

theorem radialFrame_isRightOf_add {ℓ : ℤ → ℤ × ℤ} {z v : ℤ × ℤ} (h : Planar.IsRightOf ℓ z) :
    Planar.IsRightOf (fun n => ℓ n + v) (z + v) := by
  obtain ⟨n, y, ⟨h1, h2, h3⟩, p, hp⟩ := h
  obtain ⟨q, hq⟩ := Planar.exists_walk_map_avoid (f := fun x => x + v) (Planar.translateHom v) rfl
    (add_left_injective v) (ℓ' := fun n => ℓ n + v) rfl p hp
  refine ⟨n, y + v, ⟨Planar.squareLattice_adj_add_iff.2 h1, ?_, ?_⟩, q, hq⟩
  · exact Planar.notMem_range_map (f := fun x => x + v) (add_left_injective v) h2
  · simpa only [add_sub_add_right_eq_sub] using h3

/-- The direction of the order of the slopes: `u = s q_a + t q_b` lies strictly between them. -/
theorem radialFrame_bracket {xa ya xb yb s t : ℝ} (hxa : 0 < xa) (hxb : 0 < xb)
    (hdet : 0 < xa * yb - ya * xb) (hs : 0 < s) (ht : 0 < t) :
    ya / xa < (s * ya + t * yb) / (s * xa + t * xb) ∧
      (s * ya + t * yb) / (s * xa + t * xb) < yb / xb := by
  have hU : 0 < s * xa + t * xb := by positivity
  constructor
  · rw [div_lt_div_iff₀ hxa hU]; nlinarith [mul_pos ht hdet]
  · rw [div_lt_div_iff₀ hU hxb]; nlinarith [mul_pos hs hdet]

theorem radialFrame_toPlane_zero (z : ℤ × ℤ) : toPlane z 0 = (z.1 : ℝ) := by simp [toPlane]

theorem radialFrame_toPlane_one (z : ℤ × ℤ) : toPlane z 1 = (z.2 : ℝ) := by simp [toPlane]

/-- Coordinates of the normalized lattice point. -/
theorem radialFrame_unitDir_coords (z : ℤ × ℤ) (e : Plane) {ε : ℝ} (h : ‖unitDir z - e‖ < ε) :
    |‖toPlane z‖⁻¹ * (z.1 : ℝ) - e 0| < ε ∧ |‖toPlane z‖⁻¹ * (z.2 : ℝ) - e 1| < ε := by
  have h0 := PiLp.norm_apply_le (unitDir z - e) 0
  have h1 := PiLp.norm_apply_le (unitDir z - e) 1
  have e0 : (unitDir z - e) 0 = ‖toPlane z‖⁻¹ * (z.1 : ℝ) - e 0 := by
    rw [PiLp.sub_apply]
    show (‖toPlane z‖⁻¹ • toPlane z) 0 - e 0 = _
    rw [PiLp.smul_apply, smul_eq_mul, radialFrame_toPlane_zero]
  have e1 : (unitDir z - e) 1 = ‖toPlane z‖⁻¹ * (z.2 : ℝ) - e 1 := by
    rw [PiLp.sub_apply]
    show (‖toPlane z‖⁻¹ • toPlane z) 1 - e 1 = _
    rw [PiLp.smul_apply, smul_eq_mul, radialFrame_toPlane_one]
  rw [e0, Real.norm_eq_abs] at h0
  rw [e1, Real.norm_eq_abs] at h1
  exact ⟨lt_of_le_of_lt h0 h, lt_of_le_of_lt h1 h⟩

/-- The far-field estimate for the front point. -/
theorem radialFrame_right_arith {r x y U1 U2 θ₂ θ₃ ε : ℝ} (hr : 0 < r)
    (hε1 : ε ≤ U1 / 2) (hε2 : ε * (1 + |θ₂|) ≤ (U2 - θ₂ * U1) / 2)
    (hε3 : ε * (1 + |θ₃|) ≤ (θ₃ * U1 - U2) / 2) (hg₂ : 0 < U2 - θ₂ * U1)
    (hg₃ : 0 < θ₃ * U1 - U2) (ha : |r⁻¹ * x - U1| < ε) (hb : |r⁻¹ * y - U2| < ε) :
    θ₂ * x < y ∧ y < θ₃ * x ∧ r * (U1 / 2) ≤ x := by
  set a : ℝ := r⁻¹ * x with ha'
  set b : ℝ := r⁻¹ * y with hb'
  have hx : x = r * a := by rw [ha', mul_inv_cancel_left₀ hr.ne']
  have hy : y = r * b := by rw [hb', mul_inv_cancel_left₀ hr.ne']
  have ha2 := abs_lt.1 ha
  have hb2 := abs_lt.1 hb
  have h2 : |θ₂ * (a - U1)| ≤ |θ₂| * ε := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left ha.le (abs_nonneg _)
  have h3 : |θ₃ * (a - U1)| ≤ |θ₃| * ε := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left ha.le (abs_nonneg _)
  have h2' := abs_le.1 h2
  have h3' := abs_le.1 h3
  have hε0 : 0 < ε := lt_of_le_of_lt (abs_nonneg _) ha
  refine ⟨?_, ?_, ?_⟩
  · have : θ₂ * a < b := by nlinarith
    rw [hx, hy]; nlinarith
  · have : b < θ₃ * a := by nlinarith
    rw [hx, hy]; nlinarith
  · rw [hx]
    exact mul_le_mul_of_nonneg_left (by linarith) hr.le

end AhlbergHoffman.A2.Prescribed
