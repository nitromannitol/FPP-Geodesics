/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Topology.UniformSpace.Ascoli
public import Mathlib.Topology.UniformSpace.CompactConvergence
public import Mathlib.Topology.UniformSpace.CompleteSeparated
public import AhlbergHoffman.A2.Core

@[expose] public section

open scoped Topology
open Filter
open Set
open Topology
open scoped Uniformity UniformConvergence

namespace AhlbergHoffman.A2.PartB

def profileGrid (r n : ℕ) : Finset (ℤ × ℤ) :=
  let m : ℤ := ((r * n : ℕ) : ℤ)
  (Finset.Icc (-m) m).product (Finset.Icc (-m) m)

theorem profileGrid_nonempty (r n : ℕ) : (profileGrid r n).Nonempty := by
  refine ⟨(0, 0), ?_⟩
  simp [profileGrid]
  positivity

theorem profileGrid_coords {r n : ℕ} {z : ℤ × ℤ} (hz : z ∈ profileGrid r n) :
    |(z.1 : ℝ)| ≤ (r : ℝ) * n ∧ |(z.2 : ℝ)| ≤ (r : ℝ) * n := by
  simp [profileGrid] at hz
  constructor
  · rw [abs_le]
    constructor
    · have h := hz.1.1
      exact_mod_cast h
    · have h := hz.1.2
      exact_mod_cast h
  · rw [abs_le]
    constructor
    · have h := hz.2.1
      exact_mod_cast h
    · have h := hz.2.2
      exact_mod_cast h

theorem profileGrid_mem_of_coords {r n : ℕ} {z : ℤ × ℤ}
    (h1 : |(z.1 : ℝ)| ≤ (r : ℝ) * n) (h2 : |(z.2 : ℝ)| ≤ (r : ℝ) * n) :
    z ∈ profileGrid r n := by
  change z ∈ (Finset.Icc (-((r * n : ℕ) : ℤ)) ((r * n : ℕ) : ℤ) ×ˢ
    Finset.Icc (-((r * n : ℕ) : ℤ)) ((r * n : ℕ) : ℤ))
  rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  constructor
  · rw [abs_le] at h1
    constructor
    · exact_mod_cast h1.1
    · exact_mod_cast h1.2
  · rw [abs_le] at h2
    constructor
    · exact_mod_cast h2.1
    · exact_mod_cast h2.2

noncomputable def profileScaledPoint (n : ℕ) (z : ℤ × ℤ) : Plane :=
  (n : ℝ)⁻¹ • toPlane z

theorem profileScaledPoint_dist {n : ℕ} (hn : 0 < n) (z u : ℤ × ℤ) :
    dist (profileScaledPoint n z) (profileScaledPoint n u) =
      ‖toPlane (z - u)‖ / (n : ℝ) := by
  rw [dist_eq_norm]
  have hsub : profileScaledPoint n z - profileScaledPoint n u =
      (n : ℝ)⁻¹ • toPlane (z - u) := by
    simp [profileScaledPoint, R418.toPlane_sub, smul_sub]
  rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (Nat.cast_pos.mpr hn))]
  rw [div_eq_mul_inv]
  ring

theorem profileScaledPoint_norm {n : ℕ} (hn : 0 < n) (z : ℤ × ℤ) :
    ‖profileScaledPoint n z‖ = ‖toPlane z‖ / (n : ℝ) := by
  rw [profileScaledPoint, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (Nat.cast_pos.mpr hn)), div_eq_mul_inv]
  ring

noncomputable def profileFloorPoint (n : ℕ) (w : Plane) : ℤ × ℤ :=
  (⌊(n : ℝ) * w 0⌋, ⌊(n : ℝ) * w 1⌋)

theorem profileToPlane_pair_zero : toPlane (0, 0) = 0 := by
  change toPlane (0 : ℤ × ℤ) = 0
  exact Shape.toPlane_zero

theorem profileFloorPoint_error (n : ℕ) (w : Plane) :
    ‖toPlane (profileFloorPoint n w) - (n : ℝ) • w‖ ≤ 2 := by
  let e : Plane := toPlane (profileFloorPoint n w) - (n : ℝ) • w
  have h0 : |e 0| ≤ 1 := by
    dsimp [e]
    rw [Shape.toPlane_apply_zero]
    change |((⌊(n : ℝ) * w 0⌋ : ℤ) : ℝ) - (n : ℝ) * w 0| ≤ 1
    rw [abs_le]
    constructor <;> linarith [Int.floor_le ((n : ℝ) * w 0),
      Int.lt_floor_add_one ((n : ℝ) * w 0)]
  have h1 : |e 1| ≤ 1 := by
    dsimp [e]
    rw [Shape.toPlane_apply_one]
    change |((⌊(n : ℝ) * w 1⌋ : ℤ) : ℝ) - (n : ℝ) * w 1| ≤ 1
    rw [abs_le]
    constructor <;> linarith [Int.floor_le ((n : ℝ) * w 1),
      Int.lt_floor_add_one ((n : ℝ) * w 1)]
  have hs0 : (e 0) ^ 2 ≤ 1 := by rw [sq_le_one_iff_abs_le_one]; exact h0
  have hs1 : (e 1) ^ 2 ≤ 1 := by rw [sq_le_one_iff_abs_le_one]; exact h1
  have hs := Convex.norm_sq_eq e
  have hnorm : ‖e‖ ≤ 2 := by nlinarith [norm_nonneg e]
  simpa [e] using hnorm

theorem profileFloorPoint_norm_le {n : ℕ} (hn : 1 ≤ n) (w : Plane) :
    ‖toPlane (profileFloorPoint n w)‖ ≤
      ((Nat.ceil ‖w‖ + 2 : ℕ) : ℝ) * n := by
  have htriangle : ‖toPlane (profileFloorPoint n w)‖ ≤
      ‖toPlane (profileFloorPoint n w) - (n : ℝ) • w‖ + ‖(n : ℝ) • w‖ := by
    calc
      ‖toPlane (profileFloorPoint n w)‖ =
          ‖(toPlane (profileFloorPoint n w) - (n : ℝ) • w) + (n : ℝ) • w‖ := by
            congr 1
            abel
      _ ≤ _ := norm_add_le _ _
  have hnR : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hceil : ‖w‖ ≤ (Nat.ceil ‖w‖ : ℝ) := Nat.le_ceil _
  have hbound : ‖toPlane (profileFloorPoint n w)‖ ≤ 2 + (n : ℝ) * ‖w‖ := by
    calc
      ‖toPlane (profileFloorPoint n w)‖ ≤
          ‖toPlane (profileFloorPoint n w) - (n : ℝ) • w‖ + ‖(n : ℝ) • w‖ := htriangle
      _ ≤ 2 + (n : ℝ) * ‖w‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg n)]
        exact add_le_add (profileFloorPoint_error n w) le_rfl
  push_cast
  have hnormmul := mul_le_mul_of_nonneg_left hceil (Nat.cast_nonneg n)
  nlinarith [hnormmul, hnR]

theorem profileFloorPoint_coord_bound {n r : ℕ} (hn : 1 ≤ n) (w : Plane)
    (hr : Nat.ceil ‖w‖ + 2 ≤ r) :
    |((profileFloorPoint n w).1 : ℝ)| ≤ (r : ℝ) * n ∧
      |((profileFloorPoint n w).2 : ℝ)| ≤ (r : ℝ) * n := by
  have hrR : ((Nat.ceil ‖w‖ + 2 : ℕ) : ℝ) ≤ r := by exact_mod_cast hr
  have hnorm : ‖toPlane (profileFloorPoint n w)‖ ≤ (r : ℝ) * n :=
    (profileFloorPoint_norm_le hn w).trans
      (mul_le_mul_of_nonneg_right hrR (Nat.cast_nonneg _))
  exact ⟨(Shape.abs_fst_le_norm_toPlane _).trans hnorm,
    (Shape.abs_snd_le_norm_toPlane _).trans hnorm⟩

theorem profileScaledFloorPoint_error {n : ℕ} (hn : 0 < n) (w : Plane) :
    dist (profileScaledPoint n (profileFloorPoint n w)) w ≤ 2 / (n : ℝ) := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have hw : w = (n : ℝ)⁻¹ • ((n : ℝ) • w) := by
    rw [smul_smul, inv_mul_cancel₀ hnR, one_smul]
  have hsub : profileScaledPoint n (profileFloorPoint n w) - w =
      (n : ℝ)⁻¹ • (toPlane (profileFloorPoint n w) - (n : ℝ) • w) := by
    change (n : ℝ)⁻¹ • toPlane (profileFloorPoint n w) - w = _
    calc
      _ = (n : ℝ)⁻¹ • toPlane (profileFloorPoint n w) -
          (n : ℝ)⁻¹ • ((n : ℝ) • w) := congrArg
            (fun y : Plane => (n : ℝ)⁻¹ • toPlane (profileFloorPoint n w) - y) hw
      _ = (n : ℝ)⁻¹ • (toPlane (profileFloorPoint n w) - (n : ℝ) • w) := by
            rw [← smul_sub]
  rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (Nat.cast_pos.mpr hn))]
  calc
    (n : ℝ)⁻¹ * ‖toPlane (profileFloorPoint n w) - (n : ℝ) • w‖ ≤
        (n : ℝ)⁻¹ * 2 := mul_le_mul_of_nonneg_left (profileFloorPoint_error n w)
          (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = 2 / (n : ℝ) := by rw [div_eq_mul_inv]; ring

theorem profileScaledFloorPoint_tendsto {n : ℕ → ℕ} (hn : StrictMono n) (w : Plane) :
    Tendsto (fun k => profileScaledPoint (n k) (profileFloorPoint (n k) w))
      atTop (𝓝 w) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let N : ℕ := ⌈2 / ε⌉₊ + 1
  have hN : 2 / ε < (N : ℝ) := by
    dsimp [N]
    exact (Nat.le_ceil _).trans_lt (by exact_mod_cast Nat.lt_add_one _)
  have hev : ∀ᶠ k : ℕ in atTop, N ≤ n k :=
    hn.tendsto_atTop.eventually (eventually_ge_atTop N)
  have hpos : ∀ᶠ k : ℕ in atTop, 0 < n k :=
    hn.tendsto_atTop.eventually (eventually_gt_atTop 0)
  filter_upwards [hev, hpos] with k hk hp
  have hnk : (N : ℝ) ≤ (n k : ℝ) := by exact_mod_cast hk
  have hsmall : 2 / (n k : ℝ) < ε := by
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hp)]
    calc
      2 = (2 / ε) * ε := by field_simp [ne_of_gt hε]
      _ < (N : ℝ) * ε := mul_lt_mul_of_pos_right hN hε
      _ ≤ (n k : ℝ) * ε := mul_le_mul_of_nonneg_right hnk hε.le
      _ = ε * (n k : ℝ) := by ring
  exact (profileScaledFloorPoint_error hp w).trans_lt hsmall

theorem profile_increment_of_lattice_bounds {a b : Plane →L[ℝ] ℝ}
    (B : ℤ × ℤ → ℤ × ℤ → ℝ) (n : ℕ → ℕ) (hn : StrictMono n)
    (q : Plane → ℝ) (hq : Continuous q)
    (hadd : ∀ x y z, B x z = B x y + B y z)
    (hconv : ∀ R ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, ∀ z : ℤ × ℤ,
      ‖toPlane z‖ ≤ R * n k →
        |B 0 z / (n k : ℝ) - q ((n k : ℝ)⁻¹ • toPlane z)| ≤ ε)
    (hseg : ∀ r : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop,
      ∀ z u : ℤ × ℤ,
        (|(z.1 : ℝ)| ≤ (r : ℝ) * n k ∧ |(z.2 : ℝ)| ≤ (r : ℝ) * n k) →
        (|(u.1 : ℝ)| ≤ (r : ℝ) * n k ∧ |(u.2 : ℝ)| ≤ (r : ℝ) * n k) →
          min (a (toPlane (u - z))) (b (toPlane (u - z))) - ε * n k ≤ B z u ∧
            B z u ≤ max (a (toPlane (u - z))) (b (toPlane (u - z))) + ε * n k) :
    ∀ v w : Plane,
      min (a (v - w)) (b (v - w)) ≤ q v - q w ∧
        q v - q w ≤ max (a (v - w)) (b (v - w)) := by
  have hnpos : ∀ᶠ k : ℕ in atTop, 1 ≤ n k :=
    hn.tendsto_atTop.eventually (eventually_ge_atTop 1)
  intro v w
  have hvalue (x : Plane) :
      Tendsto (fun k => B 0 (profileFloorPoint (n k) x) / (n k : ℝ))
        atTop (𝓝 (q x)) := by
    let C : ℕ := Nat.ceil ‖x‖ + 2
    have hcoord : ∀ᶠ k : ℕ in atTop,
        ‖toPlane (profileFloorPoint (n k) x)‖ ≤ (C : ℝ) * n k := by
      filter_upwards [hnpos] with k hk
      simpa [C] using profileFloorPoint_norm_le hk x
    have hpoint := hq.tendsto x |>.comp (profileScaledFloorPoint_tendsto hn x)
    refine Metric.tendsto_nhds.2 ?_
    intro ε hε
    have hdata' := hconv (C : ℝ) (ε / 2) (by positivity)
    have hpoint' := (Metric.tendsto_nhds.mp hpoint) (ε / 2) (by positivity)
    filter_upwards [hdata', hcoord, hpoint'] with k hdk hck hpk
    have hdz := hdk (profileFloorPoint (n k) x) hck
    have hdz' : |B 0 (profileFloorPoint (n k) x) / (n k : ℝ) -
        q (profileScaledPoint (n k) (profileFloorPoint (n k) x))| ≤ ε / 2 := by
      simpa [profileScaledPoint] using hdz
    calc
      dist (B 0 (profileFloorPoint (n k) x) / (n k : ℝ)) (q x) =
          |B 0 (profileFloorPoint (n k) x) / (n k : ℝ) - q x| := by rw [Real.dist_eq]
      _ ≤ |B 0 (profileFloorPoint (n k) x) / (n k : ℝ) -
            q (profileScaledPoint (n k) (profileFloorPoint (n k) x))| +
          |q (profileScaledPoint (n k) (profileFloorPoint (n k) x)) - q x| :=
            abs_sub_le _ _ _
      _ ≤ ε / 2 + |q (profileScaledPoint (n k) (profileFloorPoint (n k) x)) - q x| :=
            by nlinarith [hdz']
      _ < ε / 2 + ε / 2 := by
            have hpk' : |q (profileScaledPoint (n k) (profileFloorPoint (n k) x)) - q x| < ε / 2 := by
              simpa [Real.dist_eq] using hpk
            nlinarith [hpk']
      _ = ε := by ring
  let z : ℕ → ℤ × ℤ := fun k => profileFloorPoint (n k) w
  let u : ℕ → ℤ × ℤ := fun k => profileFloorPoint (n k) v
  let Δ : ℕ → Plane := fun k =>
    profileScaledPoint (n k) (u k) - profileScaledPoint (n k) (z k)
  have hvlim : Tendsto (fun k => B 0 (u k) / (n k : ℝ)) atTop (𝓝 (q v)) := by
    simpa [u] using hvalue v
  have hwlim : Tendsto (fun k => B 0 (z k) / (n k : ℝ)) atTop (𝓝 (q w)) := by
    simpa [z] using hvalue w
  have hdataEq : (fun k => B (z k) (u k) / (n k : ℝ)) =
      (fun k => B 0 (u k) / (n k : ℝ) - B 0 (z k) / (n k : ℝ)) := by
    funext k
    have had := hadd 0 (z k) (u k)
    have hnum : B (z k) (u k) = B 0 (u k) - B 0 (z k) := by linarith
    rw [hnum, sub_div]
  have hdataLim : Tendsto (fun k => B (z k) (u k) / (n k : ℝ)) atTop
      (𝓝 (q v - q w)) := by
    rw [hdataEq]
    exact hvlim.sub hwlim
  have hΔlim : Tendsto Δ atTop (𝓝 (v - w)) := by
    dsimp [Δ]
    exact (profileScaledFloorPoint_tendsto hn v).sub
      (profileScaledFloorPoint_tendsto hn w)
  have hAlim : Tendsto (fun k => a (Δ k)) atTop (𝓝 (a (v - w))) :=
    (a.continuous.tendsto (v - w)).comp hΔlim
  have hBlim : Tendsto (fun k => b (Δ k)) atTop (𝓝 (b (v - w))) :=
    (b.continuous.tendsto (v - w)).comp hΔlim
  have hvec (k : ℕ) : Δ k = (n k : ℝ)⁻¹ • toPlane (u k - z k) := by
    dsimp [Δ, u, z]
    simp [profileScaledPoint, R418.toPlane_sub, smul_sub]
  have hAraw (k : ℕ) : a (Δ k) = a (toPlane (u k - z k)) / (n k : ℝ) := by
    rw [hvec k, map_smul, smul_eq_mul, div_eq_mul_inv]
    ring
  have hBraw (k : ℕ) : b (Δ k) = b (toPlane (u k - z k)) / (n k : ℝ) := by
    rw [hvec k, map_smul, smul_eq_mul, div_eq_mul_inv]
    ring
  let r : ℕ := max (Nat.ceil ‖v‖ + 2) (Nat.ceil ‖w‖ + 2)
  have hrU : Nat.ceil ‖v‖ + 2 ≤ r := by dsimp [r]; exact Nat.le_max_left _ _
  have hrZ : Nat.ceil ‖w‖ + 2 ≤ r := by dsimp [r]; exact Nat.le_max_right _ _
  have hcoordsU : ∀ᶠ k : ℕ in atTop,
      (|( (u k).1 : ℝ)| ≤ (r : ℝ) * n k ∧ |((u k).2 : ℝ)| ≤ (r : ℝ) * n k) := by
    filter_upwards [hnpos] with k hk
    simpa [u] using profileFloorPoint_coord_bound hk v hrU
  have hcoordsZ : ∀ᶠ k : ℕ in atTop,
      (|( (z k).1 : ℝ)| ≤ (r : ℝ) * n k ∧ |((z k).2 : ℝ)| ≤ (r : ℝ) * n k) := by
    filter_upwards [hnpos] with k hk
    simpa [z] using profileFloorPoint_coord_bound hk w hrZ
  constructor
  · by_contra hnot
    have hstrict : q v - q w < min (a (v - w)) (b (v - w)) := lt_of_not_ge hnot
    let δ : ℝ := (min (a (v - w)) (b (v - w)) - (q v - q w)) / 2
    have hδ : 0 < δ := by dsimp [δ]; linarith
    have hsegEvent := hseg r δ hδ
    have hleft : ∀ᶠ k : ℕ in atTop,
        min (a (Δ k)) (b (Δ k)) - δ ≤ B (z k) (u k) / (n k : ℝ) := by
      filter_upwards [hsegEvent, hnpos, hcoordsZ, hcoordsU] with k hs hp hcz hcu
      have hraw := (hs (z k) (u k) hcz hcu).1
      have hpR : 0 < (n k : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hp)
      have hEq : (min (a (Δ k)) (b (Δ k)) - δ) * (n k : ℝ) =
          min (a (toPlane (u k - z k))) (b (toPlane (u k - z k))) -
            δ * (n k : ℝ) := by
        rw [sub_mul, hAraw, hBraw]
        have hminEq := min_div_div_right (le_of_lt hpR)
          (a (toPlane (u k - z k))) (b (toPlane (u k - z k)))
        calc
          min (a (toPlane (u k - z k)) / (n k : ℝ))
              (b (toPlane (u k - z k)) / (n k : ℝ)) * (n k : ℝ) - δ * (n k : ℝ) =
              (min (a (toPlane (u k - z k))) (b (toPlane (u k - z k))) /
              (n k : ℝ)) * (n k : ℝ) - δ * (n k : ℝ) := by rw [hminEq]
          _ = _ := by field_simp [ne_of_gt hpR]
      rw [le_div_iff₀ hpR, hEq]
      exact hraw
    have hminLim : Tendsto (fun k => min (a (Δ k)) (b (Δ k))) atTop
        (𝓝 (min (a (v - w)) (b (v - w)))) := hAlim.min hBlim
    have hleftLim : Tendsto (fun k => min (a (Δ k)) (b (Δ k)) - δ) atTop
        (𝓝 (min (a (v - w)) (b (v - w)) - δ)) := by
      simpa using hminLim.sub (tendsto_const_nhds : Tendsto (fun _ : ℕ => δ) atTop (𝓝 δ))
    have hlim := le_of_tendsto_of_tendsto hleftLim hdataLim hleft
    dsimp [δ] at hlim
    linarith
  · by_contra hnot
    have hstrict : max (a (v - w)) (b (v - w)) < q v - q w := lt_of_not_ge hnot
    let δ : ℝ := (q v - q w - max (a (v - w)) (b (v - w))) / 2
    have hδ : 0 < δ := by dsimp [δ]; linarith
    have hsegEvent := hseg r δ hδ
    have hright : ∀ᶠ k : ℕ in atTop,
        B (z k) (u k) / (n k : ℝ) ≤ max (a (Δ k)) (b (Δ k)) + δ := by
      filter_upwards [hsegEvent, hnpos, hcoordsZ, hcoordsU] with k hs hp hcz hcu
      have hraw := (hs (z k) (u k) hcz hcu).2
      have hpR : 0 < (n k : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hp)
      have hEq : (max (a (Δ k)) (b (Δ k)) + δ) * (n k : ℝ) =
          max (a (toPlane (u k - z k))) (b (toPlane (u k - z k))) +
            δ * (n k : ℝ) := by
        rw [add_mul, hAraw, hBraw]
        have hmaxEq := max_div_div_right (le_of_lt hpR)
          (a (toPlane (u k - z k))) (b (toPlane (u k - z k)))
        calc
          max (a (toPlane (u k - z k)) / (n k : ℝ))
              (b (toPlane (u k - z k)) / (n k : ℝ)) * (n k : ℝ) + δ * (n k : ℝ) =
              (max (a (toPlane (u k - z k))) (b (toPlane (u k - z k))) /
              (n k : ℝ)) * (n k : ℝ) + δ * (n k : ℝ) := by rw [hmaxEq]
          _ = _ := by field_simp [ne_of_gt hpR]
      rw [div_le_iff₀ hpR, hEq]
      exact hraw
    have hmaxLim : Tendsto (fun k => max (a (Δ k)) (b (Δ k))) atTop
        (𝓝 (max (a (v - w)) (b (v - w)))) := hAlim.max hBlim
    have hrightLim : Tendsto (fun k => max (a (Δ k)) (b (Δ k)) + δ) atTop
        (𝓝 (max (a (v - w)) (b (v - w)) + δ)) := by
      simpa using hmaxLim.add (tendsto_const_nhds : Tendsto (fun _ : ℕ => δ) atTop (𝓝 δ))
    have hlim := le_of_tendsto_of_tendsto hdataLim hrightLim hright
    dsimp [δ] at hlim
    linarith

noncomputable def profileSubseq (N : ℕ → ℕ) : ℕ → ℕ
  | 0 => max (N 0) 1
  | k + 1 => max (N (k + 1)) (profileSubseq N k + 1)

theorem profileSubseq_strictMono (N : ℕ → ℕ) : StrictMono (profileSubseq N) := by
  apply strictMono_nat_of_lt_succ
  intro k
  simp only [profileSubseq]
  exact lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right _ _)

theorem profileSubseq_ge (N : ℕ → ℕ) (k : ℕ) : N k ≤ profileSubseq N k := by
  cases k with
  | zero => exact le_max_left _ _
  | succ k => exact le_max_left _ _

theorem profileSubseq_pos (N : ℕ → ℕ) (k : ℕ) : 0 < profileSubseq N k := by
  cases k with
  | zero => exact lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
  | succ k => exact lt_of_lt_of_le (Nat.zero_lt_succ _) (le_max_right _ _)

noncomputable def finiteMcShane {α ι : Type*} [PseudoMetricSpace α]
    (s : Finset ι) (hs : s.Nonempty) (p : ι → α) (v : ι → ℝ) (K : NNReal) : α → ℝ :=
  fun x => s.inf' hs (fun i => v i + (K : ℝ) * dist (p i) x)

theorem lipschitz_finiteMcShane {α ι : Type*} [PseudoMetricSpace α]
    (s : Finset ι) (hs : s.Nonempty) (p : ι → α) (v : ι → ℝ) (K : NNReal) :
    LipschitzWith K (finiteMcShane s hs p v K) := by
  refine LipschitzWith.of_le_add_mul K fun x y => ?_
  obtain ⟨i, hi, hiy⟩ := s.exists_mem_eq_inf' hs (fun i => v i + (K : ℝ) * dist (p i) y)
  calc
    finiteMcShane s hs p v K x ≤ v i + (K : ℝ) * dist (p i) x :=
      Finset.inf'_le _ hi
    _ ≤ v i + (K : ℝ) * dist (p i) y + (K : ℝ) * dist x y := by
      have htri : dist (p i) x ≤ dist (p i) y + dist y x := dist_triangle _ _ _
      have hK : 0 ≤ (K : ℝ) := K.2
      rw [dist_comm y x] at htri
      nlinarith [mul_le_mul_of_nonneg_left htri hK]
    _ = finiteMcShane s hs p v K y + (K : ℝ) * dist x y := by
      change (v i + (K : ℝ) * dist (p i) y) + (K : ℝ) * dist x y =
        (s.inf' hs (fun j => v j + (K : ℝ) * dist (p j) y)) + (K : ℝ) * dist x y
      rw [← hiy]

theorem finiteMcShane_close {α ι : Type*} [PseudoMetricSpace α]
    (s : Finset ι) (hs : s.Nonempty) (p : ι → α) (v : ι → ℝ) (K : NNReal)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hmod : ∀ i j, i ∈ s → j ∈ s →
      |v i - v j| ≤ (K : ℝ) * dist (p i) (p j) + δ) :
    ∀ i, i ∈ s → |finiteMcShane s hs p v K (p i) - v i| ≤ δ := by
  intro i hi
  have hlow : v i - δ ≤ finiteMcShane s hs p v K (p i) := by
    unfold finiteMcShane
    apply Finset.le_inf'
    intro j hj
    have hm := hmod j i hj hi
    have h := (abs_le.mp hm).1
    linarith
  have hupp : finiteMcShane s hs p v K (p i) ≤ v i := by
    unfold finiteMcShane
    calc
      s.inf' hs (fun j => v j + (K : ℝ) * dist (p j) (p i)) ≤
          v i + (K : ℝ) * dist (p i) (p i) := Finset.inf'_le _ hi
      _ = v i := by simp
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem exists_locally_uniform_subseq_of_lipschitz
    (F : ℕ → C(Plane, ℝ)) (K : NNReal)
    (hF : ∀ n, LipschitzWith K (F n)) (h0 : ∀ n, F n 0 = 0) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ q : Plane → ℝ, Continuous q ∧
      ∀ R ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, ∀ w : Plane,
        ‖w‖ ≤ R → |F (φ k) w - q w| ≤ ε := by
  classical
  let S : Set C(Plane, ℝ) := Set.range F
  let G : ℕ → Plane → ℝ := fun n w => F n w
  have hEqFam : UniformEquicontinuous G :=
    Metric.uniformEquicontinuous_of_continuity_modulus
      (fun r : ℝ => (K : ℝ) * r)
      (by
        have hid : Tendsto id (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := continuousAt_id.tendsto
        simpa using (tendsto_const_nhds.mul hid)) G (by
        intro x y n
        simpa [G] using (hF n).dist_le_mul x y)
  have hEq : ∀ T : Set Plane, IsCompact T →
      EquicontinuousOn ((↑) : S → Plane → ℝ) T := by
    intro T hT
    have hEqOn : EquicontinuousOn G T :=
      hEqFam.equicontinuous.equicontinuousOn T
    let rep : S → ℕ := fun f => Classical.choose f.property
    have hrep : ∀ f : S, F (rep f) = f := fun f => Classical.choose_spec f.property
    have hComp := hEqOn.comp rep
    have hEqComp : (fun f : S => fun w : Plane => G (rep f) w) =
        ((↑) : S → Plane → ℝ) := by
      funext f w
      simp [G, hrep]
    change EquicontinuousOn (fun f : S => fun w : Plane => G (rep f) w) T at hComp
    rw [hEqComp] at hComp
    exact hComp
  have hPoint : ∀ T : Set Plane, IsCompact T → ∀ x ∈ T,
      ∃ Q : Set ℝ, IsCompact Q ∧ ∀ f ∈ S, f x ∈ Q := by
    intro T hT x hx
    refine ⟨Metric.closedBall 0 ((K : ℝ) * ‖x‖), isCompact_closedBall 0 _, ?_⟩
    intro f hf
    obtain ⟨n, rfl⟩ := hf
    have hn := (hF n).dist_le_mul x 0
    rw [h0 n, Real.dist_eq, dist_zero_right] at hn
    exact Metric.mem_closedBall.mpr hn
  have hcover : ⋃₀ {T : Set Plane | IsCompact T} = Set.univ := by
    ext x
    constructor
    · intro _
      trivial
    · intro _
      rw [Set.mem_sUnion]
      exact ⟨{x}, isCompact_singleton, Set.mem_singleton x⟩
  let : T2Space (Plane →ᵤ[{T : Set Plane | IsCompact T}] ℝ) :=
    UniformOnFun.t2Space_of_covering hcover
  have hEmb : Topology.IsClosedEmbedding
      (UniformOnFun.ofFun {T : Set Plane | IsCompact T} ∘
        (ContinuousMap.toFun : C(Plane, ℝ) → Plane → ℝ)) := by
    exact ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isClosedEmbedding
  have hcomp : IsCompact (closure S) :=
    ArzelaAscoli.isCompact_closure_of_isClosedEmbedding
      (fun T hT => hT) hEmb hEq hPoint
  obtain ⟨qC, hqC, φ, hφ, hφtend⟩ := hcomp.tendsto_subseq
    (fun n => subset_closure ⟨n, rfl⟩)
  refine ⟨φ, hφ, qC, qC.continuous, ?_⟩
  intro R ε hε
  have hloc := (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp hφtend)
    (Metric.closedBall (0 : Plane) R) (isCompact_closedBall 0 R)
  have hu : {p : ℝ × ℝ | dist p.1 p.2 < ε} ∈ 𝓤 ℝ := by
    rw [Metric.mem_uniformity_dist]
    exact ⟨ε, hε, fun _ _ h => h⟩
  have hevent := hloc _ hu
  filter_upwards [hevent] with k hk
  intro w hw
  have hw' : w ∈ Metric.closedBall (0 : Plane) R := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hw
  have hpair := hk w hw'
  have hdist : dist (qC w) (F (φ k) w) < ε := Set.mem_ofPred.mp hpair
  have habs : |F (φ k) w - qC w| < ε := by
    simpa only [Real.dist_eq, abs_sub_comm] using hdist
  exact le_of_lt habs

theorem profile_of_increment_bounds {a b : Plane →L[ℝ] ℝ} (hab : a ≠ b)
    {q : Plane → ℝ} (hq0 : q 0 = 0)
    (hinc : ∀ v w : Plane,
      min (a (v - w)) (b (v - w)) ≤ q v - q w ∧
        q v - q w ≤ max (a (v - w)) (b (v - w))) :
    ∃ f : ℝ → ℝ, f 0 = 0 ∧ Monotone f ∧ LipschitzWith 1 f ∧
      ∀ w : Plane, q w = a w + f (b w - a w) := by
  let d : Plane →L[ℝ] ℝ := b - a
  have hd : d ≠ 0 := sub_ne_zero.mpr hab.symm
  have hex : ∃ x : Plane, d x ≠ 0 := by
    by_contra h
    push Not at h
    apply hd
    ext x
    exact h x
  obtain ⟨e₀, he₀⟩ := hex
  let e : Plane := (d e₀)⁻¹ • e₀
  have hde : d e = 1 := by
    simp [e, he₀]
  let h : Plane → ℝ := fun w => q w - a w
  have hinc' : ∀ v w : Plane,
      min 0 (d (v - w)) ≤ h v - h w ∧ h v - h w ≤ max 0 (d (v - w)) := by
    intro v w
    set A : ℝ := a (v - w)
    set D : ℝ := d (v - w)
    have hb : b (v - w) = A + D := by
      dsimp [A, D, d]
      simp
    have hh : h v - h w = (q v - q w) - A := by
      dsimp [h, A]
      rw [map_sub]
      ring
    have hi := hinc v w
    rw [hb] at hi
    rw [hh]
    have hA : a (v - w) = A := rfl
    rw [hA] at hi
    by_cases hD : D ≤ 0
    · have hmin₁ : min A (A + D) = A + D := min_eq_right (by linarith)
      have hmax₁ : max A (A + D) = A := max_eq_left (by linarith)
      rw [hmin₁, hmax₁] at hi
      simp only [min_eq_right hD, max_eq_left hD]
      constructor <;> linarith
    · have hD' : 0 ≤ D := le_of_not_ge hD
      have hmin₁ : min A (A + D) = A := min_eq_left (by linarith)
      have hmax₁ : max A (A + D) = A + D := max_eq_right (by linarith)
      rw [hmin₁, hmax₁] at hi
      simp only [min_eq_left hD', max_eq_right hD']
      constructor <;> linarith
  have hfiber : ∀ v w : Plane, d v = d w → h v = h w := by
    intro v w hvw
    have hz := hinc' v w
    have hzero : d (v - w) = 0 := by rw [map_sub, hvw, sub_self]
    simp [hzero] at hz
    linarith [hz.1, hz.2]
  let f : ℝ → ℝ := fun t => h (t • e)
  have hf0 : f 0 = 0 := by
    simp [f, h, hq0]
  have hfdiff : ∀ s t : ℝ, s ≤ t → 0 ≤ f t - f s ∧ f t - f s ≤ t - s := by
    intro s t hst
    have hi := hinc' (t • e) (s • e)
    have hdif : d (t • e - s • e) = t - s := by
      simp [map_sub, map_smul, hde]
    rw [hdif] at hi
    have hcalc : h (t • e) - h (s • e) = f t - f s := rfl
    rw [hcalc] at hi
    rw [min_eq_left (sub_nonneg.mpr hst), max_eq_right (sub_nonneg.mpr hst)] at hi
    exact ⟨hi.1, hi.2⟩
  have hfmono : Monotone f := by
    intro s t hst
    linarith [(hfdiff s t hst).1]
  have habs : ∀ s t : ℝ, |f s - f t| ≤ |s - t| := by
    intro s t
    rcases le_total s t with hst | hts
    · have h := hfdiff s t hst
      rw [abs_of_nonpos (sub_nonpos.mpr (hfmono hst)),
        abs_of_nonpos (sub_nonpos.mpr hst)]
      linarith [h.2]
    · have h := hfdiff t s hts
      rw [abs_of_nonneg (sub_nonneg.mpr (hfmono hts)),
        abs_of_nonneg (sub_nonneg.mpr hts)]
      linarith [h.2]
  have hflipschitz : LipschitzWith 1 f := by
    refine LipschitzWith.of_dist_le_mul fun s t => ?_
    simpa [Real.dist_eq, NNReal.coe_one] using habs s t
  refine ⟨f, hf0, hfmono, hflipschitz, ?_⟩
  intro w
  have hkernel : d (w - (d w) • e) = 0 := by
    simp [map_sub, map_smul, hde]
  have heqD : d w = d ((d w) • e) := by
    rw [map_sub] at hkernel
    linarith
  have heq := hfiber w ((d w) • e) heqD
  have hfval : f (d w) = h ((d w) • e) := rfl
  change q w - a w = f (d w) at heq
  have hdw : d w = b w - a w := by simp [d]
  rw [← hdw]
  linarith

end AhlbergHoffman.A2.PartB
