/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.UnitDir
public import AhlbergHoffman.Statements.ToPlane
public import AhlbergHoffman.Ordinary.Core.Terminal
public import AhlbergHoffman.Ordinary.Obligations.SingleDecrease.EventuallyToContactIff
import AhlbergHoffman.Infra.Shape.Theorem
import AhlbergHoffman.Infra.Shape.Unique
import AhlbergHoffman.R418.Trap.Shift
import AhlbergHoffman.R418.Basic.Plane

/-!
# Prefix limits have slope `f`: geometry of lattice points and terminal sequences

Source: Part I, Section 9 (the vertices of a prefix limit tend to K by (7.5);
by §7 its slope is f).

Elementary facts used to feed an injective ray, and terminals tending to a compact set of directions, into the
directions theorem (7.5):

* `tendsto_norm_of_injective`, `tendsto_norm_succ_sub`, `exists_norm_le_mul`: an injective path based at `x` has
  `|g (n+1) - x| → ∞` and `|x| ≤ C |g (n+1) - x|`;
* `mapClusterPt_unitDir_succ_sub`: every accumulation direction of `g` is an accumulation direction of
  `(g (n+1) - x) / |g (n+1) - x|`;
* `dir_nonempty_of_injective`: an injective path has an accumulation direction;
* `exists_seq_toContact`: terminals chosen in prescribed eventual sets, tending to `K`, with `|z n| ≥ n`.
-/

public section

open Filter Set Topology

namespace AhlbergHoffman.Ordinary.AeBusemannLinearToOfPrefixLimitAux

open AhlbergHoffman

/-- A nonzero lattice point has Euclidean norm at least one. -/
theorem one_le_norm_toPlane {z : ℤ × ℤ} (hz : z ≠ 0) : 1 ≤ ‖toPlane z‖ := by
  refine le_trans ?_ (Shape.supNorm_le_norm_toPlane z)
  have h : z.1 ≠ 0 ∨ z.2 ≠ 0 := by
    rcases eq_or_ne z.1 0 with h1 | h1
    · rcases eq_or_ne z.2 0 with h2 | h2
      · exact absurd (Prod.ext h1 h2) hz
      · exact Or.inr h2
    · exact Or.inl h1
  rcases h with h | h
  · have : 1 ≤ z.1.natAbs := Int.natAbs_pos.2 h
    exact_mod_cast this.trans (le_max_left _ _)
  · have : 1 ≤ z.2.natAbs := Int.natAbs_pos.2 h
    exact_mod_cast this.trans (le_max_right _ _)

/-- A sequence of lattice points whose norms tend to infinity tends to infinity in the cofinite filter. -/
theorem tendsto_cofinite_of_tendsto_norm {z : ℕ → ℤ × ℤ}
    (h : Tendsto (fun n => ‖toPlane (z n)‖) atTop atTop) : Tendsto z atTop cofinite := by
  refine le_cofinite_iff_compl_singleton_mem.2 fun x => ?_
  rw [mem_map]
  filter_upwards [h.eventually_gt_atTop ‖toPlane x‖] with n hn
  rintro (hx : z n = x)
  rw [hx] at hn
  exact lt_irrefl _ hn

/-- An injective path leaves every finite set of lattice points. -/
theorem tendsto_norm_of_injective {g : ℕ → ℤ × ℤ} (hg : Function.Injective g) :
    Tendsto (fun n => ‖toPlane (g n)‖) atTop atTop := by
  have hcof : Tendsto g atTop cofinite := by
    rw [← Nat.cofinite_eq_atTop]
    exact hg.tendsto_cofinite
  exact Shape.tendsto_norm_toPlane_cofinite.comp hcof

/-- For an injective path `g`, `|g (n+1) - x| → ∞`. -/
theorem tendsto_norm_succ_sub {g : ℕ → ℤ × ℤ} (hg : Function.Injective g) (x : ℤ × ℤ) :
    Tendsto (fun n => ‖toPlane (g (n + 1) - x)‖) atTop atTop := by
  have h1 : Tendsto (fun n => ‖toPlane (g (n + 1))‖) atTop atTop :=
    (tendsto_norm_of_injective hg).comp (tendsto_add_atTop_nat 1)
  have h2 := tendsto_atTop_add_const_right atTop (-‖toPlane x‖) h1
  refine tendsto_atTop_mono (fun n => ?_) h2
  rw [R418.toPlane_sub]
  have := norm_sub_norm_le (toPlane (g (n + 1))) (toPlane x)
  linarith

/-- For an injective path `g` based at `x`, `|x| ≤ C |g (n+1) - x|` for every `n`. -/
theorem exists_norm_le_mul {g : ℕ → ℤ × ℤ} (hg : Function.Injective g) {x : ℤ × ℤ} (hx : g 0 = x) :
    ∃ C : ℝ, ∀ n : ℕ, ‖toPlane x‖ ≤ C * ‖toPlane (g (n + 1) - x)‖ := by
  refine ⟨‖toPlane x‖, fun n => ?_⟩
  have hne : g (n + 1) - x ≠ 0 := by
    intro h
    have : g (n + 1) = g 0 := by rw [hx]; exact sub_eq_zero.1 h
    exact Nat.succ_ne_zero n (hg this)
  have h1 := one_le_norm_toPlane hne
  have h0 := norm_nonneg (toPlane x)
  nlinarith

/-- Perturbing a sequence by a null sequence preserves its accumulation points. -/
theorem mapClusterPt_of_tendsto_sub {E : Type*} [NormedAddCommGroup E] {a b : ℕ → E} {v : E}
    (hab : Tendsto (fun n => b n - a n) atTop (𝓝 0)) (ha : MapClusterPt v atTop a) :
    MapClusterPt v atTop b := by
  rw [mapClusterPt_iff_frequently]
  intro s hs
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hs
  have hev : ∀ᶠ n in atTop, ‖b n - a n‖ < ε / 2 := by
    have := (Metric.tendsto_nhds.1 hab) (ε / 2) (by positivity)
    simpa [dist_eq_norm] using this
  have hfreq : ∃ᶠ n in atTop, a n ∈ Metric.ball v (ε / 2) :=
    (mapClusterPt_iff_frequently.1 ha) _ (Metric.ball_mem_nhds v (by positivity))
  refine (hfreq.and_eventually hev).mono fun n ⟨h1, h2⟩ => hball ?_
  rw [Metric.mem_ball, dist_eq_norm] at h1 ⊢
  calc ‖b n - v‖ = ‖(b n - a n) + (a n - v)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖b n - a n‖ + ‖a n - v‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add h2 h1
    _ = ε := by ring

/-- The normalised vertex `(g (n+1) - x) / |g (n+1) - x|` is within `2 |x| / |g (n+1)|` of `g (n+1) / |g (n+1)|`. -/
theorem tendsto_unitDir_sub {g : ℕ → ℤ × ℤ} (hg : Function.Injective g) (x : ℤ × ℤ) :
    Tendsto (fun n => unitDir (g (n + 1) - x) - unitDir (g (n + 1))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n => ‖toPlane (g (n + 1))‖) atTop atTop :=
    (tendsto_norm_of_injective hg).comp (tendsto_add_atTop_nat 1)
  have hbound : ∀ᶠ n in atTop,
      ‖unitDir (g (n + 1) - x) - unitDir (g (n + 1))‖ ≤ 2 * ‖toPlane x‖ / ‖toPlane (g (n + 1))‖ := by
    filter_upwards [h1.eventually_gt_atTop 0] with n hn
    have hne : toPlane (g (n + 1)) ≠ 0 := norm_pos_iff.1 hn
    have h := R418.Trap.norm_unitDir_sub_le (a := toPlane (g (n + 1) - x)) hne
    rw [R418.toPlane_sub, sub_sub_cancel_left, norm_neg] at h
    unfold unitDir
    rw [R418.toPlane_sub]
    exact h
  have hlim : Tendsto (fun n => 2 * ‖toPlane x‖ / ‖toPlane (g (n + 1))‖) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop h1
  exact squeeze_zero_norm' hbound hlim

/-- Every accumulation direction of `g` is an accumulation direction of the normalised `g (n+1) - x`. -/
theorem mapClusterPt_unitDir_succ_sub {g : ℕ → ℤ × ℤ} (hg : Function.Injective g) (x : ℤ × ℤ) {v : Plane}
    (hv : v ∈ dir g) : MapClusterPt v atTop (fun n => unitDir (g (n + 1) - x)) := by
  have h1 : MapClusterPt v atTop (fun n => unitDir (g (n + 1))) := by
    have h := hv.2
    unfold MapClusterPt at h ⊢
    rwa [show (fun n : ℕ => unitDir (g (n + 1))) = (fun k => unitDir (g k)) ∘ (· + 1) from rfl,
      ← Filter.map_map, map_add_atTop_eq_nat]
  exact mapClusterPt_of_tendsto_sub (tendsto_unitDir_sub hg x) h1

/-- The normalised point of a nonzero lattice point is a unit vector. -/
theorem norm_unitDir_eq_one {z : ℤ × ℤ} (hz : z ≠ 0) : ‖unitDir z‖ = 1 := by
  have h := norm_ne_zero_iff.2 (Shape.toPlane_ne_zero hz)
  rw [unitDir, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h]

/-- An injective path has an accumulation direction. -/
theorem dir_nonempty_of_injective {g : ℕ → ℤ × ℤ} (hg : Function.Injective g) : (dir g).Nonempty := by
  have hcof : Tendsto g atTop cofinite := by
    rw [← Nat.cofinite_eq_atTop]
    exact hg.tendsto_cofinite
  have hev : ∀ᶠ k in atTop, unitDir (g k) ∈ Metric.sphere (0 : Plane) 1 := by
    filter_upwards [hcof.eventually (Filter.eventually_cofinite_ne 0)] with k hk
    rw [mem_sphere_zero_iff_norm]
    exact norm_unitDir_eq_one hk
  obtain ⟨u, hu, hc⟩ := (isCompact_sphere (0 : Plane) 1).exists_mapClusterPt (f := atTop)
    (u := fun k => unitDir (g k)) (tendsto_principal.2 hev)
  exact ⟨u, mem_sphere_zero_iff_norm.1 hu, hc⟩

/-- **Terminals in prescribed tails.** If for every `n` the property `p n` holds eventually along `z → K` (for a compact
set `K` containing a unit vector), there are terminals `z n` tending to `K`, with `|z n| ≥ n`, such that `p n (z n)`. -/
theorem exists_seq_toContact {K : Set Plane} (hK : IsCompact K) {u : Plane} (hu : u ∈ K) (hu1 : ‖u‖ = 1)
    (p : ℕ → ℤ × ℤ → Prop) (hp : ∀ n, ∀ᶠ z in toContact K, p n z) :
    ∃ z : ℕ → ℤ × ℤ, Tendsto z atTop (toContact K) ∧ (∀ n : ℕ, (n : ℝ) ≤ ‖toPlane (z n)‖) ∧ ∀ n, p n (z n) := by
  have := toContact_neBot hu hu1
  have hne : K.Nonempty := ⟨u, hu⟩
  have hB : ∀ n : ℕ, ∀ᶠ z in toContact K,
      (n : ℝ) ≤ ‖toPlane z‖ ∧ Metric.infDist (unitDir z) K < 1 / ((n : ℝ) + 1) := fun n =>
    (eventually_toContact_iff hK hne _).2 ⟨n, fun z h1 h2 => ⟨h1, h2⟩⟩
  choose z hz using fun n => ((hp n).and (hB n)).exists
  have hnorm : ∀ n : ℕ, (n : ℝ) ≤ ‖toPlane (z n)‖ := fun n => (hz n).2.1
  have hcof : Tendsto z atTop cofinite :=
    tendsto_cofinite_of_tendsto_norm (tendsto_atTop_mono hnorm tendsto_natCast_atTop_atTop)
  have hdist : Tendsto (fun n => Metric.infDist (unitDir (z n)) K) atTop (𝓝 0) := by
    have ht : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    exact squeeze_zero (fun n => Metric.infDist_nonneg) (fun n => (hz n).2.2.le) ht
  exact ⟨z, (tendsto_toContact_iff hK hne).2 ⟨hcof, hdist⟩, hnorm, fun n => (hz n).1⟩

end AhlbergHoffman.Ordinary.AeBusemannLinearToOfPrefixLimitAux
