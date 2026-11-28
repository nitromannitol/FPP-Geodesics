/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Deterministic.Replacement.Normalization
public import AhlbergHoffman.Statements.ToPlane
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.UnitInterval
public import Mathlib.Analysis.Convex.Function
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Topology.Order.Lattice
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Set.UnionLift
import Mathlib.Data.Int.LeastGreatest
import Mathlib.Topology.Order.AtTopBotIxx
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The running-maximum physical clock

On each finite primary or transition piece with occurrence coordinate `u ∈ [a, b]` and
scalar horizontal coordinate `x(u)`, the running maximum `m(u) = max_{v ∈ [a, u]} x(v)`
(`pieceMaximum`) is continuous, monotone, depends only on the finite prefix, and on lattice
pieces is the finite maximum over vertices and the current edge fraction
(`finitePieceMaximum_eq_of_affine`).
The affine adjustment
`φ(u) = t₀ + (t₁ - t₀) (m(u) - x(a)) / (m(b) - x(a))` (`adjustedClock`) sends the piece
endpoints to the prescribed nominal levels, is continuous and monotone (plateaus
allowed), and stays within `E + d` of `x` when the endpoint errors are `≤ E` and the
prefix drawdown is `≤ d` (`adjustedClock_tracking`). All running maxima are **per piece**,
not over the past road.

Piece clocks with matching endpoint levels glue to a continuous, monotone, proper
global clock (`gluedClock`, `exists_physical_clock`); the frame tracking norm
is controlled by the horizontal and vertical coordinate errors
(`frame_tracking_of_coordinate_bounds`, ℓ∞ norm of `Fin 2 → ℝ`).

Everything here is measure-free; `exists_normalized_walk` uses `normalizeWalk` of
`Normalization.lean`.
-/

@[expose] public noncomputable section

open Set Filter

namespace AhlbergHoffman.Strict.R415.Deterministic.Replacement

/-! ### The running maximum on a finite piece -/

/-- The running maximum `max_{v ∈ [a, u]} x v`, parameterized over the unit interval. -/
def pieceMaximum (x : C(ℝ, ℝ)) (a u : ℝ) : ℝ :=
  sSup ((fun t : unitInterval => x (a + (t : ℝ) * (u - a))) '' univ)

theorem continuous_pieceMaximum (x : C(ℝ, ℝ)) (a : ℝ) :
    Continuous (pieceMaximum x a) := by
  apply isCompact_univ.continuous_sSup
  change Continuous (fun z : ℝ × unitInterval => x (a + (z.2 : ℝ) * (z.1 - a)))
  fun_prop

theorem pieceMaximum_eq_sSup (x : C(ℝ, ℝ)) {a u : ℝ} (hau : a ≤ u) :
    pieceMaximum x a u = sSup (x '' Icc a u) := by
  unfold pieceMaximum
  apply congrArg sSup
  ext y
  constructor
  · rintro ⟨t, _, rfl⟩
    refine ⟨a + (t : ℝ) * (u - a), ?_, rfl⟩
    constructor
    · exact le_add_of_nonneg_right (mul_nonneg t.2.1 (sub_nonneg.mpr hau))
    · have hh := mul_le_mul_of_nonneg_right t.2.2 (sub_nonneg.mpr hau)
      linarith only [hh]
  · rintro ⟨v, hv, rfl⟩
    rcases hau.eq_or_lt with rfl | hau
    · have he : v = a := le_antisymm hv.2 hv.1
      subst v
      exact ⟨0, mem_univ _, by simp⟩
    · let t : unitInterval := ⟨(v - a) / (u - a),
        div_nonneg (sub_nonneg.mpr hv.1) (sub_nonneg.mpr hau.le),
        (div_le_one (sub_pos.mpr hau)).mpr (by linarith only [hv.2])⟩
      refine ⟨t, mem_univ _, ?_⟩
      change x (a + ((v - a) / (u - a)) * (u - a)) = x v
      rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hau.ne'), add_sub_cancel]

theorem pieceMaximum_start (x : C(ℝ, ℝ)) (a : ℝ) : pieceMaximum x a a = x a := by
  rw [pieceMaximum_eq_sSup x le_rfl]
  simp

theorem le_pieceMaximum (x : C(ℝ, ℝ)) {a u v : ℝ} (hv : v ∈ Icc a u) :
    x v ≤ pieceMaximum x a u := by
  rw [pieceMaximum_eq_sSup x (hv.1.trans hv.2)]
  exact x.continuous.continuousOn.le_sSup_image_Icc hv

theorem monotoneOn_pieceMaximum (x : C(ℝ, ℝ)) (a : ℝ) :
    MonotoneOn (pieceMaximum x a) (Ici a) := by
  intro u hu v hv huv
  rw [pieceMaximum_eq_sSup x hu, pieceMaximum_eq_sSup x hv]
  apply csSup_le ((nonempty_Icc.mpr hu).image x)
  rintro _ ⟨w, hw, rfl⟩
  exact x.continuous.continuousOn.le_sSup_image_Icc ⟨hw.1, hw.2.trans huv⟩

/-- Equality on the finite inspected piece suffices; no past input is read. -/
theorem pieceMaximum_congr {x y : C(ℝ, ℝ)} {a u : ℝ} (hau : a ≤ u)
    (hxy : EqOn x y (Icc a u)) : pieceMaximum x a u = pieceMaximum y a u := by
  rw [pieceMaximum_eq_sSup x hau, pieceMaximum_eq_sSup y hau]
  congr 1
  exact image_congr hxy

/-! ### The finite-prefix formula on lattice pieces -/

/-- The finite maximum over the vertices `0, …, m` truncated at `u`. -/
def finitePieceMaximum (x : ℝ → ℝ) (m : ℕ) (u : ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i : Fin (m + 1) => x (min u (i : ℕ)))

theorem finitePieceMaximum_eq (x : C(ℝ, ℝ)) (m : ℕ)
    (hx : ∀ i : ℕ, i < m → ConvexOn ℝ (Icc (i : ℝ) ((i : ℝ) + 1)) x)
    {u : ℝ} (hu : u ∈ Icc 0 (m : ℝ)) :
    pieceMaximum x 0 u = finitePieceMaximum x m u := by
  have hnode (i : Fin (m + 1)) : min u (i : ℝ) ∈ Icc 0 u :=
    ⟨le_min hu.1 (by positivity), min_le_left _ _⟩
  rw [pieceMaximum_eq_sSup x hu.1]
  apply le_antisymm
  · apply csSup_le ((nonempty_Icc.mpr hu.1).image x)
    rintro _ ⟨v, hv, rfl⟩
    let i : ℕ := ⌊v⌋₊
    have hiv : (i : ℝ) ≤ v := Nat.floor_le hv.1
    have hvi : v < (i : ℝ) + 1 := Nat.lt_floor_add_one v
    have him : i ≤ m := by exact_mod_cast (hiv.trans (hv.2.trans hu.2))
    have hbound (j : Fin (m + 1)) : x (min u (j : ℕ)) ≤ finitePieceMaximum x m u :=
      Finset.le_sup' (f := fun j : Fin (m + 1) => x (min u (j : ℕ))) (Finset.mem_univ j)
    rcases him.eq_or_lt with he | hi
    · have hvu : v = u := by
        have hmi : (i : ℝ) = m := congrArg Nat.cast he
        linarith only [hiv, hmi, hv.2, hu.2]
      rw [hvu]
      simpa only [min_eq_left hu.2] using hbound ⟨m, Nat.lt_succ_self m⟩
    · have hic : (i : ℝ) ≤ u := hiv.trans hv.2
      have hiw : (i : ℝ) ≤ min u ((i : ℝ) + 1) := le_min hic (by linarith)
      have hmax := (hx i hi).le_max_of_mem_Icc
        (left_mem_Icc.mpr (by linarith : (i : ℝ) ≤ (i : ℝ) + 1))
        (show min u ((i : ℝ) + 1) ∈ Icc (i : ℝ) ((i : ℝ) + 1) from
          ⟨hiw, min_le_right _ _⟩)
        (show v ∈ Icc (i : ℝ) (min u ((i : ℝ) + 1)) from ⟨hiv, le_min hv.2 hvi.le⟩)
      apply hmax.trans (max_le ?_ ?_)
      · simpa only [min_eq_right hic] using hbound ⟨i, Nat.lt_succ_of_le him⟩
      · simpa only [Nat.cast_add, Nat.cast_one] using hbound ⟨i + 1, by omega⟩
  · apply Finset.sup'_le
    intro i _
    exact x.continuous.continuousOn.le_sSup_image_Icc (hnode i)

/-- The finite formula is continuous even at a vertex. -/
theorem continuous_finitePieceMaximum (x : C(ℝ, ℝ)) (m : ℕ) :
    Continuous (finitePieceMaximum x m) := by
  apply Continuous.finset_sup'_apply Finset.univ_nonempty
  intro i _
  exact x.continuous.comp (continuous_id.min continuous_const)

/-- For a horizontal coordinate affine on each unit edge (coefficients may differ from
edge to edge), the running maximum is the explicit finite prefix maximum. -/
theorem finitePieceMaximum_eq_of_affine (x : C(ℝ, ℝ)) (m : ℕ)
    (hx : ∀ i : ℕ, i < m → ∃ A B : ℝ,
      ∀ v ∈ Icc (i : ℝ) ((i : ℝ) + 1), x v = A * v + B)
    {u : ℝ} (hu : u ∈ Icc 0 (m : ℝ)) :
    pieceMaximum x 0 u = finitePieceMaximum x m u := by
  apply finitePieceMaximum_eq x m ?_ hu
  intro i hi
  obtain ⟨A, B, hAB⟩ := hx i hi
  refine ⟨convex_Icc _ _, ?_⟩
  intro v hv w hw a b ha hb hab
  rw [hAB v hv, hAB w hw, hAB _ (convex_Icc _ _ hv hw ha hb hab)]
  simp only [smul_eq_mul]
  apply le_of_eq
  calc
    A * (a * v + b * w) + B = A * (a * v + b * w) + (a + b) * B := by rw [hab, one_mul]
    _ = a * (A * v + B) + b * (A * w + B) := by ring

/-! ### The affine adjustment -/

theorem affine_adjustment_bound {w x₀ x₁ M z t₀ t₁ E d : ℝ}
    (hw : w ∈ Icc 0 1) (hd : 0 ≤ d)
    (h₀ : |t₀ - x₀| ≤ E) (h₁ : |t₁ - x₁| ≤ E)
    (hM : x₁ ≤ M ∧ M ≤ x₁ + d)
    (hz : z ≤ (1 - w) * x₀ + w * M ∧ (1 - w) * x₀ + w * M ≤ z + d) :
    |(1 - w) * t₀ + w * t₁ - z| ≤ E + d := by
  obtain ⟨h₀lo, h₀hi⟩ := abs_le.mp h₀
  obtain ⟨h₁lo, h₁hi⟩ := abs_le.mp h₁
  have hw' : 0 ≤ 1 - w := sub_nonneg.mpr hw.2
  have hleft := mul_nonneg hw' (show 0 ≤ t₀ - x₀ + E + d by linarith)
  have hright := mul_nonneg hw.1 (show 0 ≤ t₁ - M + E + d by linarith)
  have hleft' := mul_nonneg hw' (show 0 ≤ E - (t₀ - x₀) by linarith)
  have hright' := mul_nonneg hw.1 (show 0 ≤ E - (t₁ - M) by linarith)
  apply abs_le.mpr
  constructor <;> nlinarith only [hleft, hright, hleft', hright', hz.1, hz.2]

/-- The affine-adjusted running-maximum clock of a piece `[a, b]`. -/
def adjustedClock (x : C(ℝ, ℝ)) (a b t₀ t₁ u : ℝ) : ℝ :=
  t₀ + (t₁ - t₀) * ((pieceMaximum x a u - x a) / (pieceMaximum x a b - x a))

theorem continuous_adjustedClock (x : C(ℝ, ℝ)) (a b t₀ t₁ : ℝ) :
    Continuous (adjustedClock x a b t₀ t₁) := by
  exact continuous_const.add (continuous_const.mul
    (((continuous_pieceMaximum x a).sub continuous_const).div_const _))

theorem adjustedClock_start (x : C(ℝ, ℝ)) (a b t₀ t₁ : ℝ) :
    adjustedClock x a b t₀ t₁ a = t₀ := by simp [adjustedClock, pieceMaximum_start]

theorem adjustedClock_congr {x y : C(ℝ, ℝ)} {a b t₀ t₁ u : ℝ}
    (hab : a ≤ b) (hu : u ∈ Icc a b) (hxy : EqOn x y (Icc a b)) :
    adjustedClock x a b t₀ t₁ u = adjustedClock y a b t₀ t₁ u := by
  have hprefix : EqOn x y (Icc a u) := fun v hv => hxy ⟨hv.1, hv.2.trans hu.2⟩
  rw [adjustedClock, adjustedClock, pieceMaximum_congr hu.1 hprefix,
    pieceMaximum_congr hab hxy, hxy ⟨le_rfl, hab⟩]

theorem maximum_end_pos (x : C(ℝ, ℝ)) {a b : ℝ} (hab : a ≤ b)
    (hforward : x a < x b) : 0 < pieceMaximum x a b - x a :=
  sub_pos.mpr (hforward.trans_le (le_pieceMaximum x ⟨hab, le_rfl⟩))

theorem adjustedClock_end (x : C(ℝ, ℝ)) {a b : ℝ} (hab : a ≤ b)
    (hforward : x a < x b) (t₀ t₁ : ℝ) : adjustedClock x a b t₀ t₁ b = t₁ := by
  rw [adjustedClock, div_self (maximum_end_pos x hab hforward).ne', mul_one]
  ring

theorem monotoneOn_adjustedClock (x : C(ℝ, ℝ)) {a b t₀ t₁ : ℝ} (hab : a ≤ b)
    (hforward : x a < x b) (ht : t₀ ≤ t₁) :
    MonotoneOn (adjustedClock x a b t₀ t₁) (Icc a b) := by
  intro u hu v hv huv
  dsimp only [adjustedClock]
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr ht)
  apply div_le_div_of_nonneg_right _ (maximum_end_pos x hab hforward).le
  exact sub_le_sub_right (monotoneOn_pieceMaximum x a hu.1 hv.1 huv) _

/-- The running-maximum clock, with pauses retained, stays within the endpoint tolerance
plus the finite-piece drawdown bound. -/
theorem adjustedClock_tracking (x : C(ℝ, ℝ)) {a b t₀ t₁ E d : ℝ}
    (hab : a ≤ b) (hforward : x a < x b) (hd : 0 ≤ d)
    (h₀ : |t₀ - x a| ≤ E) (h₁ : |t₁ - x b| ≤ E)
    (hdraw : ∀ u ∈ Icc a b, pieceMaximum x a u - x u ≤ d)
    {u : ℝ} (hu : u ∈ Icc a b) :
    |adjustedClock x a b t₀ t₁ u - x u| ≤ E + d := by
  let M := pieceMaximum x a b
  let m := pieceMaximum x a u
  let w := (m - x a) / (M - x a)
  have hden : 0 < M - x a := maximum_end_pos x hab hforward
  have hma : x a ≤ m := le_pieceMaximum x ⟨le_rfl, hu.1⟩
  have hmM : m ≤ M := monotoneOn_pieceMaximum x a hu.1 hab hu.2
  have hw : w ∈ Icc 0 1 := ⟨div_nonneg (sub_nonneg.mpr hma) hden.le,
    (div_le_one hden).mpr (sub_le_sub_right hmM _)⟩
  have hrep : (1 - w) * x a + w * M = m := by
    dsimp only [w]
    field_simp
    ring
  have hM : x b ≤ M ∧ M ≤ x b + d :=
    ⟨le_pieceMaximum x ⟨hab, le_rfl⟩, by linarith only [hdraw b ⟨hab, le_rfl⟩]⟩
  have hz : x u ≤ (1 - w) * x a + w * M ∧ (1 - w) * x a + w * M ≤ x u + d := by
    rw [hrep]
    exact ⟨le_pieceMaximum x ⟨hu.1, le_rfl⟩, by linarith only [hdraw u hu]⟩
  have hh := affine_adjustment_bound hw hd h₀ h₁ hM hz
  convert hh using 2
  dsimp only [adjustedClock, w, m, M]
  ring

/-! ### Gluing piece clocks -/

theorem piece_intervals_cover (K : ℤ → ℝ) (hK : StrictMono K)
    (hbot : Tendsto K atBot atBot) (htop : Tendsto K atTop atTop) :
    (⋃ i : ℤ, Icc (K i) (K (i + 1))) = univ := by
  apply eq_univ_of_forall
  intro u
  obtain ⟨a, ha⟩ := (hbot.eventually (eventually_le_atBot u)).exists
  obtain ⟨b, hb⟩ := (htop.eventually (eventually_gt_atTop u)).exists
  have hbound : ∀ i, K i ≤ u → i ≤ b := by
    intro i hi
    by_contra hn
    exact hb.not_ge ((hK.monotone (le_of_not_ge hn)).trans hi)
  obtain ⟨i, hi, hmax⟩ := Int.exists_greatest_of_bdd ⟨b, hbound⟩ ⟨a, ha⟩
  have hnext : u < K (i + 1) := lt_of_not_ge (fun hh => by have := hmax (i + 1) hh; omega)
  exact mem_iUnion.mpr ⟨i, hi, hnext.le⟩

theorem piece_clocks_compatible (K τ : ℤ → ℝ) (c : ℤ → C(ℝ, ℝ)) (hK : StrictMono K)
    (hstart : ∀ i, c i (K i) = τ i) (hend : ∀ i, c i (K (i + 1)) = τ (i + 1))
    (i j : ℤ) (u : ℝ) (hi : u ∈ Icc (K i) (K (i + 1)))
    (hj : u ∈ Icc (K j) (K (j + 1))) : c i u = c j u := by
  wlog hij : i ≤ j generalizing i j
  · exact (this j i hj hi (le_of_not_ge hij)).symm
  rcases hij.eq_or_lt with rfl | hij
  · rfl
  have hKij : K (i + 1) ≤ K j := hK.monotone (by omega)
  have hu : u = K (i + 1) := le_antisymm hi.2 (hKij.trans hj.1)
  have he : i + 1 = j := hK.injective (le_antisymm hKij (by linarith only [hi.2, hj.1]))
  rw [hu, hend, he, hstart]

/-- The global clock glued from piece clocks with matching endpoint levels. -/
def gluedClock (K τ : ℤ → ℝ) (c : ℤ → C(ℝ, ℝ)) (hK : StrictMono K)
    (hbot : Tendsto K atBot atBot) (htop : Tendsto K atTop atTop)
    (hstart : ∀ i, c i (K i) = τ i) (hend : ∀ i, c i (K (i + 1)) = τ (i + 1)) : ℝ → ℝ :=
  Set.liftCover (fun i => Icc (K i) (K (i + 1))) (fun i u => c i u)
    (piece_clocks_compatible K τ c hK hstart hend) (piece_intervals_cover K hK hbot htop)

theorem gluedClock_eq (K τ : ℤ → ℝ) (c : ℤ → C(ℝ, ℝ)) (hK : StrictMono K)
    (hbot : Tendsto K atBot atBot) (htop : Tendsto K atTop atTop)
    (hstart : ∀ i, c i (K i) = τ i) (hend : ∀ i, c i (K (i + 1)) = τ (i + 1))
    {i : ℤ} {u : ℝ} (hu : u ∈ Icc (K i) (K (i + 1))) :
    gluedClock K τ c hK hbot htop hstart hend u = c i u :=
  Set.liftCover_of_mem (S := fun i => Icc (K i) (K (i + 1)))
    (f := fun i u => c i u) (hf := piece_clocks_compatible K τ c hK hstart hend)
    (hS := piece_intervals_cover K hK hbot htop) hu

theorem continuous_gluedClock (K τ : ℤ → ℝ) (c : ℤ → C(ℝ, ℝ)) (hK : StrictMono K)
    (hbot : Tendsto K atBot atBot) (htop : Tendsto K atTop atTop)
    (hstart : ∀ i, c i (K i) = τ i) (hend : ∀ i, c i (K (i + 1)) = τ (i + 1)) :
    Continuous (gluedClock K τ c hK hbot htop hstart hend) := by
  have hshift : Tendsto (fun i : ℤ => K (i + 1)) atBot atBot :=
    hbot.comp (tendsto_atBot_add_const_right atBot 1 tendsto_id)
  apply (locallyFinite_Icc_of_tendsto htop hshift).continuous
    (piece_intervals_cover K hK hbot htop) (fun _ => isClosed_Icc)
  intro i
  apply (c i).continuous.continuousOn.congr
  intro u hu
  exact gluedClock_eq K τ c hK hbot htop hstart hend hu

theorem monotone_gluedClock (K τ : ℤ → ℝ) (c : ℤ → C(ℝ, ℝ)) (hK : StrictMono K)
    (hbot : Tendsto K atBot atBot) (htop : Tendsto K atTop atTop)
    (hstart : ∀ i, c i (K i) = τ i) (hend : ∀ i, c i (K (i + 1)) = τ (i + 1))
    (hτ : Monotone τ) (hc : ∀ i, MonotoneOn (c i) (Icc (K i) (K (i + 1)))) :
    Monotone (gluedClock K τ c hK hbot htop hstart hend) := by
  intro u v huv
  rcases huv.eq_or_lt with rfl | huv
  · exact le_rfl
  have hcover := piece_intervals_cover K hK hbot htop
  obtain ⟨i, hi⟩ := mem_iUnion.mp
    (show u ∈ ⋃ i, Icc (K i) (K (i + 1)) from hcover ▸ mem_univ u)
  obtain ⟨j, hj⟩ := mem_iUnion.mp
    (show v ∈ ⋃ i, Icc (K i) (K (i + 1)) from hcover ▸ mem_univ v)
  rw [gluedClock_eq K τ c hK hbot htop hstart hend hi,
    gluedClock_eq K τ c hK hbot htop hstart hend hj]
  have hij : i ≤ j := by
    by_contra hn
    have hh := hK.monotone (show j + 1 ≤ i by omega)
    exact huv.not_ge (hj.2.trans (hh.trans hi.1))
  rcases hij.eq_or_lt with rfl | hij
  · exact hc i hi hj huv.le
  · calc
      c i u ≤ c i (K (i + 1)) := hc i hi ⟨hK.monotone (by omega), le_rfl⟩ hi.2
      _ = τ (i + 1) := hend i
      _ ≤ τ j := hτ (by omega)
      _ = c j (K j) := (hstart j).symm
      _ ≤ c j v := hc j ⟨le_rfl, hK.monotone (by omega)⟩ hj hj.1

/-- Proper nominal endpoint levels force a proper glued clock. -/
theorem gluedClock_proper (K τ : ℤ → ℝ) (c : ℤ → C(ℝ, ℝ)) (hK : StrictMono K)
    (hbot : Tendsto K atBot atBot) (htop : Tendsto K atTop atTop)
    (hstart : ∀ i, c i (K i) = τ i) (hend : ∀ i, c i (K (i + 1)) = τ (i + 1))
    (hτ : Monotone τ) (hc : ∀ i, MonotoneOn (c i) (Icc (K i) (K (i + 1))))
    (hτbot : Tendsto τ atBot atBot) (hτtop : Tendsto τ atTop atTop) :
    Tendsto (gluedClock K τ c hK hbot htop hstart hend) atBot atBot ∧
      Tendsto (gluedClock K τ c hK hbot htop hstart hend) atTop atTop := by
  have hm := monotone_gluedClock K τ c hK hbot htop hstart hend hτ hc
  have he (i : ℤ) : gluedClock K τ c hK hbot htop hstart hend (K i) = τ i := by
    rw [gluedClock_eq K τ c hK hbot htop hstart hend
      (show K i ∈ Icc (K i) (K (i + 1)) from ⟨le_rfl, hK.monotone (by omega)⟩), hstart]
  constructor
  · apply hm.tendsto_atBot_atBot_iff.mpr
    intro b
    obtain ⟨i, hi⟩ := (hτbot.eventually (eventually_le_atBot b)).exists
    exact ⟨K i, (he i) ▸ hi⟩
  · apply hm.tendsto_atTop_atTop_iff.mpr
    intro b
    obtain ⟨i, hi⟩ := (hτtop.eventually (eventually_ge_atTop b)).exists
    exact ⟨K i, (he i) ▸ hi⟩

/-! ### The physical clock -/

/-- The physical clock: on the supplied primary index set the affine-adjusted running
maximum (forward separation, endpoint errors `≤ E`, drawdowns `≤ d`), on every other
piece the supplied spare clock (matching endpoint levels, monotone, tracking `≤ E + d`).
The glued clock is continuous, monotone, proper, hits the nominal levels at the piece
endpoints, and tracks `x` within `E + d` everywhere. -/
theorem exists_physical_clock (x : C(ℝ, ℝ)) (K τ : ℤ → ℝ) (primary : Set ℤ)
    (spare : ℤ → C(ℝ, ℝ)) (hK : StrictMono K)
    (hKbot : Tendsto K atBot atBot) (hKtop : Tendsto K atTop atTop)
    (hτ : Monotone τ) (hτbot : Tendsto τ atBot atBot) (hτtop : Tendsto τ atTop atTop)
    {E d : ℝ} (hd : 0 ≤ d)
    (hforward : ∀ i ∈ primary, x (K i) < x (K (i + 1)))
    (hleft : ∀ i ∈ primary, |τ i - x (K i)| ≤ E)
    (hright : ∀ i ∈ primary, |τ (i + 1) - x (K (i + 1))| ≤ E)
    (hdraw : ∀ i ∈ primary, ∀ u ∈ Icc (K i) (K (i + 1)),
      pieceMaximum x (K i) u - x u ≤ d)
    (hspare : ∀ i ∉ primary,
      spare i (K i) = τ i ∧ spare i (K (i + 1)) = τ (i + 1) ∧
      MonotoneOn (spare i) (Icc (K i) (K (i + 1))) ∧
      ∀ u ∈ Icc (K i) (K (i + 1)), |spare i u - x u| ≤ E + d) :
    ∃ c : C(ℝ, ℝ), Monotone c ∧ Tendsto c atBot atBot ∧ Tendsto c atTop atTop ∧
      (∀ i, c (K i) = τ i) ∧
      (∀ i ∈ primary, ∀ u ∈ Icc (K i) (K (i + 1)),
        c u = adjustedClock x (K i) (K (i + 1)) (τ i) (τ (i + 1)) u) ∧
      (∀ i ∉ primary, ∀ u ∈ Icc (K i) (K (i + 1)), c u = spare i u) ∧
      ∀ u, |c u - x u| ≤ E + d := by
  classical
  let pieces (i : ℤ) : C(ℝ, ℝ) :=
    if i ∈ primary then ⟨adjustedClock x (K i) (K (i + 1)) (τ i) (τ (i + 1)),
      continuous_adjustedClock x (K i) (K (i + 1)) (τ i) (τ (i + 1))⟩ else spare i
  have hstart (i : ℤ) : pieces i (K i) = τ i := by
    by_cases hi : i ∈ primary
    · exact (show pieces i (K i) = adjustedClock x (K i) (K (i + 1)) (τ i) (τ (i + 1)) (K i)
        from by simp only [pieces, hi, ite_true, ContinuousMap.coe_mk]).trans
          (adjustedClock_start x (K i) (K (i + 1)) (τ i) (τ (i + 1)))
    · simpa only [pieces, hi, ite_false] using (hspare i hi).1
  have hend (i : ℤ) : pieces i (K (i + 1)) = τ (i + 1) := by
    by_cases hi : i ∈ primary
    · simpa only [pieces, hi, ite_true, ContinuousMap.coe_mk] using
        adjustedClock_end x (hK.monotone (by omega)) (hforward i hi) (τ i) (τ (i + 1))
    · simpa only [pieces, hi, ite_false] using (hspare i hi).2.1
  have hmono (i : ℤ) : MonotoneOn (pieces i) (Icc (K i) (K (i + 1))) := by
    by_cases hi : i ∈ primary
    · simpa only [pieces, hi, ite_true, ContinuousMap.coe_mk] using
        monotoneOn_adjustedClock x (hK.monotone (by omega)) (hforward i hi) (hτ (by omega))
    · simpa only [pieces, hi, ite_false] using (hspare i hi).2.2.1
  have htrack (i : ℤ) (u : ℝ) (hu : u ∈ Icc (K i) (K (i + 1))) :
      |pieces i u - x u| ≤ E + d := by
    by_cases hi : i ∈ primary
    · simpa only [pieces, hi, ite_true, ContinuousMap.coe_mk] using
        adjustedClock_tracking x (hK.monotone (by omega)) (hforward i hi) hd
          (hleft i hi) (hright i hi) (hdraw i hi) hu
    · simpa only [pieces, hi, ite_false] using (hspare i hi).2.2.2 u hu
  let c : C(ℝ, ℝ) := ⟨gluedClock K τ pieces hK hKbot hKtop hstart hend,
    continuous_gluedClock K τ pieces hK hKbot hKtop hstart hend⟩
  have hproper := gluedClock_proper K τ pieces hK hKbot hKtop hstart hend hτ hmono hτbot hτtop
  refine ⟨c, monotone_gluedClock K τ pieces hK hKbot hKtop hstart hend hτ hmono,
    hproper.1, hproper.2, ?_, ?_, ?_, ?_⟩
  · intro i
    change gluedClock K τ pieces hK hKbot hKtop hstart hend (K i) = τ i
    rw [gluedClock_eq K τ pieces hK hKbot hKtop hstart hend
      (show K i ∈ Icc (K i) (K (i + 1)) from ⟨le_rfl, hK.monotone (by omega)⟩), hstart]
  · intro i hi u hu
    change gluedClock K τ pieces hK hKbot hKtop hstart hend u = _
    rw [gluedClock_eq K τ pieces hK hKbot hKtop hstart hend hu]
    simp only [pieces, hi, ite_true, ContinuousMap.coe_mk]
  · intro i hi u hu
    change gluedClock K τ pieces hK hKbot hKtop hstart hend u = _
    rw [gluedClock_eq K τ pieces hK hKbot hKtop hstart hend hu]
    simp only [pieces, hi, ite_false]
  · intro u
    have hcover := piece_intervals_cover K hK hKbot hKtop
    obtain ⟨i, hi⟩ := mem_iUnion.mp
      (show u ∈ ⋃ i, Icc (K i) (K (i + 1)) from hcover ▸ mem_univ u)
    change |gluedClock K τ pieces hK hKbot hKtop hstart hend u - x u| ≤ E + d
    rw [gluedClock_eq K τ pieces hK hKbot hKtop hstart hend hi]
    exact htrack i u hi

/-- Once the actual adjacent vertex sequence is supplied, the first-cut normalization
produces the normalized walk. All occurrences and pauses survive; only the integer
origin changes. -/
theorem exists_normalized_walk (v : ℤ → ℤ × ℤ) (c : C(ℝ, ℝ))
    (hadj : ∀ i, grid.Adj (v i) (v (i + 1))) (hm : Monotone c)
    (hb : Tendsto c atBot atBot) (ht : Tendsto c atTop atTop) :
    ∃ R : ParametrizedWalk, ∃ k : ℤ,
      (∀ i, R.1.1 i = v (i + k)) ∧ (∀ u, R.1.2 u = c (u + k)) := by
  let raw : UnnormalizedWalk := ⟨(v, c), hadj, hm, hb, ht⟩
  exact ⟨normalizeWalk raw, normalizationIndex raw,
    normalizeWalk_vertex raw, normalizeWalk_clock raw⟩

/-! ### Frame tracking -/

/-- Horizontal error `≤ H` and vertical error relative to the horizontal coordinate `≤ V`
give tracking `≤ max H (V + |s| H)` in the frame, in the ℓ∞ norm of `Fin 2 → ℝ`. -/
theorem frame_tracking_of_coordinate_bounds (frame : Plane ≃L[ℝ] (Fin 2 → ℝ))
    (X d : Plane) {t s H V : ℝ}
    (hd₀ : frame d 0 = 1) (hd₁ : frame d 1 = s)
    (hhor : |frame X 0 - t| ≤ H)
    (hver : |frame X 1 - s * frame X 0| ≤ V) :
    ‖frame (X - t • d)‖ ≤ max H (V + |s| * H) := by
  have hH : 0 ≤ H := (abs_nonneg _).trans hhor
  have hv : |frame X 1 - t * s| ≤ V + |s| * H := by
    calc
      |frame X 1 - t * s| = |(frame X 1 - s * frame X 0) + s * (frame X 0 - t)| := by
        congr 1
        ring
      _ ≤ |frame X 1 - s * frame X 0| + |s * (frame X 0 - t)| := abs_add_le _ _
      _ ≤ V + |s| * H := by
        rw [abs_mul]
        exact add_le_add hver (mul_le_mul_of_nonneg_left hhor (abs_nonneg s))
  apply (pi_norm_le_iff_of_nonneg (hH.trans (le_max_left _ _))).mpr
  intro i
  fin_cases i
  · change ‖frame (X - t • d) 0‖ ≤ max H (V + |s| * H)
    simp only [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs]
    rw [hd₀, mul_one]
    exact hhor.trans (le_max_left H (V + |s| * H))
  · change ‖frame (X - t • d) 1‖ ≤ max H (V + |s| * H)
    simp only [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs]
    rw [hd₁]
    exact hv.trans (le_max_right H (V + |s| * H))

/-- Integer normalization preserves a clock tracking estimate (shifted by the origin). -/
theorem exists_normalized_walk_tracking (v : ℤ → ℤ × ℤ) (c : C(ℝ, ℝ))
    (hadj : ∀ i, grid.Adj (v i) (v (i + 1))) (hm : Monotone c)
    (hb : Tendsto c atBot atBot) (ht : Tendsto c atTop atTop)
    (x : ℝ → ℝ) (C : ℝ) (htrack : ∀ u, |c u - x u| ≤ C) :
    ∃ R : ParametrizedWalk, ∃ k : ℤ,
      (∀ i, R.1.1 i = v (i + k)) ∧ (∀ u, R.1.2 u = c (u + k)) ∧
      ∀ u, |R.1.2 u - x (u + k)| ≤ C := by
  obtain ⟨R, k, hv, hc⟩ := exists_normalized_walk v c hadj hm hb ht
  refine ⟨R, k, hv, hc, ?_⟩
  intro u
  rw [hc]
  exact htrack (u + k)

end AhlbergHoffman.Strict.R415.Deterministic.Replacement
