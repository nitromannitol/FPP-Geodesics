/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Deterministic.Replacement.Partition
public import AhlbergHoffman.Strict.R415.Deterministic.Replacement.WalkChain
public import AhlbergHoffman.Strict.R415.P10.Rescaling.Costs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! # Actual first-occurrence cuts and the every-period cost identity

Let `R` be a road (in the application, the normalized output chain), `P` a slot partition, `K k` the
occurrence coordinate of the designated endpoint of block `k` with nominal level
`boundary k` (`hclock`), `g` the gauges at old-slot endpoints, `Z` the local charges and
`β` the cost unit. Assume the whole-block identity (`hwhole`, produced by
`ReplacementPieces.outputChain_whole_cost`):
`raw(K k, K (k+1)) - g(boundary (k+1)) + g(boundary k) = β ∑_{block k} Z`.

* `endpointRemainder … i`: the partial raw cost from the designated start of the block
  of slot `i - 1` to the **actual first cut** of level `i`, plus its start gauge, minus
  `β` times the charges already counted. Using the block of `i - 1` rather than `i`
  includes a terminal primary arm that follows the first occurrence of the terminal
  integer even when no replacement occurs (`actualCut_in_previous_block`).
* `actualPeriod_eq_charge_add_remainders`: for **every** `i`,
  `ruleSignedPeriod h ω R i = β·Z_i + E_{i+1} - E_i` (exact; physical cost units).
* `abs_endpointRemainder_le(_window)`: each remainder is bounded by a fixed finite sum of
  `|Z_j|`, `|g_j|` over `[i-D, i+D]` (`D` the span bound) and two displacement terms,
  independently of the number of periods.
* `endpointRemainder_rebase`: covariance of the complete remainder under simultaneous
  translation of road, partition, anchors, gauges and charges.

`monotone_costPrimitive` and `fractionalOccurrenceCost_nonneg` are proved here.
-/

@[expose] public noncomputable section

open Set

namespace AhlbergHoffman.Strict.R415.Deterministic.Replacement

theorem sum_Ico_integerPrimitive (Z : ℤ → ℝ) {a b : ℤ} (hab : a ≤ b) :
    (∑ j ∈ Finset.Ico a b, Z j) = Roads.integerPrimitive Z b - Roads.integerPrimitive Z a := by
  rcases hab.eq_or_lt with rfl | hab
  · simp only [Finset.Ico_self, Finset.sum_empty, sub_self]
  · have he : Finset.Ico a b = Finset.Icc a (b - 1) := by
      ext j
      simp only [Finset.mem_Ico, Finset.mem_Icc]
      omega
    rw [he]
    have ht := Roads.sum_Icc_telescope (Roads.integerPrimitive Z) (show a ≤ b - 1 by omega)
    simpa only [Roads.integerPrimitive_add_one, add_sub_cancel_left, sub_add_cancel] using ht

/-! ### The block containing an actual cut -/

/-- The enumeration index of the block of slot `i - 1`. -/
def cutBlock (P : SlotPartition) (i : ℤ) : ℤ := P.index (i - 1)

theorem cutBlock_bounds (P : SlotPartition) (i : ℤ) :
    P.boundary (cutBlock P i) < i ∧ i ≤ P.boundary (cutBlock P i + 1) := by
  have hl := P.boundary_index_le (i - 1)
  have hr := P.lt_boundary_index_add_one (i - 1)
  change P.boundary (P.index (i - 1)) < i ∧ i ≤ P.boundary (P.index (i - 1) + 1)
  omega

theorem cutBlock_left (P : SlotPartition) (i : ℤ) :
    P.boundary (cutBlock P i) = (P.block (i - 1)).1 :=
  P.boundary_index_eq_left (i - 1)

theorem cutBlock_right (P : SlotPartition) (i : ℤ) :
    P.boundary (cutBlock P i + 1) = (P.block (i - 1)).2 :=
  (congrArg Prod.snd (P.block_index (i - 1))).symm

/-- With block spans at most `D`, the block of `i - 1` lies in `[i-D, i+D]`. -/
theorem cutBlock_window (P : SlotPartition) (D i : ℤ)
    (hspan : ∀ j, (P.block j).2 - (P.block j).1 ≤ D) :
    i - D ≤ (P.block (i - 1)).1 ∧ (P.block (i - 1)).1 ≤ i ∧
      i ≤ (P.block (i - 1)).2 ∧ (P.block (i - 1)).2 ≤ i + D := by
  have hb := P.contains (i - 1)
  have hs := hspan (i - 1)
  omega

/-- The actual first cut of level `i` lies after the designated start of the block of
`i - 1` and no later than its designated end. -/
theorem actualCut_in_previous_block (R : ParametrizedWalk) (P : SlotPartition) (K : ℤ → ℝ)
    (hclock : ∀ k, R.1.2 (K k) = (P.boundary k : ℝ)) (i : ℤ) :
    K (cutBlock P i) < cutParameter R i ∧ cutParameter R i ≤ K (cutBlock P i + 1) := by
  have hb := cutBlock_bounds P i
  constructor
  · apply (P1.lt_cutParameter_iff R i _).mpr
    rw [hclock]
    exact_mod_cast hb.1
  · apply (P1.cutParameter_le_iff R i _).mpr
    rw [hclock]
    exact_mod_cast hb.2

/-! ### Endpoint remainders and the every-period identity -/

/-- The endpoint remainder at level `i`. -/
def endpointRemainder (h : Plane →L[ℝ] ℝ) (ω : Config) (R : ParametrizedWalk)
    (P : SlotPartition) (K : ℤ → ℝ) (g Z : ℤ → ℝ) (β : ℝ) (i : ℤ) : ℝ :=
  P2.rawOccurrenceCost h ω R (K (cutBlock P i)) (cutParameter R i) +
    g (P.boundary (cutBlock P i)) -
      β * ∑ j ∈ Finset.Ico (P.boundary (cutBlock P i)) i, Z j

theorem block_anchor_identity (h : Plane →L[ℝ] ℝ) (ω : Config) (R : ParametrizedWalk)
    (P : SlotPartition) (K : ℤ → ℝ) (g Z : ℤ → ℝ) (β : ℝ)
    (hwhole : ∀ k, P2.rawOccurrenceCost h ω R (K k) (K (k + 1)) -
      g (P.boundary (k + 1)) + g (P.boundary k) =
        β * ∑ j ∈ Finset.Ico (P.boundary k) (P.boundary (k + 1)), Z j) (k : ℤ) :
    P2.signedOccurrencePrimitive h ω R (K k) - g (P.boundary k) -
        β * Roads.integerPrimitive Z (P.boundary k) =
      P2.signedOccurrencePrimitive h ω R (K 0) - g (P.boundary 0) -
        β * Roads.integerPrimitive Z (P.boundary 0) := by
  have hs (j : ℤ) : P2.signedOccurrencePrimitive h ω R (K (j + 1)) -
      P2.signedOccurrencePrimitive h ω R (K j) - g (P.boundary (j + 1)) + g (P.boundary j) =
      β * (Roads.integerPrimitive Z (P.boundary (j + 1)) -
        Roads.integerPrimitive Z (P.boundary j)) := by
    simpa only [sum_Ico_integerPrimitive Z
      (P.boundary_strictMono.monotone (show j ≤ j + 1 by omega)),
      P2.rawOccurrenceCost] using hwhole j
  induction k using Int.induction_on with
  | zero => rfl
  | succ k ih => nlinarith only [hs k, ih]
  | pred k ih =>
    have he : -(k : ℤ) - 1 + 1 = -(k : ℤ) := by omega
    have hh := hs (-(k : ℤ) - 1)
    rw [he] at hh
    nlinarith only [hh, ih]

/-- The every-period identity (Im:648–695): from the whole-block identity, for every
`i`, `ruleSignedPeriod h ω R i = β·Z_i + E_{i+1} - E_i`. -/
theorem actualPeriod_eq_charge_add_remainders (h : Plane →L[ℝ] ℝ) (ω : Config)
    (R : ParametrizedWalk) (P : SlotPartition) (K : ℤ → ℝ) (g Z : ℤ → ℝ) (β : ℝ)
    (hwhole : ∀ k, P2.rawOccurrenceCost h ω R (K k) (K (k + 1)) -
      g (P.boundary (k + 1)) + g (P.boundary k) =
        β * ∑ j ∈ Finset.Ico (P.boundary k) (P.boundary (k + 1)), Z j) (i : ℤ) :
    P10.ruleSignedPeriod h ω R i = β * Z i +
      endpointRemainder h ω R P K g Z β (i + 1) - endpointRemainder h ω R P K g Z β i := by
  have h0 := block_anchor_identity h ω R P K g Z β hwhole (cutBlock P i)
  have h1 := block_anchor_identity h ω R P K g Z β hwhole (cutBlock P (i + 1))
  have hcost : P10.ruleSignedPeriod h ω R i =
      P2.rawOccurrenceCost h ω R (cutParameter R i) (cutParameter R ((i + 1 : ℤ) : ℝ)) := by
    simp only [P10.ruleSignedPeriod, P10.roadPeriodCost_eq_primitive, P2.rawOccurrenceCost,
      P2.signedOccurrencePrimitive, map_sub]
    ring
  rw [hcost]
  simp only [endpointRemainder, sum_Ico_integerPrimitive Z (cutBlock_bounds P i).1.le,
    sum_Ico_integerPrimitive Z (cutBlock_bounds P (i + 1)).1.le, P2.rawOccurrenceCost,
    Roads.integerPrimitive_add_one]
  nlinarith only [h0, h1]

/-! ### Pathwise bounds for the remainder -/

theorem monotone_costPrimitive (ω : Config) (R : ParametrizedWalk) :
    Monotone (Roads.costPrimitive ω R) := by
  apply monotone_int_of_le_succ
  intro k
  simp only [Roads.costPrimitive, Roads.integerPrimitive_add_one]
  exact le_add_of_nonneg_right (NNReal.coe_nonneg _)

theorem fractionalOccurrenceCost_nonneg (ω : Config) (R : ParametrizedWalk)
    {u v : ℝ} (huv : u ≤ v) : 0 ≤ Roads.fractionalOccurrenceCost ω R u v := by
  rw [Roads.fractionalOccurrenceCost_eq_primitive ω R huv]
  exact sub_nonneg.mpr (Roads.monotone_interpolateSequence (monotone_costPrimitive ω R) huv)

/-- Every forward physical subpiece costs at most the whole piece (zero costs allowed). -/
theorem fractionalOccurrenceCost_le_whole (ω : Config) (R : ParametrizedWalk)
    {a u v b : ℝ} (hau : a ≤ u) (huv : u ≤ v) (hvb : v ≤ b) :
    Roads.fractionalOccurrenceCost ω R u v ≤ Roads.fractionalOccurrenceCost ω R a b := by
  rw [Roads.fractionalOccurrenceCost_eq_primitive ω R huv,
    Roads.fractionalOccurrenceCost_eq_primitive ω R (hau.trans (huv.trans hvb))]
  have hm := Roads.monotone_interpolateSequence (monotone_costPrimitive ω R)
  exact sub_le_sub (hm hvb) (hm hau)

/-- A partial raw cost plus its start gauge is bounded by the whole corrected cost, the
two gauges and two linear displacements. -/
theorem abs_raw_add_startGauge_le (h : Plane →L[ℝ] ℝ) (ω : Config) (R : ParametrizedWalk)
    {a u b : ℝ} (hau : a ≤ u) (hub : u ≤ b) (ga gb : ℝ) :
    |P2.rawOccurrenceCost h ω R a u + ga| ≤
      |P2.rawOccurrenceCost h ω R a b - gb + ga| + 2 * |ga| + |gb| +
        |h (walkPoint R b - walkPoint R a)| + |h (walkPoint R u - walkPoint R a)| := by
  have hcost := fractionalOccurrenceCost_le_whole ω R (a := a) (u := a) (v := u) (b := b)
    le_rfl hau hub
  have hn := fractionalOccurrenceCost_nonneg ω R hau
  have ha := le_abs_self (P2.rawOccurrenceCost h ω R a b - gb + ga)
  have hga := neg_le_abs ga
  have hgb := le_abs_self gb
  have hh := le_abs_self (h (walkPoint R b - walkPoint R a))
  have hraw : |P2.rawOccurrenceCost h ω R a u| ≤
      Roads.fractionalOccurrenceCost ω R a u + |h (walkPoint R u - walkPoint R a)| := by
    rw [P2.rawOccurrenceCost_eq h ω R hau]
    exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg hn])
  rw [P2.rawOccurrenceCost_eq h ω R (hau.trans hub)] at ha ⊢
  exact (abs_add_le _ _).trans (by linarith only [hraw, hcost, ha, hga, hgb, hh])

/-- Pathwise remainder bound (new): the remainder at level `i` is bounded by the
charges and gauges of the single block of `i - 1` and two displacement terms. -/
theorem abs_endpointRemainder_le (h : Plane →L[ℝ] ℝ) (ω : Config) (R : ParametrizedWalk)
    (P : SlotPartition) (K : ℤ → ℝ) (g Z : ℤ → ℝ) (β : ℝ)
    (hclock : ∀ k, R.1.2 (K k) = (P.boundary k : ℝ))
    (hwhole : ∀ k, P2.rawOccurrenceCost h ω R (K k) (K (k + 1)) -
      g (P.boundary (k + 1)) + g (P.boundary k) =
        β * ∑ j ∈ Finset.Ico (P.boundary k) (P.boundary (k + 1)), Z j) (i : ℤ) :
    |endpointRemainder h ω R P K g Z β i| ≤
      2 * |β| * (∑ j ∈ Finset.Ico (P.block (i - 1)).1 (P.block (i - 1)).2, |Z j|) +
        2 * |g (P.block (i - 1)).1| + |g (P.block (i - 1)).2| +
        |h (walkPoint R (K (cutBlock P i + 1)) - walkPoint R (K (cutBlock P i)))| +
        |h (walkPoint R (cutParameter R i) - walkPoint R (K (cutBlock P i)))| := by
  have hcut := actualCut_in_previous_block R P K hclock i
  have hpart := abs_raw_add_startGauge_le h ω R hcut.1.le hcut.2
    (g (P.boundary (cutBlock P i))) (g (P.boundary (cutBlock P i + 1)))
  have hw := hwhole (cutBlock P i)
  rw [hw, cutBlock_left, cutBlock_right] at hpart
  have hbnd := cutBlock_bounds P i
  rw [cutBlock_left, cutBlock_right] at hbnd
  have hwholeabs : |β * ∑ j ∈ Finset.Ico (P.block (i - 1)).1 (P.block (i - 1)).2, Z j| ≤
      |β| * ∑ j ∈ Finset.Ico (P.block (i - 1)).1 (P.block (i - 1)).2, |Z j| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)
  have hsub : (∑ j ∈ Finset.Ico (P.block (i - 1)).1 i, |Z j|) ≤
      ∑ j ∈ Finset.Ico (P.block (i - 1)).1 (P.block (i - 1)).2, |Z j| :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico le_rfl hbnd.2)
      (fun j _ _ => abs_nonneg _)
  have hprefix : |β * ∑ j ∈ Finset.Ico (P.block (i - 1)).1 i, Z j| ≤
      |β| * ∑ j ∈ Finset.Ico (P.block (i - 1)).1 (P.block (i - 1)).2, |Z j| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans hsub) (abs_nonneg _)
  unfold endpointRemainder
  rw [cutBlock_left]
  have htri := abs_sub (P2.rawOccurrenceCost h ω R (K (cutBlock P i)) (cutParameter R i) +
    g (P.block (i - 1)).1) (β * ∑ j ∈ Finset.Ico (P.block (i - 1)).1 i, Z j)
  linarith only [htri, hpart, hwholeabs, hprefix]

/-- The remainder bound over a fixed window: with block spans `≤ D` and displacement
terms `≤ H`, `|E_i| ≤ 2|β| ∑_{[i-D, i+D]} |Z| + 3 ∑_{[i-D, i+D]} |g| + 2H`, a bound
independent of the number of periods. -/
theorem abs_endpointRemainder_le_window (h : Plane →L[ℝ] ℝ) (ω : Config)
    (R : ParametrizedWalk) (P : SlotPartition) (K : ℤ → ℝ) (g Z : ℤ → ℝ) (β H : ℝ) (D : ℤ)
    (hclock : ∀ k, R.1.2 (K k) = (P.boundary k : ℝ))
    (hwhole : ∀ k, P2.rawOccurrenceCost h ω R (K k) (K (k + 1)) -
      g (P.boundary (k + 1)) + g (P.boundary k) =
        β * ∑ j ∈ Finset.Ico (P.boundary k) (P.boundary (k + 1)), Z j)
    (hspan : ∀ j, (P.block j).2 - (P.block j).1 ≤ D) (i : ℤ)
    (hdisp : |h (walkPoint R (K (cutBlock P i + 1)) - walkPoint R (K (cutBlock P i)))| ≤ H ∧
      |h (walkPoint R (cutParameter R i) - walkPoint R (K (cutBlock P i)))| ≤ H) :
    |endpointRemainder h ω R P K g Z β i| ≤
      2 * |β| * (∑ j ∈ Finset.Icc (i - D) (i + D), |Z j|) +
        3 * (∑ j ∈ Finset.Icc (i - D) (i + D), |g j|) + 2 * H := by
  have hb := abs_endpointRemainder_le h ω R P K g Z β hclock hwhole i
  have hw := cutBlock_window P D i hspan
  have hZ : (∑ j ∈ Finset.Ico (P.block (i - 1)).1 (P.block (i - 1)).2, |Z j|) ≤
      ∑ j ∈ Finset.Icc (i - D) (i + D), |Z j| := by
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun j _ _ => abs_nonneg _)
    intro j hj
    have hj' := Finset.mem_Ico.mp hj
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hga : |g (P.block (i - 1)).1| ≤ ∑ j ∈ Finset.Icc (i - D) (i + D), |g j| :=
    Finset.single_le_sum (f := fun j => |g j|) (fun j _ => abs_nonneg _)
      (Finset.mem_Icc.mpr ⟨hw.1, by omega⟩)
  have hgb : |g (P.block (i - 1)).2| ≤ ∑ j ∈ Finset.Icc (i - D) (i + D), |g j| :=
    Finset.single_le_sum (f := fun j => |g j|) (fun j _ => abs_nonneg _)
      (Finset.mem_Icc.mpr ⟨by omega, hw.2.2.2⟩)
  have hβZ := mul_le_mul_of_nonneg_left hZ (by positivity : (0 : ℝ) ≤ 2 * |β|)
  linarith only [hb, hβZ, hga, hgb, hdisp.1, hdisp.2]

/-! ### Covariance of the complete remainder -/

/-- Simultaneous translation of the road (vertices by `z`, labels by `l`, levels by
`k`), the partition (by `-k`, with rebased enumeration), anchors, gauges and charges
translates the remainder exactly; the configuration is translated by `z`. -/
theorem endpointRemainder_rebase (h : Plane →L[ℝ] ℝ) (ω : Config)
    (R S : ParametrizedWalk) (P Q : SlotPartition) (K H g g' Z Z' : ℤ → ℝ) (β : ℝ)
    (k l : ℤ) (z : ℤ × ℤ)
    (hblock : ∀ j, Q.block j = ((P.block (j + k)).1 - k, (P.block (j + k)).2 - k))
    (hK : ∀ j, K (j + P.index k) = H j + l)
    (hv : ∀ j, R.1.1 (j + l) = S.1.1 j + z)
    (hc : ∀ u : ℝ, R.1.2 (u + l) = S.1.2 u + (k : ℝ))
    (hg : ∀ j, g (j + k) = g' j) (hZ : ∀ j, Z (j + k) = Z' j) (i : ℤ) :
    endpointRemainder h ω R P K g Z β (i + k) =
      endpointRemainder h (Shape.shift z ω) S Q H g' Z' β i := by
  have hi : cutBlock P (i + k) = cutBlock Q i + P.index k := by
    have hh := P.index_rebase Q k hblock (i - 1)
    simp only [cutBlock, show i - 1 + k = i + k - 1 by omega] at hh ⊢
    omega
  have hb : P.boundary (cutBlock P (i + k)) = Q.boundary (cutBlock Q i) + k := by
    rw [hi]
    have hh := P.boundary_rebase Q k hblock (cutBlock Q i)
    omega
  have hcut : cutParameter R ((i + k : ℤ) : ℝ) = cutParameter S i + l := by
    simpa only [Int.cast_add] using P1.cutParameter_rebase R S l (k : ℝ) hc i
  have hZ0 := Roads.integerPrimitive_reindex Z Z' k hZ i
  have hZ1 := Roads.integerPrimitive_reindex Z Z' k hZ (Q.boundary (cutBlock Q i))
  simp only [endpointRemainder, sum_Ico_integerPrimitive Z (cutBlock_bounds P (i + k)).1.le,
    sum_Ico_integerPrimitive Z' (cutBlock_bounds Q i).1.le]
  rw [hcut, hi, hK, rawOccurrenceCost_rebase h ω R S l z hv, ← hi, hb, hg, hZ0, hZ1]
  ring

end AhlbergHoffman.Strict.R415.Deterministic.Replacement
