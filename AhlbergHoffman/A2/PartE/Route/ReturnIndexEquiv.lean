/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartE.Core
public import AhlbergHoffman.A2.PartE.Infra.FirstReturn.Measure
public import AhlbergHoffman.A2.PartE.Route.Bridge

/-!
# The two-sided return times of a measurable equivalence

For a measurable equivalence `e` and a two-sided recurrent point `x ∈ biRecurrentSet e U`, the two-sided return
times `n_m(x) = returnIndex e e.symm U x m` of `U` satisfy, with `pairIter e e.symm` the `ℤ`-action of `e`:

* `pairIter e e.symm (n_m x) x ∈ U` for all `m ∈ ℤ`, and the orbit times in `U` are exactly the `n_m(x)`;
* `m ↦ n_m(x)` is strictly increasing, `n_m ≥ m` and `n_{-m} ≤ -m` for `m ∈ ℕ`;
* the `m`-th iterate of the first return map `T_U` (and of its inverse) is the point of the orbit at time `n_m`
  (`n_{-m}`);
* the cocycle identity `n_{i+j}(x) = n_i(x) + n_j(T_U^i x)`.

`pairIter` is the form of `crossIter` for a pair `(T, R)` of maps, so the statements transfer to
`S = crossStep D`, `S⁻¹ = crossBack D` (which invert each other only almost surely) by the almost sure layer of
`Route/ReturnIndexAe`.

* `returnIndex_spec_of_equiv`: the seven properties above.
-/

@[expose] public section

open MeasureTheory Filter Set

namespace AhlbergHoffman.A2.PartE
open PartB.CornerFlux PartB.CornerFlux.Contour PartD

/-- The `ℤ`-iterate of a pair `(T, R)` (`R = T⁻¹`) in the form of `crossIter`: `T^[n]` for `n ≥ 0` and `R^[-n]` for
`n < 0`. -/
def pairIter {X : Type*} (T R : X → X) (n : ℤ) (x : X) : X :=
  if 0 ≤ n then T^[n.toNat] x else R^[(-n).toNat] x

/-! ### The `ℤ`-action -/

private theorem retIdx_pairIter_natCast {X : Type*} (T R : X → X) (k : ℕ) (x : X) :
    pairIter T R (k : ℤ) x = T^[k] x := by
  simp [pairIter]

private theorem retIdx_pairIter_neg_natCast {X : Type*} (T R : X → X) (k : ℕ) (x : X) :
    pairIter T R (-(k : ℤ)) x = R^[k] x := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [pairIter]
  · have h1 : ¬ (0 ≤ -(k : ℤ)) := by omega
    rw [pairIter, ite_eq_right h1]
    simp only [neg_neg, Int.toNat_natCast]

private theorem retIdx_pairIter_eq_zpow {X : Type*} [MeasurableSpace X] (e : X ≃ᵐ X) (n : ℤ)
    (x : X) : pairIter e e.symm n x = ((e.toEquiv : Equiv.Perm X) ^ n) x := by
  rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
  · rw [retIdx_pairIter_natCast, zpow_natCast, ← Equiv.Perm.iterate_eq_pow]
    rfl
  · rw [retIdx_pairIter_neg_natCast, zpow_neg, zpow_natCast, ← inv_pow,
      ← Equiv.Perm.iterate_eq_pow]
    rfl

private theorem retIdx_pairIter_add {X : Type*} [MeasurableSpace X] (e : X ≃ᵐ X) (a b : ℤ) (x : X) :
    pairIter e e.symm (a + b) x = pairIter e e.symm a (pairIter e e.symm b x) := by
  rw [retIdx_pairIter_eq_zpow, retIdx_pairIter_eq_zpow, retIdx_pairIter_eq_zpow, zpow_add]
  rfl

/-! ### First returns along the orbit -/

private theorem retIdx_firstReturnTime_symm {X : Type*} [MeasurableSpace X] {e : X ≃ᵐ X}
    {U : Set X} {w : X} (hw : w ∈ biRecurrentSet e U) :
    firstReturnTime e U (firstReturnMap e.symm U w) = firstReturnTime e.symm U w := by
  have hw' : w ∈ biRecurrentSet e.symm U := by rw [biRecurrentSet_symm]; exact hw
  have hpos : 0 < firstReturnTime e.symm U w := firstReturnTime_pos_of_mem_biRecurrentSet hw'
  have hex : ∃ n, 0 < n ∧ e.symm^[n] w ∈ U := firstReturnTime_pos_iff.1 hpos
  have hw1 : firstReturnMap e.symm U w ∈ biRecurrentSet e U := by
    rw [← biRecurrentSet_symm]
    exact firstReturnMap_mem_biRecurrentSet hw'
  have hback : e^[firstReturnTime e.symm U w] (firstReturnMap e.symm U w) = w :=
    firstReturn_iterate_symm_iterate_self e _ w
  refine le_antisymm (firstReturnTime_le hpos (by rw [hback]; exact hw.1)) ?_
  by_contra hlt
  rw [not_le] at hlt
  have hspos : 0 < firstReturnTime e U (firstReturnMap e.symm U w) :=
    firstReturnTime_pos_of_mem_biRecurrentSet hw1
  have hsU : e^[firstReturnTime e U (firstReturnMap e.symm U w)] (firstReturnMap e.symm U w) ∈ U :=
    firstReturnMap_mem (firstReturnTime_pos_iff.1 hspos)
  have hxs : e^[firstReturnTime e U (firstReturnMap e.symm U w)] (firstReturnMap e.symm U w) =
      e.symm^[firstReturnTime e.symm U w - firstReturnTime e U (firstReturnMap e.symm U w)] w :=
    firstReturn_symm_iterate_iterate_apply e.symm hlt.le w
  rw [hxs] at hsU
  exact iterate_notMem_of_lt_firstReturnTime (by omega) (by omega) hsU

private theorem retIdx_returnTimeSum_succ {X : Type*} (T : X → X) (U : Set X) (k : ℕ) (x : X) :
    returnTimeSum T U (k + 1) x =
      returnTimeSum T U k x + firstReturnTime T U ((firstReturnMap T U)^[k] x) :=
  birkhoffSum_succ_apply _ _ _ _

private theorem retIdx_returnTimeSum_zero {X : Type*} (T : X → X) (U : Set X) (x : X) :
    returnTimeSum T U 0 x = 0 :=
  birkhoffSum_zero_apply _ _ _

private theorem retIdx_iterate_firstReturnMap {X : Type*} (T : X → X) (U : Set X) (x : X) (k : ℕ) :
    (firstReturnMap T U)^[k] x = T^[returnTimeSum T U k x] x := by
  induction k with
  | zero => simp [retIdx_returnTimeSum_zero]
  | succ k ih =>
    rw [Function.iterate_succ_apply', retIdx_returnTimeSum_succ, ih, firstReturnMap, add_comm,
      Function.iterate_add_apply]

private theorem retIdx_iterate_mem {X : Type*} [MeasurableSpace X] {e : X ≃ᵐ X} {U : Set X} {x : X}
    (hx : x ∈ biRecurrentSet e U) (k : ℕ) : (firstReturnMap e U)^[k] x ∈ biRecurrentSet e U :=
  (MapsTo.iterate (fun _ hy => firstReturnMap_mem_biRecurrentSet hy) k) hx

private theorem retIdx_iterate_symm_mem {X : Type*} [MeasurableSpace X] {e : X ≃ᵐ X} {U : Set X}
    {x : X} (hx : x ∈ biRecurrentSet e U) (k : ℕ) :
    (firstReturnMap e.symm U)^[k] x ∈ biRecurrentSet e U := by
  rw [← biRecurrentSet_symm] at hx ⊢
  exact retIdx_iterate_mem hx k

private theorem retIdx_sum_neg {X : Type*} [MeasurableSpace X] {e : X ≃ᵐ X} {U : Set X} {x : X}
    (hx : x ∈ biRecurrentSet e U) (k : ℕ) :
    ∑ i ∈ Finset.range k, (returnTime e U ((inducedBack e.symm U)^[i + 1] x) : ℤ) =
      (returnTimeSum e.symm U k x : ℤ) := by
  have hb : inducedBack e.symm U = firstReturnMap e.symm U :=
    funext (inducedBack_eq_firstReturnMap e.symm U)
  induction k with
  | zero => simp [retIdx_returnTimeSum_zero]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, retIdx_returnTimeSum_succ, hb, Function.iterate_succ_apply',
      returnTime_eq_firstReturnTime, retIdx_firstReturnTime_symm (retIdx_iterate_symm_mem hx k)]
    push_cast
    rfl

private theorem retIdx_returnIndex_neg {X : Type*} [MeasurableSpace X] {e : X ≃ᵐ X} {U : Set X}
    {x : X} (hx : x ∈ biRecurrentSet e U) (k : ℕ) :
    returnIndex e e.symm U x (-(k : ℤ)) = -(returnTimeSum e.symm U k x : ℤ) := by
  rcases k with _ | j
  · simp [retIdx_returnTimeSum_zero]
  · have h : -(((j + 1 : ℕ)) : ℤ) = Int.negSucc j := rfl
    rw [h]
    show -∑ i ∈ Finset.range (j + 1), (returnTime e U ((inducedBack e.symm U)^[i + 1] x) : ℤ) = _
    rw [retIdx_sum_neg hx]

/-! ### The orbit of a two-sided recurrent point -/

private theorem retIdx_orbit_pos {X : Type*} [MeasurableSpace X] (e : X ≃ᵐ X) (U : Set X) (x : X)
    (k : ℕ) :
    pairIter e e.symm (returnIndex e e.symm U x (k : ℤ)) x = (firstReturnMap e U)^[k] x := by
  rw [returnIndex_natCast, retIdx_pairIter_natCast, retIdx_iterate_firstReturnMap]

private theorem retIdx_orbit_neg {X : Type*} [MeasurableSpace X] {e : X ≃ᵐ X} {U : Set X} {x : X}
    (hx : x ∈ biRecurrentSet e U) (k : ℕ) :
    pairIter e e.symm (returnIndex e e.symm U x (-(k : ℤ))) x = (firstReturnMap e.symm U)^[k] x := by
  rw [retIdx_returnIndex_neg hx, retIdx_pairIter_neg_natCast, retIdx_iterate_firstReturnMap]

private theorem retIdx_step_pos {X : Type*} [MeasurableSpace X] {e : X ≃ᵐ X} {U : Set X} {x : X}
    (hx : x ∈ biRecurrentSet e U) (k : ℕ) :
    pairIter e e.symm (returnIndex e e.symm U x (k : ℤ)) x ∈ biRecurrentSet e U ∧
      returnIndex e e.symm U x ((k : ℤ) + 1) = returnIndex e e.symm U x (k : ℤ) +
        firstReturnTime e U (pairIter e e.symm (returnIndex e e.symm U x (k : ℤ)) x) ∧
      pairIter e e.symm (returnIndex e e.symm U x ((k : ℤ) + 1)) x =
        firstReturnMap e U (pairIter e e.symm (returnIndex e e.symm U x (k : ℤ)) x) := by
  have h1 : ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [h1, retIdx_orbit_pos, retIdx_orbit_pos, returnIndex_natCast, returnIndex_natCast,
    retIdx_returnTimeSum_succ, Function.iterate_succ_apply']
  refine ⟨retIdx_iterate_mem hx k, ?_, rfl⟩
  push_cast
  rfl

private theorem retIdx_step_neg {X : Type*} [MeasurableSpace X] {e : X ≃ᵐ X} {U : Set X} {x : X}
    (hx : x ∈ biRecurrentSet e U) (k : ℕ) :
    pairIter e e.symm (returnIndex e e.symm U x (-((k + 1 : ℕ) : ℤ))) x ∈ biRecurrentSet e U ∧
      returnIndex e e.symm U x (-(k : ℤ)) = returnIndex e e.symm U x (-((k + 1 : ℕ) : ℤ)) +
        firstReturnTime e U
          (pairIter e e.symm (returnIndex e e.symm U x (-((k + 1 : ℕ) : ℤ))) x) ∧
      pairIter e e.symm (returnIndex e e.symm U x (-(k : ℤ))) x =
        firstReturnMap e U (pairIter e e.symm (returnIndex e e.symm U x (-((k + 1 : ℕ) : ℤ))) x) := by
  have hz : (firstReturnMap e.symm U)^[k] x ∈ biRecurrentSet e U := retIdx_iterate_symm_mem hx k
  have hz' : (firstReturnMap e.symm U)^[k] x ∈ biRecurrentSet e.symm U := by
    rw [biRecurrentSet_symm]; exact hz
  rw [retIdx_orbit_neg hx, retIdx_orbit_neg hx, retIdx_returnIndex_neg hx,
    retIdx_returnIndex_neg hx, retIdx_returnTimeSum_succ, Function.iterate_succ_apply',
    retIdx_firstReturnTime_symm hz]
  refine ⟨?_, ?_, ?_⟩
  · have h := retIdx_iterate_symm_mem hx (k + 1)
    rwa [Function.iterate_succ_apply'] at h
  · push_cast
    ring
  · have h := firstReturnMap_symm_firstReturnMap hz'
    rw [MeasurableEquiv.symm_symm] at h
    exact h.symm

private theorem retIdx_step {X : Type*} [MeasurableSpace X] {e : X ≃ᵐ X} {U : Set X} {x : X}
    (hx : x ∈ biRecurrentSet e U) (m : ℤ) :
    pairIter e e.symm (returnIndex e e.symm U x m) x ∈ biRecurrentSet e U ∧
      returnIndex e e.symm U x (m + 1) = returnIndex e e.symm U x m +
        firstReturnTime e U (pairIter e e.symm (returnIndex e e.symm U x m) x) ∧
      pairIter e e.symm (returnIndex e e.symm U x (m + 1)) x =
        firstReturnMap e U (pairIter e e.symm (returnIndex e e.symm U x m) x) := by
  rcases Int.eq_nat_or_neg m with ⟨k, rfl | rfl⟩
  · exact retIdx_step_pos hx k
  · rcases k with _ | j
    · simpa using retIdx_step_pos hx 0
    · have h : -((j + 1 : ℕ) : ℤ) + 1 = -(j : ℤ) := by push_cast; ring
      rw [h]
      exact retIdx_step_neg hx j

/-! ### Monotonicity, the orbit times in `U`, and the cocycle identity -/

private theorem retIdx_strictMono {X : Type*} [MeasurableSpace X] {e : X ≃ᵐ X} {U : Set X} {x : X}
    (hx : x ∈ biRecurrentSet e U) : StrictMono (returnIndex e e.symm U x) := by
  refine strictMono_int_of_lt_succ fun m => ?_
  obtain ⟨hm, hstep, -⟩ := retIdx_step hx m
  have hpos := firstReturnTime_pos_of_mem_biRecurrentSet hm
  rw [hstep]
  omega

private theorem retIdx_bounds {X : Type*} [MeasurableSpace X] {e : X ≃ᵐ X} {U : Set X} {x : X}
    (hx : x ∈ biRecurrentSet e U) (m : ℕ) :
    (m : ℤ) ≤ returnIndex e e.symm U x (m : ℤ) ∧
      returnIndex e e.symm U x (-(m : ℤ)) ≤ -(m : ℤ) := by
  have hmono := retIdx_strictMono hx
  induction m with
  | zero => simp
  | succ k ih =>
    have h1 : (k : ℤ) < ((k + 1 : ℕ) : ℤ) := by omega
    have h2 : -((k + 1 : ℕ) : ℤ) < -(k : ℤ) := by omega
    have h3 := hmono h1
    have h4 := hmono h2
    omega

private theorem retIdx_mem_iff {X : Type*} [MeasurableSpace X] {e : X ≃ᵐ X} {U : Set X} {x : X}
    (hx : x ∈ biRecurrentSet e U) (n : ℤ) :
    pairIter e e.symm n x ∈ U ↔ ∃ m : ℤ, returnIndex e e.symm U x m = n := by
  constructor
  · intro hn
    classical
    have hbdd : ∃ b : ℤ, ∀ z : ℤ, returnIndex e e.symm U x z ≤ n → z ≤ b := by
      refine ⟨n.natAbs, fun z hz => ?_⟩
      by_contra hlt
      rw [not_le] at hlt
      obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ z by omega)
      have := (retIdx_bounds hx k).1
      omega
    have hinh : ∃ z : ℤ, returnIndex e e.symm U x z ≤ n :=
      ⟨-(n.natAbs : ℤ), by have := (retIdx_bounds hx n.natAbs).2; omega⟩
    obtain ⟨m, hm, hmax⟩ := Int.exists_greatest_of_bdd hbdd hinh
    obtain ⟨hmem, hstep, -⟩ := retIdx_step hx m
    have hlt : n < returnIndex e e.symm U x (m + 1) := by
      by_contra h
      have := hmax (m + 1) (not_lt.1 h)
      omega
    by_cases hnc : n = returnIndex e e.symm U x m
    · exact ⟨m, hnc.symm⟩
    · exfalso
      have hk0 : 0 < (n - returnIndex e e.symm U x m).toNat := by omega
      have hk : (n - returnIndex e e.symm U x m).toNat <
          firstReturnTime e U (pairIter e e.symm (returnIndex e e.symm U x m) x) := by omega
      have hnot := iterate_notMem_of_lt_firstReturnTime hk0 hk
      have hn' : n = ((n - returnIndex e e.symm U x m).toNat : ℤ) + returnIndex e e.symm U x m := by
        omega
      rw [hn', retIdx_pairIter_add, retIdx_pairIter_natCast] at hn
      exact hnot hn
  · rintro ⟨m, rfl⟩
    exact biRecurrentSet_subset e U (retIdx_step hx m).1

private theorem retIdx_eq_of_range {f₁ f₂ : ℤ → ℤ} (h₁ : StrictMono f₁) (h₂ : StrictMono f₂)
    (hr : Set.range f₁ = Set.range f₂) (h0 : f₁ 0 = f₂ 0) : f₁ = f₂ := by
  have up : ∀ j, f₁ j = f₂ j → f₁ (j + 1) = f₂ (j + 1) := by
    intro j hj
    obtain ⟨a, ha⟩ : f₁ (j + 1) ∈ Set.range f₂ := hr ▸ ⟨j + 1, rfl⟩
    obtain ⟨b, hb⟩ : f₂ (j + 1) ∈ Set.range f₁ := hr ▸ ⟨j + 1, rfl⟩
    have h1 : j < a := h₂.lt_iff_lt.1 (by rw [ha, ← hj]; exact h₁ (by omega))
    have h2 : j < b := h₁.lt_iff_lt.1 (by rw [hb, hj]; exact h₂ (by omega))
    have h3 : f₂ (j + 1) ≤ f₂ a := h₂.monotone (by omega)
    have h4 : f₁ (j + 1) ≤ f₁ b := h₁.monotone (by omega)
    omega
  have down : ∀ j, f₁ j = f₂ j → f₁ (j - 1) = f₂ (j - 1) := by
    intro j hj
    obtain ⟨a, ha⟩ : f₁ (j - 1) ∈ Set.range f₂ := hr ▸ ⟨j - 1, rfl⟩
    obtain ⟨b, hb⟩ : f₂ (j - 1) ∈ Set.range f₁ := hr ▸ ⟨j - 1, rfl⟩
    have h1 : a < j := h₂.lt_iff_lt.1 (by rw [ha, ← hj]; exact h₁ (by omega))
    have h2 : b < j := h₁.lt_iff_lt.1 (by rw [hb, hj]; exact h₂ (by omega))
    have h3 : f₂ a ≤ f₂ (j - 1) := h₂.monotone (by omega)
    have h4 : f₁ b ≤ f₁ (j - 1) := h₁.monotone (by omega)
    omega
  exact funext fun j => Int.induction_on j h0 (fun i ih => up _ ih) (fun i ih => down _ ih)

private theorem retIdx_cocycle {X : Type*} [MeasurableSpace X] {e : X ≃ᵐ X} {U : Set X} {x : X}
    (hx : x ∈ biRecurrentSet e U) (i j : ℤ) :
    returnIndex e e.symm U x (i + j) = returnIndex e e.symm U x i +
      returnIndex e e.symm U (pairIter e e.symm (returnIndex e e.symm U x i) x) j := by
  have hx' : pairIter e e.symm (returnIndex e e.symm U x i) x ∈ biRecurrentSet e U :=
    (retIdx_step hx i).1
  have hmono := retIdx_strictMono hx
  have key : (fun j => returnIndex e e.symm U x (i + j) - returnIndex e e.symm U x i) =
      returnIndex e e.symm U (pairIter e e.symm (returnIndex e e.symm U x i) x) := by
    refine retIdx_eq_of_range ?_ (retIdx_strictMono hx') ?_ ?_
    · intro a b hab
      have := hmono (show i + a < i + b by omega)
      simp only
      omega
    · ext n
      have h1 := retIdx_mem_iff hx' n
      have h2 := retIdx_mem_iff hx (n + returnIndex e e.symm U x i)
      rw [retIdx_pairIter_add] at h2
      simp only [Set.mem_range]
      rw [← h1, h2]
      constructor
      · rintro ⟨j, hj⟩
        exact ⟨i + j, by omega⟩
      · rintro ⟨m, hm⟩
        exact ⟨m - i, by simp only [add_sub_cancel]; omega⟩
    · simp
  have h : returnIndex e e.symm U x (i + j) - returnIndex e e.symm U x i =
      returnIndex e e.symm U (pairIter e e.symm (returnIndex e e.symm U x i) x) j := congrFun key j
  omega

/-- The two-sided return times of a two-sided recurrent point, for a measurable equivalence. -/
theorem returnIndex_spec_of_equiv {X : Type*} [MeasurableSpace X] (e : X ≃ᵐ X) {U : Set X} {x : X}
    (hx : x ∈ biRecurrentSet e U) :
    (∀ m : ℤ, pairIter e e.symm (returnIndex e e.symm U x m) x ∈ U) ∧
      StrictMono (returnIndex e e.symm U x) ∧
      (∀ m : ℕ, (m : ℤ) ≤ returnIndex e e.symm U x m ∧ returnIndex e e.symm U x (-(m : ℤ)) ≤ -(m : ℤ)) ∧
      (∀ n : ℤ, pairIter e e.symm n x ∈ U ↔ ∃ m : ℤ, returnIndex e e.symm U x m = n) ∧
      (∀ m : ℕ, (inducedMap e U)^[m] x = pairIter e e.symm (returnIndex e e.symm U x m) x) ∧
      (∀ m : ℕ, (inducedBack e.symm U)^[m] x = pairIter e e.symm (returnIndex e e.symm U x (-(m : ℤ))) x) ∧
      ∀ i j : ℤ, returnIndex e e.symm U x (i + j) =
        returnIndex e e.symm U x i + returnIndex e e.symm U (pairIter e e.symm (returnIndex e e.symm U x i) x) j := by
  refine ⟨fun m => biRecurrentSet_subset e U (retIdx_step hx m).1, retIdx_strictMono hx,
    retIdx_bounds hx, retIdx_mem_iff hx, fun m => ?_, fun m => ?_, retIdx_cocycle hx⟩
  · rw [show inducedMap e U = firstReturnMap e U from funext (inducedMap_eq_firstReturnMap e U),
      retIdx_orbit_pos]
  · rw [show inducedBack e.symm U = firstReturnMap e.symm U from
      funext (inducedBack_eq_firstReturnMap e.symm U), retIdx_orbit_neg hx]

end AhlbergHoffman.A2.PartE
