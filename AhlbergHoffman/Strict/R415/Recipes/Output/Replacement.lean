/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Output.Charge
public import AhlbergHoffman.Strict.R415.Integrator.HLocal
public import AhlbergHoffman.Strict.R415.Deterministic.Replacement.Witnesses
import Mathlib.Tactic

/-! # The replacement estimate on the common world (H6)

For one direction, the stationary charge `slotCharge` of `Charge.lean` is integrated
under the world law. The proof of the replacement lemma runs as follows:
* the covered mask is at most the number of flags in a window of
  `L + 2B + 1 = H_*` slots, so its mean is at most `H_* p`;
* an uncovered flag has a remote flag or a failed remote test as a
  deterministic witness, each independent of `Z_0` (radius `R < B`), so
  `E[Z_0^+ F_0 (1 - O_0)] ≤ C₀ (2 G_* p + 2 (L_* + 1) δ)`;
* retained costs are at most their clipped values plus `M O_i` plus the
  uncovered positive part;
* the spare charge sent to a root is at most the spare costs of the slots
  it can cover, times its own flag, so the spare independence gives `H_* C_V p`;
* a replacement costs at most `2 K_δ` plus the spare costs.
Stationarity of the charge means follows from joint covariance of the inputs under a
measure-preserving shift. All statements are about functions on the probability space
on which they are evaluated; `replacementEstimates_of_interface` instantiates them on
the world `I.Ω` with law `I.Q F`.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped Classical NNReal ENNReal

namespace AhlbergHoffman.Strict.R415.Recipes.Output

open Integrator Deterministic.Replacement

section Generic

variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]

/-! ### Measurability of the finite replacement rule -/

theorem measurable_shortCluster {F : ℤ → Ω → Prop} (hF : ∀ j, Measurable (F j)) (G L a b : ℤ) :
    Measurable fun ω => ShortCluster (fun j => F j ω) G L a b := by
  unfold ShortCluster
  fun_prop

theorem measurable_acceptedCluster {F Um Up : ℤ → Ω → Prop} (hF : ∀ j, Measurable (F j))
    (hUm : ∀ j, Measurable (Um j)) (hUp : ∀ j, Measurable (Up j)) (G L B a b : ℤ) :
    Measurable fun ω =>
      AcceptedCluster (fun j => F j ω) (fun j => Um j ω) (fun j => Up j ω) G L B a b := by
  unfold AcceptedCluster
  exact (measurable_shortCluster hF G L a b).and ((hUm (a - B)).and (hUp (b + B)))

theorem measurable_covered {F Um Up : ℤ → Ω → Prop} (hF : ∀ j, Measurable (F j))
    (hUm : ∀ j, Measurable (Um j)) (hUp : ∀ j, Measurable (Up j)) (G L B i : ℤ) :
    Measurable fun ω => Covered (fun j => F j ω) (fun j => Um j ω) (fun j => Up j ω) G L B i := by
  have hA := measurable_acceptedCluster hF hUm hUp G L B
  unfold Covered
  fun_prop

/-- The flag and test predicates of measurable inputs are measurable. -/
theorem measurable_flag {Z : ℤ → Ω → ℝ} (hZ : ∀ j, Measurable (Z j)) (M : ℝ) (j : ℤ) :
    Measurable fun ω => M < Z j ω :=
  measurableSet_setOfPred.mp (measurableSet_lt measurable_const (hZ j))

theorem measurable_test {C : ℤ → Ω → ℝ} (hC : ∀ j, Measurable (C j)) (K : ℝ) (j : ℤ) :
    Measurable fun ω => |C j ω| ≤ K :=
  measurableSet_setOfPred.mp (measurableSet_le (continuous_abs.measurable.comp (hC j))
    measurable_const)

theorem measurable_slotCharge {Z Cm Cp spare : ℤ → Ω → ℝ} (hZ : ∀ j, Measurable (Z j))
    (hCm : ∀ j, Measurable (Cm j)) (hCp : ∀ j, Measurable (Cp j))
    (hS : ∀ j, Measurable (spare j)) (K M : ℝ) (R : ℕ) (i : ℤ) :
    Measurable fun ω => slotCharge (fun j => Z j ω) (fun j => Cm j ω) (fun j => Cp j ω)
      (fun j => spare j ω) K M R i := by
  have hF := measurable_flag hZ M
  have hUm := measurable_test hCm K
  have hUp := measurable_test hCp K
  have h1 : Measurable fun ω => if Covered (fun j => M < Z j ω) (fun j => |Cm j ω| ≤ K)
      (fun j => |Cp j ω| ≤ K) (clusterGap R) (clusterLength R) (clusterMargin R) i then 0
      else Z i ω :=
    Measurable.ite (measurable_covered hF hUm hUp _ _ _ _).setOf measurable_const (hZ i)
  have hC (b : ℤ) : Measurable fun ω => replacementCost (fun j => Cm j ω) (fun j => Cp j ω)
      (fun j => spare j ω) (clusterMargin R) i b := by
    unfold replacementCost
    exact ((hCm _).add (Finset.measurable_sum _ fun k _ => hS k)).add (hCp _)
  have h2 : Measurable fun ω => rootReplacementCost (fun j => M < Z j ω) (fun j => |Cm j ω| ≤ K)
      (fun j => |Cp j ω| ≤ K) (replacementCost (fun j => Cm j ω) (fun j => Cp j ω)
        (fun j => spare j ω) (clusterMargin R)) (clusterGap R) (clusterLength R)
        (clusterMargin R) i := by
    unfold rootReplacementCost
    exact Finset.measurable_sum _ fun b _ =>
      Measurable.ite (measurable_acceptedCluster hF hUm hUp _ _ _ _ _).setOf (hC b)
        measurable_const
  exact h1.add h2

theorem integrable_slotCharge {Z Cm Cp spare : ℤ → Ω → ℝ} (hZ : ∀ j, Measurable (Z j))
    (hCm : ∀ j, Measurable (Cm j)) (hCp : ∀ j, Measurable (Cp j))
    (hS : ∀ j, Measurable (spare j)) (hZi : ∀ j, Integrable (Z j) Q)
    (hSi : ∀ j, Integrable (spare j) Q) {K : ℝ} (hK : 0 ≤ K) (M : ℝ) (R : ℕ) (i : ℤ) :
    Integrable (fun ω => slotCharge (fun j => Z j ω) (fun j => Cm j ω) (fun j => Cp j ω)
      (fun j => spare j ω) K M R i) Q := by
  have hsum : Integrable (fun ω => ∑ d ∈ Finset.Icc (-(clusterLength R + clusterMargin R))
      (clusterLength R + clusterMargin R), |spare (i + d) ω|) Q :=
    integrable_finsetSum _ fun d _ => (hSi (i + d)).abs
  have hg : Integrable (fun ω => |Z i ω| + (2 * K + ∑ d ∈ Finset.Icc
      (-(clusterLength R + clusterMargin R)) (clusterLength R + clusterMargin R),
        |spare (i + d) ω|)) Q :=
    (hZi i).abs.add ((integrable_const (2 * K)).add hsum)
  refine Integrable.mono' hg (measurable_slotCharge hZ hCm hCp hS K M R i).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs]
  exact abs_slotCharge_le _ _ _ _ hK R i

/-! ### Indicator integrals -/

theorem integrable_ite_one {P : Ω → Prop} {_ : DecidablePred P} (hP : Measurable P) :
    Integrable (fun ω => if P ω then (1 : ℝ) else 0) Q := by
  refine Integrable.mono' (integrable_const (1 : ℝ))
    (Measurable.ite hP.setOf measurable_const measurable_const).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => ?_)
  split <;> norm_num

omit [IsProbabilityMeasure Q] in
theorem integral_ite_one {P : Ω → Prop} {_ : DecidablePred P} (hP : Measurable P) :
    ∫ ω, (if P ω then (1 : ℝ) else 0) ∂Q = Q.real {ω | P ω} := by
  rw [← integral_indicator_one hP.setOf]
  congr 1
  funext ω
  by_cases h : P ω
  · rw [ite_eq_left h, Set.indicator_of_mem (show ω ∈ {ω | P ω} from h)]
    rfl
  · rw [ite_eq_right h, Set.indicator_of_notMem (show ω ∉ {ω | P ω} from h)]

omit [IsProbabilityMeasure Q] in
/-- The product of a function of `X` and an indicator of `Y`, for independent `X, Y`. -/
theorem integral_mul_ite_of_indepFun {X Y : Ω → ℝ} (hXY : IndepFun X Y Q) (hX : Measurable X)
    (hY : Measurable Y) {f : ℝ → ℝ} (hf : Measurable f) {T : Set ℝ} (hT : MeasurableSet T)
    {P : Ω → Prop} {_ : DecidablePred P} (hP : ∀ ω, P ω ↔ Y ω ∈ T) :
    ∫ ω, f (X ω) * (if P ω then (1 : ℝ) else 0) ∂Q = (∫ ω, f (X ω) ∂Q) * Q.real {ω | P ω} := by
  have hind : Measurable (T.indicator (1 : ℝ → ℝ)) := measurable_one.indicator hT
  have h := hXY.comp hf hind
  have he : (fun ω => f (X ω) * (if P ω then (1 : ℝ) else 0)) =
      fun ω => (f ∘ X) ω * (T.indicator 1 ∘ Y) ω := by
    funext ω
    congr 1
    by_cases hp : P ω
    · rw [ite_eq_left hp, Function.comp_apply, Set.indicator_of_mem ((hP ω).mp hp)]
      rfl
    · rw [ite_eq_right hp, Function.comp_apply,
        Set.indicator_of_notMem (fun hy => hp ((hP ω).mpr hy))]
  rw [he, h.integral_fun_mul_eq_mul_integral (hf.comp hX).aestronglyMeasurable
    (hind.comp hY).aestronglyMeasurable]
  congr 1
  have hs : {ω | P ω} = Y ⁻¹' T := by
    ext ω
    exact hP ω
  rw [hs, ← integral_indicator_one (hY hT)]
  rfl

/-! ### The mean of the slot charge -/

theorem card_Icc_real (a b : ℤ) (h : a ≤ b + 1) :
    ((Finset.Icc a b).card : ℝ) = (b : ℝ) + 1 - a := by
  have hh := Int.card_Icc_of_le a b h
  exact_mod_cast hh

omit [IsProbabilityMeasure Q] in
theorem probReal_flag_eq {Z : ℤ → Ω → ℝ} (hZ : ∀ j, Measurable (Z j))
    (hlaw : ∀ j, Q.map (Z j) = Q.map (Z 0)) (M : ℝ) (j : ℤ) :
    Q.real {ω | M < Z j ω} = Q.real {ω | M < Z 0 ω} := by
  have h1 : Q.real {ω | M < Z j ω} = (Q.map (Z j)).real (Set.Ioi M) := by
    rw [map_measureReal_apply (hZ j) measurableSet_Ioi]
    rfl
  have h2 : Q.real {ω | M < Z 0 ω} = (Q.map (Z 0)).real (Set.Ioi M) := by
    rw [map_measureReal_apply (hZ 0) measurableSet_Ioi]
    rfl
  rw [h1, h2, hlaw j]

/-- (improvement:flags:eq8) for the integrated slot charge, with the exact source
constants `H_* = L + 2B + 1`, `G_* = G`, `L_* = L`. -/
theorem integral_slotCharge_le {Z Cm Cp spare : ℤ → Ω → ℝ} {K M C₀ CV δ : ℝ} {R : ℕ}
    (hK : 0 ≤ K) (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    (hZ : ∀ j, Measurable (Z j)) (hCm : ∀ j, Measurable (Cm j)) (hCp : ∀ j, Measurable (Cp j))
    (hS : ∀ j, Measurable (spare j)) (hZi : ∀ j, Integrable (Z j) Q)
    (hSi : ∀ j, Integrable (spare j) Q) (hlaw : ∀ j, Q.map (Z j) = Q.map (Z 0))
    (hpos : ∫ ω, max (Z 0 ω) 0 ∂Q ≤ C₀) (hV : ∀ j, ∫ ω, |spare j ω| ∂Q ≤ CV)
    (hfm : ∀ j, Q {ω | ¬|Cm j ω| ≤ K} ≤ ENNReal.ofReal δ)
    (hfp : ∀ j, Q {ω | ¬|Cp j ω| ≤ K} ≤ ENNReal.ofReal δ)
    (hiZ : ∀ j : ℤ, (R : ℤ) < |j| → IndepFun (Z 0) (Z j) Q)
    (him : ∀ j : ℤ, (R : ℤ) < |j| → IndepFun (Z 0) (Cm j) Q)
    (hip : ∀ j : ℤ, (R : ℤ) < |j| → IndepFun (Z 0) (Cp j) Q)
    (hiV : ∀ j, IndepFun (spare j) (Z 0) Q) :
    ∫ ω, slotCharge (fun j => Z j ω) (fun j => Cm j ω) (fun j => Cp j ω) (fun j => spare j ω)
        K M R 0 ∂Q ≤
      (∫ ω, max (-M) (min (Z 0 ω) M) ∂Q) +
        ((clusterLength R : ℝ) + 2 * (clusterMargin R : ℝ) + 1) * M * Q.real {ω | M < Z 0 ω} +
        C₀ * (2 * (clusterGap R : ℝ) * Q.real {ω | M < Z 0 ω} +
          2 * ((clusterLength R : ℝ) + 1) * δ) +
        (((clusterLength R : ℝ) + 2 * (clusterMargin R : ℝ) + 1) * CV + 2 * K) *
          Q.real {ω | M < Z 0 ω} := by
  -- notation
  set B := clusterMargin R with hBdef
  set G := clusterGap R with hGdef
  set L := clusterLength R with hLdef
  set p := Q.real {ω | M < Z 0 ω} with hpdef
  have hB0 : 0 ≤ B := (clusterMargin_pos R).le
  have hL0 : 0 ≤ L := clusterLength_nonneg R
  have hG0 : 0 ≤ G := by
    have := clusterGap_ge R
    omega
  have hRL : 2 * (R : ℤ) ≤ L := by
    rw [hLdef]
    unfold clusterLength clusterMargin
    omega
  have hRB : (R : ℤ) < B := by
    rw [hBdef]
    unfold clusterMargin
    omega
  have hF := measurable_flag hZ M
  have hUm := measurable_test hCm K
  have hUp := measurable_test hCp K
  have hp0 : 0 ≤ p := measureReal_nonneg
  have hC₀ : 0 ≤ C₀ := (integral_nonneg fun ω => le_max_right _ _).trans hpos
  have hCV : 0 ≤ CV := (integral_nonneg fun ω => abs_nonneg _).trans (hV 0)
  have hZp : Integrable (fun ω => max (Z 0 ω) 0) Q := (hZi 0).sup (integrable_const 0)
  have hflag (j : ℤ) : Q.real {ω | M < Z j ω} = p := probReal_flag_eq hZ hlaw M j
  -- the window sets
  let s2 := Finset.Icc (0 - L - B) (0 + B)
  let s3 := remoteIndices (R : ℤ) G 0
  let s4 := Finset.Icc (0 - L - B) (0 - B)
  let s5 := Finset.Icc (0 + B) (0 + L + B)
  let s7 := Finset.Icc (-B) (L + B)
  -- the bounding pieces
  let b1 := fun ω => max (-M) (min (Z 0 ω) M)
  let b2 := fun ω => M * ∑ a ∈ s2, (if M < Z a ω then (1 : ℝ) else 0)
  let b3 := fun ω => ∑ j ∈ s3, max (Z 0 ω) 0 * (if M < Z j ω then (1 : ℝ) else 0)
  let b4 := fun ω => ∑ j ∈ s4, max (Z 0 ω) 0 * (if |Cm j ω| ≤ K then (0 : ℝ) else 1)
  let b5 := fun ω => ∑ j ∈ s5, max (Z 0 ω) 0 * (if |Cp j ω| ≤ K then (0 : ℝ) else 1)
  let b6 := fun ω => if M < Z 0 ω then 2 * K else (0 : ℝ)
  let b7 := fun ω => ∑ d ∈ s7, if M < Z 0 ω then |spare (0 + d) ω| else 0
  -- pathwise domination
  have hpath : ∀ ω, slotCharge (fun j => Z j ω) (fun j => Cm j ω) (fun j => Cp j ω)
      (fun j => spare j ω) K M R 0 ≤ b1 ω + b2 ω + (b3 ω + b4 ω + b5 ω) + (b6 ω + b7 ω) := by
    intro ω
    have hdec := slotCharge_le_decomposition (fun j => Z j ω) (fun j => Cm j ω)
      (fun j => Cp j ω) (fun j => spare j ω) hK hM R 0
    have hcov := covered_indicator_le_sum (fun j => M < Z j ω) (fun j => |Cm j ω| ≤ K)
      (fun j => |Cp j ω| ≤ K) G L B 0
    have hunc := uncovered_flag_indicator_le (F := fun j => M < Z j ω)
      (Um := fun j => |Cm j ω| ≤ K) (Up := fun j => |Cp j ω| ≤ K) (G := G) (i := 0)
      (Nat.cast_nonneg R) hB0 hRL
    have hsp := spareRootCharge_le_flag (fun j => M < Z j ω) (fun j => |Cm j ω| ≤ K)
      (fun j => |Cp j ω| ≤ K) (fun j => abs_nonneg (spare j ω)) (G := G) (B := B) hL0 0
    have h2 : (if Covered (fun j => M < Z j ω) (fun j => |Cm j ω| ≤ K) (fun j => |Cp j ω| ≤ K)
        G L B 0 then M else 0) ≤ b2 ω := by
      have hm := mul_le_mul_of_nonneg_left hcov hM
      refine le_trans ?_ hm
      split <;> simp
    have h3 : (if M < Z 0 ω ∧ ¬Covered (fun j => M < Z j ω) (fun j => |Cm j ω| ≤ K)
        (fun j => |Cp j ω| ≤ K) G L B 0 then max (Z 0 ω) 0 else 0) ≤ b3 ω + b4 ω + b5 ω := by
      have hm := mul_le_mul_of_nonneg_left hunc (le_max_right (Z 0 ω) 0)
      simp only [b3, b4, b5, ← Finset.mul_sum, ← mul_add]
      refine le_trans ?_ hm
      split <;> simp
    have h7 : spareRootCharge (fun j => M < Z j ω) (fun j => |Cm j ω| ≤ K)
        (fun j => |Cp j ω| ≤ K) (fun j => |spare j ω|) G L B 0 ≤ b7 ω := hsp
    linarith only [hdec, h2, h3, h7]
  -- integrability of the pieces
  have hI1 : Integrable b1 Q := by
    refine Integrable.mono' (integrable_const M) ?_ (Filter.Eventually.of_forall fun ω => ?_)
    · exact (measurable_const.max ((hZ 0).min measurable_const)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_le]
      exact ⟨le_max_left (-M) (min (Z 0 ω) M), max_le (by linarith only [hM]) (min_le_right _ _)⟩
  have hI2 : Integrable b2 Q :=
    (integrable_finsetSum _ fun a _ => integrable_ite_one (hF a)).const_mul M
  have hmulZ (P : Ω → Prop) (hP : Measurable P) :
      Integrable (fun ω => max (Z 0 ω) 0 * (if P ω then (1 : ℝ) else 0)) Q := by
    refine Integrable.mono' hZp ?_ (Filter.Eventually.of_forall fun ω => ?_)
    · exact (((hZ 0).max measurable_const).mul
        (Measurable.ite hP.setOf measurable_const measurable_const)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (le_max_right _ _)]
      apply mul_le_of_le_one_right (le_max_right _ _)
      split <;> norm_num
  have hmulZ' (P : Ω → Prop) (hP : Measurable P) :
      Integrable (fun ω => max (Z 0 ω) 0 * (if P ω then (0 : ℝ) else 1)) Q := by
    refine Integrable.mono' hZp ?_ (Filter.Eventually.of_forall fun ω => ?_)
    · exact (((hZ 0).max measurable_const).mul
        (Measurable.ite hP.setOf measurable_const measurable_const)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (le_max_right _ _)]
      apply mul_le_of_le_one_right (le_max_right _ _)
      split <;> norm_num
  have hI3 : Integrable b3 Q := integrable_finsetSum _ fun j _ => hmulZ _ (hF j)
  have hI4 : Integrable b4 Q := integrable_finsetSum _ fun j _ => hmulZ' _ (hUm j)
  have hI5 : Integrable b5 Q := integrable_finsetSum _ fun j _ => hmulZ' _ (hUp j)
  have hI6 : Integrable b6 Q := by
    have he : b6 = fun ω => 2 * K * (if M < Z 0 ω then (1 : ℝ) else 0) := by
      funext ω
      simp only [b6]
      split <;> simp
    rw [he]
    exact (integrable_ite_one (hF 0)).const_mul (2 * K)
  have hspare (d : ℤ) : Integrable (fun ω => if M < Z 0 ω then |spare (0 + d) ω| else 0) Q := by
    refine Integrable.mono' (hSi (0 + d)).abs ?_ (Filter.Eventually.of_forall fun ω => ?_)
    · exact (Measurable.ite (hF 0).setOf (continuous_abs.measurable.comp (hS (0 + d)))
        measurable_const).aestronglyMeasurable
    · rw [Real.norm_eq_abs]
      split
      · rw [abs_abs]
      · rw [abs_zero]
        exact abs_nonneg _
  have hI7 : Integrable b7 Q := integrable_finsetSum _ fun d _ => hspare d
  -- the integrals of the pieces
  have hJ2 : ∫ ω, b2 ω ∂Q = M * (((L : ℝ) + 2 * B + 1) * p) := by
    simp only [b2]
    rw [integral_const_mul, integral_finsetSum _ fun a _ => integrable_ite_one (hF a)]
    congr 1
    rw [Finset.sum_congr rfl fun a _ => (integral_ite_one (hF a)).trans (hflag a),
      Finset.sum_const, nsmul_eq_mul, card_Icc_real _ _ (by omega)]
    push_cast
    ring
  have hJ3 : ∫ ω, b3 ω ∂Q ≤ 2 * (G : ℝ) * (C₀ * p) := by
    simp only [b3]
    rw [integral_finsetSum _ fun j _ => hmulZ _ (hF j)]
    have hterm : ∀ j ∈ s3, ∫ ω, max (Z 0 ω) 0 * (if M < Z j ω then (1 : ℝ) else 0) ∂Q ≤
        C₀ * p := by
      intro j hj
      have hjR : (R : ℤ) < |j| := by
        have := ((mem_remoteIndices (Nat.cast_nonneg R)).mp hj).1
        simpa only [sub_zero] using this
      rw [integral_mul_ite_of_indepFun (f := fun x => max x 0) (P := fun ω => M < Z j ω)
        (hiZ j hjR) (hZ 0) (hZ j) (measurable_id.max measurable_const) measurableSet_Ioi
        (fun ω => Iff.rfl), hflag j]
      exact mul_le_mul_of_nonneg_right hpos hp0
    calc
      _ ≤ (s3.card : ℝ) * (C₀ * p) := by
        have := Finset.sum_le_card_nsmul s3 _ _ hterm
        rwa [nsmul_eq_mul] at this
      _ ≤ 2 * (G : ℝ) * (C₀ * p) :=
        mul_le_mul_of_nonneg_right (card_remoteIndices_le hG0) (mul_nonneg hC₀ hp0)
  have htest (C : ℤ → Ω → ℝ) (hC : ∀ j, Measurable (C j))
      (hf : ∀ j, Q {ω | ¬|C j ω| ≤ K} ≤ ENNReal.ofReal δ)
      (hi : ∀ j : ℤ, (R : ℤ) < |j| → IndepFun (Z 0) (C j) Q) (s : Finset ℤ)
      (hs : ∀ j ∈ s, (R : ℤ) < |j|) :
      ∫ ω, (∑ j ∈ s, max (Z 0 ω) 0 * (if |C j ω| ≤ K then (0 : ℝ) else 1)) ∂Q ≤
        (s.card : ℝ) * (C₀ * δ) := by
    have hint : ∀ j ∈ s, Integrable
        (fun ω => max (Z 0 ω) 0 * (if |C j ω| ≤ K then (0 : ℝ) else 1)) Q :=
      fun j _ => hmulZ' _ (measurable_test hC K j)
    rw [integral_finsetSum _ hint]
    have hterm : ∀ j ∈ s, ∫ ω, max (Z 0 ω) 0 * (if |C j ω| ≤ K then (0 : ℝ) else 1) ∂Q ≤
        C₀ * δ := by
      intro j hj
      have he : (fun ω => max (Z 0 ω) 0 * (if |C j ω| ≤ K then (0 : ℝ) else 1)) =
          fun ω => max (Z 0 ω) 0 * (if ¬|C j ω| ≤ K then (1 : ℝ) else 0) := by
        funext ω
        by_cases h : |C j ω| ≤ K <;> simp [h]
      rw [he, integral_mul_ite_of_indepFun (f := fun x => max x 0)
        (P := fun ω => ¬|C j ω| ≤ K) (T := {a : ℝ | |a| ≤ K}ᶜ) (hi j (hs j hj)) (hZ 0) (hC j)
        (measurable_id.max measurable_const)
        (measurableSet_le continuous_abs.measurable measurable_const).compl
        (fun ω => Iff.rfl)]
      have hq : Q.real {ω | ¬|C j ω| ≤ K} ≤ δ := by
        unfold Measure.real
        exact ENNReal.toReal_le_of_le_ofReal hδ (hf j)
      exact mul_le_mul hpos hq measureReal_nonneg hC₀
    have := Finset.sum_le_card_nsmul s _ _ hterm
    rwa [nsmul_eq_mul] at this
  have hJ4 : ∫ ω, b4 ω ∂Q ≤ ((L : ℝ) + 1) * (C₀ * δ) := by
    have h := htest Cm hCm hfm him s4 (fun j hj => by
      have := Finset.mem_Icc.mp hj
      rw [abs_of_neg (by omega)]
      omega)
    rwa [card_Icc_real _ _ (by omega), show ((0 - B : ℤ) : ℝ) + 1 - ((0 - L - B : ℤ) : ℝ) =
      (L : ℝ) + 1 by push_cast; ring] at h
  have hJ5 : ∫ ω, b5 ω ∂Q ≤ ((L : ℝ) + 1) * (C₀ * δ) := by
    have h := htest Cp hCp hfp hip s5 (fun j hj => by
      have := Finset.mem_Icc.mp hj
      rw [abs_of_pos (by omega)]
      omega)
    rwa [card_Icc_real _ _ (by omega), show ((0 + L + B : ℤ) : ℝ) + 1 - ((0 + B : ℤ) : ℝ) =
      (L : ℝ) + 1 by push_cast; ring] at h
  have hJ6 : ∫ ω, b6 ω ∂Q = 2 * K * p := by
    have he : b6 = fun ω => 2 * K * (if M < Z 0 ω then (1 : ℝ) else 0) := by
      funext ω
      simp only [b6]
      split <;> simp
    rw [he, integral_const_mul, integral_ite_one (hF 0)]
  have hJ7 : ∫ ω, b7 ω ∂Q ≤ ((L : ℝ) + 2 * B + 1) * (CV * p) := by
    simp only [b7]
    rw [integral_finsetSum _ fun d _ => hspare d]
    have hterm : ∀ d ∈ s7, ∫ ω, (if M < Z 0 ω then |spare (0 + d) ω| else 0) ∂Q ≤ CV * p := by
      intro d _
      have he : (fun ω => if M < Z 0 ω then |spare (0 + d) ω| else 0) =
          fun ω => |spare (0 + d) ω| * (if M < Z 0 ω then (1 : ℝ) else 0) := by
        funext ω
        split <;> simp
      rw [he, integral_mul_ite_of_indepFun (f := fun x => |x|) (P := fun ω => M < Z 0 ω)
        (hiV (0 + d)) (hS (0 + d)) (hZ 0) continuous_abs.measurable measurableSet_Ioi
        (fun ω => Iff.rfl)]
      exact mul_le_mul_of_nonneg_right (hV (0 + d)) hp0
    have h := Finset.sum_le_card_nsmul s7 _ _ hterm
    rw [nsmul_eq_mul, card_Icc_real _ _ (by omega)] at h
    refine h.trans (le_of_eq ?_)
    push_cast
    ring
  -- assemble
  have hcharge := integrable_slotCharge (Q := Q) hZ hCm hCp hS hZi hSi hK M R 0
  have h12 : Integrable (fun ω => b1 ω + b2 ω) Q := hI1.add hI2
  have h34 : Integrable (fun ω => b3 ω + b4 ω) Q := hI3.add hI4
  have h345 : Integrable (fun ω => b3 ω + b4 ω + b5 ω) Q := h34.add hI5
  have h15 : Integrable (fun ω => b1 ω + b2 ω + (b3 ω + b4 ω + b5 ω)) Q := h12.add h345
  have h67 : Integrable (fun ω => b6 ω + b7 ω) Q := hI6.add hI7
  have hall : Integrable (fun ω => b1 ω + b2 ω + (b3 ω + b4 ω + b5 ω) + (b6 ω + b7 ω)) Q :=
    h15.add h67
  calc
    _ ≤ ∫ ω, (b1 ω + b2 ω + (b3 ω + b4 ω + b5 ω) + (b6 ω + b7 ω)) ∂Q :=
      integral_mono hcharge hall hpath
    _ = (∫ ω, b1 ω ∂Q) + (∫ ω, b2 ω ∂Q) + ((∫ ω, b3 ω ∂Q) + (∫ ω, b4 ω ∂Q) + (∫ ω, b5 ω ∂Q)) +
        ((∫ ω, b6 ω ∂Q) + (∫ ω, b7 ω ∂Q)) := by
      rw [integral_add h15 h67, integral_add h12 h345, integral_add hI1 hI2,
        integral_add h34 hI5, integral_add hI3 hI4, integral_add hI6 hI7]
    _ ≤ _ := by
      rw [hJ2, hJ6]
      nlinarith only [hJ3, hJ4, hJ5, hJ7, hp0, hC₀, hδ, hM, hCV]

omit [IsProbabilityMeasure Q] in
/-- Stationarity of the slot-charge means from joint covariance under a
measure-preserving shift. -/
theorem integral_slotCharge_shift {Z Cm Cp spare : ℤ → Ω → ℝ} {K M : ℝ} {R : ℕ} (k : ℤ)
    {T : Ω → Ω} (hT : MeasurePreserving T Q Q)
    (hcov : ∀ᵐ ω ∂Q, ∀ j, Z (j + k) ω = Z j (T ω) ∧ Cm (j + k) ω = Cm j (T ω) ∧
      Cp (j + k) ω = Cp j (T ω) ∧ spare (j + k) ω = spare j (T ω))
    (hm : AEStronglyMeasurable (fun ω => slotCharge (fun j => Z j ω) (fun j => Cm j ω)
      (fun j => Cp j ω) (fun j => spare j ω) K M R 0) Q) :
    ∫ ω, slotCharge (fun j => Z j ω) (fun j => Cm j ω) (fun j => Cp j ω) (fun j => spare j ω)
        K M R k ∂Q =
      ∫ ω, slotCharge (fun j => Z j ω) (fun j => Cm j ω) (fun j => Cp j ω)
        (fun j => spare j ω) K M R 0 ∂Q := by
  set f := fun ω => slotCharge (fun j => Z j ω) (fun j => Cm j ω) (fun j => Cp j ω)
    (fun j => spare j ω) K M R 0
  have he : (fun ω => slotCharge (fun j => Z j ω) (fun j => Cm j ω) (fun j => Cp j ω)
      (fun j => spare j ω) K M R k) =ᵐ[Q] fun ω => f (T ω) := by
    filter_upwards [hcov] with ω hω
    have h := slotCharge_translate (fun j => Z j ω) (fun j => Cm j ω) (fun j => Cp j ω)
      (fun j => spare j ω) K M R 0 k
    rw [zero_add] at h
    rw [← h]
    simp only [f]
    congr 1
    · funext j
      exact (hω j).1
    · funext j
      exact (hω j).2.1
    · funext j
      exact (hω j).2.2.1
    · funext j
      exact (hω j).2.2.2
  have hm' : AEStronglyMeasurable f (Q.map T) := by
    rw [hT.map_eq]
    exact hm
  rw [integral_congr_ae he, ← integral_map hT.measurable.aemeasurable hm', hT.map_eq]

omit [IsProbabilityMeasure Q] in
/-- Equality of the laws of `Z_j` from joint covariance. -/
theorem map_eq_of_shift {Z : ℤ → Ω → ℝ} (hZ : ∀ j, Measurable (Z j)) (k : ℤ) {T : Ω → Ω}
    (hT : MeasurePreserving T Q Q) (hcov : ∀ᵐ ω ∂Q, Z (0 + k) ω = Z 0 (T ω)) :
    Q.map (Z k) = Q.map (Z 0) := by
  have he : Z k =ᵐ[Q] Z 0 ∘ T := by
    filter_upwards [hcov] with ω hω
    simpa only [zero_add, Function.comp_apply] using hω
  rw [Measure.map_congr he, ← Measure.map_map (hZ 0) hT.measurable, hT.map_eq]

end Generic

/-! ### The replacement estimate for the actual fields -/

variable {P : Measure Config} [IsProbabilityMeasure P]
  {F : Measure ℝ≥0} [IsProbabilityMeasure F] {p : ℝ} {μ : PlaneNorm}

/-- Numeric conditions on the schedule for the replacement estimate, for the independence
radius `R ≥ T_*`. They concern the plan numbers `δ, K_δ, M₀` and the structural constants
`H_*, G_*, L_*` only. -/
structure ReplacementSide {S : Schedule μ} (I : Run P p S) (R : ℕ) : Prop where
  radius : 64 ≤ R
  M₀_nonneg : 0 ≤ I.plan.M₀
  δ_nonneg : 0 ≤ I.plan.δ
  Kδ_nonneg : 0 ≤ I.plan.Kδ
  Hstar : 10 * ((R : ℝ) + 1) + 1 ≤ I.constants.Hstar
  Gstar : 4 * ((R : ℝ) + 1) ≤ I.constants.Gstar
  Lstar : 8 * ((R : ℝ) + 1) ≤ I.constants.Lstar

/-- The properties of the primary minima `Z`, the transition costs and the normalized
corrected spare periods that the replacement estimate uses:
measurability, integrable spare periods with mean at most `C_V`, joint stationarity under
measure-preserving shifts, independence of `Z_0` from every flag and test at distance more
than `R`, and independence of every spare period from `Z_0`. This is the interface to the
primary construction (`Z`, `transition`) and to the gauges (the spare gauge `H_s`). -/
structure ReplacementInterface {S : Schedule μ} (I : Run P p S) (F : Measure ℝ≥0)
    (Z : Fin 2 → ℤ → I.Ω → ℝ) (transition : Fin 2 → Fin 2 → ℤ → I.Ω → ℝ)
    (spare : Fin 2 → ℤ → I.Ω → ℝ) (R : ℕ) : Prop where
  measurable_Z : ∀ o j, Measurable (Z o j)
  measurable_transition : ∀ o side j, Measurable (transition o side j)
  measurable_spare : ∀ o j, Measurable (spare o j)
  integrable_Z : ∀ o j, Integrable (Z o j) (I.Q F)
  integrable_spare : ∀ o j, Integrable (spare o j) (I.Q F)
  spare_mean : ∀ o j, ∫ ω, |spare o j ω| ∂I.Q F ≤ I.constants.CV
  stationary : ∀ o (k : ℤ), ∃ T : I.Ω → I.Ω, MeasurePreserving T (I.Q F) (I.Q F) ∧
    ∀ᵐ ω ∂I.Q F, ∀ j, Z o (j + k) ω = Z o j (T ω) ∧
      transition o 0 (j + k) ω = transition o 0 j (T ω) ∧
      transition o 1 (j + k) ω = transition o 1 j (T ω) ∧ spare o (j + k) ω = spare o j (T ω)
  indep_flag : ∀ o (j : ℤ), (R : ℤ) < |j| → IndepFun (Z o 0) (Z o j) (I.Q F)
  indep_test : ∀ o side (j : ℤ), (R : ℤ) < |j| → IndepFun (Z o 0) (transition o side j) (I.Q F)
  indep_spare : ∀ o j, IndepFun (spare o j) (Z o 0) (I.Q F)

/-- The replacement estimate (`ReplacementEstimates`) for the charge recipe, from the
interface properties and the primary estimates of H5. -/
theorem replacementEstimates_of_interface {S : Schedule μ} {I : Run P p S} (v : Fields I)
    (R : ℕ) (spare : Fin 2 → ℤ → I.Ω → ℝ)
    (hcharge : v.charge = charge I R v.Z v.transition spare)
    (hside : ReplacementSide I R) (hI : ReplacementInterface I F v.Z v.transition spare R)
    (hP : PrimaryEstimates (F := F) v) {M : ℝ} (hM : 0 ≤ M) :
    ReplacementEstimates (F := F) v M := by
  have hZ := hI.measurable_Z
  have hT := hI.measurable_transition
  have hS := hI.measurable_spare
  refine ⟨fun o i => ?_, fun o i => ?_, fun o => ?_⟩
  · rw [hcharge]
    exact integrable_slotCharge (hZ o) (hT o 0) (hT o 1) (hS o) (hI.integrable_Z o)
      (hI.integrable_spare o) hside.Kδ_nonneg M R i
  · rw [hcharge]
    obtain ⟨T, hTm, hcov⟩ := hI.stationary o i
    exact integral_slotCharge_shift i hTm hcov
      (measurable_slotCharge (hZ o) (hT o 0) (hT o 1) (hS o) _ M R 0).aestronglyMeasurable
  · rw [hcharge]
    have hlaw : ∀ j, (I.Q F).map (v.Z o j) = (I.Q F).map (v.Z o 0) := by
      intro j
      obtain ⟨T, hTm, hcov⟩ := hI.stationary o j
      exact map_eq_of_shift (hZ o) j hTm (by
        filter_upwards [hcov] with ω hω
        exact (hω 0).1)
    have hfail (side : Fin 2) (j : ℤ) :
        I.Q F {ω | ¬|v.transition o side j ω| ≤ I.plan.Kδ} ≤ ENNReal.ofReal I.plan.δ := by
      have h := hP.failed_tests o side j
      rwa [Fields.test, Set.compl_ofPred] at h
    have hmain := integral_slotCharge_le (Q := I.Q F) (R := R) hside.Kδ_nonneg hM
      hside.δ_nonneg (hZ o) (hT o 0) (hT o 1) (hS o) (hI.integrable_Z o) (hI.integrable_spare o)
      hlaw (hP.positive_mean o) (hI.spare_mean o) (hfail 0) (hfail 1) (hI.indep_flag o)
      (hI.indep_test o 0) (hI.indep_test o 1) (hI.indep_spare o)
    have hp : (I.Q F).real {ω | M < v.Z o 0 ω} = v.flagProbability F M o := by
      unfold Fields.flagProbability Fields.positivePrimary
      congr 2
      ext ω
      simp only [lt_max_iff]
      constructor
      · exact Or.inl
      · rintro (h | h)
        · exact h
        · exact absurd h (not_lt.mpr hM)
    rw [hp] at hmain
    have hW : (∫ ω, max (-M) (min (v.Z o 0 ω) M) ∂I.Q F) = ∫ ω, v.W M o 0 ω ∂I.Q F := rfl
    rw [hW] at hmain
    refine hmain.trans ?_
    have hp0 : 0 ≤ v.flagProbability F M o := ENNReal.toReal_nonneg
    have hC₀ : 0 ≤ I.constants.C₀ :=
      (integral_nonneg fun ω => le_max_right _ _).trans (hP.positive_mean o)
    have hCV : 0 ≤ I.constants.CV :=
      (integral_nonneg fun ω => abs_nonneg _).trans (hI.spare_mean o 0)
    have hH : (clusterLength R : ℝ) + 2 * (clusterMargin R : ℝ) + 1 ≤ I.constants.Hstar := by
      have := hside.Hstar
      simp only [clusterLength, clusterMargin]
      push_cast
      linarith only [this]
    have hG : (clusterGap R : ℝ) ≤ I.constants.Gstar := by
      have := hside.Gstar
      simp only [clusterGap, clusterMargin]
      push_cast
      linarith only [this]
    have hL : (clusterLength R : ℝ) ≤ I.constants.Lstar := by
      have := hside.Lstar
      simp only [clusterLength, clusterMargin]
      push_cast
      linarith only [this]
    have hδ := hside.δ_nonneg
    have hK := hside.Kδ_nonneg
    have h1 : ((clusterLength R : ℝ) + 2 * (clusterMargin R : ℝ) + 1) * M *
        v.flagProbability F M o ≤ I.constants.Hstar * M * v.flagProbability F M o :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hH hM) hp0
    have h2 : I.constants.C₀ * (2 * (clusterGap R : ℝ) * v.flagProbability F M o +
          2 * ((clusterLength R : ℝ) + 1) * I.plan.δ) ≤
        I.constants.C₀ * (2 * I.constants.Gstar * v.flagProbability F M o +
          2 * (I.constants.Lstar + 1) * I.plan.δ) := by
      apply mul_le_mul_of_nonneg_left _ hC₀
      have ha := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hG (by norm_num : (0 : ℝ) ≤ 2)) hp0
      have hb := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (add_le_add_left hL 1) (by norm_num : (0 : ℝ) ≤ 2)) hδ
      linarith only [ha, hb]
    have h3 : (((clusterLength R : ℝ) + 2 * (clusterMargin R : ℝ) + 1) * I.constants.CV +
          2 * I.plan.Kδ) * v.flagProbability F M o ≤
        (I.constants.Hstar * I.constants.CV + 2 * I.plan.Kδ) * v.flagProbability F M o := by
      apply mul_le_mul_of_nonneg_right _ hp0
      have := mul_le_mul_of_nonneg_right hH hCV
      linarith only [this]
    linarith only [h1, h2, h3]

end AhlbergHoffman.Strict.R415.Recipes.Output
