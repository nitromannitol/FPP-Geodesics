/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Faces.Core.Interpolation
public import AhlbergHoffman.A2.Faces.Obligations.Interpolation.PartsClosedWalkAux
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Auxiliary steps for the finite identity of the column comparison

Part II, Section 5.2. On one step the interpolations of the potentials and of their
projections are Lipschitz functions of the common parameter, differentiable off a countable set, so
the product rule integrates:

* `finIdGood_parts`: `∫₀¹ (u v' + v u') = u(1) v(1) - u(0) v(0)` for two such functions;
* `finIdStep`: for a cyclic family `u_i, v_i` of such functions, the difference of the cyclic sums
  `Σ_i ∫ u_i u_{i+1}' - Σ_i ∫ v_i v_{i+1}'` and `Σ_i ∫ d_i d(h_{i+1} - h_{i-1})` (with `d = u - v`,
  `h = (u + v)/2`) differs by a boundary term;
* `finIdMain`: the finite identity itself, after the boundary terms telescope around the closed list.
-/

@[expose] public section

namespace AhlbergHoffman.A2.Faces

open MeasureTheory Set Filter Topology AhlbergHoffman.A2

/-- A Lipschitz function that is differentiable off a countable set (a piecewise linear function with
finitely many kinks is such a function). -/
def FinIdGood (u : ℝ → ℝ) : Prop :=
  (∃ K : NNReal, LipschitzWith K u) ∧ ∃ s : Set ℝ, s.Countable ∧ ∀ t ∉ s, DifferentiableAt ℝ u t

theorem finIdGood_bondPath (fx fy D : ℝ) : FinIdGood (bondPath fx fy D) :=
  ⟨⟨_, bondParts_lipschitz fx fy D⟩, bondParts_exists_countable fx fy D⟩

theorem finIdGood_add {u v : ℝ → ℝ} (hu : FinIdGood u) (hv : FinIdGood v) :
    FinIdGood (fun t => u t + v t) := by
  obtain ⟨⟨K, hK⟩, s, hs, hd⟩ := hu
  obtain ⟨⟨L, hL⟩, r, hr, he⟩ := hv
  refine ⟨⟨K + L, hK.add hL⟩, s ∪ r, hs.union hr, fun t ht => ?_⟩
  exact (hd t fun h => ht (Or.inl h)).add (he t fun h => ht (Or.inr h))

theorem finIdGood_sub {u v : ℝ → ℝ} (hu : FinIdGood u) (hv : FinIdGood v) :
    FinIdGood (fun t => u t - v t) := by
  obtain ⟨⟨K, hK⟩, s, hs, hd⟩ := hu
  obtain ⟨⟨L, hL⟩, r, hr, he⟩ := hv
  refine ⟨⟨K + L, hK.sub hL⟩, s ∪ r, hs.union hr, fun t ht => ?_⟩
  exact (hd t fun h => ht (Or.inl h)).sub (he t fun h => ht (Or.inr h))

theorem finIdGood_continuous {u : ℝ → ℝ} (hu : FinIdGood u) : Continuous u := by
  obtain ⟨⟨K, hK⟩, _⟩ := hu
  exact hK.continuous

theorem finIdGood_intervalIntegrable {u v : ℝ → ℝ} (hu : FinIdGood u) (hv : FinIdGood v)
    (a b : ℝ) : IntervalIntegrable (fun t => u t * deriv v t) volume a b := by
  obtain ⟨⟨K, hK⟩, _⟩ := hv
  exact bondParts_intervalIntegrable_mul_deriv (finIdGood_continuous hu) hK a b

/-- Integration by parts for two Lipschitz functions that are differentiable off a countable set. -/
theorem finIdGood_parts {u v : ℝ → ℝ} (hu : FinIdGood u) (hv : FinIdGood v) :
    (∫ t in (0 : ℝ)..1, u t * deriv v t) + ∫ t in (0 : ℝ)..1, v t * deriv u t =
      u 1 * v 1 - u 0 * v 0 := by
  have h1 := finIdGood_intervalIntegrable hu hv 0 1
  have h2 := finIdGood_intervalIntegrable hv hu 0 1
  obtain ⟨s₁, hs₁, hd₁⟩ := hu.2
  obtain ⟨s₂, hs₂, hd₂⟩ := hv.2
  have hcu := finIdGood_continuous hu
  have hcv := finIdGood_continuous hv
  rw [← intervalIntegral.integral_add h1 h2]
  refine integral_eq_of_hasDerivAt_off_countable_of_le
    (fun t => u t * v t) (fun t => u t * deriv v t + v t * deriv u t) zero_le_one
    (hs₁.union hs₂) (hcu.mul hcv).continuousOn (fun t ht => ?_) (h1.add h2)
  have hu' := DifferentiableAt.hasDerivAt (hd₁ t fun h => ht.2 (Or.inl h))
  have hv' := DifferentiableAt.hasDerivAt (hd₂ t fun h => ht.2 (Or.inr h))
  exact (hu'.fun_mul hv').congr_deriv (by ring)

/-- The finite identity on one step, for an abstract cyclic family of piecewise linear functions: the
difference of the cyclic sums and the sum of the integrals `∫ d_i d(h_{i+1} - h_{i-1})` is half the sum of
the boundary terms `[d_{i+1} (u_i + v_i)]₀¹`. -/
theorem finIdStep {m : ℕ} (u v : Fin m → ℝ → ℝ) (hu : ∀ i, FinIdGood (u i))
    (hv : ∀ i, FinIdGood (v i)) :
    ∑ i : Fin m, ((∫ t in (0 : ℝ)..1, u i t * deriv (u (finRotate m i)) t) -
        ∫ t in (0 : ℝ)..1, v i t * deriv (v (finRotate m i)) t) -
      ∑ i : Fin m, ∫ t in (0 : ℝ)..1, (u i t - v i t) *
        deriv (fun t : ℝ => (u (finRotate m i) t + v (finRotate m i) t -
          (u ((finRotate m).symm i) t + v ((finRotate m).symm i) t)) / 2) t =
    (1 / 2) * ∑ i : Fin m, ((u (finRotate m i) 1 - v (finRotate m i) 1) * (u i 1 + v i 1) -
        (u (finRotate m i) 0 - v (finRotate m i) 0) * (u i 0 + v i 0)) := by
  classical
  choose s hs hd using fun i => (hu i).2
  choose r hr he using fun i => (hv i).2
  have hEc : ((⋃ i, s i) ∪ ⋃ i, r i).Countable :=
    (Set.countable_iUnion hs).union (Set.countable_iUnion hr)
  have hae : ∀ᵐ t ∂(volume : Measure ℝ), t ∉ (⋃ i, s i) ∪ ⋃ i, r i :=
    measure_eq_zero_iff_ae_notMem.mp (hEc.measure_zero volume)
  have hdu : ∀ i, ∀ t, t ∉ (⋃ i, s i) ∪ ⋃ i, r i → DifferentiableAt ℝ (u i) t :=
    fun i t ht => hd i t fun h => ht (Or.inl (Set.mem_iUnion.mpr ⟨i, h⟩))
  have hdv : ∀ i, ∀ t, t ∉ (⋃ i, s i) ∪ ⋃ i, r i → DifferentiableAt ℝ (v i) t :=
    fun i t ht => he i t fun h => ht (Or.inr (Set.mem_iUnion.mpr ⟨i, h⟩))
  obtain ⟨S, hSe⟩ : ∃ S : Fin m → ℝ → ℝ, ∀ i, S i = fun t => u i t + v i t := ⟨_, fun _ => rfl⟩
  obtain ⟨D, hDe⟩ : ∃ D : Fin m → ℝ → ℝ, ∀ i, D i = fun t => u i t - v i t := ⟨_, fun _ => rfl⟩
  have hS : ∀ i, FinIdGood (S i) := fun i => by rw [hSe]; exact finIdGood_add (hu i) (hv i)
  have hD : ∀ i, FinIdGood (D i) := fun i => by rw [hDe]; exact finIdGood_sub (hu i) (hv i)
  have hSv : ∀ i t, S i t = u i t + v i t := fun i t => by rw [hSe]
  have hDv : ∀ i t, D i t = u i t - v i t := fun i t => by rw [hDe]
  have hSd : ∀ i t, t ∉ (⋃ i, s i) ∪ ⋃ i, r i →
      deriv (S i) t = deriv (u i) t + deriv (v i) t := fun i t ht => by
    rw [hSe]
    exact ((hdu i t ht).hasDerivAt.add (hdv i t ht).hasDerivAt).deriv
  have hDd : ∀ i t, t ∉ (⋃ i, s i) ∪ ⋃ i, r i →
      deriv (D i) t = deriv (u i) t - deriv (v i) t := fun i t ht => by
    rw [hDe]
    exact ((hdu i t ht).hasDerivAt.sub (hdv i t ht).hasDerivAt).deriv
  have hHd : ∀ i t, t ∉ (⋃ i, s i) ∪ ⋃ i, r i →
      deriv (fun t : ℝ => (u (finRotate m i) t + v (finRotate m i) t -
          (u ((finRotate m).symm i) t + v ((finRotate m).symm i) t)) / 2) t =
        (deriv (S (finRotate m i)) t - deriv (S ((finRotate m).symm i)) t) / 2 := fun i t ht => by
    rw [hSd _ t ht, hSd _ t ht]
    exact ((((hdu _ t ht).hasDerivAt.add (hdv _ t ht).hasDerivAt).sub
      ((hdu _ t ht).hasDerivAt.add (hdv _ t ht).hasDerivAt)).div_const 2).deriv
  -- the three families of integrals
  have step1 : ∀ i, ((∫ t in (0 : ℝ)..1, u i t * deriv (u (finRotate m i)) t) -
        ∫ t in (0 : ℝ)..1, v i t * deriv (v (finRotate m i)) t) =
      (1 / 2) * ((∫ t in (0 : ℝ)..1, D i t * deriv (S (finRotate m i)) t) +
        ∫ t in (0 : ℝ)..1, S i t * deriv (D (finRotate m i)) t) := fun i => by
    rw [← intervalIntegral.integral_sub (finIdGood_intervalIntegrable (hu i) (hu _) 0 1)
      (finIdGood_intervalIntegrable (hv i) (hv _) 0 1),
      ← intervalIntegral.integral_add (finIdGood_intervalIntegrable (hD i) (hS _) 0 1)
        (finIdGood_intervalIntegrable (hS i) (hD _) 0 1),
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae (hae.mono fun t ht _ => ?_)
    rw [hSd _ t ht, hDd _ t ht, hSv, hDv]
    ring
  have step2 : ∀ i, (∫ t in (0 : ℝ)..1, (u i t - v i t) *
        deriv (fun t : ℝ => (u (finRotate m i) t + v (finRotate m i) t -
          (u ((finRotate m).symm i) t + v ((finRotate m).symm i) t)) / 2) t) =
      (1 / 2) * ((∫ t in (0 : ℝ)..1, D i t * deriv (S (finRotate m i)) t) -
        ∫ t in (0 : ℝ)..1, D i t * deriv (S ((finRotate m).symm i)) t) := fun i => by
    rw [← intervalIntegral.integral_sub (finIdGood_intervalIntegrable (hD i) (hS _) 0 1)
      (finIdGood_intervalIntegrable (hD i) (hS _) 0 1),
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae (hae.mono fun t ht _ => ?_)
    rw [hHd i t ht, ← hDv]
    ring
  have hre : ∑ i : Fin m, (∫ t in (0 : ℝ)..1, D i t * deriv (S ((finRotate m).symm i)) t) =
      ∑ i : Fin m, ∫ t in (0 : ℝ)..1, D (finRotate m i) t * deriv (S i) t := by
    refine (Equiv.sum_comp (finRotate m)
      (fun i => ∫ t in (0 : ℝ)..1, D i t * deriv (S ((finRotate m).symm i)) t)).symm.trans ?_
    simp only [Equiv.symm_apply_apply]
  have hparts : ∀ i, (∫ t in (0 : ℝ)..1, D (finRotate m i) t * deriv (S i) t) =
      ((u (finRotate m i) 1 - v (finRotate m i) 1) * (u i 1 + v i 1) -
        (u (finRotate m i) 0 - v (finRotate m i) 0) * (u i 0 + v i 0)) -
        ∫ t in (0 : ℝ)..1, S i t * deriv (D (finRotate m i)) t := fun i => by
    have := finIdGood_parts (hD (finRotate m i)) (hS i)
    rw [hDv _ 1, hDv _ 0, hSv _ 1, hSv _ 0] at this
    linarith
  have hsum : ∑ i : Fin m, ∫ t in (0 : ℝ)..1, D (finRotate m i) t * deriv (S i) t =
      ∑ i : Fin m, (((u (finRotate m i) 1 - v (finRotate m i) 1) * (u i 1 + v i 1) -
        (u (finRotate m i) 0 - v (finRotate m i) 0) * (u i 0 + v i 0)) -
        ∫ t in (0 : ℝ)..1, S i t * deriv (D (finRotate m i)) t) :=
    Finset.sum_congr rfl fun i _ => hparts i
  simp only [step1, step2, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  simp only [Finset.sum_sub_distrib] at hsum
  rw [hre, hsum]
  ring

/-- Several finite sums of list sums commute. -/
theorem finIdSum_comm_list {α : Type*} {m : ℕ} (L : List α) (g : Fin m → α → ℝ) :
    ∑ i : Fin m, (L.map (g i)).sum = (L.map fun p => ∑ i : Fin m, g i p).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [Finset.sum_add_distrib, ih]

theorem finIdList_sum_sub {α : Type*} (L : List α) (g k : α → ℝ) :
    (L.map fun p => g p - k p).sum = (L.map g).sum - (L.map k).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

/-- The boundary terms telescope around a closed list. -/
theorem finIdList_telescope (W : List (ℤ × ℤ)) (Φ : ℤ × ℤ → ℝ) :
    ((W.zip (W.rotate 1)).map fun p => Φ p.2 - Φ p.1).sum = 0 := by
  rw [finIdList_sum_sub]
  have hfst : (W.zip (W.rotate 1)).map Prod.fst = W := List.map_fst_zip (by simp)
  have hsnd : (W.zip (W.rotate 1)).map Prod.snd = W.rotate 1 := List.map_snd_zip (by simp)
  have h1 : ((W.zip (W.rotate 1)).map fun p => Φ p.1) = W.map Φ := by
    have := congrArg (List.map Φ) hfst
    rw [List.map_map] at this
    exact this
  have h2 : ((W.zip (W.rotate 1)).map fun p => Φ p.2) = (W.rotate 1).map Φ := by
    have := congrArg (List.map Φ) hsnd
    rw [List.map_map] at this
    exact this
  have hperm : ((W.rotate 1).map Φ).sum = (W.map Φ).sum :=
    ((List.rotate_perm W 1).map Φ).sum_eq
  rw [h1, h2, hperm]
  ring

/-- The closed integral along the projected list is the sum over the original steps of the integrals along
the projected steps. -/
theorem finIdLoop_map (ω : Config) (f g : ℤ × ℤ → ℝ) (W : List (ℤ × ℤ)) (π : ℤ × ℤ → ℤ × ℤ) :
    loopIntegral ω f g (W.map π) =
      ((W.zip (W.rotate 1)).map fun p => bondIntegral ω f g (π p.1) (π p.2)).sum := by
  unfold loopIntegral
  rw [← List.map_rotate, List.zip_map, List.map_map]
  rfl

/-- The finite identity on one step of the walk and the corresponding projected step. -/
theorem finIdStep_stepFn (ω : Config) {m : ℕ} (F : Fin m → ℤ × ℤ → ℝ) (x y x' y' : ℤ × ℤ) :
    ∑ i : Fin m, (bondIntegral ω (F i) (F (finRotate m i)) x y -
        bondIntegral ω (F i) (F (finRotate m i)) x' y') -
      ∑ i : Fin m, ∫ t in (0 : ℝ)..1, (stepFn ω (F i) x y t - stepFn ω (F i) x' y' t) *
        deriv (fun t : ℝ => (stepFn ω (F (finRotate m i)) x y t +
          stepFn ω (F (finRotate m i)) x' y' t -
            (stepFn ω (F ((finRotate m).symm i)) x y t +
              stepFn ω (F ((finRotate m).symm i)) x' y' t)) / 2) t =
    (1 / 2) * ∑ i : Fin m, ((stepFn ω (F (finRotate m i)) x y 1 - stepFn ω (F (finRotate m i)) x' y' 1) *
        (stepFn ω (F i) x y 1 + stepFn ω (F i) x' y' 1) -
      (stepFn ω (F (finRotate m i)) x y 0 - stepFn ω (F (finRotate m i)) x' y' 0) *
        (stepFn ω (F i) x y 0 + stepFn ω (F i) x' y' 0)) :=
  finIdStep (fun i => stepFn ω (F i) x y) (fun i => stepFn ω (F i) x' y')
    (fun _ => finIdGood_bondPath _ _ _) (fun _ => finIdGood_bondPath _ _ _)

/-- **The finite identity of the column comparison** (see `sum_loopIntegral_sub_eq`). -/
theorem finIdMain (ω : Config) {m : ℕ} (F : Fin m → ℤ × ℤ → ℝ) (W : List (ℤ × ℤ))
    (π : ℤ × ℤ → ℤ × ℤ)
    (hF : ∀ i, ∀ p ∈ W.zip (W.rotate 1),
      |F i p.1 - F i p.2| ≤ (passageTime ω p.1 p.2 : ℝ) ∧
        |F i (π p.1) - F i (π p.2)| ≤ (passageTime ω (π p.1) (π p.2) : ℝ)) :
    ∑ i : Fin m, (loopIntegral ω (F i) (F (finRotate m i)) W -
        loopIntegral ω (F i) (F (finRotate m i)) (W.map π)) =
      (((W.zip (W.rotate 1)).map fun p => ∑ i : Fin m, ∫ t in (0 : ℝ)..1,
        (stepFn ω (F i) p.1 p.2 t - stepFn ω (F i) (π p.1) (π p.2) t) *
          deriv (fun t : ℝ =>
            (stepFn ω (F (finRotate m i)) p.1 p.2 t + stepFn ω (F (finRotate m i)) (π p.1) (π p.2) t -
              (stepFn ω (F ((finRotate m).symm i)) p.1 p.2 t +
                stepFn ω (F ((finRotate m).symm i)) (π p.1) (π p.2) t)) / 2) t).sum) := by
  have hLi : ∀ i : Fin m, loopIntegral ω (F i) (F (finRotate m i)) W -
      loopIntegral ω (F i) (F (finRotate m i)) (W.map π) =
      ((W.zip (W.rotate 1)).map fun p => bondIntegral ω (F i) (F (finRotate m i)) p.1 p.2 -
        bondIntegral ω (F i) (F (finRotate m i)) (π p.1) (π p.2)).sum := fun i => by
    rw [finIdLoop_map, finIdList_sum_sub]
    rfl
  rw [Finset.sum_congr rfl fun i _ => hLi i,
    finIdSum_comm_list (W.zip (W.rotate 1))
      (fun i p => bondIntegral ω (F i) (F (finRotate m i)) p.1 p.2 -
        bondIntegral ω (F i) (F (finRotate m i)) (π p.1) (π p.2))]
  rw [← sub_eq_zero, ← finIdList_sum_sub]
  have key : ∀ p ∈ W.zip (W.rotate 1),
      (∑ i : Fin m, (bondIntegral ω (F i) (F (finRotate m i)) p.1 p.2 -
        bondIntegral ω (F i) (F (finRotate m i)) (π p.1) (π p.2))) -
      (∑ i : Fin m, ∫ t in (0 : ℝ)..1,
        (stepFn ω (F i) p.1 p.2 t - stepFn ω (F i) (π p.1) (π p.2) t) *
          deriv (fun t : ℝ =>
            (stepFn ω (F (finRotate m i)) p.1 p.2 t + stepFn ω (F (finRotate m i)) (π p.1) (π p.2) t -
              (stepFn ω (F ((finRotate m).symm i)) p.1 p.2 t +
                stepFn ω (F ((finRotate m).symm i)) (π p.1) (π p.2) t)) / 2) t) =
      (1 / 2) * ((fun a : ℤ × ℤ => ∑ i : Fin m, (F (finRotate m i) a - F (finRotate m i) (π a)) *
          (F i a + F i (π a))) p.2 -
        (fun a : ℤ × ℤ => ∑ i : Fin m, (F (finRotate m i) a - F (finRotate m i) (π a)) *
          (F i a + F i (π a))) p.1) := fun p hp => by
    refine (finIdStep_stepFn ω F p.1 p.2 (π p.1) (π p.2)).trans ?_
    have e1 : ∀ j, stepFn ω (F j) p.1 p.2 1 = F j p.2 := fun j => stepFn_one (hF j p hp).1
    have e0 : ∀ j, stepFn ω (F j) p.1 p.2 0 = F j p.1 := fun j => stepFn_zero (hF j p hp).1
    have e1' : ∀ j, stepFn ω (F j) (π p.1) (π p.2) 1 = F j (π p.2) :=
      fun j => stepFn_one (hF j p hp).2
    have e0' : ∀ j, stepFn ω (F j) (π p.1) (π p.2) 0 = F j (π p.1) :=
      fun j => stepFn_zero (hF j p hp).2
    simp only [e1, e0, e1', e0', Finset.sum_sub_distrib]
  rw [List.map_congr_left key, List.sum_map_mul_left, finIdList_telescope W
    (fun a : ℤ × ℤ => ∑ i : Fin m, (F (finRotate m i) a - F (finRotate m i) (π a)) *
          (F i a + F i (π a))), mul_zero]

end AhlbergHoffman.A2.Faces
