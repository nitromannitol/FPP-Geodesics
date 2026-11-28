/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.References.BasicAux
public import AhlbergHoffman.R418.Exist.Main
public import AhlbergHoffman.R418.Stability.Raise

/-!
# Finite-target paths for upward modifications

The finite-target arrows are stopped upon entering the target half-plane. This keeps
the artificial direction assigned to code `4` out of the finite-target comparison.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.A2.PartA.Modification

open R418.Exist

local notation "Z2" => (ℤ × ℤ)
local notation "X" => Xsp

/-- At a target vertex the finite path stays put. -/
noncomputable def stoppedSucc (ξ : X) (x : Z2) : Z2 :=
  if ξ (aIdx x) = 4 then x else succX ξ x

/-- The finite-target path extended constantly after its endpoint. -/
noncomputable def stoppedPath (ξ : X) (x : Z2) (k : ℕ) : Z2 :=
  (stoppedSucc ξ)^[k] x

theorem stoppedPath_succ (ξ : X) (x : Z2) (k : ℕ) :
    stoppedPath ξ x (k + 1) = stoppedSucc ξ (stoppedPath ξ x k) :=
  Function.iterate_succ_apply' _ _ _

/-- Valid finite-target codes form a closed set. -/
def validCodes (ξ : X) : Prop := ∀ x, ξ (aIdx x) ∈ ({0, 1, 2, 3, 4} : Set ℝ)

theorem isClosed_validCodes : IsClosed {ξ : X | validCodes ξ} := by
  simp only [validCodes, ofPred_forall]
  exact isClosed_iInter fun x => (by norm_num :
    Set.Finite ({0, 1, 2, 3, 4} : Set ℝ)).isClosed.preimage (continuous_apply _)

theorem validCodes_Ξ (r : Plane →L[ℝ] ℝ) (t : ℝ) (ω : Config) :
    validCodes (Ξ r t ω) := by
  intro x
  have h := arrowCode_le (ρ := r) t ω x
  simp only [Ξ_aIdx, mem_insert_iff, mem_singleton_iff]
  interval_cases hcode : arrowCode (ρ := r) t ω x <;> norm_num

/-- On a finite set of possible values, convergence eventually fixes the value. -/
theorem eventually_eq_of_finite_range {Y : Type*} [TopologicalSpace Y] [T1Space Y]
    {u : ℕ → Y} {a : Y} {S : Set Y} (hS : S.Finite) (hu : ∀ n, u n ∈ S)
    (ha : Tendsto u atTop (𝓝 a)) : ∀ᶠ n in atTop, u n = a := by
  have hnot : a ∉ S \ {a} := by simp
  filter_upwards [ha.eventually ((hS.sdiff (t := {a})).isClosed.isOpen_compl.mem_nhds hnot)] with n hn
  by_contra hne
  exact hn ⟨hu n, by simpa using hne⟩

/-- Valid arrow codes make every fixed stopped prefix continuous. -/
theorem stoppedPath_eventually_eq {u : ℕ → X} {ξ : X}
    (hu : ∀ n, validCodes (u n)) (hlim : Tendsto u atTop (𝓝 ξ)) (x : Z2) (k : ℕ) :
    ∀ᶠ n in atTop, stoppedPath (u n) x k = stoppedPath ξ x k := by
  induction k with
  | zero => exact Eventually.of_forall fun _ => rfl
  | succ k ih =>
    have hc := eventually_eq_of_finite_range
      (by norm_num : Set.Finite ({0, 1, 2, 3, 4} : Set ℝ))
      (fun n => hu n (stoppedPath ξ x k))
      ((continuous_apply (aIdx (stoppedPath ξ x k))).tendsto ξ |>.comp hlim)
    filter_upwards [ih, hc] with n hn hc
    simp only [stoppedPath_succ, hn, stoppedSucc, succX, hc]

theorem stoppedPath_eq_arrowPath {ξ : X} (hξ : ∀ x, ξ (aIdx x) ≠ 4) (x : Z2) :
    stoppedPath ξ x = arrowPath (fun y => succX ξ y - y) x := by
  have hs : stoppedSucc ξ = fun y => y + (succX ξ y - y) := by
    funext y
    simp [stoppedSucc, hξ y]
  funext k
  simp only [stoppedPath, arrowPath, hs]

theorem hitE_mono {ω η : Config} (hle : ∀ e, ω e ≤ η e)
    (r : Plane →L[ℝ] ℝ) (t : ℝ) (x : Z2) : hitE r t ω x ≤ hitE r t η x := by
  apply iInf_mono
  intro y
  split_ifs
  · exact_mod_cast R418.Trap.passageTime_mono hle x y
  · exact le_rfl

theorem forwardPath_adj (ξ : X) (x : Z2) (k : ℕ) :
    grid.Adj (R418.forwardPath (succX ξ) x k) (R418.forwardPath (succX ξ) x (k + 1)) := by
  rw [R418.forwardPath_succ]
  exact grid_adj_add_unitVec _ _

theorem hit_eq_weight_add {r : Plane →L[ℝ] ℝ} (hr : r ≠ 0) (t : ℝ) (ω : Config)
    {x : Z2} (hx : ¬ t ≤ r (toPlane x)) :
    hit r t ω x = wt ω x (succX (Ξ r t ω) x) + hit r t ω (succX (Ξ r t ω) x) := by
  obtain ⟨k, hk, hcal⟩ := hitE_eq_stepVal_arrowCode (ρ := r) ω hx
  have hs : succX (Ξ r t ω) x = x + Planar.unitVec k :=
    succX_of_eq (by simpa only [Ξ_aIdx] using congrArg (fun n : ℕ => (n : ℝ)) hk)
  rw [hs, hit, hcal, stepVal, ENNReal.toReal_add ENNReal.coe_ne_top
    (hitE_ne_top (exists_lattice_ge hr t) ω _), ENNReal.coe_toReal]
  simp only [wt, grid_adj_add_unitVec, dite_true, nbrEdge, hit]

/-- Before hitting the target, each finite arrow prefix is a finite geodesic. -/
theorem hitting_prefix_isGeodesic {r : Plane →L[ℝ] ℝ} (hr : r ≠ 0)
    (t : ℝ) (ω : Config) (x : Z2) (n : ℕ)
    (hbelow : ∀ i < n, ¬ t ≤ r (toPlane (R418.forwardPath (succX (Ξ r t ω)) x i))) :
    IsGeodesic ω (Glue.rayPrefix (R418.forwardPath (succX (Ξ r t ω)) x)
      (forwardPath_adj _ x) n) ∧
    (walkCost ω (Glue.rayPrefix (R418.forwardPath (succX (Ξ r t ω)) x)
      (forwardPath_adj _ x) n) : ℝ) =
      hit r t ω x - hit r t ω (R418.forwardPath (succX (Ξ r t ω)) x n) := by
  let g := R418.forwardPath (succX (Ξ r t ω)) x
  have hsum : ∀ m ≤ n, ∑ i ∈ Finset.range m, wt ω (g i) (g (i + 1)) =
      hit r t ω x - hit r t ω (g m) := by
    intro m hm
    induction m with
    | zero => simp [g, R418.forwardPath_zero]
    | succ m ih =>
      rw [Finset.sum_range_succ, ih (by omega)]
      have hc := hit_eq_weight_add hr t ω (hbelow m (by omega))
      have hgm : g (m + 1) = succX (Ξ r t ω) (g m) := R418.forwardPath_succ _ _ _
      rw [← hgm] at hc
      linarith
  have hcost : (walkCost ω (Glue.rayPrefix g (forwardPath_adj _ x) n) : ℝ) =
      hit r t ω x - hit r t ω (g n) := by
    rw [R418.Trap.walkCost_eq_sum, Glue.length_rayPrefix]
    rw [← hsum n le_rfl]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.1 hi
    rw [R418.Trap.getVert_rayPrefix _ _ hi'.le,
      R418.Trap.getVert_rayPrefix _ _ hi']
  refine ⟨?_, hcost⟩
  apply NNReal.coe_injective
  change (walkCost ω (Glue.rayPrefix g (forwardPath_adj _ x) n) : ℝ) =
    (passageTime ω (g 0) (g n) : ℝ)
  apply le_antisymm
  · rw [hcost]
    exact (le_abs_self _).trans (abs_hit_sub_le hr t ω x (g n))
  · exact_mod_cast Glue.passageTime_le ω (Glue.rayPrefix g (forwardPath_adj _ x) n)

/-- Properness rules out an infinite finite-target path of bounded cost. -/
theorem exists_forwardPath_hit {r : Plane →L[ℝ] ℝ} (hr : r ≠ 0)
    (t : ℝ) {ω : Config} (hω : IsMetricConfig ω) (x : Z2) :
    ∃ n, t ≤ r (toPlane (R418.forwardPath (succX (Ξ r t ω)) x n)) := by
  by_contra! hnone
  let g := R418.forwardPath (succX (Ξ r t ω)) x
  have hprefix := fun n => hitting_prefix_isGeodesic hr t ω x n (fun i _ => not_le.2 (hnone i))
  have hray : IsRay ω g := by
    exact R418.Trap.mem_rays_of_approx (fun n =>
      ⟨g n, Glue.rayPrefix g (forwardPath_adj _ x) n,
        (hprefix n).1, by rw [Glue.length_rayPrefix],
        fun i hi => R418.Trap.getVert_rayPrefix _ _ hi⟩) |>.2
  have hinj := R418.isRay_injective_of_pos hω.1 hray
  have hfinite : (Set.range g).Finite := (hω.2.1 x (hit r t ω x)).subset (by
    rintro _ ⟨n, rfl⟩
    have heq := (hprefix n).1
    change walkCost ω _ = passageTime ω x (g n) at heq
    change (passageTime ω x (g n) : ℝ) ≤ hit r t ω x
    rw [← heq]
    rw [(hprefix n).2]
    exact sub_le_self _ ENNReal.toReal_nonneg)
  exact Set.infinite_range_of_injective hinj hfinite

/-- Up to the first target vertex, stopping does not change a prefix. -/
theorem stoppedPath_eq_forwardPath {r : Plane →L[ℝ] ℝ} (t : ℝ) (ω : Config) (x : Z2)
    {n : ℕ} (hbelow : ∀ i < n,
      ¬ t ≤ r (toPlane (R418.forwardPath (succX (Ξ r t ω)) x i))) :
    ∀ i ≤ n, stoppedPath (Ξ r t ω) x i = R418.forwardPath (succX (Ξ r t ω)) x i := by
  intro i hi
  induction i with
  | zero => rfl
  | succ i ih =>
    have hn : (Ξ r t ω) (aIdx (R418.forwardPath (succX (Ξ r t ω)) x i)) ≠ 4 := by
      simp only [Ξ_aIdx]
      exact_mod_cast (arrowCode_eq_four_iff t ω _).not.2 (hbelow i (by omega))
    rw [stoppedPath_succ, ih (by omega), stoppedSucc, ite_eq_right hn,
      R418.forwardPath_succ]

theorem stoppedPath_stays {ξ : X} {x : Z2} {n : ℕ}
    (hn : ξ (aIdx (stoppedPath ξ x n)) = 4) :
    ∀ k, stoppedPath ξ x (n + k) = stoppedPath ξ x n := by
  intro k
  induction k with
  | zero => simp
  | succ k ih => simp [← Nat.add_assoc, stoppedPath_succ, ih, stoppedSucc, hn]

/-- A nonconstant step of a stopped target path has a geodesic prefix of exactly
the step's index. -/
theorem stoppedPath_edge_prefix {r : Plane →L[ℝ] ℝ} (hr : r ≠ 0)
    (t : ℝ) {ω : Config} (hω : IsMetricConfig ω) (x : Z2) (k : ℕ)
    (hne : stoppedPath (Ξ r t ω) x k ≠ stoppedPath (Ξ r t ω) x (k + 1)) :
    ∃ p : grid.Walk x (stoppedPath (Ξ r t ω) x k), IsGeodesic ω p ∧ p.length = k := by
  let hex := exists_forwardPath_hit hr t hω x
  let N := Nat.find hex
  have hN : t ≤ r (toPlane (R418.forwardPath (succX (Ξ r t ω)) x N)) := Nat.find_spec hex
  have hbelow : ∀ i < N,
      ¬ t ≤ r (toPlane (R418.forwardPath (succX (Ξ r t ω)) x i)) :=
    fun i hi => Nat.find_min hex hi
  have hagree := stoppedPath_eq_forwardPath t ω x hbelow
  have hcode : (Ξ r t ω) (aIdx (stoppedPath (Ξ r t ω) x N)) = 4 := by
    rw [hagree N le_rfl, Ξ_aIdx, (arrowCode_eq_four_iff t ω _).2 hN]
    norm_num
  have hstay := stoppedPath_stays hcode
  have hk : k < N := by
    by_contra! hk
    apply hne
    have h1 := hstay (k - N)
    have h2 := hstay (k + 1 - N)
    rw [Nat.add_sub_of_le hk] at h1
    rw [Nat.add_sub_of_le (by omega : N ≤ k + 1)] at h2
    exact h1.trans h2.symm
  rw [hagree k hk.le]
  refine ⟨Glue.rayPrefix (R418.forwardPath (succX (Ξ r t ω)) x) (forwardPath_adj _ x) k,
    (hitting_prefix_isGeodesic hr t ω x k (fun i hi => hbelow i (hi.trans hk))).1,
    Glue.length_rayPrefix _ _ _⟩

/-- All endpoints of the finitely many modified edges. -/
noncomputable def endpoints (F : Finset Edge) : Finset Z2 :=
  F.biUnion fun e => e.val.toFinset

/-- A measurable event bounding the lengths of geodesics to the endpoints. -/
def shortGeodesics (F : Finset Edge) (x : Z2) (N : ℕ) : Set Config :=
  {ω | ∀ y ∈ endpoints F, ∀ p : grid.Walk x y, IsGeodesic ω p → p.length < N}

theorem measurableSet_shortGeodesics (F : Finset Edge) (x : Z2) (N : ℕ) :
    MeasurableSet (shortGeodesics F x N) := by
  simp only [shortGeodesics, ofPred_forall]
  refine MeasurableSet.iInter fun y => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun p => ?_
  by_cases hp : p.length < N
  · simp [hp]
  · convert (measurableSet_eq_fun (Shape.measurable_walkCost p)
        (Shape.measurable_passageTime x y)).compl using 1
    ext ω
    simp [hp, IsGeodesic]

theorem shortGeodesics_mono (F : Finset Edge) (x : Z2) : Monotone (shortGeodesics F x) :=
  fun _ _ h _ hω y hy p hp => (hω y hy p hp).trans_le h

theorem exists_shortGeodesics {ω : Config} (hω : IsMetricConfig ω) (F : Finset Edge) (x : Z2) :
    ∃ N, ω ∈ shortGeodesics F x N := by
  classical
  choose p hp hu using fun y : Z2 => hω.2.2 x y
  refine ⟨(endpoints F).sup (fun y => (p y).length) + 1, fun y hy q hq => ?_⟩
  rw [hu y q hq]
  exact Nat.lt_succ_of_le (Finset.le_sup (f := fun y => (p y).length) hy)

/-- On the length-bound event, an edge cannot first appear beyond the bound. -/
theorem avoidsEdges_of_prefix {r : Plane →L[ℝ] ℝ} (hr : r ≠ 0)
    (t : ℝ) {ω : Config} (hω : IsMetricConfig ω) (F : Finset Edge) (x : Z2) (N : ℕ)
    (hshort : ω ∈ shortGeodesics F x N)
    (havoid : ∀ k < N, ∀ e ∈ F,
      s(stoppedPath (Ξ r t ω) x k, stoppedPath (Ξ r t ω) x (k + 1)) ≠ e.val) :
    avoidsEdges (stoppedPath (Ξ r t ω)) F x := by
  intro k e he hke
  have hne : stoppedPath (Ξ r t ω) x k ≠ stoppedPath (Ξ r t ω) x (k + 1) := by
    intro h
    have heAdj := e.property
    rw [← hke, h] at heAdj
    exact grid.irrefl heAdj
  obtain ⟨p, hp, hlen⟩ := stoppedPath_edge_prefix hr t hω x k hne
  have hy : stoppedPath (Ξ r t ω) x k ∈ endpoints F := by
    apply Finset.mem_biUnion.2
    refine ⟨e, he, Sym2.mem_toFinset.2 ?_⟩
    rw [← hke]
    simp
  have hk := hshort _ hy p hp
  rw [hlen] at hk
  exact havoid k hk e he hke

theorem tendsto_measure_not_shortGeodesics (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (F : Finset Edge) (x : Z2) :
    Tendsto (fun N => P (shortGeodesics F x N)ᶜ) atTop (𝓝 0) := by
  have hlim := tendsto_measure_iInter_atTop (μ := P)
    (fun N => (measurableSet_shortGeodesics F x N).compl.nullMeasurableSet)
    (fun _ _ h => compl_subset_compl.2 (shortGeodesics_mono F x h))
    ⟨0, measure_ne_top _ _⟩
  have hzero : P (⋂ N, (shortGeodesics F x N)ᶜ) = 0 := by
    apply measure_mono_null (t := {ω | ¬ IsMetricConfig ω})
    · intro ω hω hmetric
      obtain ⟨N, hN⟩ := exists_shortGeodesics hmetric F x
      exact Set.mem_iInter.1 hω N hN
    · exact ae_iff.1 (ae_isMetricConfig P hP)
  rwa [hzero] at hlim

/-- Raising cannot introduce an earlier minimizing neighbour when the old chosen
step still attains the minimum. -/
theorem arrowCode_eq_of_raise {r : Plane →L[ℝ] ℝ} (t : ℝ) {ω η : Config}
    (hle : ∀ e, ω e ≤ η e) (x : Z2)
    (hx : hitE r t η x = hitE r t ω x)
    (hstep : ∀ k : Fin 4, arrowCode (ρ := r) t ω x = k →
      stepVal (ρ := r) t η x k = hitE r t ω x) :
    arrowCode (ρ := r) t η x = arrowCode (ρ := r) t ω x := by
  have hmono (k : Fin 4) : stepVal (ρ := r) t ω x k ≤ stepVal (ρ := r) t η x k :=
    add_le_add (by exact_mod_cast hle (nbrEdge x k)) (hitE_mono hle r t _)
  have hne (k : Fin 4) (hk : hitE r t ω x ≠ stepVal (ρ := r) t ω x k) :
      hitE r t ω x ≠ stepVal (ρ := r) t η x k :=
    ne_of_lt ((lt_of_le_of_ne (hitE_le_stepVal t ω x k) hk).trans_le (hmono k))
  by_cases ht : t ≤ r (toPlane x)
  · simp [arrowCode, ht]
  by_cases h0 : hitE r t ω x = stepVal (ρ := r) t ω x 0
  · have hc : arrowCode (ρ := r) t ω x = 0 := by
      simp only [arrowCode, ite_eq_right ht, ite_eq_left h0]
    have hs := hstep 0 hc
    rw [hc, arrowCode, ite_eq_right ht, hx, ite_eq_left hs.symm]
  by_cases h1 : hitE r t ω x = stepVal (ρ := r) t ω x 1
  · have hc : arrowCode (ρ := r) t ω x = 1 := by
      simp only [arrowCode, ite_eq_right ht, ite_eq_right h0, ite_eq_left h1]
    have hs := hstep 1 hc
    rw [hc, arrowCode, ite_eq_right ht, hx, ite_eq_right (hne 0 h0), ite_eq_left hs.symm]
  by_cases h2 : hitE r t ω x = stepVal (ρ := r) t ω x 2
  · have hc : arrowCode (ρ := r) t ω x = 2 := by
      simp only [arrowCode, ite_eq_right ht, ite_eq_right h0, ite_eq_right h1, ite_eq_left h2]
    have hs := hstep 2 hc
    rw [hc, arrowCode, ite_eq_right ht, hx, ite_eq_right (hne 0 h0),
      ite_eq_right (hne 1 h1), ite_eq_left hs.symm]
  · simp only [arrowCode, ite_eq_right ht, hx, ite_eq_right h0, ite_eq_right h1,
      ite_eq_right h2, ite_eq_right (hne 0 h0), ite_eq_right (hne 1 h1), ite_eq_right (hne 2 h2)]

/-- If a stopped target path avoids the modified edges, recomputing the target
arrows after raising preserves that entire stopped path. -/
theorem stoppedPath_raise {r : Plane →L[ℝ] ℝ} (hr : r ≠ 0) (t : ℝ)
    {ω η : Config} (hω : IsMetricConfig ω) (F : Finset Edge)
    (hle : ∀ e, ω e ≤ η e) (heq : ∀ e, e ∉ F → η e = ω e) (x : Z2)
    (havoid : avoidsEdges (stoppedPath (Ξ r t ω)) F x) :
    stoppedPath (Ξ r t η) x = stoppedPath (Ξ r t ω) x := by
  let hex := exists_forwardPath_hit hr t hω x
  let N := Nat.find hex
  let g := R418.forwardPath (succX (Ξ r t ω)) x
  have hN : t ≤ r (toPlane (g N)) := Nat.find_spec hex
  have hbelow : ∀ i < N, ¬ t ≤ r (toPlane (g i)) := fun i hi => Nat.find_min hex hi
  have hagree := stoppedPath_eq_forwardPath t ω x hbelow
  have hweight : ∀ i < N, ∀ k : Fin 4, arrowCode (ρ := r) t ω (g i) = k →
      η (nbrEdge (g i) k) = ω (nbrEdge (g i) k) := by
    intro i hi k hk
    apply heq
    intro he
    have hs : succX (Ξ r t ω) (g i) = g i + Planar.unitVec k :=
      succX_of_eq (by simpa only [Ξ_aIdx] using congrArg (fun n : ℕ => (n : ℝ)) hk)
    have hai := havoid i (nbrEdge (g i) k) he
    rw [hagree i hi.le, hagree (i + 1) hi, R418.forwardPath_succ, hs] at hai
    exact hai rfl
  have hvalues : ∀ i ≤ N, hitE r t η (g i) = hitE r t ω (g i) := by
    intro i hi
    refine Nat.decreasingInduction (n := N)
      (motive := fun i _ => hitE r t η (g i) = hitE r t ω (g i)) ?_ ?_ hi
    · intro i hi ih
      obtain ⟨k, hk, hc⟩ := hitE_eq_stepVal_arrowCode (ρ := r) ω (hbelow i hi)
      have hs : succX (Ξ r t ω) (g i) = g i + Planar.unitVec k :=
        succX_of_eq (by simpa only [Ξ_aIdx] using congrArg (fun n : ℕ => (n : ℝ)) hk)
      have hnext : g (i + 1) = g i + Planar.unitVec k :=
        (R418.forwardPath_succ _ _ _).trans hs
      apply le_antisymm
      · calc
          hitE r t η (g i) ≤ stepVal (ρ := r) t η (g i) k := hitE_le_stepVal t η _ k
          _ = stepVal (ρ := r) t ω (g i) k := by
            rw [stepVal, stepVal, hweight i hi k hk, ← hnext, ih]
          _ = hitE r t ω (g i) := hc.symm
      · exact hitE_mono hle r t _
    · rw [hitE_eq_zero η hN, hitE_eq_zero ω hN]
  have hcodes : ∀ i ≤ N, arrowCode (ρ := r) t η (g i) = arrowCode (ρ := r) t ω (g i) := by
    intro i hi
    by_cases hin : i = N
    · subst i
      rw [(arrowCode_eq_four_iff t η _).2 hN, (arrowCode_eq_four_iff t ω _).2 hN]
    apply arrowCode_eq_of_raise t hle (g i) (hvalues i hi)
    intro k hk
    obtain ⟨j, hj, hc⟩ := hitE_eq_stepVal_arrowCode (ρ := r) ω (hbelow i (by omega))
    have hjk : j = k := Fin.ext (hj.symm.trans hk)
    subst j
    have hs : succX (Ξ r t ω) (g i) = g i + Planar.unitVec k :=
      succX_of_eq (by simpa only [Ξ_aIdx] using congrArg (fun n : ℕ => (n : ℝ)) hk)
    have hnext : g (i + 1) = g i + Planar.unitVec k := (R418.forwardPath_succ _ _ _).trans hs
    rw [stepVal, hweight i (by omega) k hk, ← hnext, hvalues (i + 1) (by omega)]
    simpa only [stepVal, ← hnext] using hc.symm
  have hpartial : ∀ i ≤ N, stoppedPath (Ξ r t η) x i = stoppedPath (Ξ r t ω) x i := by
    intro i hi
    induction i with
    | zero =>
      change x = x
      rfl
    | succ i ih =>
      rw [stoppedPath_succ, ih (by omega), stoppedPath_succ, hagree i (by omega)]
      change stoppedSucc (Ξ r t η) (g i) = stoppedSucc (Ξ r t ω) (g i)
      simp only [stoppedSucc, succX, Ξ_aIdx, hcodes i (by omega)]
      rfl
  have hstopω : (Ξ r t ω) (aIdx (stoppedPath (Ξ r t ω) x N)) = 4 := by
    rw [hagree N le_rfl, Ξ_aIdx, (arrowCode_eq_four_iff t ω _).2 hN]
    norm_num
  have hstopη : (Ξ r t η) (aIdx (stoppedPath (Ξ r t η) x N)) = 4 := by
    rw [hpartial N le_rfl, hagree N le_rfl, Ξ_aIdx, (arrowCode_eq_four_iff t η _).2 hN]
    norm_num
  funext k
  by_cases hk : k ≤ N
  · exact hpartial k hk
  · have h1 := stoppedPath_stays hstopη (k - N)
    have h2 := stoppedPath_stays hstopω (k - N)
    rw [Nat.add_sub_of_le (by omega : N ≤ k)] at h1 h2
    exact h1.trans ((hpartial N le_rfl).trans h2.symm)

end AhlbergHoffman.A2.PartA.Modification
