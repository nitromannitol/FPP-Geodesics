/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.TransferAux.Resample.Events
public import AhlbergHoffman.A2.PartB.TransferAux.Eligibility

/-!
# The measurable eligibility event and its eventual annular count

No bad-limit selection is needed to choose an excess cutoff. The normalized
passage times along any ray converge. Both this cutoff and the finite
connector cutoff may remain existential in the measurable eligibility event.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped NNReal Topology

namespace AhlbergHoffman.A2.PartB.Transfer

/-- Some target index has uniformly small continuing excess. -/
theorem exists_continuing_excess_index {ω : Config} {v x : ℤ × ℤ}
    {h : ℕ → ℤ × ℤ} (hh : h ∈ rays ω v) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ j ≥ N, (passageTime ω x (h N) : ℝ) +
      passageTime ω (h N) (h j) - passageTime ω x (h j) < δ := by
  obtain ⟨B, hB⟩ := R418.exists_isBusemann ω hh.2
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (hB x v) (δ / 2) (half_pos hδ)
  refine ⟨N, fun j hj => ?_⟩
  have hnearN := hN N le_rfl
  have hnearj := hN j hj
  rw [Real.dist_eq] at hnearN hnearj
  obtain ⟨-, hupper⟩ := abs_lt.1 hnearN
  obtain ⟨hlower, -⟩ := abs_lt.1 hnearj
  have hadd := passageTime_ray_add hh hj
  linarith only [hupper, hlower, hadd]

/-- The eligibility conditions refer only to the fixed selected input ray,
the two finite connector sets and the one edge being resampled. -/
def eligibleEvent (h : Config → ℕ → ℤ × ℤ) (v x : ℤ × ℤ) (m : ℕ)
    (t δ : ℝ) (n : ℕ) (e : Edge) : Set Config :=
  {ω | IsBoxEdge (2 * n) e ∧ t < (ω e : ℝ) ∧ ∃ N i : ℕ,
    m ≤ i ∧ N ≤ i ∧ s(h ω i, h ω (i + 1)) = (e : Sym2 (ℤ × ℤ)) ∧
    (∀ z ∈ geoSet ω v x ∪ geoSet ω x (h ω N),
      passageTime ω v z < passageTime ω v (h ω i)) ∧
    ∀ J ≥ N, (passageTime ω x (h ω N) : ℝ) + passageTime ω (h ω N) (h ω J) -
      passageTime ω x (h ω J) < δ / 2}

/-- The exact heavy-edge event from A2(vii)(b). -/
def heavyEvent (t γ : ℝ) (n : ℕ) : Set Config :=
  {ω | ∀ x y : ℤ × ℤ, max |x.1| |x.2| = n → max |y.1| |y.2| = 2 * n →
    ∀ p : grid.Walk x y, p.IsPath → IsGeodesic ω p →
      γ * p.length < (p.darts.countP fun d => t < (ω ⟨d.edge, d.edge_mem⟩ : ℝ) : ℕ)}

/-- The finite input count expected by the resampling count. -/
def inputCountEvent (h : Config → ℕ → ℤ × ℤ) (v x : ℤ × ℤ) (m : ℕ)
    (t δ γ : ℝ) (n : ℕ) : Set Config :=
  {ω | ∃ F : Finset Edge,
    (∀ e ∈ F, ¬ IsBoxEdge n e ∧ ω ∈ eligibleEvent h v x m t δ n e) ∧ γ * n ≤ F.card}

theorem eventually_inputCountEvent {h : Config → ℕ → ℤ × ℤ} {ω : Config}
    (hω : IsMetricConfig ω) {v x : ℤ × ℤ} (hh : h ω ∈ rays ω v)
    (m : ℕ) {t δ γ : ℝ} (hδ : 0 < δ) (hγ : 0 ≤ γ) :
    ∀ᶠ n : ℕ in atTop, ω ∈ heavyEvent t γ n → ω ∈ inputCountEvent h v x m t δ γ n := by
  classical
  obtain ⟨N, hN⟩ := exists_continuing_excess_index (x := x) hh (half_pos hδ)
  have hfinite (u z : ℤ × ℤ) : (geoSet ω u z).Finite := by
    obtain ⟨p, -, -, -, hp⟩ := geoSet_eq_support hω u z
    rw [hp]
    exact p.support.finite_toSet
  let S := ((hfinite v x).union (hfinite x (h ω N))).toFinset
  filter_upwards [eventually_heavy_eligible_edges hω hh S (max m N) hγ] with n hn hheavy
  obtain ⟨F, hF, hcard⟩ := hn hheavy
  refine ⟨F, fun e he => ?_, hcard⟩
  obtain ⟨hout, hin, hweight, i, hi, hedge, hcut⟩ := hF e he
  refine ⟨hout, hin, hweight, N, i, (le_max_left m N).trans hi,
    (le_max_right m N).trans hi, hedge, ?_, hN⟩
  intro z hz
  exact hcut z (by simpa only [S, Set.Finite.mem_toFinset] using hz)

/-- Eligibility is Borel; the cutoffs are existential natural numbers. -/
theorem measurableSet_eligibleEvent {h : Config → ℕ → ℤ × ℤ} (hh : Measurable h)
    (v x : ℤ × ℤ) (m : ℕ) (t δ : ℝ) (n : ℕ) (e : Edge) :
    MeasurableSet (eligibleEvent h v x m t δ n e) := by
  refine (measurableSet_const_pred (IsBoxEdge (2 * n) e)).inter
    ((measurableSet_lt measurable_const (measurable_pi_apply e).coe_nnreal_real).inter ?_)
  apply measurableSet_some
  intro N
  apply measurableSet_some
  intro i
  have hcoord (j : ℕ) : Measurable (fun ω => h ω j) := (measurable_pi_apply j).comp hh
  have htime (a b : Config → ℤ × ℤ) (ha : Measurable a) (hb : Measurable b) :=
    measurable_passageTime_selected measurable_id ha hb
  refine (measurableSet_const_pred (m ≤ i)).inter
    ((measurableSet_const_pred (N ≤ i)).inter (?_ : MeasurableSet {ω |
      s(h ω i, h ω (i + 1)) = (e : Sym2 (ℤ × ℤ)) ∧
      (∀ z ∈ geoSet ω v x ∪ geoSet ω x (h ω N),
        passageTime ω v z < passageTime ω v (h ω i)) ∧
      ∀ J ≥ N, (passageTime ω x (h ω N) : ℝ) + passageTime ω (h ω N) (h ω J) -
        passageTime ω x (h ω J) < δ / 2}))
  refine (measurableSet_pred ((hcoord i).prodMk (hcoord (i + 1)))
    (fun z => s(z.1, z.2) = (e : Sym2 (ℤ × ℤ)))).inter (MeasurableSet.inter ?_ ?_)
  · apply measurableSet_all
    intro z
    apply measurableSet_imp
    · exact (measurableSet_mem_geoSet_selected measurable_id measurable_const v z).union
        (measurableSet_mem_geoSet_selected measurable_id (hcoord N) x z)
    · exact measurableSet_lt (Shape.measurable_passageTime v z)
        (htime (fun _ => v) (fun ω => h ω i) measurable_const (hcoord i))
  · apply measurableSet_all
    intro J
    apply measurableSet_imp (measurableSet_const_pred (N ≤ J))
    exact measurableSet_lt
      ((((htime (fun _ => x) (fun ω => h ω N) measurable_const (hcoord N)).coe_nnreal_real).add
        ((htime (fun ω => h ω N) (fun ω => h ω J) (hcoord N) (hcoord J)).coe_nnreal_real)).sub
        ((htime (fun _ => x) (fun ω => h ω J) measurable_const (hcoord J)).coe_nnreal_real))
      measurable_const

private theorem measurable_countP {β : Type*} (l : List β) (p : β → Config → Bool)
    (hp : ∀ b, MeasurableSet {ω | p b ω}) :
    Measurable (fun ω => l.countP fun b => p b ω) := by
  classical
  induction l with
  | nil => exact measurable_const
  | cons b l ih =>
    simp only [List.countP_cons]
    exact ih.add (Measurable.ite (hp b) measurable_const measurable_const)

theorem measurableSet_heavyEvent (t γ : ℝ) (n : ℕ) : MeasurableSet (heavyEvent t γ n) := by
  apply measurableSet_all
  intro x
  apply measurableSet_all
  intro y
  apply measurableSet_imp (measurableSet_const_pred (max |x.1| |x.2| = (n : ℤ)))
  apply measurableSet_imp (measurableSet_const_pred (max |y.1| |y.2| = 2 * (n : ℤ)))
  apply measurableSet_all
  intro p
  apply measurableSet_imp (measurableSet_const_pred p.IsPath)
  apply measurableSet_imp (measurableSet_isGeodesic measurable_id p)
  exact measurableSet_lt measurable_const
    ((measurable_of_countable (fun k : ℕ => (k : ℝ))).comp (measurable_countP p.darts (fun d ω => t < (ω ⟨d.edge, d.edge_mem⟩ : ℝ))
      (fun d => by
        simpa only [decide_eq_true_eq] using measurableSet_lt measurable_const
          (measurable_pi_apply (⟨d.edge, d.edge_mem⟩ : Edge)).coe_nnreal_real)))

theorem measurableSet_inputCountEvent {h : Config → ℕ → ℤ × ℤ} (hh : Measurable h)
    (v x : ℤ × ℤ) (m : ℕ) (t δ γ : ℝ) (n : ℕ) :
    MeasurableSet (inputCountEvent h v x m t δ γ n) := by
  apply measurableSet_some
  intro F
  refine MeasurableSet.inter ?_ (measurableSet_const_pred (γ * n ≤ F.card))
  apply measurableSet_all
  intro e
  apply measurableSet_imp (measurableSet_const_pred (e ∈ F))
  exact (measurableSet_const_pred (¬ IsBoxEdge n e)).inter
    (measurableSet_eligibleEvent hh v x m t δ n e)

end AhlbergHoffman.A2.PartB.Transfer
