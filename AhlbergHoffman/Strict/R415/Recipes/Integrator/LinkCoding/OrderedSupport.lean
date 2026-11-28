/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.RouteReduction

/-! # Drawdown bounds on the ordered endpoint list

For an affine coordinate and a nonnegative
drawdown allowance, testing ordered segment endpoints is equivalent to
testing all points in traversal order. Endpoint-list subsequences therefore
preserve the original continuum condition.
-/

@[expose] public noncomputable section

open Set
open scoped Classical NNReal

namespace AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding

theorem segmentPoint_zero (s : Plane × Plane) : Links.segmentPoint s 0 = s.1 := by
  change (1 - (0 : ℝ)) • s.1 + (0 : ℝ) • s.2 = s.1
  simp only [sub_zero, one_smul, zero_smul, add_zero]

theorem segmentPoint_one (s : Plane × Plane) : Links.segmentPoint s 1 = s.2 := by
  change (1 - (1 : ℝ)) • s.1 + (1 : ℝ) • s.2 = s.2
  simp only [sub_self, zero_smul, one_smul, zero_add]

def pointSupport {x y : MetricGraphPoint} (p : MetricGraphWalk x y) : List Plane :=
  (MetricGraph.support p).map Subtype.val

theorem pointSupport_cons {x y z : MetricGraphPoint} (s : MetricGraphStep x y) (p : MetricGraphWalk y z) :
    pointSupport (.cons s p) = x.val :: pointSupport p := rfl

instance {x y z : MetricGraphPoint} (s : MetricGraphStep x y) (p : MetricGraphWalk y z) :
    NeZero (Links.segments (.cons s p)).length :=
  ⟨by simp only [Links.segments, List.length_cons]; omega⟩

theorem segment_cons_zero {x y z : MetricGraphPoint} (s : MetricGraphStep x y) (p : MetricGraphWalk y z) :
    (Links.segments (.cons s p)).get 0 = (x.val, y.val) := rfl

theorem segment_cons_succ {x y z : MetricGraphPoint} (s : MetricGraphStep x y) (p : MetricGraphWalk y z)
    (i : Fin (Links.segments p).length) :
    (Links.segments (.cons s p)).get i.succ = (Links.segments p).get i := rfl

theorem start_mem_pointSupport {x y : MetricGraphPoint} (p : MetricGraphWalk x y) : x.val ∈ pointSupport p :=
  List.mem_map.mpr ⟨x, MetricGraph.start_mem_support p, rfl⟩

theorem segment_endpoints_mem_pointSupport {x y : MetricGraphPoint} (p : MetricGraphWalk x y)
    (i : Fin (Links.segments p).length) :
    ((Links.segments p).get i).1 ∈ pointSupport p ∧ ((Links.segments p).get i).2 ∈ pointSupport p := by
  induction p with
  | nil => exact Fin.elim0 i
  | @cons x y z s p ih =>
    cases i using Fin.cases with
    | zero =>
      exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ (start_mem_pointSupport p)⟩
    | succ i =>
      exact ⟨List.mem_cons_of_mem _ (ih i).1, List.mem_cons_of_mem _ (ih i).2⟩

theorem mem_pointSupport_start_or_end {x y : MetricGraphPoint} (p : MetricGraphWalk x y)
    {a : Plane} (ha : a ∈ pointSupport p) :
    a = x.val ∨ ∃ i : Fin (Links.segments p).length, a = ((Links.segments p).get i).2 := by
  induction p with
  | nil => exact Or.inl (List.mem_singleton.mp ha)
  | @cons x y z s p ih =>
    rcases List.mem_cons.mp ha with h | h
    · exact Or.inl h
    · rcases ih h with h | ⟨i, hi⟩
      · exact Or.inr ⟨0, h⟩
      · exact Or.inr ⟨i.succ, hi⟩

def Drawdown (u : Plane → ℝ) (back : ℝ) {x y : MetricGraphPoint} (p : MetricGraphWalk x y) : Prop :=
  ∀ (i k : Fin (Links.segments p).length) (θ φ : unitInterval),
    (i.val < k.val ∨ (i = k ∧ θ ≤ φ)) →
    u (Links.segmentPoint ((Links.segments p).get i) θ) - back ≤
      u (Links.segmentPoint ((Links.segments p).get k) φ)

theorem pairwise_pointSupport_of_drawdown (u : Plane → ℝ) (back : ℝ)
    {x y : MetricGraphPoint} (p : MetricGraphWalk x y) (h : Drawdown u back p) :
    (pointSupport p).Pairwise (fun a b => u a - back ≤ u b) := by
  induction p with
  | nil => exact List.pairwise_singleton _ _
  | @cons x y z s p ih =>
    have ht : Drawdown u back p := by
      intro i k θ φ hik
      have horder : i.succ.val < k.succ.val ∨ (i.succ = k.succ ∧ θ ≤ φ) :=
        hik.imp Nat.succ_lt_succ (fun h => ⟨congrArg Fin.succ h.1, h.2⟩)
      exact h i.succ k.succ θ φ horder
    apply List.pairwise_cons.mpr
    refine ⟨?_, ih ht⟩
    intro a ha
    rcases mem_pointSupport_start_or_end p ha with rfl | ⟨i, rfl⟩
    · simpa only [segment_cons_zero, segmentPoint_zero, segmentPoint_one] using
        h 0 0 0 1 (Or.inr ⟨rfl, zero_le_one⟩)
    · simpa only [segment_cons_zero, segment_cons_succ, segmentPoint_zero, segmentPoint_one] using
        h 0 i.succ 0 1 (Or.inl (Nat.zero_lt_succ _))

theorem convex_combination_le {a b c : ℝ} (θ : unitInterval) (ha : a ≤ c) (hb : b ≤ c) :
    (1 - (θ : ℝ)) * a + (θ : ℝ) * b ≤ c := by
  calc
    _ ≤ (1 - (θ : ℝ)) * c + (θ : ℝ) * c :=
      add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr θ.property.2))
        (mul_le_mul_of_nonneg_left hb θ.property.1)
    _ = c := by ring

theorem le_convex_combination {a b c : ℝ} (θ : unitInterval) (ha : c ≤ a) (hb : c ≤ b) :
    c ≤ (1 - (θ : ℝ)) * a + (θ : ℝ) * b := by
  calc
    c = (1 - (θ : ℝ)) * c + (θ : ℝ) * c := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr θ.property.2))
      (mul_le_mul_of_nonneg_left hb θ.property.1)

theorem drawdown_convex_combinations {a b c d back : ℝ} (θ φ : unitInterval)
    (hac : a - back ≤ c) (had : a - back ≤ d) (hbc : b - back ≤ c) (hbd : b - back ≤ d) :
    (1 - (θ : ℝ)) * a + (θ : ℝ) * b - back ≤ (1 - (φ : ℝ)) * c + (φ : ℝ) * d := by
  have ha := le_convex_combination φ hac had
  have hb := le_convex_combination φ hbc hbd
  have h := convex_combination_le θ ha hb
  linarith only [h]

theorem drawdown_within_segment {a b back : ℝ} (hback : 0 ≤ back) (hab : a - back ≤ b)
    (θ φ : unitInterval) (hθφ : θ ≤ φ) :
    (1 - (θ : ℝ)) * a + (θ : ℝ) * b - back ≤ (1 - (φ : ℝ)) * a + (φ : ℝ) * b := by
  have hd0 : 0 ≤ (φ : ℝ) - (θ : ℝ) := sub_nonneg.mpr hθφ
  have hd1 : (φ : ℝ) - (θ : ℝ) ≤ 1 := by linarith only [φ.property.2, θ.property.1]
  have h := (mul_le_mul_of_nonneg_left (show a - b ≤ back by linarith only [hab]) hd0).trans
    (mul_le_of_le_one_left hback hd1)
  have he : ((1 - (θ : ℝ)) * a + (θ : ℝ) * b) -
      ((1 - (φ : ℝ)) * a + (φ : ℝ) * b) = ((φ : ℝ) - (θ : ℝ)) * (a - b) := by ring
  linarith only [h, he]

theorem start_drawdown_pointSupport (u : Plane → ℝ) {back : ℝ} (hback : 0 ≤ back)
    {x y : MetricGraphPoint} (p : MetricGraphWalk x y)
    (h : (pointSupport p).Pairwise (fun a b => u a - back ≤ u b)) :
    ∀ a ∈ pointSupport p, u x.val - back ≤ u a := by
  cases p with
  | nil =>
    intro a ha
    have ha' := List.mem_singleton.mp ha
    rw [ha']
    exact sub_le_self _ hback
  | cons s p =>
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact sub_le_self _ hback
    · exact (List.pairwise_cons.mp h).1 a ha

theorem drawdown_of_pairwise_pointSupport (u : Plane → ℝ) {back : ℝ} (hback : 0 ≤ back)
    (hu : ∀ a b : Plane, ∀ θ : unitInterval,
      u (Links.segmentPoint (a, b) θ) = (1 - (θ : ℝ)) * u a + (θ : ℝ) * u b)
    {x y : MetricGraphPoint} (p : MetricGraphWalk x y)
    (h : (pointSupport p).Pairwise (fun a b => u a - back ≤ u b)) : Drawdown u back p := by
  induction p with
  | nil => intro i; exact Fin.elim0 i
  | @cons x y z s p ih =>
    have hhead := (List.pairwise_cons.mp h).1
    have htail := (List.pairwise_cons.mp h).2
    intro i k θ φ hik
    cases i using Fin.cases with
    | zero =>
      cases k using Fin.cases with
      | zero =>
        have hθφ : θ ≤ φ := hik.resolve_left (Nat.lt_irrefl _) |>.2
        simp only [hu]
        exact drawdown_within_segment hback (hhead y.val (start_mem_pointSupport p)) θ φ hθφ
      | succ k =>
        have hmem := segment_endpoints_mem_pointSupport p k
        have hstart := start_drawdown_pointSupport u hback p htail
        simp only [segment_cons_succ, hu]
        exact drawdown_convex_combinations θ φ (hhead _ hmem.1) (hhead _ hmem.2)
          (hstart _ hmem.1) (hstart _ hmem.2)
    | succ i =>
      cases k using Fin.cases with
      | zero =>
        rcases hik with hik | ⟨hik, _⟩
        · exact False.elim (Nat.not_lt_zero _ hik)
        · exact False.elim (Fin.succ_ne_zero i hik)
      | succ k =>
        exact ih htail i k θ φ (hik.imp Nat.lt_of_succ_lt_succ
          (fun h => ⟨Fin.succ_inj.mp h.1, h.2⟩))

end AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding
