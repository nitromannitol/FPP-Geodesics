/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Logic.Equiv.Fin.Rotate
public import AhlbergHoffman.Statements.ToPlane
public import AhlbergHoffman.Infra.RayGlue
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.Core.Ends

/-!
# Rooted geodesic wedges

Fix `ω ∈ Ω_metric` and a root `x ∈ ℤ²`. Given two rays `R⁻(x), R⁺(x)` starting at `x`: if
`R⁻(x) = R⁺(x)`, define the degenerate wedge `W_x(R⁻(x), R⁺(x)) := V(R⁻(x))`; if
`R⁻(x)` and `R⁺(x)` have distinct global ends, fix an exterior reference ray `E(x)` from `x` whose global end is
distinct from both `R⁻(x)` and `R⁺(x)` and lies strictly outside the intended counterclockwise end interval
`[R⁻(x), R⁺(x)]`. By finite geodesic uniqueness, `R⁻(x) ∩ R⁺(x) = R⁻(x)[x, z_fork]` is a finite stem, after
which the embedded polygonal rays `R⁻(x)[z_fork, ∞)` and `R⁺(x)[z_fork, ∞)` form a proper simple bi-infinite
curve `Υ ⊂ ℝ²`. Let `U_ext` be the open component of `ℝ² \ Υ` containing the distant tail of `E(x)`, let
`U_int` be the complementary open component of `ℝ² \ Υ`, and define
`W_x(R⁻(x), R⁺(x)) := (cl U_int ∪ R⁻(x)[x, z_fork]) ∩ ℤ²`.

**Domain.** Every object of this file is defined exactly on this domain, given by explicit proof
arguments (no record, no assumed separation theorem): `hω : IsMetricConfig ω` (`ω ∈ Ω_metric`);
`hRm : R⁻ ∈ rays ω x`, `hRp : R⁺ ∈ rays ω x` (two rays from
the common root `x`); for the stem and `Υ`, `R⁻ ≠ R⁺` (on this domain the same as distinct global ends,
`eq_of_coalesce_of_mem_rays`); for `U_ext` and `U_int`, a ray `hE : E ∈ rays ω x` with
`hext : EndsCCW R⁺ E R⁻` (the end of `E` is strictly counterclockwise after `R⁺` and before `R⁻`, i.e. strictly
outside `[R⁻, R⁺]`; it forces `R⁻ ≠ R⁺`, `E ≠ R⁻`, `E ≠ R⁺`, so the three global ends are distinct); for the
wedge, `hext : R⁻ = R⁺ ∨ EndsCCW R⁺ E R⁻` (the two cases of the definition; the degenerate wedge does not depend
on `E`). The values are given by the formulas above in the plane `Plane = ℝ²`, lattice points embedded by `toPlane`:

* `AgreeUpTo R⁻ R⁺ k` (a predicate on any two paths): they agree at the indices `0, …, k`;
* `wedgeStem R⁻ R⁺ …`: the stem `R⁻[x, z_fork]` by its vertices, the common initial vertices of `R⁻` and
  `R⁺`; it is `R⁻ ∩ R⁺` and finite (`wedgeStem_eq_inter`, `finite_wedgeStem`);
* `wedgeCurve R⁻ R⁺ …`: `Υ`, the union of the closed embedded unit edges of `R⁻` and `R⁺` from the fork on;
* `wedgeExterior R⁻ R⁺ E …`: `U_ext`, the points whose connected component of `ℝ² \ Υ` contains `E k` for all
  large `k`;
* `wedgeInterior R⁻ R⁺ E …`: `U_int`, the complementary part `(ℝ² \ Υ) \ U_ext`;
* `wedge R⁻ R⁺ E …`: `V(R⁻)` if `R⁻ = R⁺`, otherwise the lattice points of `cl U_int` and of the stem.

No value is chosen and no branch is added to the defining formula.

**Characterization on the whole domain**: `Υ` is closed and its lattice points are the
vertices of `R⁻`, `R⁺` from the fork on; `U_ext` is the open connected component of `ℝ² \ Υ` containing `E k`
for every large `k` (`eventually_wedgeExterior_eq`, `isConnected_wedgeExterior`, `isOpen_wedgeExterior`);
`U_ext`, `U_int` are open and partition `ℝ² \ Υ`, and every component of `ℝ² \ Υ` lies in one of them
(`connectedComponentIn_subset_wedgeExterior_or_wedgeInterior`). That `U_int` is a single component, and that
`Υ` is the common boundary of `U_ext` and `U_int`, is the Jordan separation theorem for the proper simple curve
`Υ`; the definition does not use it, and the proofs that need it prove what they use.

Proved API:

* domain: `EndsCCW.left_ne_right`, `EndsCCW.distinct` (distinctness), `endsCCW_finRotate` (cyclically
  consecutive triples of a counterclockwise cyclic family are exterior references), `eq_of_coalesce_of_mem_rays`;
* unit edges: `mem_segment_of_adj` (in coordinates), `toPlane_mem_segment_iff`, `endpoint_mem_segment_of_mem`
  (two unit edges meet only if an endpoint of one lies on the other);
* the stem and `Υ`: `wedgeStem_eq_inter`, `finite_wedgeStem`, `toPlane_mem_wedgeCurve_iff`,
  `segment_subset_compl_wedgeCurve` (an edge with both endpoints off `Υ` misses `Υ`), `isClosed_wedgeCurve`;
* `U_ext`, `U_int`: `isOpen_wedgeExterior`, `isOpen_wedgeInterior`, `disjoint_wedgeExterior_wedgeInterior`,
  `wedgeExterior_union_wedgeInterior`, `mem_wedgeExterior_of_mem_connectedComponentIn`,
  `connectedComponentIn_subset_wedgeExterior_or_wedgeInterior`, `closure_wedgeInterior_subset`,
  `wedgeExterior_eq_connectedComponentIn` (the component of the tail of `E` once that tail is off `Υ`),
  `eventually_toPlane_notMem_wedgeCurve`, `eventually_wedgeExterior_eq`, `isConnected_wedgeExterior`;
* the wedge: `wedge_of_eq`, `wedge_of_ne`, `mem_wedge_iff_of_notMem_wedgeCurve` (off `Υ`: in the stem or
  outside `U_ext`), `wedge_subset_of_ne`.
-/

@[expose] public section

open Filter Set

namespace AhlbergHoffman.A2

/-! ### The domain -/

private theorem argCCW_not_left_eq_right {z₁ z₂ : ℂ} : ¬ ArgCCW z₁ z₂ z₁ := by
  rintro ⟨-, -, -, h⟩
  rcases h with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> linarith

/-- In a strict counterclockwise triple of ends the first and the last path differ. -/
theorem EndsCCW.left_ne_right {g₁ g₂ g₃ : ℕ → ℤ × ℤ} (h : EndsCCW g₁ g₂ g₃) : g₁ ≠ g₃ := by
  rintro rfl
  obtain ⟨n, hn⟩ := h.exists
  obtain ⟨k₁, k₂, k₃, h₁, -, h₃, hc⟩ := hn
  obtain rfl := h₁.unique h₃
  exact argCCW_not_left_eq_right hc

/-- The three paths of a strict counterclockwise triple of ends are pairwise distinct. -/
theorem EndsCCW.distinct {g₁ g₂ g₃ : ℕ → ℤ × ℤ} (h : EndsCCW g₁ g₂ g₃) :
    g₁ ≠ g₂ ∧ g₂ ≠ g₃ ∧ g₁ ≠ g₃ :=
  ⟨fun e => h.rotate.left_ne_right e.symm, fun e => h.rotate.rotate.left_ne_right e.symm,
    h.left_ne_right⟩

/-- **Cyclically consecutive triples.** If `k ≥ 3` paths `R 0, …, R (k − 1)` have their ends in counterclockwise
cyclic order (every increasing triple is counterclockwise), then for every `j` the next-but-one path
`R (j + 2)` (indices mod `k`) is strictly counterclockwise after `R (j + 1)` and before `R j`: it is an exterior
reference for the wedge from `R j` to `R (j + 1)`. -/
theorem endsCCW_finRotate {k : ℕ} (hk : 3 ≤ k) {R : Fin k → ℕ → ℤ × ℤ}
    (hccw : ∀ i j l : Fin k, i < j → j < l → EndsCCW (R i) (R j) (R l)) (j : Fin k) :
    EndsCCW (R (finRotate k j)) (R (finRotate k (finRotate k j))) (R j) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
  have hval : ∀ i : Fin (m + 3), (finRotate (m + 3) i).val = if i.val = m + 2 then 0 else i.val + 1 := by
    intro i
    rw [finRotate_apply, Fin.val_add_one]
    split_ifs with h1 h2 h2 <;> simp_all [Fin.ext_iff]
  have hj := j.isLt
  have ea := hval j
  have eb := hval (finRotate (m + 3) j)
  set a := finRotate (m + 3) j
  set b := finRotate (m + 3) a
  split_ifs at ea eb with h1 h2 h2
  · omega
  · -- `j = k - 1`, `a = 0`, `b = 1`: `EndsCCW (R 0) (R 1) (R (k - 1))`
    exact hccw a b j (Fin.lt_def.2 (by omega)) (Fin.lt_def.2 (by omega))
  · -- `j = k - 2`, `a = k - 1`, `b = 0`: rotate `EndsCCW (R 0) (R (k - 2)) (R (k - 1))` twice
    exact (hccw b j a (Fin.lt_def.2 (by omega)) (Fin.lt_def.2 (by omega))).rotate.rotate
  · -- `j < k - 2`, `a = j + 1`, `b = j + 2`: rotate `EndsCCW (R j) (R (j + 1)) (R (j + 2))` once
    exact (hccw j a b (Fin.lt_def.2 (by omega)) (Fin.lt_def.2 (by omega))).rotate

/-- On the metric event, two coalescing rays from `x` are equal; so for rays from `x`, `R⁻ ≠ R⁺` is the
case of distinct ends. -/
theorem eq_of_coalesce_of_mem_rays {ω : Config} {x : ℤ × ℤ} (hω : IsMetricConfig ω) {g h : ℕ → ℤ × ℤ}
    (hg : g ∈ rays ω x) (hh : h ∈ rays ω x) (hc : Coalesce g h) : g = h := by
  obtain ⟨i, j, hij⟩ := hc
  obtain ⟨e, hpre⟩ := Glue.treeLike_of_mem_rays hω.2.2 hg hh i j (by simpa using hij 0)
  subst e
  funext k
  rcases le_or_gt k i with hk | hk
  · exact hpre k hk
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk.le
    exact hij m

/-! ### The definitions -/

/-- The paths `R⁻, R⁺` agree at the indices `0, …, k`. -/
def AgreeUpTo (Rm Rp : ℕ → ℤ × ℤ) (k : ℕ) : Prop :=
  ∀ i ≤ k, Rm i = Rp i

/-- The stem `R⁻ ∩ R⁺ = R⁻[x, z_fork]` of two distinct rays `R⁻, R⁺` from `x` on the metric
event, as its vertex set: the common initial vertices of `R⁻` and `R⁺` (the lattice points of the embedded
stem are its vertices, `toPlane_mem_segment_iff`; it is `R⁻ ∩ R⁺`, `wedgeStem_eq_inter`). -/
def wedgeStem (Rm Rp : ℕ → ℤ × ℤ) {ω : Config} {x : ℤ × ℤ} (_ : IsMetricConfig ω) (_ : Rm ∈ rays ω x)
    (_ : Rp ∈ rays ω x) (_ : Rm ≠ Rp) : Set (ℤ × ℤ) :=
  {z | ∃ k, AgreeUpTo Rm Rp k ∧ Rm k = z}

/-- The curve `Υ = R⁻[z_fork, ∞) ∪ R⁺[z_fork, ∞) ⊂ ℝ²` of two distinct rays `R⁻, R⁺` from `x`
on the metric event: the closed embedded unit edges `[R⁻ k, R⁻ (k + 1)]` and `[R⁺ k, R⁺ (k + 1)]` with `k` at or
after the fork, i.e. such that the paths do not agree up to `k + 1`. -/
def wedgeCurve (Rm Rp : ℕ → ℤ × ℤ) {ω : Config} {x : ℤ × ℤ} (_ : IsMetricConfig ω) (_ : Rm ∈ rays ω x)
    (_ : Rp ∈ rays ω x) (_ : Rm ≠ Rp) : Set Plane :=
  ⋃ (k : ℕ) (_ : ¬ AgreeUpTo Rm Rp (k + 1)),
    segment ℝ (toPlane (Rm k)) (toPlane (Rm (k + 1))) ∪ segment ℝ (toPlane (Rp k)) (toPlane (Rp (k + 1)))

/-- `U_ext` for rays `R⁻, R⁺, E` from `x` on the metric event with `E` strictly outside
`[R⁻, R⁺]`: the component of `ℝ² \ Υ` containing the distant tail of `E`, i.e. the points `p` whose component of
`ℝ² \ Υ` contains `E k` for all large `k` (it is that component, `eventually_wedgeExterior_eq`). -/
def wedgeExterior (Rm Rp E : ℕ → ℤ × ℤ) {ω : Config} {x : ℤ × ℤ} (hω : IsMetricConfig ω)
    (hRm : Rm ∈ rays ω x) (hRp : Rp ∈ rays ω x) (_ : E ∈ rays ω x) (hext : EndsCCW Rp E Rm) : Set Plane :=
  {p | ∀ᶠ k in atTop,
    toPlane (E k) ∈ connectedComponentIn (wedgeCurve Rm Rp hω hRm hRp hext.left_ne_right.symm)ᶜ p}

/-- `U_int` for rays `R⁻, R⁺, E` from `x` on the metric event with `E` strictly outside
`[R⁻, R⁺]`: the complementary part `(ℝ² \ Υ) \ U_ext` of `ℝ² \ Υ`. -/
def wedgeInterior (Rm Rp E : ℕ → ℤ × ℤ) {ω : Config} {x : ℤ × ℤ} (hω : IsMetricConfig ω)
    (hRm : Rm ∈ rays ω x) (hRp : Rp ∈ rays ω x) (hE : E ∈ rays ω x) (hext : EndsCCW Rp E Rm) : Set Plane :=
  (wedgeCurve Rm Rp hω hRm hRp hext.left_ne_right.symm)ᶜ \ wedgeExterior Rm Rp E hω hRm hRp hE hext

/-- The rooted geodesic wedge `W_x(R⁻, R⁺)` for rays `R⁻, R⁺` from `x` on the
metric event, with exterior reference ray `E` from `x` (`R⁻ = R⁺`, or `E` strictly outside `[R⁻, R⁺]`): the
vertex set of `R⁻` if `R⁻ = R⁺`; otherwise `(cl U_int ∪ R⁻[x, z_fork]) ∩ ℤ²`. -/
def wedge (Rm Rp E : ℕ → ℤ × ℤ) {ω : Config} {x : ℤ × ℤ} (hω : IsMetricConfig ω) (hRm : Rm ∈ rays ω x)
    (hRp : Rp ∈ rays ω x) (hE : E ∈ rays ω x) (hext : Rm = Rp ∨ EndsCCW Rp E Rm) : Set (ℤ × ℤ) :=
  open Classical in
  if h : Rm = Rp then Set.range Rm
  else {z | toPlane z ∈ closure (wedgeInterior Rm Rp E hω hRm hRp hE (hext.resolve_left h))} ∪
    wedgeStem Rm Rp hω hRm hRp h

/-! ### Unit lattice edges in the plane -/

section Edges

private theorem toPlane_ofLp_zero (z : ℤ × ℤ) : (toPlane z).ofLp 0 = z.1 := by simp [toPlane]

private theorem toPlane_ofLp_one (z : ℤ × ℤ) : (toPlane z).ofLp 1 = z.2 := by simp [toPlane]

private theorem plane_ext {p q : Plane} (h0 : p.ofLp 0 = q.ofLp 0) (h1 : p.ofLp 1 = q.ofLp 1) : p = q := by
  ext i; fin_cases i <;> simp [h0, h1]

private theorem grid_adj_cases {a b : ℤ × ℤ} (h : grid.Adj a b) :
    (a.2 = b.2 ∧ (b.1 = a.1 + 1 ∨ a.1 = b.1 + 1)) ∨ (a.1 = b.1 ∧ (b.2 = a.2 + 1 ∨ a.2 = b.2 + 1)) := by
  simp only [grid, SimpleGraph.fromRel_adj] at h
  obtain ⟨-, h | h⟩ := h
  · rcases h with rfl | rfl
    · left; simp
    · right; simp
  · rcases h with rfl | rfl
    · left; simp
    · right; simp

/-- Points of the segment between two lattice points, in coordinates. -/
private theorem mem_segment_toPlane {a b : ℤ × ℤ} {p : Plane} :
    p ∈ segment ℝ (toPlane a) (toPlane b) ↔
      ∃ t ∈ Icc (0 : ℝ) 1, p.ofLp 0 = a.1 + t * (b.1 - a.1) ∧ p.ofLp 1 = a.2 + t * (b.2 - a.2) := by
  rw [segment_eq_image']
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t, ht, by simp [toPlane], by simp [toPlane]⟩
  · rintro ⟨t, ht, h0, h1⟩
    exact ⟨t, ht, plane_ext (by simp [toPlane, h0]) (by simp [toPlane, h1])⟩

/-- Points of a unit lattice edge: one coordinate is that of both endpoints, the other lies between theirs. -/
theorem mem_segment_of_adj {a b : ℤ × ℤ} (h : grid.Adj a b) {p : Plane} :
    p ∈ segment ℝ (toPlane a) (toPlane b) ↔
      (min (a.1 : ℝ) b.1 ≤ p.ofLp 0 ∧ p.ofLp 0 ≤ max (a.1 : ℝ) b.1) ∧
        (min (a.2 : ℝ) b.2 ≤ p.ofLp 1 ∧ p.ofLp 1 ≤ max (a.2 : ℝ) b.2) := by
  rw [mem_segment_toPlane]
  rcases grid_adj_cases h with ⟨e2, e1 | e1⟩ | ⟨e1, e2 | e2⟩
  · -- `b = a + (1, 0)`
    have c1 : (b.1 : ℝ) = a.1 + 1 := by rw [e1]; push_cast; ring
    have c2 : (b.2 : ℝ) = a.2 := by rw [e2]
    rw [c1, c2]
    constructor
    · rintro ⟨t, ⟨t0, t1⟩, h0, h1⟩
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · rw [min_eq_left (by linarith)]; rw [h0]; nlinarith
      · rw [max_eq_right (by linarith)]; rw [h0]; nlinarith
      · rw [min_self, h1]; ring_nf; rfl
      · rw [max_self, h1]; ring_nf; rfl
    · rintro ⟨⟨h0, h0'⟩, ⟨h1, h1'⟩⟩
      rw [min_eq_left (by linarith)] at h0
      rw [max_eq_right (by linarith)] at h0'
      rw [min_self] at h1
      rw [max_self] at h1'
      refine ⟨p.ofLp 0 - a.1, ⟨by linarith, by linarith⟩, by ring, by linarith⟩
  · -- `a = b + (1, 0)`
    have c1 : (a.1 : ℝ) = b.1 + 1 := by rw [e1]; push_cast; ring
    have c2 : (b.2 : ℝ) = a.2 := by rw [e2]
    rw [c1, c2]
    constructor
    · rintro ⟨t, ⟨t0, t1⟩, h0, h1⟩
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · rw [min_eq_right (by linarith)]; rw [h0]; nlinarith
      · rw [max_eq_left (by linarith)]; rw [h0]; nlinarith
      · rw [min_self, h1]; ring_nf; rfl
      · rw [max_self, h1]; ring_nf; rfl
    · rintro ⟨⟨h0, h0'⟩, ⟨h1, h1'⟩⟩
      rw [min_eq_right (by linarith)] at h0
      rw [max_eq_left (by linarith)] at h0'
      rw [min_self] at h1
      rw [max_self] at h1'
      refine ⟨b.1 + 1 - p.ofLp 0, ⟨by linarith, by linarith⟩, by ring, by linarith⟩
  · -- `b = a + (0, 1)`
    have c1 : (b.1 : ℝ) = a.1 := by rw [e1]
    have c2 : (b.2 : ℝ) = a.2 + 1 := by rw [e2]; push_cast; ring
    rw [c1, c2]
    constructor
    · rintro ⟨t, ⟨t0, t1⟩, h0, h1⟩
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · rw [min_self, h0]; ring_nf; rfl
      · rw [max_self, h0]; ring_nf; rfl
      · rw [min_eq_left (by linarith)]; rw [h1]; nlinarith
      · rw [max_eq_right (by linarith)]; rw [h1]; nlinarith
    · rintro ⟨⟨h0, h0'⟩, ⟨h1, h1'⟩⟩
      rw [min_self] at h0
      rw [max_self] at h0'
      rw [min_eq_left (by linarith)] at h1
      rw [max_eq_right (by linarith)] at h1'
      refine ⟨p.ofLp 1 - a.2, ⟨by linarith, by linarith⟩, by linarith, by ring⟩
  · -- `a = b + (0, 1)`
    have c1 : (b.1 : ℝ) = a.1 := by rw [e1]
    have c2 : (a.2 : ℝ) = b.2 + 1 := by rw [e2]; push_cast; ring
    rw [c1, c2]
    constructor
    · rintro ⟨t, ⟨t0, t1⟩, h0, h1⟩
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · rw [min_self, h0]; ring_nf; rfl
      · rw [max_self, h0]; ring_nf; rfl
      · rw [min_eq_right (by linarith)]; rw [h1]; nlinarith
      · rw [max_eq_left (by linarith)]; rw [h1]; nlinarith
    · rintro ⟨⟨h0, h0'⟩, ⟨h1, h1'⟩⟩
      rw [min_self] at h0
      rw [max_self] at h0'
      rw [min_eq_right (by linarith)] at h1
      rw [max_eq_left (by linarith)] at h1'
      refine ⟨b.2 + 1 - p.ofLp 1, ⟨by linarith, by linarith⟩, by linarith, by ring⟩

end Edges

private theorem int_min_le {a b z : ℤ} (h : min (a : ℝ) b ≤ z) : min a b ≤ z := by
  have : ((min a b : ℤ) : ℝ) ≤ ((z : ℤ) : ℝ) := by push_cast; exact h
  exact Int.cast_le.1 this

private theorem int_le_max {a b z : ℤ} (h : (z : ℝ) ≤ max (a : ℝ) b) : z ≤ max a b := by
  have : ((z : ℤ) : ℝ) ≤ ((max a b : ℤ) : ℝ) := by push_cast; exact h
  exact Int.cast_le.1 this

private theorem int_min_le_max {a b c d : ℤ} (h : min (a : ℝ) b ≤ max (c : ℝ) d) : min a b ≤ max c d := by
  have : ((min a b : ℤ) : ℝ) ≤ ((max c d : ℤ) : ℝ) := by push_cast; exact h
  exact Int.cast_le.1 this

/-- The lattice points of a unit lattice edge are its two endpoints. -/
theorem toPlane_mem_segment_iff {a b : ℤ × ℤ} (h : grid.Adj a b) {z : ℤ × ℤ} :
    toPlane z ∈ segment ℝ (toPlane a) (toPlane b) ↔ z = a ∨ z = b := by
  constructor
  · intro hz
    obtain ⟨⟨h0, h0'⟩, ⟨h1, h1'⟩⟩ := (mem_segment_of_adj h).1 hz
    rw [toPlane_ofLp_zero] at h0 h0'
    rw [toPlane_ofLp_one] at h1 h1'
    have i0 : min a.1 b.1 ≤ z.1 := int_min_le h0
    have i0' : z.1 ≤ max a.1 b.1 := int_le_max h0'
    have i1 : min a.2 b.2 ≤ z.2 := int_min_le h1
    have i1' : z.2 ≤ max a.2 b.2 := int_le_max h1'
    rcases grid_adj_cases h with ⟨e2, e1 | e1⟩ | ⟨e1, e2 | e2⟩
    · rcases (by omega : z.1 = a.1 ∨ z.1 = b.1) with c | c
      · exact Or.inl (Prod.ext c (by omega))
      · exact Or.inr (Prod.ext c (by omega))
    · rcases (by omega : z.1 = a.1 ∨ z.1 = b.1) with c | c
      · exact Or.inl (Prod.ext c (by omega))
      · exact Or.inr (Prod.ext c (by omega))
    · rcases (by omega : z.2 = a.2 ∨ z.2 = b.2) with c | c
      · exact Or.inl (Prod.ext (by omega) c)
      · exact Or.inr (Prod.ext (by omega) c)
    · rcases (by omega : z.2 = a.2 ∨ z.2 = b.2) with c | c
      · exact Or.inl (Prod.ext (by omega) c)
      · exact Or.inr (Prod.ext (by omega) c)
  · rintro (rfl | rfl)
    · exact left_mem_segment ℝ _ _
    · exact right_mem_segment ℝ _ _

/-- Two unit lattice edges meet only if an endpoint of the first lies on the second. -/
theorem endpoint_mem_segment_of_mem {a b c d : ℤ × ℤ} (hab : grid.Adj a b) (hcd : grid.Adj c d) {p : Plane}
    (hp : p ∈ segment ℝ (toPlane a) (toPlane b)) (hq : p ∈ segment ℝ (toPlane c) (toPlane d)) :
    toPlane a ∈ segment ℝ (toPlane c) (toPlane d) ∨ toPlane b ∈ segment ℝ (toPlane c) (toPlane d) := by
  obtain ⟨⟨h0, h0'⟩, ⟨h1, h1'⟩⟩ := (mem_segment_of_adj hab).1 hp
  obtain ⟨⟨k0, k0'⟩, ⟨k1, k1'⟩⟩ := (mem_segment_of_adj hcd).1 hq
  have o1 : min a.1 b.1 ≤ max c.1 d.1 := int_min_le_max (h0.trans k0')
  have o2 : min c.1 d.1 ≤ max a.1 b.1 := int_min_le_max (k0.trans h0')
  have o3 : min a.2 b.2 ≤ max c.2 d.2 := int_min_le_max (h1.trans k1')
  have o4 : min c.2 d.2 ≤ max a.2 b.2 := int_min_le_max (k1.trans h1')
  have key : (min c.1 d.1 ≤ a.1 ∧ a.1 ≤ max c.1 d.1 ∧ min c.2 d.2 ≤ a.2 ∧ a.2 ≤ max c.2 d.2) ∨
      (min c.1 d.1 ≤ b.1 ∧ b.1 ≤ max c.1 d.1 ∧ min c.2 d.2 ≤ b.2 ∧ b.2 ≤ max c.2 d.2) := by
    rcases grid_adj_cases hab with ⟨e2, e1 | e1⟩ | ⟨e1, e2 | e2⟩ <;>
      rcases grid_adj_cases hcd with ⟨f2, f1 | f1⟩ | ⟨f1, f2 | f2⟩ <;> omega
  rcases key with ⟨u0, u0', u1, u1'⟩ | ⟨u0, u0', u1, u1'⟩
  · refine Or.inl ((mem_segment_of_adj hcd).2 ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩) <;>
      simp only [toPlane_ofLp_zero, toPlane_ofLp_one] <;> exact_mod_cast (by assumption)
  · refine Or.inr ((mem_segment_of_adj hcd).2 ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩) <;>
      simp only [toPlane_ofLp_zero, toPlane_ofLp_one] <;> exact_mod_cast (by assumption)

private theorem dist_toPlane_le_one {a b : ℤ × ℤ} (h : grid.Adj a b) : dist (toPlane a) (toPlane b) ≤ 1 := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, toPlane_ofLp_zero, toPlane_ofLp_zero, toPlane_ofLp_one,
    toPlane_ofLp_one, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
  have hs : ((a.1 : ℝ) - b.1) ^ 2 + ((a.2 : ℝ) - b.2) ^ 2 = 1 := by
    rcases grid_adj_cases h with ⟨e2, e1 | e1⟩ | ⟨e1, e2 | e2⟩
    · rw [e2, e1]; push_cast; ring
    · rw [e2, e1]; push_cast; ring
    · rw [e1, e2]; push_cast; ring
    · rw [e1, e2]; push_cast; ring
  rw [hs, Real.sqrt_one]

private theorem finite_toPlane_dist_lt (x : Plane) (r : ℝ) : {z : ℤ × ℤ | dist (toPlane z) x < r}.Finite := by
  have hc : ∀ z : ℤ × ℤ, |(z.1 : ℝ) - x.ofLp 0| ≤ dist (toPlane z) x ∧
      |(z.2 : ℝ) - x.ofLp 1| ≤ dist (toPlane z) x := by
    intro z
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, toPlane_ofLp_zero, toPlane_ofLp_one, Real.dist_eq,
      Real.dist_eq]
    constructor <;> apply Real.abs_le_sqrt <;> nlinarith [sq_abs ((z.1 : ℝ) - x.ofLp 0),
      sq_abs ((z.2 : ℝ) - x.ofLp 1), sq_nonneg ((z.1 : ℝ) - x.ofLp 0), sq_nonneg ((z.2 : ℝ) - x.ofLp 1)]
  refine ((finite_Icc ⌊x.ofLp 0 - r⌋ ⌈x.ofLp 0 + r⌉).prod (finite_Icc ⌊x.ofLp 1 - r⌋ ⌈x.ofLp 1 + r⌉)).subset ?_
  intro z hz
  have hz' : dist (toPlane z) x < r := hz
  obtain ⟨c0, c1⟩ := hc z
  rw [abs_le] at c0 c1
  have f0 := Int.floor_le (x.ofLp 0 - r)
  have f1 := Int.floor_le (x.ofLp 1 - r)
  have g0 := Int.le_ceil (x.ofLp 0 + r)
  have g1 := Int.le_ceil (x.ofLp 1 + r)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · have : (⌊x.ofLp 0 - r⌋ : ℝ) < z.1 := by linarith
    exact_mod_cast this.le
  · have : (z.1 : ℝ) < ⌈x.ofLp 0 + r⌉ := by linarith
    exact_mod_cast this.le
  · have : (⌊x.ofLp 1 - r⌋ : ℝ) < z.2 := by linarith
    exact_mod_cast this.le
  · have : (z.2 : ℝ) < ⌈x.ofLp 1 + r⌉ := by linarith
    exact_mod_cast this.le

private theorem isClosed_segment_plane (x y : Plane) : IsClosed (segment ℝ x y) := by
  rw [segment_eq_image']
  exact (isCompact_Icc.image (by fun_prop)).isClosed

/-! ### The stem and the curve `Υ` -/

section Curve

variable {ω : Config} {x : ℤ × ℤ} {Rm Rp : ℕ → ℤ × ℤ}

private theorem adj_of_mem_rays {g : ℕ → ℤ × ℤ} (hg : g ∈ rays ω x) : ∀ k, grid.Adj (g k) (g (k + 1)) := by
  obtain ⟨-, hadj, -⟩ := hg
  exact hadj

private theorem injective_of_mem_rays (hω : IsMetricConfig ω) {g : ℕ → ℤ × ℤ} (hg : g ∈ rays ω x) :
    Function.Injective g :=
  (Glue.isRay_planar hω.1 hg.2).injective

private theorem not_agreeUpTo_succ {k : ℕ} (h : ¬ AgreeUpTo Rm Rp k) : ¬ AgreeUpTo Rm Rp (k + 1) :=
  fun h' => h fun i hi => h' i (by omega)

/-- The stem is the intersection `R⁻ ∩ R⁺` of the vertex sets (by uniqueness of finite geodesics). -/
theorem wedgeStem_eq_inter (hω : IsMetricConfig ω) (hRm : Rm ∈ rays ω x) (hRp : Rp ∈ rays ω x)
    (hne : Rm ≠ Rp) : wedgeStem Rm Rp hω hRm hRp hne = range Rm ∩ range Rp := by
  ext z
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨⟨k, rfl⟩, ⟨k, (hk k le_rfl).symm⟩⟩
  · rintro ⟨⟨i, rfl⟩, ⟨j, hj⟩⟩
    obtain ⟨rfl, hpre⟩ := Glue.treeLike_of_mem_rays hω.2.2 hRm hRp i j hj.symm
    exact ⟨i, hpre, rfl⟩

/-- The stem is finite. -/
theorem finite_wedgeStem (hω : IsMetricConfig ω) (hRm : Rm ∈ rays ω x) (hRp : Rp ∈ rays ω x)
    (hne : Rm ≠ Rp) : (wedgeStem Rm Rp hω hRm hRp hne).Finite := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hne
  refine ((finite_Iio j).image Rm).subset ?_
  rintro z ⟨k, hk, rfl⟩
  refine ⟨k, ?_, rfl⟩
  by_contra hkj
  exact hj (hk j (by simp only [mem_Iio, not_lt] at hkj; exact hkj))

/-- The lattice points of `Υ` are the vertices of `R⁻` and `R⁺` at or after the fork. -/
theorem toPlane_mem_wedgeCurve_iff (hω : IsMetricConfig ω) (hRm : Rm ∈ rays ω x) (hRp : Rp ∈ rays ω x)
    (hne : Rm ≠ Rp) {z : ℤ × ℤ} :
    toPlane z ∈ wedgeCurve Rm Rp hω hRm hRp hne ↔
      ∃ k, ¬ AgreeUpTo Rm Rp (k + 1) ∧ (Rm k = z ∨ Rp k = z) := by
  have hm := adj_of_mem_rays hRm
  have hp := adj_of_mem_rays hRp
  simp only [wedgeCurve, mem_iUnion, mem_union, exists_prop]
  constructor
  · rintro ⟨k, hk, h | h⟩
    · rcases (toPlane_mem_segment_iff (hm k)).1 h with rfl | rfl
      · exact ⟨k, hk, Or.inl rfl⟩
      · exact ⟨k + 1, not_agreeUpTo_succ hk, Or.inl rfl⟩
    · rcases (toPlane_mem_segment_iff (hp k)).1 h with rfl | rfl
      · exact ⟨k, hk, Or.inr rfl⟩
      · exact ⟨k + 1, not_agreeUpTo_succ hk, Or.inr rfl⟩
  · rintro ⟨k, hk, rfl | rfl⟩
    · exact ⟨k, hk, Or.inl (left_mem_segment ℝ _ _)⟩
    · exact ⟨k, hk, Or.inr (left_mem_segment ℝ _ _)⟩

/-- A unit lattice edge whose endpoints are off `Υ` is disjoint from `Υ`. -/
theorem segment_subset_compl_wedgeCurve (hω : IsMetricConfig ω) (hRm : Rm ∈ rays ω x)
    (hRp : Rp ∈ rays ω x) (hne : Rm ≠ Rp) {a b : ℤ × ℤ} (hab : grid.Adj a b)
    (ha : toPlane a ∉ wedgeCurve Rm Rp hω hRm hRp hne) (hb : toPlane b ∉ wedgeCurve Rm Rp hω hRm hRp hne) :
    segment ℝ (toPlane a) (toPlane b) ⊆ (wedgeCurve Rm Rp hω hRm hRp hne)ᶜ := by
  have hm := adj_of_mem_rays hRm
  have hp := adj_of_mem_rays hRp
  intro q hq hqc
  simp only [wedgeCurve, mem_iUnion, mem_union, exists_prop] at hqc
  obtain ⟨k, hk, h | h⟩ := hqc
  · rcases endpoint_mem_segment_of_mem hab (hm k) hq h with h' | h'
    · exact ha (mem_iUnion₂.2 ⟨k, hk, Or.inl h'⟩)
    · exact hb (mem_iUnion₂.2 ⟨k, hk, Or.inl h'⟩)
  · rcases endpoint_mem_segment_of_mem hab (hp k) hq h with h' | h'
    · exact ha (mem_iUnion₂.2 ⟨k, hk, Or.inr h'⟩)
    · exact hb (mem_iUnion₂.2 ⟨k, hk, Or.inr h'⟩)

/-- `Υ` is closed (rays on the metric event are injective nearest-neighbour paths, so `Υ` is a locally finite
union of closed unit edges). -/
theorem isClosed_wedgeCurve (hω : IsMetricConfig ω) (hRm : Rm ∈ rays ω x) (hRp : Rp ∈ rays ω x)
    (hne : Rm ≠ Rp) : IsClosed (wedgeCurve Rm Rp hω hRm hRp hne) := by
  have hm := adj_of_mem_rays hRm
  have hp := adj_of_mem_rays hRp
  have hmi := injective_of_mem_rays hω hRm
  have hpi := injective_of_mem_rays hω hRp
  unfold wedgeCurve
  refine LocallyFinite.isClosed_iUnion ?_ fun k => ?_
  · intro x
    refine ⟨Metric.ball x 1, Metric.ball_mem_nhds x one_pos, ?_⟩
    refine ((finite_toPlane_dist_lt x 2).preimage hmi.injOn |>.union
      ((finite_toPlane_dist_lt x 2).preimage hpi.injOn)).subset ?_
    rintro k ⟨q, hq, hqx⟩
    simp only [mem_iUnion, mem_union, exists_prop] at hq
    have hqx' : dist q x < 1 := hqx
    obtain ⟨-, h | h⟩ := hq
    · left
      have h1 := segment_subset_closedBall_left _ _ h
      rw [Metric.mem_closedBall] at h1
      have h2 := dist_toPlane_le_one (hm k)
      show dist (toPlane (Rm k)) x < 2
      calc dist (toPlane (Rm k)) x ≤ dist q (toPlane (Rm k)) + dist q x := dist_triangle_left _ _ _
        _ < 2 := by linarith
    · right
      have h1 := segment_subset_closedBall_left _ _ h
      rw [Metric.mem_closedBall] at h1
      have h2 := dist_toPlane_le_one (hp k)
      show dist (toPlane (Rp k)) x < 2
      calc dist (toPlane (Rp k)) x ≤ dist q (toPlane (Rp k)) + dist q x := dist_triangle_left _ _ _
        _ < 2 := by linarith
  · by_cases hk : AgreeUpTo Rm Rp (k + 1)
    · simp [hk]
    · simpa [hk] using (isClosed_segment_plane _ _).union (isClosed_segment_plane _ _)

end Curve

/-! ### The components `U_ext` and `U_int` -/

section Components

variable {ω : Config} {x : ℤ × ℤ} {Rm Rp E : ℕ → ℤ × ℤ}

theorem notMem_wedgeCurve_of_mem_wedgeExterior (hω : IsMetricConfig ω) (hRm : Rm ∈ rays ω x)
    (hRp : Rp ∈ rays ω x) (hE : E ∈ rays ω x) (hext : EndsCCW Rp E Rm) {p : Plane}
    (hp : p ∈ wedgeExterior Rm Rp E hω hRm hRp hE hext) :
    p ∉ wedgeCurve Rm Rp hω hRm hRp hext.left_ne_right.symm := by
  intro hc
  have he : connectedComponentIn (wedgeCurve Rm Rp hω hRm hRp hext.left_ne_right.symm)ᶜ p = ∅ :=
    connectedComponentIn_eq_empty (not_not_intro hc)
  obtain ⟨k, hk⟩ := (hp : ∀ᶠ k in atTop, _).exists
  rw [he] at hk
  exact hk

/-- `U_ext` is a union of components of `ℝ² \ Υ`. -/
theorem mem_wedgeExterior_of_mem_connectedComponentIn (hω : IsMetricConfig ω) (hRm : Rm ∈ rays ω x)
    (hRp : Rp ∈ rays ω x) (hE : E ∈ rays ω x) (hext : EndsCCW Rp E Rm) {p q : Plane}
    (hp : p ∈ wedgeExterior Rm Rp E hω hRm hRp hE hext)
    (hq : q ∈ connectedComponentIn (wedgeCurve Rm Rp hω hRm hRp hext.left_ne_right.symm)ᶜ p) :
    q ∈ wedgeExterior Rm Rp E hω hRm hRp hE hext := by
  have he := connectedComponentIn_eq hq
  show ∀ᶠ k in atTop, _
  filter_upwards [(hp : ∀ᶠ k in atTop, _)] with k hk
  rwa [← he]

theorem wedgeExterior_subset_compl (hω : IsMetricConfig ω) (hRm : Rm ∈ rays ω x) (hRp : Rp ∈ rays ω x)
    (hE : E ∈ rays ω x) (hext : EndsCCW Rp E Rm) :
    wedgeExterior Rm Rp E hω hRm hRp hE hext ⊆ (wedgeCurve Rm Rp hω hRm hRp hext.left_ne_right.symm)ᶜ :=
  fun _ hp => notMem_wedgeCurve_of_mem_wedgeExterior hω hRm hRp hE hext hp

theorem disjoint_wedgeExterior_wedgeInterior (hω : IsMetricConfig ω) (hRm : Rm ∈ rays ω x)
    (hRp : Rp ∈ rays ω x) (hE : E ∈ rays ω x) (hext : EndsCCW Rp E Rm) :
    Disjoint (wedgeExterior Rm Rp E hω hRm hRp hE hext) (wedgeInterior Rm Rp E hω hRm hRp hE hext) :=
  Set.disjoint_left.2 fun _ hp hq => hq.2 hp

/-- `U_ext` and `U_int` partition `ℝ² \ Υ`. -/
theorem wedgeExterior_union_wedgeInterior (hω : IsMetricConfig ω) (hRm : Rm ∈ rays ω x)
    (hRp : Rp ∈ rays ω x) (hE : E ∈ rays ω x) (hext : EndsCCW Rp E Rm) :
    wedgeExterior Rm Rp E hω hRm hRp hE hext ∪ wedgeInterior Rm Rp E hω hRm hRp hE hext =
      (wedgeCurve Rm Rp hω hRm hRp hext.left_ne_right.symm)ᶜ := by
  ext p
  by_cases hp : p ∈ wedgeExterior Rm Rp E hω hRm hRp hE hext
  · simp only [mem_union, hp, true_or, true_iff]
    exact notMem_wedgeCurve_of_mem_wedgeExterior hω hRm hRp hE hext hp
  · simp [wedgeInterior, hp]

/-- Every component of `ℝ² \ Υ` lies in `U_ext` or in `U_int`. -/
theorem connectedComponentIn_subset_wedgeExterior_or_wedgeInterior (hω : IsMetricConfig ω)
    (hRm : Rm ∈ rays ω x) (hRp : Rp ∈ rays ω x) (hE : E ∈ rays ω x) (hext : EndsCCW Rp E Rm) (p : Plane) :
    connectedComponentIn (wedgeCurve Rm Rp hω hRm hRp hext.left_ne_right.symm)ᶜ p ⊆
        wedgeExterior Rm Rp E hω hRm hRp hE hext ∨
      connectedComponentIn (wedgeCurve Rm Rp hω hRm hRp hext.left_ne_right.symm)ᶜ p ⊆
        wedgeInterior Rm Rp E hω hRm hRp hE hext := by
  by_cases hp : p ∈ wedgeExterior Rm Rp E hω hRm hRp hE hext
  · exact Or.inl fun q hq => mem_wedgeExterior_of_mem_connectedComponentIn hω hRm hRp hE hext hp hq
  · refine Or.inr fun q hq => ⟨connectedComponentIn_subset _ _ hq, fun hqe => hp ?_⟩
    have he := connectedComponentIn_eq hq
    have hpc : p ∈ (wedgeCurve Rm Rp hω hRm hRp hext.left_ne_right.symm)ᶜ := by
      by_contra hpc
      rw [connectedComponentIn_eq_empty hpc] at hq
      exact hq
    exact mem_wedgeExterior_of_mem_connectedComponentIn hω hRm hRp hE hext hqe
      (he ▸ mem_connectedComponentIn hpc)

theorem isOpen_wedgeExterior (hω : IsMetricConfig ω) (hRm : Rm ∈ rays ω x) (hRp : Rp ∈ rays ω x)
    (hE : E ∈ rays ω x) (hext : EndsCCW Rp E Rm) : IsOpen (wedgeExterior Rm Rp E hω hRm hRp hE hext) := by
  have hc := isClosed_wedgeCurve hω hRm hRp hext.left_ne_right.symm
  refine isOpen_iff_forall_mem_open.2 fun p hp => ⟨_,
    fun q hq => mem_wedgeExterior_of_mem_connectedComponentIn hω hRm hRp hE hext hp hq,
    hc.isOpen_compl.connectedComponentIn, mem_connectedComponentIn ?_⟩
  exact notMem_wedgeCurve_of_mem_wedgeExterior hω hRm hRp hE hext hp

theorem isOpen_wedgeInterior (hω : IsMetricConfig ω) (hRm : Rm ∈ rays ω x) (hRp : Rp ∈ rays ω x)
    (hE : E ∈ rays ω x) (hext : EndsCCW Rp E Rm) : IsOpen (wedgeInterior Rm Rp E hω hRm hRp hE hext) := by
  have hc := isClosed_wedgeCurve hω hRm hRp hext.left_ne_right.symm
  refine isOpen_iff_forall_mem_open.2 fun p hp => ⟨_, ?_, hc.isOpen_compl.connectedComponentIn,
    mem_connectedComponentIn hp.1⟩
  rcases connectedComponentIn_subset_wedgeExterior_or_wedgeInterior hω hRm hRp hE hext p with h | h
  · exact absurd (h (mem_connectedComponentIn hp.1)) hp.2
  · exact h

theorem closure_wedgeInterior_subset (hω : IsMetricConfig ω) (hRm : Rm ∈ rays ω x) (hRp : Rp ∈ rays ω x)
    (hE : E ∈ rays ω x) (hext : EndsCCW Rp E Rm) :
    closure (wedgeInterior Rm Rp E hω hRm hRp hE hext) ⊆ (wedgeExterior Rm Rp E hω hRm hRp hE hext)ᶜ :=
  closure_minimal (fun _ hp => hp.2) (isOpen_wedgeExterior hω hRm hRp hE hext).isClosed_compl

/-- If `E k` is off `Υ` for every `k ≥ k₀`, then for every `k ≥ k₀`, `U_ext` is the connected component of
`ℝ² \ Υ` containing `E k` (the tail of `E` from `k₀` on lies in one component). -/
theorem wedgeExterior_eq_connectedComponentIn (hω : IsMetricConfig ω) (hRm : Rm ∈ rays ω x)
    (hRp : Rp ∈ rays ω x) (hE : E ∈ rays ω x) (hext : EndsCCW Rp E Rm) {k₀ : ℕ}
    (hk₀ : ∀ k ≥ k₀, toPlane (E k) ∉ wedgeCurve Rm Rp hω hRm hRp hext.left_ne_right.symm) {k : ℕ}
    (hk : k₀ ≤ k) :
    wedgeExterior Rm Rp E hω hRm hRp hE hext =
      connectedComponentIn (wedgeCurve Rm Rp hω hRm hRp hext.left_ne_right.symm)ᶜ (toPlane (E k)) := by
  set Y := wedgeCurve Rm Rp hω hRm hRp hext.left_ne_right.symm with hY
  set C := fun j => connectedComponentIn Yᶜ (toPlane (E j)) with hC
  have step : ∀ j ≥ k₀, C (j + 1) = C j := by
    intro j hj
    have hs := segment_subset_compl_wedgeCurve hω hRm hRp hext.left_ne_right.symm
      (adj_of_mem_rays hE j) (hk₀ j hj) (hk₀ (j + 1) (by omega))
    have hsub := (convex_segment (toPlane (E j)) (toPlane (E (j + 1)))).isPreconnected.subset_connectedComponentIn
      (left_mem_segment ℝ _ _) hs
    exact (connectedComponentIn_eq (hsub (right_mem_segment ℝ _ _))).symm
  have hall : ∀ j ≥ k₀, C j = C k₀ := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => rfl
    | succ j hj ih => rw [step j hj, ih]
  ext p
  constructor
  · intro hpe
    obtain ⟨j, hj, hjk⟩ := ((hpe : ∀ᶠ j in atTop, _).and (eventually_ge_atTop k₀)).exists
    have hpc : p ∈ Yᶜ := notMem_wedgeCurve_of_mem_wedgeExterior hω hRm hRp hE hext hpe
    have e1 : connectedComponentIn Yᶜ p = C j := connectedComponentIn_eq hj
    have : p ∈ C j := e1 ▸ mem_connectedComponentIn hpc
    show p ∈ C k
    rwa [hall k hk, ← hall j hjk]
  · intro hpk
    have e1 : C k = connectedComponentIn Yᶜ p := connectedComponentIn_eq hpk
    show ∀ᶠ j in atTop, _
    filter_upwards [eventually_ge_atTop k₀] with j hj
    rw [← e1, hall k hk, ← hall j hj]
    exact mem_connectedComponentIn (hk₀ j hj)

/-- The tail of the exterior reference `E` avoids `Υ` (finite geodesic uniqueness: two rays from `x` that meet
agree up to the meeting point, and `E ≠ R⁻, R⁺`). -/
theorem eventually_toPlane_notMem_wedgeCurve (hω : IsMetricConfig ω) (hRm : Rm ∈ rays ω x)
    (hRp : Rp ∈ rays ω x) (hE : E ∈ rays ω x) (hext : EndsCCW Rp E Rm) :
    ∀ᶠ k in atTop, toPlane (E k) ∉ wedgeCurve Rm Rp hω hRm hRp hext.left_ne_right.symm := by
  obtain ⟨hpE, hEm, -⟩ := hext.distinct
  have tm := Glue.treeLike_of_mem_rays hω.2.2 hE hRm
  have tp := Glue.treeLike_of_mem_rays hω.2.2 hE hRp
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hEm
  obtain ⟨j, hj⟩ := Function.ne_iff.1 (Ne.symm hpE)
  filter_upwards [eventually_ge_atTop i, eventually_ge_atTop j] with k hki hkj hk
  obtain ⟨l, -, hl | hl⟩ :=
    (toPlane_mem_wedgeCurve_iff hω hRm hRp hext.left_ne_right.symm).1 hk
  · exact hi ((tm k l hl.symm).2 i hki)
  · exact hj ((tp k l hl.symm).2 j hkj)

/-- **Characterization of `U_ext` on its whole domain**: for rays `R⁻, R⁺, E` from `x` on the
metric event with `E` strictly outside `[R⁻, R⁺]`, for every large `k` the vertex `E k` is off `Υ`, lies in
`U_ext`, and `U_ext` is the connected component of `ℝ² \ Υ` containing `E k`. (`Υ` is closed, `U_ext` and
`U_int = (ℝ² \ Υ) \ U_ext` are open: `isClosed_wedgeCurve`, `isOpen_wedgeExterior`, `isOpen_wedgeInterior`.) -/
theorem eventually_wedgeExterior_eq (hω : IsMetricConfig ω) (hRm : Rm ∈ rays ω x)
    (hRp : Rp ∈ rays ω x) (hE : E ∈ rays ω x) (hext : EndsCCW Rp E Rm) :
    ∀ᶠ k in atTop, toPlane (E k) ∉ wedgeCurve Rm Rp hω hRm hRp hext.left_ne_right.symm ∧
      toPlane (E k) ∈ wedgeExterior Rm Rp E hω hRm hRp hE hext ∧
      wedgeExterior Rm Rp E hω hRm hRp hE hext =
        connectedComponentIn (wedgeCurve Rm Rp hω hRm hRp hext.left_ne_right.symm)ᶜ (toPlane (E k)) := by
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 (eventually_toPlane_notMem_wedgeCurve hω hRm hRp hE hext)
  filter_upwards [eventually_ge_atTop k₀] with k hk
  have he := wedgeExterior_eq_connectedComponentIn hω hRm hRp hE hext hk₀ hk
  exact ⟨hk₀ k hk, he ▸ mem_connectedComponentIn (hk₀ k hk), he⟩

/-- `U_ext` is a nonempty connected open subset of `ℝ² \ Υ` (a connected component of it). -/
theorem isConnected_wedgeExterior (hω : IsMetricConfig ω) (hRm : Rm ∈ rays ω x)
    (hRp : Rp ∈ rays ω x) (hE : E ∈ rays ω x) (hext : EndsCCW Rp E Rm) :
    IsConnected (wedgeExterior Rm Rp E hω hRm hRp hE hext) := by
  obtain ⟨k, -, hk, he⟩ := (eventually_wedgeExterior_eq hω hRm hRp hE hext).exists
  rw [he] at hk ⊢
  exact ⟨⟨_, hk⟩, isPreconnected_connectedComponentIn⟩

end Components

/-! ### The wedge -/

section Wedge

variable {ω : Config} {x : ℤ × ℤ} {Rm Rp E : ℕ → ℤ × ℤ}

theorem wedge_of_eq (hω : IsMetricConfig ω) (hRm : Rm ∈ rays ω x) (hRp : Rp ∈ rays ω x)
    (hE : E ∈ rays ω x) (hext : Rm = Rp ∨ EndsCCW Rp E Rm) (h : Rm = Rp) :
    wedge Rm Rp E hω hRm hRp hE hext = Set.range Rm := by
  simp [wedge, h]

theorem wedge_of_ne (hω : IsMetricConfig ω) (hRm : Rm ∈ rays ω x) (hRp : Rp ∈ rays ω x)
    (hE : E ∈ rays ω x) (hext : Rm = Rp ∨ EndsCCW Rp E Rm) (h : Rm ≠ Rp) :
    wedge Rm Rp E hω hRm hRp hE hext =
      {z | toPlane z ∈ closure (wedgeInterior Rm Rp E hω hRm hRp hE (hext.resolve_left h))} ∪
        wedgeStem Rm Rp hω hRm hRp h := by
  simp [wedge, h]

/-- The lattice points of the wedge off `Υ`: the stem and the points outside `U_ext`. -/
theorem mem_wedge_iff_of_notMem_wedgeCurve (hω : IsMetricConfig ω) (hRm : Rm ∈ rays ω x)
    (hRp : Rp ∈ rays ω x) (hE : E ∈ rays ω x) (hext : Rm = Rp ∨ EndsCCW Rp E Rm) (h : Rm ≠ Rp)
    {z : ℤ × ℤ} (hz : toPlane z ∉ wedgeCurve Rm Rp hω hRm hRp h) :
    z ∈ wedge Rm Rp E hω hRm hRp hE hext ↔
      z ∈ wedgeStem Rm Rp hω hRm hRp h ∨
        toPlane z ∉ wedgeExterior Rm Rp E hω hRm hRp hE (hext.resolve_left h) := by
  rw [wedge_of_ne hω hRm hRp hE hext h, mem_union, mem_ofPred_eq, or_comm]
  exact or_congr_right ⟨fun hz' => closure_wedgeInterior_subset hω hRm hRp hE _ hz',
    fun hz' => subset_closure ⟨hz, hz'⟩⟩

/-- Every wedge point outside the stem lies outside `U_ext`. -/
theorem wedge_subset_of_ne (hω : IsMetricConfig ω) (hRm : Rm ∈ rays ω x) (hRp : Rp ∈ rays ω x)
    (hE : E ∈ rays ω x) (hext : Rm = Rp ∨ EndsCCW Rp E Rm) (h : Rm ≠ Rp) :
    wedge Rm Rp E hω hRm hRp hE hext ⊆
      wedgeStem Rm Rp hω hRm hRp h ∪
        {z | toPlane z ∉ wedgeExterior Rm Rp E hω hRm hRp hE (hext.resolve_left h)} := by
  rw [wedge_of_ne hω hRm hRp hE hext h]
  rintro z (hz | hz)
  · exact Or.inr (closure_wedgeInterior_subset hω hRm hRp hE _ hz)
  · exact Or.inl hz

end Wedge

end AhlbergHoffman.A2
