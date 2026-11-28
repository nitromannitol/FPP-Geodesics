/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R418.Trap
public import AhlbergHoffman.R418.Rayb

/-!
# Pathwise facts about geodesic rays

Helpers shared by the `equal`, `crossing` and `squeeze` lemmas and the sector and `allrays` theorems:

* passage times add along a ray (`passageTime_ray_add`); a vertex `z` with
  `T(y, v) = T(y, z) + T(z, v)` for `v` on a ray from `y` lies on that ray
  (`exists_eq_of_passageTime_add`);
* the function `F(z) = T(x, z) - T(v, z)` increases along a ray from `x` to `B(x, v)`
  (`sub_le_isBusemann`) and decreases along a ray from `v` to `B(x, v)` (`isBusemann_le_sub`);
* a nearest-neighbour path moves by at most one unit per step in frame coordinates
  (`abs_frame_fst_sub_le`, `abs_frame_snd_sub_le`);
* lines of two rays ending in disjoint slope cones are proper and column-finite
  (`isLine_columnFinite_line`), and a third ray from the same root ends on one side
  (`eventually_side`);
* asymptotic linearity from uniform affine bounds (`asympLinearTo_of_bound`), its invariance under
  translation of the configuration (`busemannLinearTo_envAct_iff`).
-/

@[expose] public section

open Filter Set
open scoped Topology NNReal

namespace AhlbergHoffman.R418

variable {ω : Config}

/-! ### Passage times along rays -/

/-- Passage times add along a geodesic ray. -/
theorem passageTime_ray_add {x : ℤ × ℤ} {g : ℕ → ℤ × ℤ} (hg : g ∈ rays ω x) {i j k : ℕ}
    (hij : i ≤ j) (hjk : j ≤ k) :
    (passageTime ω (g i) (g k) : ℝ) = passageTime ω (g i) (g j) + passageTime ω (g j) (g k) := by
  obtain ⟨B, hB⟩ := exists_isBusemann ω hg.2
  rw [← isBusemann_calibration hB hg.2 (hij.trans hjk), ← isBusemann_calibration hB hg.2 hij,
    ← isBusemann_calibration hB hg.2 hjk, isBusemann_add hB _ (g j)]

theorem passageTime_tri (ω : Config) (u v w : ℤ × ℤ) :
    (passageTime ω u w : ℝ) ≤ passageTime ω u v + passageTime ω v w := by
  exact_mod_cast Shape.passageTime_triangle ω u v w

theorem passageTime_comm (ω : Config) (u v : ℤ × ℤ) :
    (passageTime ω u v : ℝ) = passageTime ω v u := by
  rw [Shape.passageTime_symm]

/-- Along a ray `g` from `x`, `T(x, g k) - T(v, g k) ≤ B(x, v)`. -/
theorem sub_le_isBusemann {x : ℤ × ℤ} {g : ℕ → ℤ × ℤ} (hg : g ∈ rays ω x)
    {B : ℤ × ℤ → ℤ × ℤ → ℝ} (hB : IsBusemann ω g B) (v : ℤ × ℤ) (k : ℕ) :
    (passageTime ω x (g k) : ℝ) - passageTime ω v (g k) ≤ B x v := by
  refine ge_of_tendsto (hB x v) (eventually_atTop.2 ⟨k, fun m hm => ?_⟩)
  have hadd := passageTime_ray_add hg (Nat.zero_le k) hm
  rw [hg.1] at hadd
  have htri := passageTime_tri ω v (g k) (g m)
  linarith

/-- Along a ray `h` from `v`, `B(x, v) ≤ T(x, h k) - T(v, h k)`. -/
theorem isBusemann_le_sub {v : ℤ × ℤ} {h : ℕ → ℤ × ℤ} (hh : h ∈ rays ω v)
    {B : ℤ × ℤ → ℤ × ℤ → ℝ} (hB : IsBusemann ω h B) (x : ℤ × ℤ) (k : ℕ) :
    B x v ≤ (passageTime ω x (h k) : ℝ) - passageTime ω v (h k) := by
  refine le_of_tendsto (hB x v) (eventually_atTop.2 ⟨k, fun m hm => ?_⟩)
  have hadd := passageTime_ray_add hh (Nat.zero_le k) hm
  rw [hh.1] at hadd
  have htri := passageTime_tri ω x (h k) (h m)
  linarith

/-- A vertex `z` with `T(y, v) = T(y, z) + T(z, v)`, for `v = g m` on a ray `g` from `y`, is on the
ray before `v` (unique finite geodesics). -/
theorem exists_eq_of_passageTime_add (hu : ∀ u v : ℤ × ℤ, ∃! p : grid.Walk u v, IsGeodesic ω p)
    {y z : ℤ × ℤ} {g : ℕ → ℤ × ℤ} (hg : g ∈ rays ω y) {m : ℕ}
    (h : (passageTime ω y (g m) : ℝ) = passageTime ω y z + passageTime ω z (g m)) :
    ∃ i ≤ m, g i = z := by
  obtain ⟨p₁, hp₁, -⟩ := hu y z
  obtain ⟨p₂, hp₂, -⟩ := hu z (g m)
  have hp : IsGeodesic ω (p₁.append p₂) := by
    unfold IsGeodesic at hp₁ hp₂ ⊢
    rw [Glue.walkCost_append, hp₁, hp₂]
    apply NNReal.coe_injective
    push_cast
    exact h.symm
  obtain ⟨hlen, hagree⟩ := Trap.walk_eq_ray_of_getVert_eq hu hp hg le_rfl
    (SimpleGraph.Walk.getVert_length _)
  have hle : p₁.length ≤ (p₁.append p₂).length := by
    rw [SimpleGraph.Walk.length_append]; omega
  refine ⟨p₁.length, hlen ▸ hle, ?_⟩
  rw [← hagree _ hle, SimpleGraph.Walk.getVert_append]
  simp

/-! ### Frame coordinates along paths -/

theorem abs_frame_fst_sub_le (F : Frame) {g : ℕ → ℤ × ℤ} (hg : ∀ k, grid.Adj (g k) (g (k + 1)))
    (j : ℕ) : |(F.R (g j)).1 - (F.R (g 0)).1| ≤ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := Planar.squareLattice_adj.1 (F.adj_grid (hg j))
    have h1 : |(F.R (g j)).1 - (F.R (g (j + 1))).1| ≤ 1 := by
      have := abs_nonneg ((F.R (g j)).2 - (F.R (g (j + 1))).2); omega
    rw [abs_le] at ih h1 ⊢
    push_cast
    constructor <;> omega

theorem abs_frame_snd_sub_le (F : Frame) {g : ℕ → ℤ × ℤ} (hg : ∀ k, grid.Adj (g k) (g (k + 1)))
    (j : ℕ) : |(F.R (g j)).2 - (F.R (g 0)).2| ≤ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := Planar.squareLattice_adj.1 (F.adj_grid (hg j))
    have h1 : |(F.R (g j)).2 - (F.R (g (j + 1))).2| ≤ 1 := by
      have := abs_nonneg ((F.R (g j)).1 - (F.R (g (j + 1))).1); omega
    rw [abs_le] at ih h1 ⊢
    push_cast
    constructor <;> omega

/-! ### Lines of two rays -/

/-- The line of two rays from a common root that end in disjoint slope cones is proper and
column-finite. -/
theorem isLine_columnFinite_line {F : Frame} (hpos : ∀ e : Edge, 0 < ω e)
    (hu : ∀ u v : ℤ × ℤ, ∃! p : grid.Walk u v, IsGeodesic ω p) {x : ℤ × ℤ}
    {a b : ℕ → ℤ × ℤ} (ha : a ∈ rays ω x) (hb : b ∈ rays ω x) {θ₁ θ₂ θ₃ θ₄ : ℝ}
    (h23 : θ₂ < θ₃) (hac : ∀ᶠ k in atTop, F.R (a k) ∈ Planar.slopeCone θ₁ θ₂)
    (hbc : ∀ᶠ k in atTop, F.R (b k) ∈ Planar.slopeCone θ₃ θ₄) :
    Planar.IsLine Planar.squareLattice (Trap.line F a b) ∧
      Planar.ColumnFinite (Trap.line F a b) := by
  have hne : a ≠ b := by
    rintro rfl
    exact not_eventually_slopeCone_and h23 hac hbc
  have hL := Trap.isLine_line (F := F) hpos hu ha hb hne
  have hrayneg : Planar.IsRay Planar.squareLattice
      (fun n : ℕ => Trap.line F a b (-(n : ℤ))) := by
    refine ⟨fun n => ?_, fun m n hmn => ?_⟩
    · have := hL.adj (-((n : ℤ) + 1))
      rw [show -((n : ℤ) + 1) + 1 = -(n : ℤ) by ring] at this
      push_cast
      exact this.symm
    · have := hL.injective hmn
      omega
  have hraypos : Planar.IsRay Planar.squareLattice (fun n : ℕ => Trap.line F a b (n : ℤ)) := by
    refine ⟨fun n => by push_cast; exact hL.adj n, fun m n hmn => ?_⟩
    have := hL.injective hmn
    omega
  have hneg := Trap.lineOfRays_neg_eventually (b := F.R ∘ b) hac
  have hposc := Trap.lineOfRays_pos_eventually (a := F.R ∘ a) hbc
  exact ⟨hL, Planar.columnFinite_of_tendsto
    (Planar.tendsto_fst_of_eventually_mem_slopeCone hrayneg.injective hneg)
    (Planar.tendsto_fst_of_eventually_mem_slopeCone hraypos.injective hposc)⟩

/-- Left sides propagate along a sequence of adjacent vertices off the line. -/
theorem isLeftOf_of_steps {ℓ : ℤ → ℤ × ℤ} {f : ℕ → ℤ × ℤ}
    (hadj : ∀ i, Planar.squareLattice.Adj (f i) (f (i + 1))) {k j : ℕ} (hkj : k ≤ j)
    (hoff : ∀ i, k ≤ i → i ≤ j → f i ∉ Set.range ℓ) (h : Planar.IsLeftOf ℓ (f k)) :
    Planar.IsLeftOf ℓ (f j) := by
  have hw := h.of_walk (Planar.seqWalk f hadj k (j - k)) fun v hv => by
    obtain ⟨i, hi, rfl⟩ := (Planar.mem_support_seqWalk_iff f hadj k (j - k)).1 hv
    exact hoff _ (by omega) (by omega)
  rwa [show k + (j - k) = j by omega] at hw

/-- A third ray from the root ends on one side of the line of two rays. -/
theorem eventually_side {F : Frame}
    (hu : ∀ u v : ℤ × ℤ, ∃! p : grid.Walk u v, IsGeodesic ω p) {x : ℤ × ℤ}
    {a b g : ℕ → ℤ × ℤ} (ha : a ∈ rays ω x) (hb : b ∈ rays ω x) (hg : g ∈ rays ω x)
    (hL : Planar.IsLine Planar.squareLattice (Trap.line F a b)) (hga : g ≠ a) (hgb : g ≠ b) :
    (∀ᶠ j in atTop, Planar.IsRightOf (Trap.line F a b) (F.R (g j))) ∨
      (∀ᶠ j in atTop, Planar.IsLeftOf (Trap.line F a b) (F.R (g j))) := by
  set k := max (Planar.splitIndex g a) (Planar.splitIndex g b) + 1
  have hk : g k ∉ range a ∪ range b :=
    Trap.eventually_notMem_range hu ha hb hg hga hgb ⟨by omega, by omega⟩
  have hoff : ∀ i, k ≤ i → F.R (g i) ∉ range (Trap.line F a b) := fun i hi =>
    Trap.notMem_range_line (Trap.ray_notMem_of_notMem hu ha hb hg hk hi)
  rcases Planar.isLeftOf_or_isRightOf hL (hoff k le_rfl) with h | h
  · refine Or.inr (eventually_atTop.2 ⟨k, fun j hj => ?_⟩)
    exact isLeftOf_of_steps (f := F.R ∘ g) (fun i => F.adj_grid (hg.2.1 i)) hj
      (fun i hi _ => hoff i hi) h
  · exact Or.inl (eventually_atTop.2 ⟨k, fun j hj => (Trap.ray_side_const hu ha hb hg hk hj).1 h⟩)

/-! ### Asymptotic linearity -/

/-- Uniform affine bounds give asymptotic linearity. -/
theorem asympLinearTo_of_bound {f : ℤ × ℤ → ℝ} {ρ : Plane →L[ℝ] ℝ}
    (h : ∀ ε > 0, ∃ K, ∀ y, |f y - ρ (toPlane y)| ≤ ε * ‖toPlane y‖ + K) :
    AsympLinearTo f ρ := by
  unfold AsympLinearTo
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨K, hK⟩ := h (ε / 2) (by positivity)
  filter_upwards [Shape.tendsto_norm_toPlane_cofinite.eventually
    (eventually_gt_atTop (2 * |K| / ε + 1))] with y hy
  have hpos : 0 < ‖toPlane y‖ := by
    have : 0 ≤ 2 * |K| / ε := by positivity
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_lt_iff₀ hpos]
  have h1 := hK y
  have h2 : 2 * |K| < ε * ‖toPlane y‖ := by
    have := (div_lt_iff₀ hε).1 (show 2 * |K| / ε < ‖toPlane y‖ by linarith)
    linarith
  have h3 := le_abs_self K
  nlinarith

/-- Busemann functions of translated rays. -/
theorem isBusemann_envAct {x : ℤ × ℤ} {g : ℕ → ℤ × ℤ} {B : ℤ × ℤ → ℤ × ℤ → ℝ}
    (hB : IsBusemann (envAct x ω) (fun n => g n - x) B) :
    IsBusemann ω g (fun y z => B (y - x) (z - x)) := by
  intro y z
  have := hB (y - x) (z - x)
  simp only [passageTime_envAct, sub_add_cancel] at this
  exact this

/-- Asymptotic linearity of a Busemann function is invariant under translation. -/
theorem busemannLinearTo_of_envAct {x : ℤ × ℤ} {g : ℕ → ℤ × ℤ} {ρ : Plane →L[ℝ] ℝ}
    (h : BusemannLinearTo (envAct x ω) (fun n => g n - x) ρ) : BusemannLinearTo ω g ρ := by
  obtain ⟨B, hB, hlin⟩ := h
  refine ⟨_, isBusemann_envAct hB, asympLinearTo_of_bound fun ε hε => ?_⟩
  obtain ⟨K, -, hK⟩ := exists_bound_of_tendsto hlin hε
  refine ⟨ε * ‖toPlane x‖ + K + |B (0 - x) 0| + |ρ (toPlane x)|, fun y => ?_⟩
  have hadd := isBusemann_add hB (0 - x) 0 (y - x)
  have hρ : ρ (toPlane y) = ρ (toPlane (y - x)) + ρ (toPlane x) := by
    rw [toPlane_sub, map_sub]; ring
  have hn : ‖toPlane (y - x)‖ ≤ ‖toPlane y‖ + ‖toPlane x‖ := by
    rw [toPlane_sub]; exact norm_sub_le _ _
  have h1 := hK (y - x)
  show |B (0 - x) (y - x) - ρ (toPlane y)| ≤ _
  rw [hadd, hρ]
  have e1 := abs_le.1 h1
  have e2 := neg_abs_le (B (0 - x) 0)
  have e3 := le_abs_self (B (0 - x) 0)
  have e4 := neg_abs_le (ρ (toPlane x))
  have e5 := le_abs_self (ρ (toPlane x))
  rw [abs_le]
  constructor <;> nlinarith

/-! ### Coalescence -/

theorem Coalesce.symm {g h : ℕ → ℤ × ℤ} (hc : Coalesce g h) : Coalesce h g := by
  obtain ⟨a, b, hab⟩ := hc
  exact ⟨b, a, fun n => (hab n).symm⟩

theorem Coalesce.trans {g h k : ℕ → ℤ × ℤ} (h₁ : Coalesce g h) (h₂ : Coalesce h k) :
    Coalesce g k := by
  obtain ⟨a, b, hab⟩ := h₁
  obtain ⟨c, d, hcd⟩ := h₂
  refine ⟨a + c, d + b, fun n => ?_⟩
  rw [show a + c + n = a + (c + n) by ring, hab, show b + (c + n) = c + (b + n) by ring, hcd]
  congr 1; ring

/-- Two coalescing rays from a common root are equal (unique finite geodesics). -/
theorem eq_of_coalesce (hu : ∀ u v : ℤ × ℤ, ∃! p : grid.Walk u v, IsGeodesic ω p) {x : ℤ × ℤ}
    {g h : ℕ → ℤ × ℤ} (hg : g ∈ rays ω x) (hh : h ∈ rays ω x) (hc : Coalesce g h) : g = h := by
  obtain ⟨a, b, hab⟩ := hc
  have ht := Glue.treeLike_of_mem_rays hu hg hh
  funext n
  exact (ht (a + n) (b + n) (hab n)).2 n (by omega)

theorem coalesce_of_eq {g h : ℕ → ℤ × ℤ} (e : g = h) : Coalesce g h := ⟨0, 0, fun n => by rw [e]⟩

/-- `EventuallyBelow` in a frame is unchanged by passing to coalescing rays. -/
theorem below_congr {F : Frame} {g g' h h' : ℕ → ℤ × ℤ}
    (hga : ∀ n, grid.Adj (g n) (g (n + 1))) (hha : ∀ n, grid.Adj (h n) (h (n + 1)))
    (hgs : Tendsto (fun n => (F.R (g n)).1) atTop atTop)
    (hhs : Tendsto (fun n => (F.R (h n)).1) atTop atTop) (hg : Coalesce g g')
    (hh : Coalesce h h') : Trap.Below F g h ↔ Trap.Below F g' h' := by
  obtain ⟨a, b, hab⟩ := hg
  obtain ⟨c, d, hcd⟩ := hh
  unfold Trap.Below
  rw [Planar.eventuallyBelow_congr_left (f := F.R ∘ g) (f' := F.R ∘ g')
    (fun n => F.adj_grid (hga n)) hgs
    ⟨a, b, fun n => by simp [hab n]⟩,
    Planar.eventuallyBelow_congr_right (g := F.R ∘ h) (g' := F.R ∘ h')
    (fun n => F.adj_grid (hha n)) hhs
    ⟨c, d, fun n => by simp [hcd n]⟩]

end AhlbergHoffman.R418
