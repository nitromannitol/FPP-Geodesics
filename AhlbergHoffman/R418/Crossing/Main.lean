/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R418.Basic.Geodesic

/-!
# The crossing lemma: two exterior points

The forward sector `W_x(A, B)` is
represented by the right side of the line `Trap.line F (A x) (B x)` formed by the two rays from
`x` in the coordinates of a frame `F` in which `A(x)` ends below `B(x)` (`Crossing.InSector`); a
point is exterior if it is on the left side (`Crossing.OutSector`). The stem of the two rays is not
part of the line; the root may lie on either side, and only these sides are used.

* `Crossing.le_max_of_outSector`: for a ray `g` from `x` ending inside `W_x(a, b)` and a point `v`
  outside it, `B_g(x, v) ≤ max (B_a(x, v), B_b(x, v))`.
* `Crossing.min_le_of_outSector`: for rays `a, b` from `y`, a ray `g` from `x` ending inside
  `W_y(a, b)`, and `x` outside it, `min (B_a(x, y), B_b(x, y)) ≤ B_g(x, y)`.
* `Crossing.eventually_inSector_of_coalesce`: matching boundary rays from two roots coalesce, so the
  two sectors differ on a finite set and a ray ending inside one ends inside the other (by
  `Planar.finite_setOf_isRightOf_ne`).
* `Crossing.crossing`: **the crossing lemma**, for coalescing families ending in disjoint slope
  cones, simultaneously for every ray `g` from the root ending inside the sector.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace AhlbergHoffman.R418.Crossing

open Trap

variable {ω : Config}

/-- `z` is inside the forward sector of the rays `a, b` (right side of their line in `F`). -/
def InSector (F : Frame) (a b : ℕ → ℤ × ℤ) (z : ℤ × ℤ) : Prop :=
  Planar.IsRightOf (line F a b) (F.R z)

/-- `z` is outside the forward sector of the rays `a, b` (left side of their line in `F`). -/
def OutSector (F : Frame) (a b : ℕ → ℤ × ℤ) (z : ℤ × ℤ) : Prop :=
  Planar.IsLeftOf (line F a b) (F.R z)

/-- A geodesic walk from an exterior point to an interior point meets one of the two rays. -/
theorem exists_mem_of_walk {F : Frame} {a b : ℕ → ℤ × ℤ}
    (hJ : ∀ z, ¬ (Planar.IsLeftOf (line F a b) z ∧ Planar.IsRightOf (line F a b) z))
    {v w : ℤ × ℤ} (p : grid.Walk v w) (hv : OutSector F a b v) (hw : InSector F a b w) :
    ∃ i ≤ p.length, p.getVert i ∈ range a ∪ range b := by
  by_contra hno
  push Not at hno
  have := isRightOf_iff_of_steps (ℓ := line F a b) (f := fun i => F.R (p.getVert i))
    (le_refl p.length |>.trans' (Nat.zero_le _)) (fun i _ hi => F.adj_grid (p.adj_getVert_succ hi))
    fun i _ hil => notMem_range_line (hno i hil)
  simp only [SimpleGraph.Walk.getVert_zero, SimpleGraph.Walk.getVert_length] at this
  exact hJ _ ⟨hv, this.2 hw⟩

/-- **Upper bound of Lemma `crossing`** (ll. 958–979). -/
theorem le_max_of_outSector (hu : ∀ u v : ℤ × ℤ, ∃! p : grid.Walk u v, IsGeodesic ω p)
    {F : Frame} {x : ℤ × ℤ} {a b g : ℕ → ℤ × ℤ} (ha : a ∈ rays ω x) (hb : b ∈ rays ω x)
    (hJ : ∀ z, ¬ (Planar.IsLeftOf (line F a b) z ∧ Planar.IsRightOf (line F a b) z))
    (hgin : ∀ᶠ m in atTop, InSector F a b (g m)) {v : ℤ × ℤ} (hv : OutSector F a b v)
    {Ba Bb Bg : ℤ × ℤ → ℤ × ℤ → ℝ} (hBa : IsBusemann ω a Ba) (hBb : IsBusemann ω b Bb)
    (hBg : IsBusemann ω g Bg) : Bg x v ≤ max (Ba x v) (Bb x v) := by
  refine le_of_tendsto (hBg x v) (hgin.mono fun m hm => ?_)
  obtain ⟨p, hp, -⟩ := hu v (g m)
  obtain ⟨i, hi, hz⟩ := exists_mem_of_walk hJ p hv hm
  set z := p.getVert i
  have hsplit : (passageTime ω v (g m) : ℝ) = passageTime ω v z + passageTime ω z (g m) := by
    have h1 := isGeodesic_take hp i
    have h2 := isGeodesic_drop hp i
    unfold IsGeodesic at hp h1 h2
    have := walkCost_take_add_drop ω p i
    rw [h1, h2, hp] at this
    exact_mod_cast this.symm
  have htri := passageTime_tri ω x z (g m)
  rcases hz with ⟨j, hj⟩ | ⟨j, hj⟩
  · have := sub_le_isBusemann ha hBa v j
    rw [hj] at this
    have := le_max_left (Ba x v) (Bb x v)
    linarith
  · have := sub_le_isBusemann hb hBb v j
    rw [hj] at this
    have := le_max_right (Ba x v) (Bb x v)
    linarith

/-- **Lower bound of Lemma `crossing`** (ll. 986–992). -/
theorem min_le_of_outSector {F : Frame} {y : ℤ × ℤ} {a b : ℕ → ℤ × ℤ} (ha : a ∈ rays ω y)
    (hb : b ∈ rays ω y)
    (hJ : ∀ z, ¬ (Planar.IsLeftOf (line F a b) z ∧ Planar.IsRightOf (line F a b) z))
    {x : ℤ × ℤ} {g : ℕ → ℤ × ℤ} (hg : g ∈ rays ω x) (hgin : ∀ᶠ m in atTop, InSector F a b (g m))
    (hx : OutSector F a b x) {Ba Bb Bg : ℤ × ℤ → ℤ × ℤ → ℝ} (hBa : IsBusemann ω a Ba)
    (hBb : IsBusemann ω b Bb) (hBg : IsBusemann ω g Bg) : min (Ba x y) (Bb x y) ≤ Bg x y := by
  refine ge_of_tendsto (hBg x y) (hgin.mono fun m hm => ?_)
  have hz : ∃ i ≤ m, g i ∈ range a ∪ range b := by
    by_contra hno
    push Not at hno
    have := isRightOf_iff_of_steps (ℓ := line F a b) (f := F.R ∘ g) (Nat.zero_le m)
      (fun i _ _ => F.adj_grid (hg.2.1 i)) fun i _ hil => notMem_range_line (hno i hil)
    simp only [Function.comp_apply, hg.1] at this
    exact hJ _ ⟨hx, this.2 hm⟩
  obtain ⟨i, hi, hz⟩ := hz
  have hadd := passageTime_ray_add hg (Nat.zero_le i) hi
  rw [hg.1] at hadd
  have htri := passageTime_tri ω y (g i) (g m)
  rcases hz with ⟨j, hj⟩ | ⟨j, hj⟩
  · have := isBusemann_le_sub ha hBa x j
    rw [hj] at this
    have := min_le_left (Ba x y) (Bb x y)
    linarith
  · have := isBusemann_le_sub hb hBb x j
    rw [hj] at this
    have := min_le_right (Ba x y) (Bb x y)
    linarith

/-- Lines of coalescing pairs of rays have common tails at both ends. -/
theorem line_tails {a b a' b' : ℕ → ℤ × ℤ} (ha : Coalesce a a') (hb : Coalesce b b') :
    (∃ i j : ℤ, ∀ n : ℕ, Planar.lineOfRays a b (i + n) = Planar.lineOfRays a' b' (j + n)) ∧
      ∃ i j : ℤ, ∀ n : ℕ, Planar.lineOfRays a b (i - n) = Planar.lineOfRays a' b' (j - n) := by
  set s := Planar.splitIndex a b
  set s' := Planar.splitIndex a' b'
  obtain ⟨c, d, hcd⟩ := hb
  obtain ⟨c₂, d₂, hcd₂⟩ := ha
  refine ⟨⟨(c + s' : ℕ), (d + s : ℕ), fun n => ?_⟩, ⟨-((c₂ + s' + 1 : ℕ) : ℤ),
    -((d₂ + s + 1 : ℕ) : ℤ), fun n => ?_⟩⟩
  · rw [show ((c + s' : ℕ) : ℤ) + n = ((c + s' + n : ℕ) : ℤ) by push_cast; ring,
      show ((d + s : ℕ) : ℤ) + n = ((d + s + n : ℕ) : ℤ) by push_cast; ring,
      Planar.lineOfRays_natCast, Planar.lineOfRays_natCast,
      show s + (c + s' + n) = c + (s + s' + n) by ring, hcd,
      show s' + (d + s + n) = d + (s + s' + n) by ring]
  · rw [show -((c₂ + s' + 1 : ℕ) : ℤ) - n = -((c₂ + s' + 1 + n : ℕ) : ℤ) by push_cast; ring,
      show -((d₂ + s + 1 : ℕ) : ℤ) - n = -((d₂ + s + 1 + n : ℕ) : ℤ) by push_cast; ring,
      Planar.lineOfRays_neg a b (by omega), Planar.lineOfRays_neg a' b' (by omega),
      show s + (c₂ + s' + 1 + n) = c₂ + (s + s' + 1 + n) by ring, hcd₂,
      show s' + (d₂ + s + 1 + n) = d₂ + (s + s' + 1 + n) by ring]

theorem coalesce_comp (F : Frame) {g h : ℕ → ℤ × ℤ} (hc : Coalesce g h) :
    Coalesce (F.R ∘ g) (F.R ∘ h) := by
  obtain ⟨a, b, hab⟩ := hc
  exact ⟨a, b, fun n => by simp [hab n]⟩

/-- **Sectors of coalescing pairs agree outside a finite set**, so a ray ending inside one sector
ends inside the other. -/
theorem eventually_inSector_of_coalesce {F : Frame} {a b a' b' : ℕ → ℤ × ℤ}
    (hL : Planar.IsLine Planar.squareLattice (line F a b) ∧ Planar.ColumnFinite (line F a b))
    (hL' : Planar.IsLine Planar.squareLattice (line F a' b') ∧
      Planar.ColumnFinite (line F a' b'))
    (ha : Coalesce a a') (hb : Coalesce b b') {g : ℕ → ℤ × ℤ} (hg : Tendsto g atTop cofinite)
    (hgin : ∀ᶠ m in atTop, InSector F a b (g m)) : ∀ᶠ m in atTop, InSector F a' b' (g m) := by
  obtain ⟨hfwd, hbwd⟩ := line_tails (coalesce_comp F ha) (coalesce_comp F hb)
  have hfin := Planar.finite_setOf_isRightOf_ne hL.1 hL'.1 hL.2 hL'.2 hfwd hbwd
  have hev : ∀ᶠ m in atTop, F.R (g m) ∉ {z | ¬ (Planar.IsRightOf (line F a b) z ↔
      Planar.IsRightOf (line F a' b') z)} :=
    (tendsto_R_cofinite (F := F) hg).eventually (hfin.eventually_cofinite_notMem)
  filter_upwards [hev, hgin] with m h1 h2
  simp only [not_not] at h1
  exact h1.1 h2

/-- **The crossing lemma.** Let `A, B` be families of rays, one from each root, coalescing within
each family, with common Busemann functions `bA, bB`, and ending (at every root) in the slope cones
`[θ₁, θ₂]` and `[θ₃, θ₄]` of a frame, `θ₂ < θ₃`. If `y` is outside `W_0(A, B)` and `0` is outside
`W_y(A, B)`, then simultaneously for every ray `g` from `0` ending inside `W_0(A, B)`,
`min (bA(0, y), bB(0, y)) ≤ B_g(0, y) ≤ max (bA(0, y), bB(0, y))`. -/
theorem crossing (hpos : ∀ e : Edge, 0 < ω e)
    (hu : ∀ u v : ℤ × ℤ, ∃! p : grid.Walk u v, IsGeodesic ω p) {F : Frame}
    {A B : ℤ × ℤ → ℕ → ℤ × ℤ} (hA : ∀ x, A x ∈ rays ω x) (hB : ∀ x, B x ∈ rays ω x)
    (hAc : ∀ x y, Coalesce (A x) (A y)) (hBc : ∀ x y, Coalesce (B x) (B y))
    {θ₁ θ₂ θ₃ θ₄ : ℝ} (h23 : θ₂ < θ₃)
    (hAcone : ∀ x, ∀ᶠ k in atTop, F.R (A x k) ∈ Planar.slopeCone θ₁ θ₂)
    (hBcone : ∀ x, ∀ᶠ k in atTop, F.R (B x k) ∈ Planar.slopeCone θ₃ θ₄)
    {bA bB : ℤ × ℤ → ℤ × ℤ → ℝ} (hbA : ∀ x, IsBusemann ω (A x) bA)
    (hbB : ∀ x, IsBusemann ω (B x) bB) {y : ℤ × ℤ} (hy : OutSector F (A 0) (B 0) y)
    (h0 : OutSector F (A y) (B y) 0) :
    ∀ g ∈ rays ω 0, ∀ Bg : ℤ × ℤ → ℤ × ℤ → ℝ, IsBusemann ω g Bg →
      (∀ᶠ m in atTop, InSector F (A 0) (B 0) (g m)) →
        min (bA 0 y) (bB 0 y) ≤ Bg 0 y ∧ Bg 0 y ≤ max (bA 0 y) (bB 0 y) := by
  intro g hg Bg hBg hgin
  have hL0 := isLine_columnFinite_line hpos hu (hA 0) (hB 0) h23 (hAcone 0) (hBcone 0)
  have hLy := isLine_columnFinite_line hpos hu (hA y) (hB y) h23 (hAcone y) (hBcone y)
  have hJ0 := fun z => Planar.not_isLeftOf_and_isRightOf (z := z) hL0.1 hL0.2
  have hJy := fun z => Planar.not_isLeftOf_and_isRightOf (z := z) hLy.1 hLy.2
  have hginy := eventually_inSector_of_coalesce hL0 hLy (hAc 0 y) (hBc 0 y)
    (tendsto_cofinite_of_mem_rays hpos hg) hgin
  exact ⟨min_le_of_outSector (hA y) (hB y) hJy hg hginy h0 (hbA y) (hbB y) hBg,
    le_max_of_outSector hu (hA 0) (hB 0) hJ0 hgin hy (hbA 0) (hbB 0) hBg⟩

end AhlbergHoffman.R418.Crossing
