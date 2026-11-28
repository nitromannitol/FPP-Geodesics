/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R418.Trap.Walk

/-!
# The sector-trapping rule

For two geodesic rays `a, b` from a common root `x`, the line `lineOfRays (R ∘ a) (R ∘ b)` of a
frame `F` (`Trap.line`) is a proper simple line (`isLine_line`). A geodesic from the root, finite or
infinite, that is off `a` and `b` at some vertex stays off them and on the same side of the line
(`ray_side_const`, `walk_side_const`): a geodesic from the root cannot diverge into one component
and later enter the other. Consequently a limit of geodesics to targets on the right of the line
either is one of the two rays or ends on the right (`trap_limit`). The winding sides of
`Infra/Planar` are used, and only the target's side matters, not the root's.

Barrier lines (`barrier_sides`): if `a` ends in the slope cone `[θ₁, θ₂]` and `b` in `[θ₃, θ₄]` with
`θ₂ < θ₃`, remote points strictly between the cones are on the right, and remote points outside
`[θ₁, θ₄]` are on the left (`exists_isLeftOf_of_slopeCone` replaces the connectedness of the
exterior of a cone and a disk).
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace AhlbergHoffman.R418.Trap

variable {ω : Config} {μ : PlaneNorm} {ρ : Plane →L[ℝ] ℝ} {F : Frame}

/-- The proper line formed by two rays from a common root, in the coordinates of the frame. -/
noncomputable def line (F : Frame) (a b : ℕ → ℤ × ℤ) : ℤ → ℤ × ℤ :=
  Planar.lineOfRays (F.R ∘ a) (F.R ∘ b)

theorem notMem_range_line {a b : ℕ → ℤ × ℤ} {v : ℤ × ℤ} (hv : v ∉ range a ∪ range b) :
    F.R v ∉ range (line F a b) := fun h => by
  rcases Planar.range_lineOfRays_subset _ _ h with h | h
  · exact hv (Or.inl (F.mem_range_comp_iff.1 h))
  · exact hv (Or.inr (F.mem_range_comp_iff.1 h))

/-- Sides are constant along a sequence of adjacent vertices off the line. -/
theorem isRightOf_iff_of_steps {ℓ : ℤ → ℤ × ℤ} {f : ℕ → ℤ × ℤ} {k j : ℕ} (hkj : k ≤ j)
    (hadj : ∀ i, k ≤ i → i < j → Planar.squareLattice.Adj (f i) (f (i + 1)))
    (hoff : ∀ i, k ≤ i → i ≤ j → f i ∉ Set.range ℓ) :
    Planar.IsRightOf ℓ (f k) ↔ Planar.IsRightOf ℓ (f j) := by
  induction j, hkj using Nat.le_induction with
  | base => exact Iff.rfl
  | succ j hkj ih =>
    rw [ih (fun i h1 h2 => hadj i h1 (by omega)) (fun i h1 h2 => hoff i h1 (by omega))]
    refine Planar.isRightOf_iff_of_walk
      (SimpleGraph.Walk.cons (hadj j hkj (by omega)) SimpleGraph.Walk.nil) fun v hv => ?_
    simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact hoff j hkj (by omega)
    · exact hoff (j + 1) (by omega) le_rfl

/-- **Trapping rule for rays.** -/
theorem ray_side_const (hu : ∀ u v : ℤ × ℤ, ∃! p : grid.Walk u v, IsGeodesic ω p)
    {x : ℤ × ℤ} {a b g : ℕ → ℤ × ℤ} (ha : a ∈ rays ω x) (hb : b ∈ rays ω x) (hg : g ∈ rays ω x)
    {k : ℕ} (hk : g k ∉ range a ∪ range b) {j : ℕ} (hkj : k ≤ j) :
    Planar.IsRightOf (line F a b) (F.R (g k)) ↔ Planar.IsRightOf (line F a b) (F.R (g j)) :=
  isRightOf_iff_of_steps (f := F.R ∘ g) hkj (fun i _ _ => F.adj_grid (hg.2.1 i))
    fun _ hi _ => notMem_range_line (ray_notMem_of_notMem hu ha hb hg hk hi)

/-- **Trapping rule for finite geodesics.** -/
theorem walk_side_const (hu : ∀ u v : ℤ × ℤ, ∃! p : grid.Walk u v, IsGeodesic ω p)
    {x z : ℤ × ℤ} {p : grid.Walk x z} (hp : IsGeodesic ω p) {a b : ℕ → ℤ × ℤ}
    (ha : a ∈ rays ω x) (hb : b ∈ rays ω x) {k : ℕ} (hk : p.getVert k ∉ range a ∪ range b)
    (hkl : k ≤ p.length) :
    Planar.IsRightOf (line F a b) (F.R (p.getVert k)) ↔ Planar.IsRightOf (line F a b) (F.R z) := by
  have := isRightOf_iff_of_steps (ℓ := line F a b) (f := fun i => F.R (p.getVert i)) hkl
    (fun i _ hi => F.adj_grid (p.adj_getVert_succ hi))
    fun i hi hil => notMem_range_line (walk_notMem_of_notMem hu hp ha hb hk hi hil)
  simpa [SimpleGraph.Walk.getVert_length] using this

/-- Past the two split indices, a ray from the root is off two other rays from the root. -/
theorem eventually_notMem_range (hu : ∀ u v : ℤ × ℤ, ∃! p : grid.Walk u v, IsGeodesic ω p)
    {x : ℤ × ℤ} {a b h : ℕ → ℤ × ℤ} (ha : a ∈ rays ω x) (hb : b ∈ rays ω x) (hh : h ∈ rays ω x)
    (hha : h ≠ a) (hhb : h ≠ b) {k : ℕ}
    (hk : Planar.splitIndex h a < k ∧ Planar.splitIndex h b < k) : h k ∉ range a ∪ range b := by
  have h0a : h 0 = a 0 := hh.1.trans ha.1.symm
  have h0b : h 0 = b 0 := hh.1.trans hb.1.symm
  rintro (⟨m, hm⟩ | ⟨m, hm⟩)
  · exact (Glue.treeLike_of_mem_rays hu hh ha).ne_of_lt_left h0a hha hk.1 hm.symm
  · exact (Glue.treeLike_of_mem_rays hu hh hb).ne_of_lt_left h0b hhb hk.2 hm.symm

/-- **Limits of trapped geodesics.** A ray from the root approximated by geodesic walks to targets
on the right of the line of `a` and `b` is `a`, `b`, or ends on the right. -/
theorem trap_limit (hu : ∀ u v : ℤ × ℤ, ∃! p : grid.Walk u v, IsGeodesic ω p)
    {x : ℤ × ℤ} {a b h : ℕ → ℤ × ℤ} (ha : a ∈ rays ω x) (hb : b ∈ rays ω x) (hh : h ∈ rays ω x)
    (happrox : ∀ k, ∃ (z : ℤ × ℤ) (p : grid.Walk x z), IsGeodesic ω p ∧ k ≤ p.length ∧
      (∀ i ≤ k, p.getVert i = h i) ∧ Planar.IsRightOf (line F a b) (F.R z)) :
    h = a ∨ h = b ∨ ∀ᶠ j in atTop, Planar.IsRightOf (line F a b) (F.R (h j)) := by
  by_cases hha : h = a
  · exact Or.inl hha
  by_cases hhb : h = b
  · exact Or.inr (Or.inl hhb)
  refine Or.inr (Or.inr ?_)
  set k := max (Planar.splitIndex h a) (Planar.splitIndex h b) + 1
  have hk : h k ∉ range a ∪ range b :=
    eventually_notMem_range hu ha hb hh hha hhb ⟨by omega, by omega⟩
  obtain ⟨z, p, hp, hl, hph, hz⟩ := happrox k
  have hk' : p.getVert k ∉ range a ∪ range b := by rw [hph k le_rfl]; exact hk
  have hside := (walk_side_const hu hp ha hb hk' hl).2 hz
  rw [hph k le_rfl] at hside
  filter_upwards [eventually_ge_atTop k] with j hj
  exact (ray_side_const hu ha hb hh hk hj).1 hside

/-! ### Lines of two rays in a frame -/

theorem isLine_line (hpos : ∀ e : Edge, 0 < ω e)
    (hu : ∀ u v : ℤ × ℤ, ∃! p : grid.Walk u v, IsGeodesic ω p) {x : ℤ × ℤ}
    {a b : ℕ → ℤ × ℤ} (ha : a ∈ rays ω x) (hb : b ∈ rays ω x) (hne : a ≠ b) :
    Planar.IsLine Planar.squareLattice (line F a b) :=
  Planar.isLine_lineOfRays (F.isRay_comp (Glue.isRay_planar hpos ha.2))
    (F.isRay_comp (Glue.isRay_planar hpos hb.2)) (by simp [ha.1, hb.1])
    (F.treeLike_comp (Glue.treeLike_of_mem_rays hu ha hb))
    fun h => hne (funext fun n => F.injective (congrFun h n))

theorem lineOfRays_neg_eventually {a b : ℕ → ℤ × ℤ} {p : ℤ × ℤ → Prop}
    (h : ∀ᶠ k in atTop, p (a k)) :
    ∀ᶠ n : ℕ in atTop, p (Planar.lineOfRays a b (-(n : ℤ))) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  filter_upwards [eventually_ge_atTop (N + 1)] with n hn
  rw [Planar.lineOfRays_neg a b (by omega)]
  exact hN _ (by omega)

theorem lineOfRays_pos_eventually {a b : ℕ → ℤ × ℤ} {p : ℤ × ℤ → Prop}
    (h : ∀ᶠ k in atTop, p (b k)) :
    ∀ᶠ n : ℕ in atTop, p (Planar.lineOfRays a b (n : ℤ)) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [Planar.lineOfRays_natCast]
  exact hN _ (by omega)

theorem lineOfRays_eventually_atBot {a b : ℕ → ℤ × ℤ} {p : ℤ × ℤ → Prop}
    (h : ∀ᶠ k in atTop, p (a k)) : ∀ᶠ n in atBot, p (Planar.lineOfRays a b n) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (lineOfRays_neg_eventually (b := b) h)
  filter_upwards [eventually_le_atBot (-(N : ℤ))] with n hn
  have := hN n.natAbs (by omega)
  rwa [show (-(n.natAbs : ℤ)) = n by omega] at this

theorem lineOfRays_eventually_atTop {a b : ℕ → ℤ × ℤ} {p : ℤ × ℤ → Prop}
    (h : ∀ᶠ k in atTop, p (b k)) : ∀ᶠ n in atTop, p (Planar.lineOfRays a b n) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (lineOfRays_pos_eventually (a := a) h)
  filter_upwards [eventually_ge_atTop (N : ℤ)] with n hn
  have := hN n.toNat (by omega)
  rwa [show ((n.toNat : ℕ) : ℤ) = n by omega] at this

theorem slopeCone_mono {a b a' b' : ℝ} (ha : a' ≤ a) (hb : b ≤ b') :
    Planar.slopeCone a b ⊆ Planar.slopeCone a' b' := by
  rintro z ⟨h0, h1, h2⟩
  have h0' : (0 : ℝ) < z.1 := by exact_mod_cast h0
  exact ⟨h0, by nlinarith, by nlinarith⟩

theorem le_of_eventually_slopeCone {f : ℕ → ℤ × ℤ} {a b : ℝ}
    (h : ∀ᶠ n in atTop, f n ∈ Planar.slopeCone a b) : a ≤ b := by
  obtain ⟨n, h0, h1, h2⟩ := h.exists
  have h0' : (0 : ℝ) < (f n).1 := by exact_mod_cast h0
  nlinarith

/-- **Barrier lines.** If `R ∘ a` ends in the cone `[θ₁, θ₂]` and `R ∘ b` in `[θ₃, θ₄]` with
`θ₂ < θ₃`, then remote points strictly between the cones are on the right of the line, remote
points outside `[θ₁, θ₄]` are on the left, and no point is on both sides. -/
theorem barrier_sides (hpos : ∀ e : Edge, 0 < ω e)
    (hu : ∀ u v : ℤ × ℤ, ∃! p : grid.Walk u v, IsGeodesic ω p) {x : ℤ × ℤ}
    {a b : ℕ → ℤ × ℤ} (ha : a ∈ rays ω x) (hb : b ∈ rays ω x) {θ₁ θ₂ θ₃ θ₄ : ℝ}
    (h23 : θ₂ < θ₃) (hac : ∀ᶠ k in atTop, F.R (a k) ∈ Planar.slopeCone θ₁ θ₂)
    (hbc : ∀ᶠ k in atTop, F.R (b k) ∈ Planar.slopeCone θ₃ θ₄) :
    (∃ R₀ : ℤ, ∀ z : ℤ × ℤ, R₀ ≤ z.1 → θ₂ * z.1 < z.2 → (z.2 : ℝ) < θ₃ * z.1 →
      Planar.IsRightOf (line F a b) z) ∧
    (∃ R₁ : ℤ, ∀ z : ℤ × ℤ, R₁ ≤ |z.1| + |z.2| → z ∉ Planar.slopeCone θ₁ θ₄ →
      Planar.IsLeftOf (line F a b) z) ∧
    ∀ z, ¬ (Planar.IsLeftOf (line F a b) z ∧ Planar.IsRightOf (line F a b) z) := by
  have hne : a ≠ b := by
    rintro rfl
    exact not_eventually_slopeCone_and h23 hac hbc
  have hL := isLine_line (F := F) hpos hu ha hb hne
  have h12 : θ₁ ≤ θ₂ := le_of_eventually_slopeCone hac
  have h34 : θ₃ ≤ θ₄ := le_of_eventually_slopeCone hbc
  have hrayneg : Planar.IsRay Planar.squareLattice (fun n : ℕ => line F a b (-(n : ℤ))) := by
    refine ⟨fun n => ?_, fun m n hmn => ?_⟩
    · have := hL.adj (-((n : ℤ) + 1))
      rw [show -((n : ℤ) + 1) + 1 = -(n : ℤ) by ring] at this
      push_cast
      exact this.symm
    · have := hL.injective hmn
      omega
  have hraypos : Planar.IsRay Planar.squareLattice (fun n : ℕ => line F a b (n : ℤ)) := by
    refine ⟨fun n => by push_cast; exact hL.adj n, fun m n hmn => ?_⟩
    have := hL.injective hmn
    omega
  have hneg := lineOfRays_neg_eventually (b := F.R ∘ b) hac
  have hposc := lineOfRays_pos_eventually (a := F.R ∘ a) hbc
  have hcf : Planar.ColumnFinite (line F a b) :=
    Planar.columnFinite_of_tendsto
      (Planar.tendsto_fst_of_eventually_mem_slopeCone hrayneg.injective hneg)
      (Planar.tendsto_fst_of_eventually_mem_slopeCone hraypos.injective hposc)
  refine ⟨Planar.exists_isRightOf_of_slopeCone hL (lineOfRays_eventually_atBot hac)
    (lineOfRays_eventually_atTop hbc), ?_, Planar.not_isLeftOf_and_isRightOf hL hcf⟩
  have hac' : ∀ᶠ k in atTop, F.R (a k) ∈ Planar.slopeCone θ₁ θ₄ :=
    hac.mono fun k hk => slopeCone_mono le_rfl (by linarith) hk
  have hbc' : ∀ᶠ k in atTop, F.R (b k) ∈ Planar.slopeCone θ₁ θ₄ :=
    hbc.mono fun k hk => slopeCone_mono (by linarith) le_rfl hk
  exact Planar.exists_isLeftOf_of_slopeCone hL (lineOfRays_eventually_atBot hac')
    (lineOfRays_eventually_atTop hbc')
    (eventuallyBelow_of_slopeCone hrayneg hraypos h23 hneg hposc)

end AhlbergHoffman.R418.Trap
