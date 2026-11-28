/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R418.Squeeze.Exterior
public import AhlbergHoffman.R418.Crossing
public import AhlbergHoffman.R418.Translated
public import AhlbergHoffman.R418.Continuity

/-!
# The `squeeze` lemma: the small-sector estimate

Setting (`Squeeze.Pair`): in one configuration, two families of rays `A, B` (one ray from each
root) directed in the contact arcs of supports `α, β`, coalescing within each family, with common
Busemann functions `bA, bB` asymptotic to `α, β`; the arcs lie in the forward cone
`{s > 0, |t - m s| < δ s}` of a frame `F`, with `α e₂ < β e₂` (so `A` ends below `B`).

* `Squeeze.outSector_zero`: exterior points `v` (`Squeeze.Ext`) far from the origin are outside
  `W_0(A, B)` (barrier lines).
* `Squeeze.outSector_root`: the origin is outside `W_v(A, B)` for every exterior `v` far from the
  origin: the vertical half-line from the origin away from `v` avoids `A(v), B(v)` by the
  `translated` lemma, and ends on the left of their line (only the side of the origin is used, not
  the stem).
* `Squeeze.bracket`: hence by the `crossing` lemma, simultaneously for every ray `g` from the origin
  ending inside `W_0(A, B)`, `B_g(0, v)` lies between `bA(0, v)` and `bB(0, v)` for all far
  exterior `v`.
* `Squeeze.squeeze`: **the `squeeze` lemma.** For every `κ ∈ (0, 1/2]`, every reference
  functional `ρ`, every `C` with `μ ≤ C |·|` and every `η > 0`, there is `K` with
  `|B_g(0, y) - ρ(y)| ≤ (M (1 + 4(δ + κ)) + (C + ‖ρ‖) 4(δ + κ) + η) |y| + K` for all `y`, where
  `M = max (‖α - ρ‖, ‖β - ρ‖)`. Non-exterior `y` are moved vertically by `O((δ + κ)|y|)` into the
  exterior (replacing a finite net), and domination and the uniform shape estimate
  pay for the move. All cutoffs depend only on the two families, never on `g`.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace AhlbergHoffman.R418.Squeeze

open Trap Crossing

variable {μ : PlaneNorm} {ω : Config}

/-- The data of a squeezing pair in one configuration. -/
structure Pair (μ : PlaneNorm) (ω : Config) (F : Frame) (m δ : ℝ) (α β : Plane →L[ℝ] ℝ)
    (A B : ℤ × ℤ → ℕ → ℤ × ℤ) (bA bB : ℤ × ℤ → ℤ × ℤ → ℝ) : Prop where
  supp_α : IsSupporting μ α
  supp_β : IsSupporting μ β
  memA : ∀ x, A x ∈ directedRays ω (contactArc μ α) x
  memB : ∀ x, B x ∈ directedRays ω (contactArc μ β) x
  coalA : ∀ x y, Coalesce (A x) (A y)
  coalB : ∀ x y, Coalesce (B x) (B y)
  busA : ∀ x, IsBusemann ω (A x) bA
  busB : ∀ x, IsBusemann ω (B x) bB
  linA : AsympLinearTo (bA 0) α
  linB : AsympLinearTo (bB 0) β
  arcA : ∀ u ∈ contactArc μ α, 0 < inner ℝ F.e₁ u ∧ |F.slope u - m| < δ
  arcB : ∀ u ∈ contactArc μ β, 0 < inner ℝ F.e₁ u ∧ |F.slope u - m| < δ
  lt : α F.e₂ < β F.e₂

variable {F : Frame} {m δ κ : ℝ} {α β : Plane →L[ℝ] ℝ} {A B : ℤ × ℤ → ℕ → ℤ × ℤ}
  {bA bB : ℤ × ℤ → ℤ × ℤ → ℝ}

/-- The two families end in disjoint slope cones inside `[m - δ, m + δ]`. -/
theorem Pair.cones (hsmooth : ∀ x ≠ 0, DifferentiableAt ℝ μ.1 x)
    (hp : Pair μ ω F m δ α β A B bA bB) :
    ∃ θ₂ θ₃ : ℝ, θ₂ < θ₃ ∧
      (∀ x, ∀ᶠ k in atTop, F.R (A x k) ∈ Planar.slopeCone (m - δ) θ₂) ∧
      ∀ x, ∀ᶠ k in atTop, F.R (B x k) ∈ Planar.slopeCone θ₃ (m + δ) := by
  obtain ⟨θ₂, θ₃, h23, h1, h2⟩ := Continuity.exists_slope_sep hsmooth F hp.supp_α hp.supp_β
    (fun u hu => (hp.arcA u hu).1) (fun u hu => (hp.arcB u hu).1) hp.lt
  refine ⟨θ₂, θ₃, h23, fun x => F.eventually_mem_slopeCone (fun u hu => ?_) (hp.memA x).2,
    fun x => F.eventually_mem_slopeCone (fun u hu => ?_) (hp.memB x).2⟩
  · obtain ⟨h0, h⟩ := hp.arcA u hu
    rw [abs_lt] at h
    exact ⟨h0, by linarith, h1 u hu⟩
  · obtain ⟨h0, h⟩ := hp.arcB u hu
    rw [abs_lt] at h
    exact ⟨h0, h2 u hu, by linarith⟩

theorem fnorm_pos_of_norm {v : ℤ × ℤ} (hv : 1 ≤ ‖toPlane v‖) : 0 < fnorm F v :=
  lt_of_lt_of_le one_pos (hv.trans (norm_le_fnorm F v))

/-- **Exterior points are outside `W_0(A, B)`.** -/
theorem outSector_zero (hsmooth : ∀ x ≠ 0, DifferentiableAt ℝ μ.1 x)
    (hpos : ∀ e : Edge, 0 < ω e) (hu : ∀ u v : ℤ × ℤ, ∃! p : grid.Walk u v, IsGeodesic ω p)
    (hp : Pair μ ω F m δ α β A B bA bB) (hκ : 0 < κ) :
    ∃ R₁ : ℝ, ∀ v : ℤ × ℤ, R₁ ≤ ‖toPlane v‖ → ∀ σ : ℝ, |σ| = 1 → Ext F m δ κ σ v →
      OutSector F (A 0) (B 0) v := by
  obtain ⟨θ₂, θ₃, h23, hAc, hBc⟩ := hp.cones hsmooth
  obtain ⟨-, ⟨R, hR⟩, -⟩ := barrier_sides hpos hu (hp.memA 0).1 (hp.memB 0).1 h23 (hAc 0) (hBc 0)
  refine ⟨max R 1, fun v hv σ hσ hext => hR _ ?_ (hext.notMem_slopeCone hκ
    (fnorm_pos_of_norm ((le_max_right _ _).trans hv)) hσ)⟩
  have h1 := (le_max_left (R : ℝ) 1).trans (hv.trans (norm_le_fnorm F v))
  unfold fnorm at h1
  exact_mod_cast h1

/-- **The origin is outside `W_v(A, B)`** for far exterior `v`, by the vertical half-line from the
origin away from `v` and Lemma `translated`. -/
theorem outSector_root (hsmooth : ∀ x ≠ 0, DifferentiableAt ℝ μ.1 x)
    (hpos : ∀ e : Edge, 0 < ω e) (hu : ∀ u v : ℤ × ℤ, ∃! p : grid.Walk u v, IsGeodesic ω p)
    (hshape : UniformShape μ ω) (hp : Pair μ ω F m δ α β A B bA bB) (hδ : 0 ≤ δ) (hκ : 0 < κ)
    (hκ1 : κ ≤ 1) :
    ∃ R₂ : ℝ, ∀ v : ℤ × ℤ, R₂ ≤ ‖toPlane v‖ → ∀ σ : ℤ, (σ = 1 ∨ σ = -1) →
      Ext F m δ κ (-σ) v → OutSector F (A v) (B v) 0 := by
  obtain ⟨θ₂, θ₃, h23, hAc, hBc⟩ := hp.cones hsmooth
  set δ₀ := κ / (2 * (1 + |m|))
  have hδ₀ : 0 < δ₀ := by positivity
  have hU : ∀ γ : Plane →L[ℝ] ℝ, (∀ u ∈ contactArc μ γ, 0 < inner ℝ F.e₁ u ∧
      |F.slope u - m| < δ) → contactArc μ γ ⊆ coneU F m δ κ := fun γ h u hu =>
    mem_coneU hκ.le (h u hu).1 (h u hu).2
  obtain ⟨RA, -, hRA⟩ := Translated.translated hshape (fun x => (hp.memA x).1) hp.busA
    hp.supp_α hp.linA hδ₀ isOpen_coneU (hU α hp.arcA)
  obtain ⟨RB, -, hRB⟩ := Translated.translated hshape (fun x => (hp.memB x).1) hp.busB
    hp.supp_β hp.linB hδ₀ isOpen_coneU (hU β hp.arcB)
  refine ⟨max RA RB, fun v hv σ hσ hext => ?_⟩
  have hσr : |(σ : ℝ)| = 1 := by rcases hσ with rfl | rfl <;> simp
  have hextv : Ext F m δ κ σ (-v) := by
    have := hext.neg; rwa [neg_neg] at this
  -- the vertical half-line avoids the two rays from `v`
  have havoid : ∀ j : ℕ, F.R.symm (0, σ * j) ∉ range (A v) ∪ range (B v) := by
    intro j hmem
    set P := F.R.symm (0, σ * j)
    have hw : Ext F m δ κ σ (P - v) := by
      rw [sub_eq_add_neg]
      exact (ext_vertical hκ1 hσ j).add hδ hκ.le hextv
    -- the distance from `v`
    have hfar : δ₀ * ‖toPlane v‖ ≤ ‖toPlane (P - v)‖ := by
      have hlin := lin_le_fnorm (F := F) (m := m) hσr (P - v)
      have hlow : κ * fnorm F v ≤ (σ : ℝ) * (((F.R (P - v)).2 : ℝ) - m * (F.R (P - v)).1) := by
        have e : (σ : ℝ) * (((F.R (P - v)).2 : ℝ) - m * (F.R (P - v)).1) =
            (σ : ℝ) * (σ * j) + (σ : ℝ) * (((F.R (-v)).2 : ℝ) - m * (F.R (-v)).1) := by
          simp only [P, map_sub, map_neg, AddEquiv.apply_symm_apply, Prod.fst_sub, Prod.snd_sub,
            Prod.fst_neg, Prod.snd_neg]
          push_cast; ring
        have hσσ : (σ : ℝ) * (σ * j) = j := by
          rcases hσ with rfl | rfl <;> simp
        have := hextv
        unfold Ext at this
        rw [fnorm_neg] at this
        have : 0 ≤ δ * |((F.R (-v)).1 : ℝ)| := by positivity
        have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
        linarith
      have h1 := fnorm_le F (P - v)
      have h2 := norm_le_fnorm F v
      have hm : 0 < 1 + |m| := by positivity
      have : κ * ‖toPlane v‖ ≤ (1 + |m|) * (2 * ‖toPlane (P - v)‖) := by nlinarith
      simp only [δ₀]
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      linarith
    rcases hmem with ⟨k, hk⟩ | ⟨k, hk⟩
    · have := hRA v ((le_max_left _ _).trans hv) k (by rw [hk]; exact hfar)
      rw [hk] at this
      exact unitDir_notMem_coneU hσr hw this
    · have := hRB v ((le_max_right _ _).trans hv) k (by rw [hk]; exact hfar)
      rw [hk] at this
      exact unitDir_notMem_coneU hσr hw this
  -- far points of the half-line are on the left
  obtain ⟨-, ⟨R₁, hR₁⟩, -⟩ := barrier_sides hpos hu (hp.memA v).1 (hp.memB v).1 h23 (hAc v)
    (hBc v)
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, R₁ ≤ (J : ℤ) := ⟨R₁.toNat, Int.self_le_toNat R₁⟩
  have hleft : Planar.IsLeftOf (line F (A v) (B v)) (0, σ * J) := by
    refine hR₁ _ ?_ fun h => ?_
    · rcases hσ with rfl | rfl <;> simp <;> omega
    · exact lt_irrefl _ h.1
  set f : ℕ → ℤ × ℤ := fun i => (0, σ * ((J : ℤ) - i))
  have hfa : ∀ i, Planar.squareLattice.Adj (f i) (f (i + 1)) := fun i => by
    rw [Planar.squareLattice_adj]
    simp only [f, sub_self, abs_zero, zero_add]
    rcases hσ with rfl | rfl <;> push_cast <;> ring_nf <;> simp
  have hres := isLeftOf_of_steps (ℓ := line F (A v) (B v)) hfa (Nat.zero_le J)
    (fun i _ hiJ => by
      have : f i = F.R (F.R.symm (0, σ * ((J - i : ℕ) : ℤ))) := by
        simp only [f, AddEquiv.apply_symm_apply, Nat.cast_sub hiJ]
      rw [this]
      exact notMem_range_line (havoid (J - i)))
    (by simpa [f] using hleft)
  unfold OutSector
  rw [map_zero, show (0 : ℤ × ℤ) = (0, 0) from rfl]
  simpa [f] using hres

/-- **Bracketing of trapped Busemann functions at far exterior points** (Lemma `crossing`). -/
theorem bracket (hsmooth : ∀ x ≠ 0, DifferentiableAt ℝ μ.1 x)
    (hpos : ∀ e : Edge, 0 < ω e) (hu : ∀ u v : ℤ × ℤ, ∃! p : grid.Walk u v, IsGeodesic ω p)
    (hshape : UniformShape μ ω) (hp : Pair μ ω F m δ α β A B bA bB) (hδ : 0 ≤ δ) (hκ : 0 < κ)
    (hκ1 : κ ≤ 1) :
    ∃ R₀ : ℝ, ∀ v : ℤ × ℤ, R₀ ≤ ‖toPlane v‖ → ∀ σ : ℤ, (σ = 1 ∨ σ = -1) →
      Ext F m δ κ σ v → ∀ g ∈ rays ω 0, ∀ Bg : ℤ × ℤ → ℤ × ℤ → ℝ, IsBusemann ω g Bg →
        (∀ᶠ k in atTop, InSector F (A 0) (B 0) (g k)) →
          min (bA 0 v) (bB 0 v) ≤ Bg 0 v ∧ Bg 0 v ≤ max (bA 0 v) (bB 0 v) := by
  obtain ⟨θ₂, θ₃, h23, hAc, hBc⟩ := hp.cones hsmooth
  obtain ⟨R₁, hR₁⟩ := outSector_zero hsmooth hpos hu hp hκ
  obtain ⟨R₂, hR₂⟩ := outSector_root hsmooth hpos hu hshape hp hδ hκ hκ1
  refine ⟨max R₁ R₂, fun v hv σ hσ hext g hg Bg hBg hgin => ?_⟩
  have hσr : |(σ : ℝ)| = 1 := by rcases hσ with rfl | rfl <;> simp
  exact crossing hpos hu (fun x => (hp.memA x).1) (fun x => (hp.memB x).1) hp.coalA hp.coalB
    h23 hAc hBc hp.busA hp.busB (hR₁ v ((le_max_left _ _).trans hv) σ hσr hext)
    (hR₂ v ((le_max_right _ _).trans hv) (-σ) (by rcases hσ with rfl | rfl <;> simp)
      (by rwa [Int.cast_neg, neg_neg])) g hg Bg hBg hgin

end AhlbergHoffman.R418.Squeeze
