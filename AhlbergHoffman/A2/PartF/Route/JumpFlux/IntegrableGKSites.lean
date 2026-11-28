/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.JumpFlux.IntegrableSites
public import AhlbergHoffman.A2.PartF.Stmt.PalmSystem

/-!
# The first site after the origin as a Borel partition

The measurability of `g_K` is not argued in the written proof. The first site `x₁(ω, ρ)` of `S(ρ; ω)` after the origin is the unique
`y ∈ Λ` with `y₁ > 0`, `(θ_y ω, ρ) ∈ 𝒳` and no `y' ∈ Λ` with `0 < y'₁ < y₁` and `(θ_{y'} ω, ρ) ∈ 𝒳`.
With the Borel set `{z ∈ 𝒳 : z.1 ∈ Ω₂}` the sets `{(ω, ρ) : x₁(ω, ρ) = y}` are Borel, and
for `ω` with all shifts in `Ω₂` they describe `X ω ρ 1`.
-/

@[expose] public section

open MeasureTheory Filter Set

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux

namespace JumpFluxAux

variable {μ : PlaneNorm} {C : Canon} {J : Chart} {t₀ H : ℝ}

/-- `{z ∈ 𝒳 : z.1 ∈ Ω₂}`, the Borel part of the Palm space. -/
def palmGood (μ : PlaneNorm) (C : Canon) (J : Chart) (t₀ H : ℝ) (Ω₂ : Set Config) :
    Set (Config × Slope) :=
  {z | z.1 ∈ Ω₂ ∧ z ∈ palmSpace μ C J t₀ H}

/-- The points whose first site after the origin is `y`. -/
def firstSiteSet (μ : PlaneNorm) (C : Canon) (J : Chart) (t₀ H : ℝ) (Ω₂ : Set Config) (y : Vertex) :
    Set (Config × Slope) :=
  {z | z ∈ palmGood μ C J t₀ H Ω₂ ∧ y ∈ horizLattice H ∧ 0 < y.1 ∧
    (latticeShift y z.1, z.2) ∈ palmGood μ C J t₀ H Ω₂ ∧
    ∀ y' ∈ horizLattice H, 0 < y'.1 → y'.1 < y.1 →
      (latticeShift y' z.1, z.2) ∉ palmGood μ C J t₀ H Ω₂}

/-- The sets `firstSiteSet` are Borel. -/
theorem measurableSet_firstSiteSet {Ω₂ : Set Config} (hG : MeasurableSet (palmGood μ C J t₀ H Ω₂))
    (hθ : ∀ y : Vertex, Measurable (latticeShift y)) (y : Vertex) :
    MeasurableSet (firstSiteSet μ C J t₀ H Ω₂ y) := by
  have hpre : ∀ y' : Vertex, MeasurableSet
      {z : Config × Slope | (latticeShift y' z.1, z.2) ∈ palmGood μ C J t₀ H Ω₂} := fun y' =>
    hG.preimage (((hθ y').comp measurable_fst).prodMk measurable_snd)
  have h : firstSiteSet μ C J t₀ H Ω₂ y = palmGood μ C J t₀ H Ω₂ ∩
      {_z | y ∈ horizLattice H ∧ 0 < y.1} ∩
      {z : Config × Slope | (latticeShift y z.1, z.2) ∈ palmGood μ C J t₀ H Ω₂} ∩
      ⋂ y' : Vertex, {z : Config × Slope | y' ∈ horizLattice H → 0 < y'.1 → y'.1 < y.1 →
        (latticeShift y' z.1, z.2) ∉ palmGood μ C J t₀ H Ω₂} := by
    ext z
    simp only [firstSiteSet, mem_ofPred_eq, mem_inter_iff, mem_iInter]
    tauto
  rw [h]
  refine (((hG.inter (MeasurableSet.const _)).inter (hpre y))).inter (MeasurableSet.iInter fun y' => ?_)
  by_cases hc : y' ∈ horizLattice H ∧ 0 < y'.1 ∧ y'.1 < y.1
  · have e : {z : Config × Slope | y' ∈ horizLattice H → 0 < y'.1 → y'.1 < y.1 →
        (latticeShift y' z.1, z.2) ∉ palmGood μ C J t₀ H Ω₂} =
        {z : Config × Slope | (latticeShift y' z.1, z.2) ∈ palmGood μ C J t₀ H Ω₂}ᶜ := by
      ext z
      simp only [mem_ofPred_eq, mem_compl_iff]
      exact ⟨fun h => h hc.1 hc.2.1 hc.2.2, fun h _ _ _ => h⟩
    rw [e]
    exact (hpre y').compl
  · have e : {z : Config × Slope | y' ∈ horizLattice H → 0 < y'.1 → y'.1 < y.1 →
        (latticeShift y' z.1, z.2) ∉ palmGood μ C J t₀ H Ω₂} = univ := by
      ext z
      simp only [mem_ofPred_eq, mem_univ, iff_true]
      exact fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ hc
    rw [e]
    exact MeasurableSet.univ

/-- A first site is unique. -/
theorem firstSiteSet_unique {Ω₂ : Set Config} {z : Config × Slope} {y y' : Vertex}
    (hy : z ∈ firstSiteSet μ C J t₀ H Ω₂ y) (hy' : z ∈ firstSiteSet μ C J t₀ H Ω₂ y') :
    y = y' := by
  obtain ⟨-, hyΛ, hy0, hyG, hymin⟩ := hy
  obtain ⟨-, hy'Λ, hy'0, hy'G, hy'min⟩ := hy'
  obtain ⟨k, hk⟩ := hyΛ
  obtain ⟨k', hk'⟩ := hy'Λ
  rcases lt_trichotomy y.1 y'.1 with h | h | h
  · exact absurd hyG (hy'min y ⟨k, hk⟩ hy0 h)
  · exact Prod.ext h (by rw [congrArg Prod.snd hk, congrArg Prod.snd hk'])
  · exact absurd hy'G (hymin y' ⟨k', hk'⟩ hy'0 h)

/-- For `ω` all of whose shifts lie in `Ω₂`, the first site of `(ω, ρ) ∈ 𝒳` is `X ω ρ 1`. -/
theorem firstSiteSet_iff {Ω₂ : Set Config} {X : Config → Slope → ℤ → Vertex} {ω : Config}
    {ρ : Slope} (hΩ : ∀ y : Vertex, latticeShift y ω ∈ Ω₂)
    (hz : (ω, ρ) ∈ palmSpace μ C J t₀ H)
    (hA : ∀ y : Vertex, ω ∈ heavyEventA μ C J t₀ H y ↔ latticeShift y ω ∈ heavyEventA μ C J t₀ H 0)
    (hheavy : ∀ y : Vertex, heavyBigeoSlopes μ J t₀ (latticeShift y ω) 0 =
      heavyBigeoSlopes μ J t₀ ω y)
    (hen : IsSiteEnumeration μ C J t₀ H ω ρ (X ω ρ)) (y : Vertex) :
    (ω, ρ) ∈ firstSiteSet μ C J t₀ H Ω₂ y ↔ y = X ω ρ 1 := by
  have hS : ∀ y : Vertex, y ∈ horizontalSet μ C J t₀ H 0 ρ ω ↔
      y ∈ horizLattice H ∧ (latticeShift y ω, ρ) ∈ palmSpace μ C J t₀ H := by
    intro y
    change (y - 0 ∈ horizLattice H ∧ ω ∈ heavyEventA μ C J t₀ H y ∧
      ρ ∈ heavyBigeoSlopes μ J t₀ ω y) ↔ _
    rw [sub_zero, hA y, ← hheavy y]
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, hz.1, h2, h3⟩, fun ⟨h1, h2⟩ => ⟨h1, h2.2.1, h2.2.2⟩⟩
  have hgood : ∀ y : Vertex, (latticeShift y ω, ρ) ∈ palmGood μ C J t₀ H Ω₂ ↔
      (latticeShift y ω, ρ) ∈ palmSpace μ C J t₀ H := fun y => ⟨fun h => h.2, fun h => ⟨hΩ y, h⟩⟩
  have hω₂ : ω ∈ Ω₂ := by simpa [latticeShift_zero] using hΩ 0
  have hmem : ∀ y : Vertex, (ω, ρ) ∈ firstSiteSet μ C J t₀ H Ω₂ y ↔
      y ∈ horizontalSet μ C J t₀ H 0 ρ ω ∧ 0 < y.1 ∧ ∀ y' ∈ horizLattice H, 0 < y'.1 → y'.1 < y.1 →
        y' ∉ horizontalSet μ C J t₀ H 0 ρ ω := by
    intro y
    constructor
    · rintro ⟨-, hyΛ, hy0, hyG, hmin⟩
      refine ⟨(hS y).2 ⟨hyΛ, (hgood y).1 hyG⟩, hy0, fun y' hy'Λ hy'0 hlt hy'S => ?_⟩
      exact hmin y' hy'Λ hy'0 hlt ((hgood y').2 ((hS y').1 hy'S).2)
    · rintro ⟨hyS, hy0, hmin⟩
      obtain ⟨hyΛ, hyP⟩ := (hS y).1 hyS
      refine ⟨⟨hω₂, hz⟩, hyΛ, hy0, (hgood y).2 hyP, fun y' hy'Λ hy'0 hlt hy'G => ?_⟩
      exact hmin y' hy'Λ hy'0 hlt ((hS y').2 ⟨hy'Λ, (hgood y').1 hy'G⟩)
  rw [hmem]
  have hmono : StrictMono (fun m : ℤ => (X ω ρ m).1) := strictMono_int_of_lt_succ hen.2.1
  have h0 : (X ω ρ 0).1 = 0 := by rw [hen.1]; rfl
  have hxS : ∀ k : ℤ, X ω ρ k ∈ horizontalSet μ C J t₀ H 0 ρ ω := fun k =>
    hen.2.2 ▸ mem_range_self k
  have h1pos : 0 < (X ω ρ 1).1 := by
    have : (X ω ρ 0).1 < (X ω ρ 1).1 := hmono (show (0 : ℤ) < 1 by norm_num)
    omega
  constructor
  · rintro ⟨hyS, hy0, hmin⟩
    obtain ⟨k, hk⟩ : y ∈ range (X ω ρ) := hen.2.2 ▸ hyS
    subst hk
    have hk0 : 0 < k := by
      by_contra h
      have : (X ω ρ k).1 ≤ (X ω ρ 0).1 := hmono.monotone (show k ≤ 0 by omega)
      omega
    by_contra hne
    have hk1 : 1 < k := by
      by_contra h
      exact hne (by rw [show k = 1 by omega])
    exact hmin (X ω ρ 1) (mem_horizLattice_of_mem_horizontalSet (hxS 1)) h1pos (hmono hk1) (hxS 1)
  · intro hy
    subst hy
    refine ⟨hxS 1, h1pos, fun y' hy'Λ hy'0 hlt hy'S => ?_⟩
    obtain ⟨k, hk⟩ : y' ∈ range (X ω ρ) := hen.2.2 ▸ hy'S
    subst hk
    have hk0 : 0 < k := by
      by_contra h
      have : (X ω ρ k).1 ≤ (X ω ρ 0).1 := hmono.monotone (show k ≤ 0 by omega)
      omega
    have : (X ω ρ 1).1 ≤ (X ω ρ k).1 := hmono.monotone (show 1 ≤ k by omega)
    omega

end JumpFluxAux

end AhlbergHoffman.A2.PartF
