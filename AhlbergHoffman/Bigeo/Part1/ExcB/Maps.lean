/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Part1.ExcB.Values
public import AhlbergHoffman.Bigeo.Part1.ExcB.Offsets
public import AhlbergHoffman.Bigeo.Part1.BigeoEventMeasAux

/-!
# The measurable maps `σ_{x,y,q}` (step 3 of `exceptional_countable_cover`)

`rinvArc J` is a Borel inverse of the order coordinate `r` on the arc; `tval` is the supremum of the
`r`-values of the labels `γ ∈ D` with canonical Busemann value `β_γ(x, y) ≤ q`; `excMap` is
`σ_{x,y,q} = r⁻¹ (t)` on the (measurable) separation event and `ρ_ℓ` elsewhere.
-/

@[expose] public section

open MeasureTheory Set

namespace AhlbergHoffman.Bigeo.Part1

open AhlbergHoffman

variable {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)}

/-- The order coordinate `r` on the arc, as a function on the subtype. -/
def arcR (J : Chart μ D₀) : J.arc → ℝ := fun a => J.r a.1

theorem arcR_injective (J : Chart μ D₀) : Function.Injective (arcR J) := fun a b h =>
  Subtype.ext (injOn_r_upperDual μ J.F a.2.1 b.2.1 h)

theorem continuous_arcR (J : Chart μ D₀) : Continuous (arcR J) :=
  (ContinuousLinearMap.apply ℝ ℝ J.F.e₁).continuous.comp continuous_subtype_val

/-- A Borel inverse of `r` on the arc (value `ρ_ℓ` off the image). -/
noncomputable def rinvArc (J : Chart μ D₀) : ℝ → Plane →L[ℝ] ℝ :=
  Function.extend (arcR J) (fun a => a.1) (fun _ => J.ρl)

theorem measurable_rinvArc (J : Chart μ D₀) : Measurable (rinvArc J) := by
  have : PolishSpace J.arc := (isClosed_chart_arc J).polishSpace
  exact (Continuous.measurableEmbedding (continuous_arcR J) (arcR_injective J)).measurable_extend
    measurable_subtype_coe measurable_const

theorem rinvArc_r (J : Chart μ D₀) {ρ : Plane →L[ℝ] ℝ} (hρ : ρ ∈ J.arc) :
    rinvArc J (J.r ρ) = ρ := by
  have := (arcR_injective J).extend_apply (fun a : J.arc => a.1) (fun _ => J.ρl) ⟨ρ, hρ⟩
  exact this

theorem rinvArc_mem (J : Chart μ D₀) (t : ℝ) : rinvArc J t ∈ J.arc := by
  classical
  unfold rinvArc
  by_cases h : ∃ a, arcR J a = t
  · rw [Function.extend_def, dite_eq_left h]
    exact h.choose.2
  · rw [Function.extend_apply' _ _ _ h]
    exact J.ρl_mem_arc

/-- The supremum `t(ω)` of the `r`-values of the labels `γ ∈ D` with `β_γ(x, y)(ω) ≤ q` (and of `r ρ_ℓ`). -/
noncomputable def tval (J : Chart μ D₀) (D : Set (Plane →L[ℝ] ℝ))
    (G : (Plane →L[ℝ] ℝ) → Config → ℤ × ℤ → ℕ → ℤ × ℤ) (x y : ℤ × ℤ) (q : ℚ) (ω : Config) : ℝ :=
  ⨆ γ : D, if canonBusemann (G γ) x y ω ≤ (q : ℝ) then J.r γ else J.r J.ρl

theorem measurable_tval (J : Chart μ D₀) {D : Set (Plane →L[ℝ] ℝ)} (hD : D.Countable)
    {G : (Plane →L[ℝ] ℝ) → Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hG : ∀ γ ∈ D, ∀ x n, Measurable fun ω => G γ ω x n) (x y : ℤ × ℤ) (q : ℚ) :
    Measurable (tval J D G x y q) := by
  have : Countable D := hD.to_subtype
  refine Measurable.iSup fun γ => ?_
  exact Measurable.ite (measurableSet_le (measurable_canonBusemann _ (hG γ γ.2) x y) measurable_const)
    measurable_const measurable_const

/-- The separation condition on the integer offsets `k + 1`, `l + 1`. -/
def SepCond (J : Chart μ D₀) (x y : ℤ × ℤ) (k l : ℕ) : Prop :=
  J.x1 x < J.x1 y ∧
    ((k : ℝ) + 1) + ((l : ℝ) + 1) + |((J.x2 x : ℤ) : ℝ) - J.x2 y| < J.s * (J.x1 y - J.x1 x)

open Classical in
/-- The map `σ_{x,y,k,l,q}`. -/
noncomputable def excMap (J : Chart μ D₀) (D : Set (Plane →L[ℝ] ℝ))
    (G : (Plane →L[ℝ] ℝ) → Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (Gl Gr Gnl Gnr : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (x y : ℤ × ℤ) (k l : ℕ) (q : ℚ) (ω : Config) :
    Plane →L[ℝ] ℝ :=
  if SepCond J x y k l ∧ ω ∈ confEvent J Gl Gr Gnl Gnr x ((k : ℝ) + 1) ∧
      ω ∈ confEvent J Gl Gr Gnl Gnr y ((l : ℝ) + 1) then rinvArc J (tval J D G x y q ω) else J.ρl

theorem excMap_mem_arc (J : Chart μ D₀) (D : Set (Plane →L[ℝ] ℝ))
    (G : (Plane →L[ℝ] ℝ) → Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (Gl Gr Gnl Gnr : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (x y : ℤ × ℤ) (k l : ℕ) (q : ℚ) (ω : Config) :
    excMap J D G Gl Gr Gnl Gnr x y k l q ω ∈ J.arc := by
  unfold excMap
  split_ifs
  · exact rinvArc_mem J _
  · exact J.ρl_mem_arc

theorem measurable_excMap (J : Chart μ D₀) {D : Set (Plane →L[ℝ] ℝ)} (hD : D.Countable)
    {G : (Plane →L[ℝ] ℝ) → Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hG : ∀ γ ∈ D, ∀ x n, Measurable fun ω => G γ ω x n)
    {Gl Gr Gnl Gnr : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hl : ∀ x n, Measurable fun ω => Gl ω x n) (hr : ∀ x n, Measurable fun ω => Gr ω x n)
    (hnl : ∀ x n, Measurable fun ω => Gnl ω x n) (hnr : ∀ x n, Measurable fun ω => Gnr ω x n)
    (x y : ℤ × ℤ) (k l : ℕ) (q : ℚ) :
    Measurable (excMap J D G Gl Gr Gnl Gnr x y k l q) := by
  classical
  have hset : MeasurableSet {ω : Config | SepCond J x y k l ∧
      ω ∈ confEvent J Gl Gr Gnl Gnr x ((k : ℝ) + 1) ∧
        ω ∈ confEvent J Gl Gr Gnl Gnr y ((l : ℝ) + 1)} := by
    by_cases h : SepCond J x y k l
    · simp only [h, true_and]
      exact (measurableSet_confEvent J hl hr hnl hnr x _).inter
        (measurableSet_confEvent J hl hr hnl hnr y _)
    · simp [h]
  exact Measurable.ite hset ((measurable_rinvArc J).comp (measurable_tval J hD hG x y q))
    measurable_const

theorem excMap_eq (J : Chart μ D₀) (D : Set (Plane →L[ℝ] ℝ))
    (G : (Plane →L[ℝ] ℝ) → Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (Gl Gr Gnl Gnr : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (x y : ℤ × ℤ) (k l : ℕ) (q : ℚ) (ω : Config)
    (hs : SepCond J x y k l) (hx : ω ∈ confEvent J Gl Gr Gnl Gnr x ((k : ℝ) + 1))
    (hy : ω ∈ confEvent J Gl Gr Gnl Gnr y ((l : ℝ) + 1)) :
    excMap J D G Gl Gr Gnl Gnr x y k l q ω = rinvArc J (tval J D G x y q ω) := by
  unfold excMap
  rw [ite_eq_left ⟨hs, hx, hy⟩]

/-- The supremum computation: if the labels of `D` below `ρ` have canonical Busemann value `≤ q`, those above
have value `> q`, none has the order coordinate of `ρ`, and `D` approaches `ρ` from below in the order `r`,
then `t = r ρ`. -/
theorem tval_eq (J : Chart μ D₀) {D : Set (Plane →L[ℝ] ℝ)} (hρl : J.ρl ∈ D)
    (G : (Plane →L[ℝ] ℝ) → Config → ℤ × ℤ → ℕ → ℤ × ℤ) (x y : ℤ × ℤ) (q : ℚ) (ω : Config)
    {ρ : Plane →L[ℝ] ℝ} (hρ : ρ ∈ J.arc)
    (hlow : ∀ γ ∈ D, J.r γ < J.r ρ → canonBusemann (G γ) x y ω ≤ q)
    (hhigh : ∀ γ ∈ D, J.r ρ < J.r γ → (q : ℝ) < canonBusemann (G γ) x y ω)
    (hne : ∀ γ ∈ D, J.r γ ≠ J.r ρ)
    (happrox : ∀ ε > 0, ∃ γ ∈ D, J.r ρ - ε < J.r γ ∧ J.r γ < J.r ρ) :
    tval J D G x y q ω = J.r ρ := by
  have : Nonempty D := ⟨⟨J.ρl, hρl⟩⟩
  have hle : J.r J.ρl ≤ J.r ρ := hρ.2.1
  have hf : ∀ γ : D, (if canonBusemann (G γ) x y ω ≤ (q : ℝ) then J.r γ else J.r J.ρl) ≤ J.r ρ := by
    intro γ
    split_ifs with h
    · rcases lt_or_gt_of_ne (hne γ γ.2) with h' | h'
      · exact h'.le
      · exact absurd h (not_le.2 (hhigh γ γ.2 h'))
    · exact hle
  have hbdd : BddAbove (Set.range fun γ : D =>
      if canonBusemann (G γ) x y ω ≤ (q : ℝ) then J.r γ else J.r J.ρl) :=
    ⟨J.r ρ, by rintro _ ⟨γ, rfl⟩; exact hf γ⟩
  unfold tval
  refine le_antisymm (ciSup_le hf) ?_
  refine le_of_forall_sub_le fun ε hε => ?_
  obtain ⟨γ, hγD, h1, h2⟩ := happrox ε hε
  have := le_ciSup hbdd ⟨γ, hγD⟩
  have hc : canonBusemann (G γ) x y ω ≤ (q : ℝ) := hlow γ hγD h2
  simp only [hc, ite_true] at this
  linarith

end AhlbergHoffman.Bigeo.Part1
