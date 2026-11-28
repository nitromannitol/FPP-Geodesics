/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Route.QuaternaryTree
public import AhlbergHoffman.A2.PartD.Route.TreeContinuum
public import AhlbergHoffman.A2.PartD.Route.AdmissibleTree
public import AhlbergHoffman.A2.PartD.Route.RetainedCountable
public import AhlbergHoffman.A2.PartA.Obligations.Compare
public import AhlbergHoffman.A2.PartA.Obligations.Cardinality
public import AhlbergHoffman.A2.PartA.CyclicOrderAux
public import AhlbergHoffman.A2.PartA.EndCongrAux
public import AhlbergHoffman.A2.Surface.Main.CardRaysUncountable
public import AhlbergHoffman.A2.Surface.Main.SlopeSetCompact
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.Statements.Main.ShapeTheorem

/-!
# The cross-root transfer of uncountability

If some root has continuum many rays then every root does. If the slope set is uncountable this is a separate
statement; otherwise some interior ray set of a gap is uncountable at the first root, and the quaternary tree
and the capped fusion give continuum many rays at the second root.
-/

@[expose] public section

open MeasureTheory Filter Set

namespace AhlbergHoffman.A2.PartD

private theorem ct_endsCCW_mid {a r r' b : ℕ → ℤ × ℤ} (h : Coalesce r r') :
    EndsCCW a r b ↔ EndsCCW a r' b := by
  constructor
  · intro ho
    exact ((PartA.endsCCW_congr_coalesce_aux h).mp ho.rotate).rotate.rotate
  · intro ho
    exact ((PartA.endsCCW_congr_coalesce_aux h).mpr ho.rotate).rotate.rotate

private theorem ct_endsCCW_right {a r b b' : ℕ → ℤ × ℤ} (h : Coalesce b b') :
    EndsCCW a r b ↔ EndsCCW a r b' := by
  constructor
  · intro ho
    exact ((PartA.endsCCW_congr_coalesce_aux h).mp ho.rotate.rotate).rotate
  · intro ho
    exact ((PartA.endsCCW_congr_coalesce_aux h).mpr ho.rotate.rotate).rotate

private theorem ct_planeRot_sq (x : Plane) : planeRot (planeRot x) = -x := by
  ext i
  fin_cases i <;> simp [planeRot]

/-- A slope `c` of `D` strictly clockwise of a gap `(a, b)`, i.e. outside the gap and distinct from
its endpoints. -/
private theorem ct_exists_cut (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) :
    ∃ c ∈ slopeSet P, SlopeCCW c a b := by
  obtain ⟨μ, hμ, -, -⟩ := exists_isShapeNorm_of_assumptionA2 P hP
  obtain ⟨hsub, -, hsym⟩ := slopeSet_subset_isCompact_symmetric P hP μ hμ
  have ha0 : ∃ x, a x ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have : a = 0 := by ext x; simpa using hcon x
    exact PartA.slopeNormal_ne_zero_of_supporting (hsub hab.1)
      (by rw [this]; apply Complex.ext <;> simp [PartA.slopeNormal])
  obtain ⟨x0, hx0⟩ := ha0
  obtain ⟨r1, hr1, e1⟩ := (hsym a hab.1).1
  obtain ⟨r2, hr2, e2⟩ := (hsym r1 hr1).1
  have h2 : ∀ x, r2 x = - a x := by
    intro x
    rw [e2, e1, ct_planeRot_sq, map_neg]
  have n1 : r1 ≠ a := by
    intro h
    have h1 : a (planeRot x0) = a x0 := by rw [← e1, h]
    have h3 : a (planeRot (planeRot x0)) = a (planeRot x0) := by
      rw [← e1 (planeRot x0), h]
    rw [ct_planeRot_sq, map_neg, h1] at h3
    exact hx0 (by linarith)
  have n2 : r2 ≠ a := by
    intro h
    have := h2 x0
    rw [h] at this
    exact hx0 (by linarith)
  have n3 : r1 ≠ r2 := by
    intro h
    have h3 := h2 (planeRot x0)
    rw [← h, e1 (planeRot x0), ct_planeRot_sq, map_neg] at h3
    have hA : a (planeRot x0) = - a x0 := by rw [← e1, h, h2]
    exact hx0 (by linarith [h3, hA])
  have hex : ∃ c ∈ slopeSet P, c ≠ a ∧ c ≠ b := by
    by_cases hb : r1 = b
    · exact ⟨r2, hr2, n2, fun h => n3 (hb.trans h.symm)⟩
    · exact ⟨r1, hr1, n1, hb⟩
  obtain ⟨c, hc, hca, hcb⟩ := hex
  have hor := PartA.slopeCCW_or_slopeCCW_of_supporting (hsub hab.1) (hsub hc) (hsub hab.2.1)
    hca.symm hcb hab.2.2.1
  refine ⟨c, hc, ?_⟩
  rcases hor with h | h
  · exact absurd h (hab.2.2.2 c hc)
  · exact h.rotate.rotate

/-- The deterministic core: at a good configuration, an uncountable interior ray set of a gap at `v`
gives continuum many rays at every root `u`. -/
private theorem ct_det {ω : Config} (hω : IsMetricConfig ω) (D : Set (Plane →L[ℝ] ℝ))
    (hD : D.Countable) (G : (Plane →L[ℝ] ℝ) → Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (Hsel : ℤ × ℤ → List (ℤ × ℤ) → Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (hconv : ∀ v : ℤ × ℤ, ∀ E ∈ rays ω v, ∀ Q : List (ℤ × ℤ),
      Q ≠ pathPrefix E Q.length → ∀ g₁ g₂ g : ℕ → ℤ × ℤ, g₁ ∈ cyl ω v Q →
        g₂ ∈ cyl ω v Q → g ∈ rays ω v → EndsLE E g₁ g → EndsLE E g g₂ →
          g ∈ cyl ω v Q)
    (hclosed : ∀ v : ℤ × ℤ, ∀ E ∈ rays ω v,
      ∀ g₁ g₂ : ℕ → ℤ × ℤ, g₁ ∈ rays ω v → g₂ ∈ rays ω v → EndsLE E g₁ g₂ → g₁ ≠ E →
        IsClosed {g | g ∈ rays ω v ∧ EndsLE E g₁ g ∧ EndsLE E g g₂})
    (hroot : ∀ r ∈ D, ∀ x, G r ω x ∈ rays ω x)
    (hcoal : ∀ r ∈ D, ∀ x y, Coalesce (G r ω x) (G r ω y))
    (hret : ∀ x, {g | g ∈ rays ω x ∧ IsRetained D G ω g}.Countable)
    (hcut : ∀ a b, IsGap D a b → ∃ c ∈ D, ∀ x, EndsCCW (G c ω x) (G a ω x) (G b ω x))
    (hfus : ∀ a b, IsGap D a b → ∀ (v : ℤ × ℤ) (Q : List (ℤ × ℤ)),
      (cyl ω v Q).Nonempty → (∀ g ∈ cyl ω v Q, EndsCCW (G a ω v) g (G b ω v)) →
      IsAllRootFamily ω (Hsel v Q ω) ∧ Hsel v Q ω v ∈ cyl ω v Q)
    (u v : ℤ × ℤ) (hv : Cardinal.mk (rays ω v) = Cardinal.continuum) :
    Cardinal.mk (rays ω u) = Cardinal.continuum := by
  refine le_antisymm (PartA.card_rays_le_continuum ω u) ?_
  have hunc : ¬ (rays ω v).Countable := by
    intro hc
    have := Cardinal.mk_le_aleph0_iff.2 hc.to_subtype
    rw [hv] at this
    exact absurd Cardinal.aleph0_lt_continuum (not_lt.2 this)
  have hcntp : {p : (Plane →L[ℝ] ℝ) × (Plane →L[ℝ] ℝ) | IsGap D p.1 p.2}.Countable :=
    (hD.prod hD).mono fun p hp => Set.mk_mem_prod hp.1 hp.2.1
  have : Countable {p : (Plane →L[ℝ] ℝ) × (Plane →L[ℝ] ℝ) // IsGap D p.1 p.2} :=
    hcntp.to_subtype
  have key : ∃ p : (Plane →L[ℝ] ℝ) × (Plane →L[ℝ] ℝ), IsGap D p.1 p.2 ∧
      ¬ {g | g ∈ rays ω v ∧ EndsCCW (G p.1 ω v) g (G p.2 ω v)}.Countable := by
    by_contra hcon
    push Not at hcon
    apply hunc
    refine ((hret v).union (Set.countable_iUnion
      (ι := {p : (Plane →L[ℝ] ℝ) × (Plane →L[ℝ] ℝ) // IsGap D p.1 p.2})
      (fun p => hcon p.1 p.2))).mono ?_
    intro g hg
    by_cases hr : IsRetained D G ω g
    · exact Or.inl ⟨hg, hr⟩
    · right
      simp only [IsRetained, not_forall, not_not] at hr
      obtain ⟨a, b, hab, hccw⟩ := hr
      have h0 : g 0 = v := hg.1
      rw [h0] at hccw
      exact Set.mem_iUnion.2 ⟨⟨(a, b), hab⟩, hg, hccw⟩
  obtain ⟨⟨a, b⟩, hab, hX⟩ := key
  simp only at hab hX
  obtain ⟨Y, hYX, hYunc, hYk⟩ := exists_uncountable_cylinder_kernel_proof hX
  have hYne : Y.Nonempty := by
    by_contra h
    exact hYunc (by rw [Set.not_nonempty_iff_eq_empty] at h; simp [h])
  obtain ⟨c, hcD, hcut'⟩ := hcut a b hab
  have haD := hab.1
  have hbD := hab.2.1
  have hE := hroot c hcD v
  have hL := hroot a haD v
  have hU := hroot b hbD v
  obtain ⟨T, hT1, hT2, hT3, hT4⟩ := exists_quaternary_tree_of_convex hω hE hL hU (hcut' v)
    (hconv v _ hE) (fun g hg => hYX hg) hYne hYk
  have hH : ∀ σ, IsAllRootFamily ω (Hsel v (T σ) ω) ∧
      Hsel v (T σ) ω v ∈ cyl ω v (T σ) := fun σ =>
    hfus a b hab v (T σ) (let ⟨g, hg, _⟩ := hT2 σ; ⟨g, hg⟩) (hT1 σ)
  refine continuum_le_card_rays_of_tree_of_closed hω (fun σ j => (hT3 σ j).1) hT4
    (H := fun σ => Hsel v (T σ) ω) (fun σ => (hH σ).1) (fun σ => (hH σ).2)
    (hroot c hcD u) (hroot a haD u) (hroot b hbD u) (hcoal c hcD u v) (hcut' u) ?_
    (hclosed u _ (hroot c hcD u))
  intro σ
  have h0 := hT1 σ _ (hH σ).2
  have h1 : EndsCCW (G a ω u) (Hsel v (T σ) ω v) (G b ω v) :=
    (PartA.endsCCW_congr_coalesce_aux (hcoal a haD v u)).mp h0
  have h2 : EndsCCW (G a ω u) (Hsel v (T σ) ω u) (G b ω v) :=
    (ct_endsCCW_mid ((hH σ).1.2 v u)).mp h1
  exact (ct_endsCCW_right (hcoal b hbD v u)).mp h2

theorem ae_card_rays_continuum_transfer_of (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P)
    (hconv : ∀ ω : Config, IsMetricConfig ω → ∀ v : ℤ × ℤ, ∀ E ∈ rays ω v, ∀ Q : List (ℤ × ℤ),
      Q ≠ pathPrefix E Q.length → ∀ g₁ g₂ g : ℕ → ℤ × ℤ, g₁ ∈ cyl ω v Q →
        g₂ ∈ cyl ω v Q → g ∈ rays ω v → EndsLE E g₁ g → EndsLE E g g₂ →
          g ∈ cyl ω v Q)
    (hclosed : ∀ ω : Config, IsMetricConfig ω → ∀ v : ℤ × ℤ, ∀ E ∈ rays ω v,
      ∀ g₁ g₂ : ℕ → ℤ × ℤ, g₁ ∈ rays ω v → g₂ ∈ rays ω v → EndsLE E g₁ g₂ → g₁ ≠ E →
        IsClosed {g | g ∈ rays ω v ∧ EndsLE E g₁ g ∧ EndsLE E g g₂})
    (hfusion : ∀ G : (Plane →L[ℝ] ℝ) → Config → ℤ × ℤ → ℕ → ℤ × ℤ,
      (∀ a b : Plane →L[ℝ] ℝ, IsGap (slopeSet P) a b →
        IsCanonicalFamily P (G a) a ∧ IsCanonicalFamily P (G b) b) →
      ∃ Hsel : ℤ × ℤ → List (ℤ × ℤ) → Config → ℤ × ℤ → ℕ → ℤ × ℤ,
        (∀ v Q x k, Measurable fun ω => Hsel v Q ω x k) ∧
        ∀ᵐ ω ∂P, ∀ a b : Plane →L[ℝ] ℝ, IsGap (slopeSet P) a b → ∀ (v : ℤ × ℤ) (Q : List (ℤ × ℤ)),
          (cyl ω v Q).Nonempty → (∀ g ∈ cyl ω v Q, EndsCCW (G a ω v) g (G b ω v)) →
          IsAllRootFamily ω (Hsel v Q ω) ∧ Hsel v Q ω v ∈ cyl ω v Q) :
    ∀ᵐ ω ∂P, ∀ u v : ℤ × ℤ, Cardinal.mk (rays ω v) = Cardinal.continuum →
      Cardinal.mk (rays ω u) = Cardinal.continuum := by
  classical
  by_cases hD : (slopeSet P).Countable
  · let G : (Plane →L[ℝ] ℝ) → Config → ℤ × ℤ → ℕ → ℤ × ℤ := fun r =>
      if h : r ∈ slopeSet P then Classical.choose h else fun _ _ _ => 0
    have hG : ∀ r ∈ slopeSet P, IsCanonicalFamily P (G r) r := by
      intro r hr
      simp only [G, dite_eq_left hr]
      exact Classical.choose_spec hr
    obtain ⟨Hsel, -, hHsel⟩ := hfusion G (fun a b hab => ⟨hG a hab.1, hG b hab.2.1⟩)
    have : Countable (slopeSet P) := hD.to_subtype
    have hroots : ∀ᵐ ω ∂P, ∀ r : slopeSet P, (∀ x, G r ω x ∈ rays ω x) ∧
        ∀ x y, Coalesce (G r ω x) (G r ω y) := by
      rw [ae_all_iff]
      intro r
      filter_upwards [(hG r r.2).1.2.1, (hG r r.2).1.2.2.2] with ω h1 h2
      exact ⟨h1, h2⟩
    have htri : ∀ᵐ ω ∂P, ∀ t : slopeSet P × slopeSet P × slopeSet P, ∀ x,
        EndsCCW (G t.1 ω x) (G t.2.1 ω x) (G t.2.2 ω x) ↔ SlopeCCW t.1 t.2.1 t.2.2 := by
      rw [ae_all_iff]
      intro t
      exact PartA.ae_endsCCW_iff_slopeCCW P hP (hG t.1 t.1.2) (hG t.2.1 t.2.1.2) (hG t.2.2 t.2.2.2)
    filter_upwards [ae_isMetricConfig P hP, ae_countable_retained_proof P hP hD G hG, hHsel, hroots, htri]
      with ω hω hret hH hr ht u v hv
    refine ct_det hω (slopeSet P) hD G Hsel (hconv ω hω) (hclosed ω hω)
      (fun r hr' x => (hr ⟨r, hr'⟩).1 x) (fun r hr' x y => (hr ⟨r, hr'⟩).2 x y) hret ?_
      (fun a b hab v Q hne hcy => hH a b hab v Q hne hcy) u v hv
    intro a b hab
    obtain ⟨c, hc, hcab⟩ := ct_exists_cut P hP hab
    exact ⟨c, hc, fun x => (ht (⟨c, hc⟩, ⟨a, hab.1⟩, ⟨b, hab.2.1⟩) x).2 hcab⟩
  · filter_upwards [card_rays_of_not_countable P hP hD] with ω h u v _
    exact h u

end AhlbergHoffman.A2.PartD
