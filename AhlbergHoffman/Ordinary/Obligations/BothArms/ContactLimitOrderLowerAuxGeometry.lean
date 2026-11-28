/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.Statements.ToPlane
public import AhlbergHoffman.Statements.UnitDir
public import AhlbergHoffman.Ordinary.Core.Terminal

/-!
# The vertical reflection and the ordering of ordinary limits at separated lower contacts

Source: Part I, Section 13 ((8.2) for contacts in the lower half-plane, in the
frame with reversed vertical coordinate and the same horizontal axis).

Deterministic part of the reflection argument. The vertical reflection `(a, b) ↦ (a, -b)` is an automorphism `reflIso`
of the grid, induced by the linear isometry `reflLIE` of the plane. For weights `ω'` related to `ω` by the relabelling
along `reflIso` (passage times and geodesic walks correspond), the statement (8.2) at `ω'` for the contacts in the open
upper half-plane implies the statement for the contacts in the open lower half-plane at `ω`: supporting forms are
pulled back by `reflLIE`, contact arcs and compact sets are mapped by `reflLIE`, the terminal filter is carried along
`reflIso`, rows and the horizontal order are unchanged, and walks are carried by `Walk.map`.
-/

@[expose] public section

open Filter Set Topology

namespace AhlbergHoffman.Ordinary.ContactLimitOrderLowerAux

/-! ### The reflection as a lattice automorphism and a linear isometry -/

/-- The vertical reflection `(a, b) ↦ (a, -b)` as an automorphism of the grid. -/
def reflIso : grid ≃g grid where
  toEquiv := Equiv.prodCongr (Equiv.refl ℤ) (Equiv.neg ℤ)
  map_rel_iff' := by
    intro a b
    obtain ⟨a1, a2⟩ := a
    obtain ⟨b1, b2⟩ := b
    simp only [grid, SimpleGraph.fromRel_adj, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply,
      Equiv.neg_apply, ne_eq, Prod.mk.injEq, Prod.mk_add_mk]
    omega

@[simp] theorem reflIso_apply (z : ℤ × ℤ) : reflIso z = (z.1, -z.2) := rfl

theorem reflIso_reflIso (z : ℤ × ℤ) : reflIso (reflIso z) = z := by
  simp

/-- The vertical reflection `x ↦ (x₀, -x₁)` of the plane as a linear isometry. -/
noncomputable def reflLIE : Plane ≃ₗᵢ[ℝ] Plane where
  toFun x := !₂[x 0, -x 1]
  invFun x := !₂[x 0, -x 1]
  map_add' x y := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' c x := by ext i; fin_cases i <;> simp
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv x := by ext i; fin_cases i <;> simp
  norm_map' x := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two]

@[simp] theorem reflLIE_apply (x : Plane) : reflLIE x = !₂[x 0, -x 1] := rfl

theorem reflLIE_zero (x : Plane) : (reflLIE x) 0 = x 0 := by simp

theorem reflLIE_one (x : Plane) : (reflLIE x) 1 = -x 1 := by simp

theorem reflLIE_reflLIE (x : Plane) : reflLIE (reflLIE x) = x := by
  ext i; fin_cases i <;> simp

theorem toPlane_reflIso (z : ℤ × ℤ) : toPlane (reflIso z) = reflLIE (toPlane z) := by
  ext i; fin_cases i <;> simp [toPlane]

theorem unitDir_reflIso (z : ℤ × ℤ) : unitDir (reflIso z) = reflLIE (unitDir z) := by
  rw [unitDir, unitDir, toPlane_reflIso, LinearIsometryEquiv.norm_map, map_smul]

/-- The reflection of a difference: `|σ x - y| = |x - σ y|`. -/
theorem norm_toPlane_reflIso_sub (x y : ℤ × ℤ) : ‖toPlane (reflIso x - y)‖ = ‖toPlane (x - reflIso y)‖ := by
  have h : toPlane (reflIso x - y) = reflLIE (toPlane (x - reflIso y)) := by
    ext i; fin_cases i
    · simp [toPlane]
    · simp [toPlane]; ring
  rw [h, LinearIsometryEquiv.norm_map]

/-- The vertical reflection preserves a norm invariant under the swap and the reflection of the first coordinate. -/
theorem norm_reflLIE (μ : PlaneNorm) (hswap : ∀ x : Plane, μ.1 !₂[x 1, x 0] = μ.1 x)
    (hrefl : ∀ x : Plane, μ.1 !₂[-x 0, x 1] = μ.1 x) (x : Plane) : μ.1 (reflLIE x) = μ.1 x := by
  have h1 := hswap !₂[x 0, -x 1]
  have h2 := hrefl !₂[x 1, x 0]
  have h3 := hswap x
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2
  rw [reflLIE_apply, ← h1, h2, h3]

/-! ### Supporting forms and contact arcs -/

/-- The pull-back `f ∘ reflLIE` of a form. -/
noncomputable def pull (f : Plane →L[ℝ] ℝ) : Plane →L[ℝ] ℝ :=
  f.comp (reflLIE.toContinuousLinearEquiv : Plane →L[ℝ] Plane)

@[simp] theorem pull_apply (f : Plane →L[ℝ] ℝ) (x : Plane) : pull f x = f (reflLIE x) := rfl

/-- The reflection carries a supporting form `f` to the supporting form `f ∘ reflLIE`. -/
theorem isSupporting_pull {μ : PlaneNorm} (hμ : ∀ x, μ.1 (reflLIE x) = μ.1 x) {f : Plane →L[ℝ] ℝ}
    (hf : IsSupporting μ f) : IsSupporting μ (pull f) := by
  obtain ⟨p, hp1, hp2, hp3⟩ := hf
  refine ⟨reflLIE p, (hμ p).trans hp1, ?_, fun q hq => ?_⟩
  · rw [pull_apply, reflLIE_reflLIE, hp2]
  · rw [pull_apply]
    exact hp3 _ (by rwa [hμ])

/-- The contact arc of `f ∘ reflLIE` is the reflection of the contact arc of `f`. -/
theorem contactArc_pull {μ : PlaneNorm} (hμ : ∀ x, μ.1 (reflLIE x) = μ.1 x) (f : Plane →L[ℝ] ℝ) :
    contactArc μ (pull f) = reflLIE '' contactArc μ f := by
  ext u
  constructor
  · rintro ⟨hu1, hu2⟩
    refine ⟨reflLIE u, ⟨?_, ?_⟩, reflLIE_reflLIE u⟩
    · rw [LinearIsometryEquiv.norm_map, hu1]
    · rw [hμ, hu2, pull_apply]
  · rintro ⟨v, ⟨hv1, hv2⟩, rfl⟩
    refine ⟨by rw [LinearIsometryEquiv.norm_map, hv1], ?_⟩
    rw [pull_apply, reflLIE_reflLIE, ← hv2, hμ]

/-! ### The terminal filter -/

/-- The reflection of the lattice carries the terminals `z → K` to the terminals `z → reflLIE '' K`. -/
theorem tendsto_reflIso_toContact (K : Set Plane) :
    Tendsto reflIso (toContact K) (toContact (reflLIE '' K)) := by
  unfold toContact
  refine tendsto_inf.2 ⟨?_, ?_⟩
  · exact (reflIso.injective.tendsto_cofinite).comp inf_le_left
  · rw [tendsto_comap_iff]
    have h1 : Tendsto unitDir (cofinite ⊓ comap unitDir (𝓝ˢ K)) (𝓝ˢ K) :=
      tendsto_comap.mono_left inf_le_right
    have h2 := (reflLIE.continuous.tendsto_nhdsSet (mapsTo_image reflLIE K)).comp h1
    refine h2.congr fun z => ?_
    simp only [Function.comp_apply, unitDir_reflIso]

theorem image_reflLIE_image (K : Set Plane) : reflLIE '' (reflLIE '' K) = K := by
  rw [image_image]
  simp only [reflLIE_reflLIE, image_id']

/-- The reflection of the lattice carries the terminals `z → reflLIE '' K` back to the terminals `z → K`. -/
theorem tendsto_reflIso_toContact_image (K : Set Plane) :
    Tendsto reflIso (toContact (reflLIE '' K)) (toContact K) := by
  have h := tendsto_reflIso_toContact (reflLIE '' K)
  rwa [image_reflLIE_image] at h

/-! ### Transport of walks and of ordinary limits -/

theorem walkCost_copy_isGeodesic {ω : Config} {u v u' v' : ℤ × ℤ} (p : grid.Walk u v) (hu : u = u')
    (hv : v = v') : IsGeodesic ω (p.copy hu hv) ↔ IsGeodesic ω p := by
  subst hu hv
  rfl

/-- The finite offset bound for walks from `a` to `reflIso z'` in `ω` gives the offset bound, below the row, for
walks from `reflIso a` to `z'` in the relabelled configuration `ω'`. -/
theorem bound_transport {ω ω' : Config}
    (hG : ∀ {u v : ℤ × ℤ} (p : grid.Walk u v), IsGeodesic ω' p ↔ IsGeodesic ω (p.map reflIso.toHom))
    (a z' : ℤ × ℤ) (H : ℕ)
    (h : ∀ p : grid.Walk a (reflIso z'), p.IsPath → IsGeodesic ω p →
      ∀ w ∈ p.support, a.2 ≤ w.2 → ‖toPlane (w - a)‖ ≤ H) :
    ∀ p : grid.Walk (reflIso a) z', p.IsPath → IsGeodesic ω' p →
      ∀ w ∈ p.support, w.2 ≤ (reflIso a).2 → ‖toPlane (w - reflIso a)‖ ≤ H := by
  intro p hp hg w hw hw2
  let q : grid.Walk a (reflIso z') := (p.map reflIso.toHom).copy (reflIso_reflIso a) rfl
  have hq : q.IsPath := by
    rw [SimpleGraph.Walk.isPath_copy]
    exact hp.map reflIso.injective
  have hqg : IsGeodesic ω q := (walkCost_copy_isGeodesic _ _ _).2 ((hG p).1 hg)
  have hwq : reflIso w ∈ q.support := by
    simp only [q, SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_map]
    exact List.mem_map.2 ⟨w, hw, rfl⟩
  have h1 := h q hq hqg (reflIso w) hwq (by simp only [reflIso_apply] at hw2 ⊢; omega)
  rwa [norm_toPlane_reflIso_sub] at h1

/-- Ordinary limits at the contact arc of `f` for `ω` give ordinary limits at the contact arc of `f ∘ reflLIE` for
the relabelled configuration `ω'`, with the arguments reflected. -/
theorem isContactLimit_reflect {μ : PlaneNorm} (hμ : ∀ x, μ.1 (reflLIE x) = μ.1 x) {ω ω' : Config}
    (hT : ∀ x y : ℤ × ℤ, passageTime ω' x y = passageTime ω (reflIso x) (reflIso y))
    {f : Plane →L[ℝ] ℝ} {P : ℤ × ℤ → ℤ × ℤ → ℝ} (hP : IsContactLimit ω (contactArc μ f) P) :
    IsContactLimit ω' (contactArc μ (pull f)) (fun x y => P (reflIso x) (reflIso y)) := by
  obtain ⟨z, hz, hlim⟩ := hP
  refine ⟨fun n => reflIso (z n), ?_, fun x y => ?_⟩
  · rw [contactArc_pull hμ]
    exact (tendsto_reflIso_toContact _).comp hz
  · have := hlim (reflIso x) (reflIso y)
    simpa only [hT, reflIso_reflIso] using this

/-! ### The reflection argument -/

/-- The conclusion of (8.2) for contacts in the open upper half-plane, at the configuration `ω`. -/
def UpperOrder (μ : PlaneNorm) (ω : Config) : Prop :=
  ∀ U : Set Plane, IsCompact U → (∀ u ∈ U, ‖u‖ = 1 ∧ 0 < u 1) →
    ∀ fs ft : Plane →L[ℝ] ℝ, IsSupporting μ fs → IsSupporting μ ft →
      contactArc μ fs ⊆ U → contactArc μ ft ⊆ U →
      (∀ u ∈ contactArc μ fs, ∀ v ∈ contactArc μ ft, u 0 * v 1 < v 0 * u 1) →
      ∀ (a b : ℤ × ℤ) (Ha Hb : ℕ), a.2 = b.2 → a.1 + Ha + Hb < b.1 →
        (∀ᶠ z in toContact U, ∀ p : grid.Walk a z, p.IsPath → IsGeodesic ω p →
          ∀ w ∈ p.support, w.2 ≤ a.2 → ‖toPlane (w - a)‖ ≤ Ha) →
        (∀ᶠ z in toContact U, ∀ p : grid.Walk b z, p.IsPath → IsGeodesic ω p →
          ∀ w ∈ p.support, w.2 ≤ b.2 → ‖toPlane (w - b)‖ ≤ Hb) →
        ∀ Ps Pt : ℤ × ℤ → ℤ × ℤ → ℝ, IsContactLimit ω (contactArc μ fs) Ps →
          IsContactLimit ω (contactArc μ ft) Pt → Ps a b ≤ Pt a b

/-- The conclusion of (8.2) for contacts in the open lower half-plane, at the configuration `ω`. -/
def LowerOrder (μ : PlaneNorm) (ω : Config) : Prop :=
  ∀ U : Set Plane, IsCompact U → (∀ u ∈ U, ‖u‖ = 1 ∧ u 1 < 0) →
    ∀ fs ft : Plane →L[ℝ] ℝ, IsSupporting μ fs → IsSupporting μ ft →
      contactArc μ fs ⊆ U → contactArc μ ft ⊆ U →
      (∀ u ∈ contactArc μ fs, ∀ v ∈ contactArc μ ft, v 0 * u 1 < u 0 * v 1) →
      ∀ (a b : ℤ × ℤ) (Ha Hb : ℕ), a.2 = b.2 → a.1 + Ha + Hb < b.1 →
        (∀ᶠ z in toContact U, ∀ p : grid.Walk a z, p.IsPath → IsGeodesic ω p →
          ∀ w ∈ p.support, a.2 ≤ w.2 → ‖toPlane (w - a)‖ ≤ Ha) →
        (∀ᶠ z in toContact U, ∀ p : grid.Walk b z, p.IsPath → IsGeodesic ω p →
          ∀ w ∈ p.support, b.2 ≤ w.2 → ‖toPlane (w - b)‖ ≤ Hb) →
        ∀ Ps Pt : ℤ × ℤ → ℤ × ℤ → ℝ, IsContactLimit ω (contactArc μ fs) Ps →
          IsContactLimit ω (contactArc μ ft) Pt → Ps a b ≤ Pt a b

/-- **Reflection of (8.2).** If `ω'` is the relabelling of `ω` along the vertical reflection (passage times and
geodesic walks correspond), `μ` is invariant under the reflection, and (8.2) holds at `ω'` for contacts in the open
upper half-plane, then it holds at `ω` for contacts in the open lower half-plane, in the frame with reversed vertical
coordinate. -/
theorem lowerOrder_of_upperOrder {μ : PlaneNorm} (hμ : ∀ x, μ.1 (reflLIE x) = μ.1 x) {ω ω' : Config}
    (hT : ∀ x y : ℤ × ℤ, passageTime ω' x y = passageTime ω (reflIso x) (reflIso y))
    (hG : ∀ {u v : ℤ × ℤ} (p : grid.Walk u v), IsGeodesic ω' p ↔ IsGeodesic ω (p.map reflIso.toHom))
    (hup : UpperOrder μ ω') : LowerOrder μ ω := by
  unfold UpperOrder at hup
  unfold LowerOrder
  intro U hUc hU1 fs ft hfs hft hsU htU hsep a b Ha Hb hab hsepab hlateA hlateB Ps Pt hPs hPt
  have hU'1 : ∀ u ∈ reflLIE '' U, ‖u‖ = 1 ∧ 0 < u 1 := by
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨h1, h2⟩ := hU1 u hu
    exact ⟨by rw [LinearIsometryEquiv.norm_map, h1], by rw [reflLIE_one]; linarith⟩
  have hsub : ∀ {f : Plane →L[ℝ] ℝ}, contactArc μ f ⊆ U → contactArc μ (pull f) ⊆ reflLIE '' U := by
    intro f hf
    rw [contactArc_pull hμ]
    exact image_mono hf
  have hsep' : ∀ u ∈ contactArc μ (pull fs), ∀ v ∈ contactArc μ (pull ft), u 0 * v 1 < v 0 * u 1 := by
    intro u hu v hv
    rw [contactArc_pull hμ] at hu hv
    obtain ⟨u', hu', rfl⟩ := hu
    obtain ⟨v', hv', rfl⟩ := hv
    have := hsep u' hu' v' hv'
    rw [reflLIE_zero, reflLIE_zero, reflLIE_one, reflLIE_one]
    linarith
  have hab' : (reflIso a).2 = (reflIso b).2 := by simpa using hab
  have hsepab' : (reflIso a).1 + Ha + Hb < (reflIso b).1 := by simpa using hsepab
  have hA' : ∀ᶠ z' in toContact (reflLIE '' U), ∀ p : grid.Walk (reflIso a) z', p.IsPath → IsGeodesic ω' p →
      ∀ w ∈ p.support, w.2 ≤ (reflIso a).2 → ‖toPlane (w - reflIso a)‖ ≤ Ha :=
    ((tendsto_reflIso_toContact_image U).eventually hlateA).mono fun z' hz' =>
      bound_transport hG a z' Ha hz'
  have hB' : ∀ᶠ z' in toContact (reflLIE '' U), ∀ p : grid.Walk (reflIso b) z', p.IsPath → IsGeodesic ω' p →
      ∀ w ∈ p.support, w.2 ≤ (reflIso b).2 → ‖toPlane (w - reflIso b)‖ ≤ Hb :=
    ((tendsto_reflIso_toContact_image U).eventually hlateB).mono fun z' hz' =>
      bound_transport hG b z' Hb hz'
  have key := hup (reflLIE '' U) (hUc.image reflLIE.continuous) hU'1 (pull fs) (pull ft)
    (isSupporting_pull hμ hfs) (isSupporting_pull hμ hft) (hsub hsU) (hsub htU) hsep' (reflIso a) (reflIso b)
    Ha Hb hab' hsepab' hA' hB' _ _ (isContactLimit_reflect hμ hT hPs) (isContactLimit_reflect hμ hT hPt)
  simpa only [reflIso_reflIso] using key

end AhlbergHoffman.Ordinary.ContactLimitOrderLowerAux
