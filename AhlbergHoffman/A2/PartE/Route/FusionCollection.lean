/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily
public import AhlbergHoffman.A2.Surface.SlopeSet
public import AhlbergHoffman.A2.Surface.IsGap
public import AhlbergHoffman.A2.Surface.EndsCCW
public import AhlbergHoffman.A2.PartE.Core
public import AhlbergHoffman.A2.PartB.GapSetAux.GapRayClass
public import AhlbergHoffman.A2.PartB.IdealAux.Covariance

/-!
# The covariant fusion collection from the capped fusion approximants

The collection of all
lattice translates `x ↦ H_k(θ_w ω)(x - w) + w` (`k ∈ ℕ`, `w ∈ ℤ²`) of a Borel collection `H` of all-root
coalescent ends in `𝒪_J` (the conclusion of `exists_fusion_approximants_route`) is covariant as a set: the index bijection
`π_z (k, w) = (k, z + w)` gives `F(θ_z ω)(k, w) = F(ω)(k, z + w)(· + z) - z` for every `ω`. Its members are all-root
coalescent ends in `𝒪_J` by the covariance of the interior class (`PartB.GapSetAux.ae_gapRayClass_covariant`) and of
the geodesic rays, and it inherits the approximation of interior rays from its members with `w = 0`.

* `exists_covariant_fusionCollection_route_of_approximants`: the covariant collection, from the conclusion of `exists_fusion_approximants_route`.
-/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory

namespace AhlbergHoffman.A2.PartE

open PartB.CornerFlux PartB.CornerFlux.Contour PartD

/-- The lattice translate of the `k`-th member at the shift `w`: `x ↦ H_k(θ_w ω)(x - w) + w`. -/
def fusionColl_translateMember (H : Config → ℕ → Vertex → Ray) (kw : ℕ × Vertex) (ω : Config)
    (x : Vertex) : Ray :=
  fun j => H (latticeShift kw.2 ω) kw.1 (x - kw.2) j + kw.2

theorem fusionColl_coalesce_add_iff {g g' : Ray} (w : Vertex) :
    Coalesce (fun n => g n + w) (fun n => g' n + w) ↔ Coalesce g g' := by
  constructor
  · rintro ⟨i, j, h⟩
    exact ⟨i, j, fun k => add_right_cancel (h k)⟩
  · rintro ⟨i, j, h⟩
    exact ⟨i, j, fun k => by simp only [h k]⟩

theorem fusionColl_interior_iff_gapRayClass {Ga Gb : Config → Vertex → Ray} {ω : Config} {x : Vertex}
    {g : Ray} :
    Interior Ga Gb ω x g ↔ g 0 = x ∧ g ∈ PartB.GapSetAux.gapRayClass Ga Gb ω := by
  constructor
  · rintro ⟨hg, hc⟩
    have h0 : g 0 = x := hg.1
    subst h0
    exact ⟨rfl, hg, hc⟩
  · rintro ⟨h0, hg, hc⟩
    subst h0
    exact ⟨hg, hc⟩

theorem fusionColl_translateMember_zero (H : Config → ℕ → Vertex → Ray) (k : ℕ) (ω : Config)
    (x : Vertex) : fusionColl_translateMember H (k, 0) ω x = H ω k x := by
  funext j
  simp [fusionColl_translateMember, latticeShift_zero]

theorem fusionColl_measurable_translateMember {H : Config → ℕ → Vertex → Ray}
    (hHm : ∀ k x j, Measurable fun ω => H ω k x j) (kw : ℕ × Vertex) (x : Vertex) (j : ℕ) :
    Measurable fun ω => fusionColl_translateMember H kw ω x j := by
  have h1 := (hHm kw.1 (x - kw.2) j).comp (measurable_latticeShift kw.2)
  exact h1.add_const kw.2

theorem fusionColl_translateMember_cov (H : Config → ℕ → Vertex → Ray) (k : ℕ) (w z : Vertex)
    (ω : Config) (x : Vertex) :
    fusionColl_translateMember H (k, w) (latticeShift z ω) x =
      fun j => fusionColl_translateMember H (k, z + w) ω (x + z) j - z := by
  funext j
  simp only [fusionColl_translateMember, latticeShift_latticeShift]
  have : x + z - (z + w) = x - w := by abel
  rw [this]
  abel

/-- The covariant collection (`exists_covariant_fusionCollection`), given the conclusion of
`exists_fusion_approximants_route` as the hypothesis `hH`. -/
theorem exists_covariant_fusionCollection_route_of_approximants (P : Measure Config)
    [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} {Ga Gb : Config → Vertex → Ray}
    (hGa : IsCanonicalFamily P Ga a) (hGb : IsCanonicalFamily P Gb b)
    (hH : ∃ H : Config → ℕ → Vertex → Ray, (∀ k x j, Measurable fun ω => H ω k x j) ∧
      ∀ᵐ ω ∂P, (∃ x g, Interior Ga Gb ω x g) →
        (∀ k, IsAllRootFamily ω (H ω k) ∧ ∀ x, H ω k x ∈ gapRays Ga Gb ω x) ∧
        ∀ v : Vertex, ∀ h ∈ gapRays Ga Gb ω v, ∀ (n : ℕ) (Fs : Finset Vertex) (ε : ℝ), 0 < ε →
          ∃ k, (∀ j ≤ n, H ω k v j = h j) ∧ ∀ z ∈ Fs, ∀ (hH : H ω k v ∈ rays ω v) (hh : h ∈ rays ω v),
            |rayBusemann ω (H ω k v) v z hH - rayBusemann ω h v z hh| < ε) :
    ∃ F : Config → ℕ → Vertex → Ray, (∀ i x k, Measurable fun ω => F ω i x k) ∧
      (∀ z : Vertex, ∃ π : ℕ ≃ ℕ, ∀ ω i x, F (latticeShift z ω) i x = fun k => F ω (π i) (x + z) k - z) ∧
      ∀ᵐ ω ∂P, (∃ x g, Interior Ga Gb ω x g) →
        (∀ i, IsAllRootFamily ω (F ω i) ∧ ∀ x, F ω i x ∈ gapRays Ga Gb ω x) ∧
        ∀ v : Vertex, ∀ h ∈ gapRays Ga Gb ω v, ∀ (n : ℕ) (Fs : Finset Vertex) (ε : ℝ), 0 < ε →
          ∃ i, (∀ k ≤ n, F ω i v k = h k) ∧ ∀ z ∈ Fs, ∀ (hF : F ω i v ∈ rays ω v) (hh : h ∈ rays ω v),
            |rayBusemann ω (F ω i v) v z hF - rayBusemann ω h v z hh| < ε := by
  obtain ⟨H, hHm, hHae⟩ := hH
  let e : ℕ × Vertex ≃ ℕ := Denumerable.eqv (ℕ × Vertex)
  refine ⟨fun ω i x => fusionColl_translateMember H (e.symm i) ω x, fun i x k => ?_, fun z => ?_, ?_⟩
  · exact fusionColl_measurable_translateMember hHm (e.symm i) x k
  · refine ⟨e.symm.trans ((Equiv.prodCongr (Equiv.refl ℕ) (Equiv.addLeft z)).trans e), fun ω i x => ?_⟩
    obtain ⟨⟨k, w⟩, rfl⟩ := e.surjective i
    simp only [Equiv.symm_apply_apply, Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.coe_refl,
      Equiv.coe_addLeft, Prod.map_apply, id_eq]
    exact fusionColl_translateMember_cov H k w z ω x
  · -- almost sure facts
    have hall : ∀ᵐ ω ∂P, ∀ w : Vertex, ((∃ x g, Interior Ga Gb (latticeShift w ω) x g) →
        (∀ k, IsAllRootFamily (latticeShift w ω) (H (latticeShift w ω) k) ∧
          ∀ x, H (latticeShift w ω) k x ∈ gapRays Ga Gb (latticeShift w ω) x) ∧
        ∀ v : Vertex, ∀ h ∈ gapRays Ga Gb (latticeShift w ω) v, ∀ (n : ℕ) (Fs : Finset Vertex)
          (ε : ℝ), 0 < ε → ∃ k, (∀ j ≤ n, H (latticeShift w ω) k v j = h j) ∧ ∀ z ∈ Fs,
            ∀ (hH : H (latticeShift w ω) k v ∈ rays (latticeShift w ω) v)
              (hh : h ∈ rays (latticeShift w ω) v),
              |rayBusemann (latticeShift w ω) (H (latticeShift w ω) k v) v z hH -
                rayBusemann (latticeShift w ω) h v z hh| < ε) := by
      rw [ae_all_iff]
      intro w
      exact (hP.ergodic.1 w).quasiMeasurePreserving.ae hHae
    filter_upwards [hall, PartB.GapSetAux.ae_gapRayClass_covariant P hP hGa hGb] with ω hω hcov
    intro hint
    -- the shifted environments contain an interior ray as well
    have hint' : ∀ w : Vertex, ∃ x g, Interior Ga Gb (latticeShift w ω) x g := by
      intro w
      obtain ⟨x, g, hg⟩ := hint
      obtain ⟨h0, hgc⟩ := fusionColl_interior_iff_gapRayClass.1 hg
      refine ⟨x - w, fun n => g n - w, fusionColl_interior_iff_gapRayClass.2 ⟨by simp [h0], ?_⟩⟩
      rw [hcov w]
      simpa using hgc
    -- covariance of the interior class
    have hgap : ∀ (w x : Vertex) (g : Ray), g ∈ gapRays Ga Gb (latticeShift w ω) x →
        (fun j => g j + w) ∈ gapRays Ga Gb ω (x + w) := by
      intro w x g hg
      obtain ⟨h0, hgc⟩ := fusionColl_interior_iff_gapRayClass.1 hg
      exact fusionColl_interior_iff_gapRayClass.2 ⟨by simp [h0], (hcov w g).1 hgc⟩
    refine ⟨fun i => ?_, fun v h hh n Fs ε hε => ?_⟩
    · obtain ⟨⟨k, w⟩, rfl⟩ := e.surjective i
      simp only [Equiv.symm_apply_apply]
      obtain ⟨hfam, hmem⟩ := (hω w (hint' w)).1 k
      have hdef : ∀ x, fusionColl_translateMember H (k, w) ω x =
          fun j => H (latticeShift w ω) k (x - w) j + w := fun x => rfl
      refine ⟨⟨fun x => ?_, fun x y => ?_⟩, fun x => ?_⟩
      · have h2 := (PartB.Ideal.mem_rays_latticeShift_iff w ω (x - w) _).1 (hfam.1 (x - w))
        rw [sub_add_cancel] at h2
        show fusionColl_translateMember H (k, w) ω x ∈ rays ω x
        rw [hdef]; exact h2
      · show Coalesce (fusionColl_translateMember H (k, w) ω x) (fusionColl_translateMember H (k, w) ω y)
        rw [hdef, hdef]
        exact (fusionColl_coalesce_add_iff w).2 (hfam.2 (x - w) (y - w))
      · have h2 := hgap w (x - w) _ (hmem (x - w))
        rw [sub_add_cancel] at h2
        show fusionColl_translateMember H (k, w) ω x ∈ gapRays Ga Gb ω x
        rw [hdef]; exact h2
    · have h0 := hω 0 (hint' 0)
      simp only [latticeShift_zero] at h0
      obtain ⟨k, hk1, hk2⟩ := h0.2 v h hh n Fs ε hε
      refine ⟨e (k, 0), ?_, ?_⟩
      · intro j hj
        simp only [Equiv.symm_apply_apply, fusionColl_translateMember_zero]
        exact hk1 j hj
      · intro z hz hF hh'
        have := hk2 z hz (by simpa [fusionColl_translateMember_zero] using hF) hh'
        simp only [Equiv.symm_apply_apply, fusionColl_translateMember_zero] at hF ⊢
        exact this

end AhlbergHoffman.A2.PartE
