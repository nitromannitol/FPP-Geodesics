/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartE.Route.T2GraphBase
public import AhlbergHoffman.A2.PartE.Route.VariationCov
public import AhlbergHoffman.A2.PartB.GapSetAux.B10Cov
public import AhlbergHoffman.A2.PartA.TheoremC.SublevelAuxShift
public import AhlbergHoffman.A2.Shape.Basic

/-!
# Covariance of `𝓘_u^*(x; ω)` and of the first-neighbour field

First step of the proof of the interior-graph proposition ("covariant by construction").

* `t2Graph_tightInterval_covariant_iff`: at an environment `ω` where `T2GraphGood` holds at `ω` and at `θ_z ω`, the
  parameter match of the covariance clause of the parametrization lemma holds (`ae_rParam_tau_match_route`: a selected ray `σ_m(θ_z ω) = σ_n(ω) - z`
  has the parameter `r_z(τ_n(ω))`), the coordinates are covariant and the members are covariant up to the bijection
  `π`: `γ ∈ 𝓘_{r_z(u)}^*(x; θ_z ω)` iff `γ + z ∈ 𝓘_u^*(x + z; ω)`. The selected rays of `θ_z ω` are the translates of
  those of `ω` (`IsVarParam.covariant_rays`), `r_z` is strictly increasing on `[0, 𝔏(ω)]`, so applicability is
  transported (with the index `π i`); the end order is translation invariant (`endsCCW_shift_iff`) and the cut ray
  `G_a(x)` of `θ_z ω` is `G_a(x + z) - z`; `b_{r_z u}(θ_z ω) = b_u(ω)(· + z, · + z)` and `T` is covariant.
* `ae_tightInterval_covariant_route`: the almost sure form.
* `t2Graph_istarArrow_covariant`: the first neighbours agree (`firstNeighbour` depends only on the set of first
  steps), and `t2Graph_rParam_mem_domain`: `r_z` maps `K(ω) ∩ (0, 𝔏(ω))` into `K(θ_z ω) ∩ (0, 𝔏(θ_z ω))`
  (`ae_nodes_covariant_route`, and `r_z(𝔏(ω)) = 𝔏(θ_z ω)`); both are used for the covariance clause of the existence of the contour graph.
-/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology

namespace AhlbergHoffman.A2.PartE

open PartB.CornerFlux PartB.CornerFlux.Contour PartD

section Pointwise

variable {Ga Gb : Config → Vertex → Ray} {D : VarData} {F : Config → ℕ → Vertex → Ray} {ω : Config}

/-- Covariance of `𝓘_u^*` at one environment: `γ ∈ 𝓘_{r_z(u)}^*(x; θ_z ω)` iff `γ + z ∈ 𝓘_u^*(x + z; ω)`. -/
theorem t2Graph_tightInterval_covariant_iff (hω : T2GraphGood Ga Gb D F ω) {z : Vertex}
    (hω' : T2GraphGood Ga Gb D F (latticeShift z ω))
    (hcr : range (fun n k => D.σ (latticeShift z ω) n k + z) = range (D.σ ω))
    (hmatch : ∀ n m : ℕ, (fun k => D.σ (latticeShift z ω) m k + z) = D.σ ω n →
      rParam D.L D.b ω z (D.τ ω n) = D.τ (latticeShift z ω) m)
    (hcoord : ∀ t ∈ Icc 0 (D.L ω), ∀ x y : Vertex,
      D.b (latticeShift z ω) (rParam D.L D.b ω z t) x y = D.b ω t (x + z) (y + z))
    {π : ℕ ≃ ℕ} (hπ : ∀ i x, F (latticeShift z ω) i x = fun k => F ω (π i) (x + z) k - z)
    {u : ℝ} (hu : u ∈ Icc 0 (D.L ω)) (x : Vertex) (γ : Ray) :
    γ ∈ tightInterval Ga D F (latticeShift z ω) (rParam D.L D.b ω z u) x ↔
      (fun k => γ k + z) ∈ tightInterval Ga D F ω u (x + z) := by
  set θ := latticeShift z ω with hθdef
  have hmono : StrictMonoOn (rParam D.L D.b ω z) (Icc 0 (D.L ω)) :=
    nearestParams_strictMonoOn_rParam hω.path z
  have htau : ∀ n, D.τ ω n ∈ Icc 0 (D.L ω) := fun n =>
    hω.path.params_bounded (subset_closure (mem_range_self n))
  have hcut : (fun k => Ga θ x k + z) = Ga ω (x + z) := by
    rw [hω.Ga_fam.2.2 z x]; funext k; simp
  have hord : ∀ g h : Ray, g ∈ rays θ (g 0) → h ∈ rays θ (h 0) →
      (EndsLE (Ga θ x) g h ↔ EndsLE (Ga ω (x + z)) (fun k => g k + z) (fun k => h k + z)) := by
    intro g h hg hh
    rw [← hcut]
    unfold EndsLE
    rw [PartB.B10.coalesce_add_iff, PartB.B10.coalesce_add_iff,
      PartB.B10.endsCCW_shift_iff hω'.metric (hω'.Ga_self x) hg hh]
  have hFadd : ∀ i y, (fun k => F θ i y k + z) = F ω (π i) (y + z) := by
    intro i y; rw [hπ i y]; funext k; simp
  have hFr : ∀ i, F θ i x ∈ rays θ (F θ i x 0) := fun i => rayArcs_mem_rays_self (hω'.F_rays i x)
  have hσr : ∀ m, D.σ θ m ∈ rays θ (D.σ θ m 0) := fun m => (hω'.path.selected_interior m).2.1
  have hofs : ∀ m, ∃ n, rParam D.L D.b ω z (D.τ ω n) = D.τ θ m ∧ (fun k => D.σ θ m k + z) = D.σ ω n := by
    intro m
    have hmem : (fun k => D.σ θ m k + z) ∈ range (D.σ ω) := by
      rw [← hcr]; exact ⟨m, rfl⟩
    obtain ⟨n, hn⟩ := hmem
    exact ⟨n, hmatch n m hn.symm, hn.symm⟩
  have htos : ∀ n, ∃ m, rParam D.L D.b ω z (D.τ ω n) = D.τ θ m ∧ (fun k => D.σ θ m k + z) = D.σ ω n := by
    intro n
    have hmem : D.σ ω n ∈ range (fun n k => D.σ θ n k + z) := by
      rw [hcr]; exact ⟨n, rfl⟩
    obtain ⟨m, hm⟩ := hmem
    exact ⟨m, hmatch n m hm, hm⟩
  have hlow : ∀ i, LowerApplicable Ga D F θ (rParam D.L D.b ω z u) x i ↔
      LowerApplicable Ga D F ω u (x + z) (π i) := by
    intro i
    constructor
    · rintro ⟨m, hmτ, hme⟩
      obtain ⟨n, h1, h2⟩ := hofs m
      refine ⟨n, ?_, ?_⟩
      · rw [← h1] at hmτ
        exact (hmono.lt_iff_lt (htau n) hu).1 hmτ
      · have h3 := (hord _ _ (hFr i) (hσr m)).1 hme
        rwa [hFadd i x, h2] at h3
    · rintro ⟨n, hnτ, hne⟩
      obtain ⟨m, h1, h2⟩ := htos n
      refine ⟨m, ?_, ?_⟩
      · rw [← h1]
        exact (hmono.lt_iff_lt (htau n) hu).2 hnτ
      · refine (hord _ _ (hFr i) (hσr m)).2 ?_
        rwa [hFadd i x, h2]
  have hup : ∀ i, UpperApplicable Ga D F θ (rParam D.L D.b ω z u) x i ↔
      UpperApplicable Ga D F ω u (x + z) (π i) := by
    intro i
    constructor
    · rintro ⟨m, hmτ, hme⟩
      obtain ⟨n, h1, h2⟩ := hofs m
      refine ⟨n, ?_, ?_⟩
      · rw [← h1] at hmτ
        exact (hmono.lt_iff_lt hu (htau n)).1 hmτ
      · have h3 := (hord _ _ (hσr m) (hFr i)).1 hme
        rwa [hFadd i x, h2] at h3
    · rintro ⟨n, hnτ, hne⟩
      obtain ⟨m, h1, h2⟩ := htos n
      refine ⟨m, ?_, ?_⟩
      · rw [← h1]
        exact (hmono.lt_iff_lt hu (htau n)).2 hnτ
      · refine (hord _ _ (hσr m) (hFr i)).2 ?_
        rwa [hFadd i x, h2]
  have htight : TightFor θ (D.b θ (rParam D.L D.b ω z u)) γ ↔ TightFor ω (D.b ω u) (fun k => γ k + z) := by
    unfold TightFor
    refine and_congr PartA.theoremC_mem_rays_latticeShift_iff (forall_congr' fun k => ?_)
    rw [hcoord u hu, hθdef, passageTime_latticeShift]
  by_cases hγ : γ ∈ rays θ (γ 0)
  swap
  · exact iff_of_false (fun h => hγ h.2.1.1)
      (fun h => hγ (PartA.theoremC_mem_rays_latticeShift_iff.2 h.2.1.1))
  refine and_congr (add_left_inj z).symm (and_congr htight (and_congr ?_ ?_))
  · constructor
    · intro H j hj
      obtain ⟨i, rfl⟩ := π.surjective j
      have h2 := (hord _ _ (hFr i) hγ).1 (H i ((hlow i).2 hj))
      rwa [hFadd i x] at h2
    · intro H i hi
      have h2 := H (π i) ((hlow i).1 hi)
      rw [← hFadd i x] at h2
      exact (hord _ _ (hFr i) hγ).2 h2
  · constructor
    · intro H j hj
      obtain ⟨i, rfl⟩ := π.surjective j
      have h2 := (hord _ _ hγ (hFr i)).1 (H i ((hup i).2 hj))
      rwa [hFadd i x] at h2
    · intro H i hi
      have h2 := H (π i) ((hup i).1 hi)
      rw [← hFadd i x] at h2
      exact (hord _ _ hγ (hFr i)).2 h2

/-- Covariance of `𝓘_u^*` at one environment, in the image form. -/
theorem t2Graph_tightInterval_covariant (hω : T2GraphGood Ga Gb D F ω) {z : Vertex}
    (hω' : T2GraphGood Ga Gb D F (latticeShift z ω))
    (hcr : range (fun n k => D.σ (latticeShift z ω) n k + z) = range (D.σ ω))
    (hmatch : ∀ n m : ℕ, (fun k => D.σ (latticeShift z ω) m k + z) = D.σ ω n →
      rParam D.L D.b ω z (D.τ ω n) = D.τ (latticeShift z ω) m)
    (hcoord : ∀ t ∈ Icc 0 (D.L ω), ∀ x y : Vertex,
      D.b (latticeShift z ω) (rParam D.L D.b ω z t) x y = D.b ω t (x + z) (y + z))
    {π : ℕ ≃ ℕ} (hπ : ∀ i x, F (latticeShift z ω) i x = fun k => F ω (π i) (x + z) k - z)
    {u : ℝ} (hu : u ∈ Icc 0 (D.L ω)) (x : Vertex) :
    tightInterval Ga D F (latticeShift z ω) (rParam D.L D.b ω z u) x =
      (fun γ : Ray => fun k => γ k - z) '' tightInterval Ga D F ω u (x + z) := by
  ext γ
  have key := t2Graph_tightInterval_covariant_iff hω hω' hcr hmatch hcoord hπ hu x
  constructor
  · intro hγ
    refine ⟨fun k => γ k + z, (key γ).1 hγ, ?_⟩
    funext k
    simp
  · rintro ⟨γ', hγ', rfl⟩
    refine (key _).2 ?_
    convert hγ' using 1
    funext k
    simp

/-- The first neighbour depends only on which first steps occur. -/
theorem t2Graph_firstNeighbour_congr {T T' : Set Ray} {x y : Vertex}
    (h : ∀ d : Fin 4, (∃ γ ∈ T, γ 1 = x + unitStep d) ↔ (∃ γ ∈ T', γ 1 = y + unitStep d)) :
    firstNeighbour T x = firstNeighbour T' y := by
  classical
  by_cases hx : ∃ d : Fin 4, ∃ γ ∈ T, γ 1 = x + unitStep d
  · have hy : ∃ d : Fin 4, ∃ γ ∈ T', γ 1 = y + unitStep d := by
      obtain ⟨d, hd⟩ := hx
      exact ⟨d, (h d).1 hd⟩
    unfold firstNeighbour
    rw [dite_eq_left hx, dite_eq_left hy]
    refine le_antisymm (Finset.min'_le _ _ ?_) (Finset.min'_le _ _ ?_)
    · have := Finset.min'_mem (Finset.univ.filter fun d : Fin 4 => ∃ γ ∈ T', γ 1 = y + unitStep d)
        (by obtain ⟨d, hd⟩ := hy; exact ⟨d, by simpa using hd⟩)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this ⊢
      exact (h _).2 this
    · have := Finset.min'_mem (Finset.univ.filter fun d : Fin 4 => ∃ γ ∈ T, γ 1 = x + unitStep d)
        (by obtain ⟨d, hd⟩ := hx; exact ⟨d, by simpa using hd⟩)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this ⊢
      exact (h _).1 this
  · have hy : ¬ ∃ d : Fin 4, ∃ γ ∈ T', γ 1 = y + unitStep d := fun ⟨d, hd⟩ => hx ⟨d, (h d).2 hd⟩
    unfold firstNeighbour
    rw [dite_eq_right hx, dite_eq_right hy]

/-- Covariance of the arrow field `istarArrow` at one environment. -/
theorem t2Graph_istarArrow_covariant (hω : T2GraphGood Ga Gb D F ω) {z : Vertex}
    (hω' : T2GraphGood Ga Gb D F (latticeShift z ω))
    (hcr : range (fun n k => D.σ (latticeShift z ω) n k + z) = range (D.σ ω))
    (hmatch : ∀ n m : ℕ, (fun k => D.σ (latticeShift z ω) m k + z) = D.σ ω n →
      rParam D.L D.b ω z (D.τ ω n) = D.τ (latticeShift z ω) m)
    (hcoord : ∀ t ∈ Icc 0 (D.L ω), ∀ x y : Vertex,
      D.b (latticeShift z ω) (rParam D.L D.b ω z t) x y = D.b ω t (x + z) (y + z))
    {π : ℕ ≃ ℕ} (hπ : ∀ i x, F (latticeShift z ω) i x = fun k => F ω (π i) (x + z) k - z)
    {u : ℝ} (hu : u ∈ Icc 0 (D.L ω)) (x : Vertex) :
    istarArrow Ga D F (latticeShift z ω) (rParam D.L D.b ω z u) x = istarArrow Ga D F ω u (x + z) := by
  have key := t2Graph_tightInterval_covariant_iff hω hω' hcr hmatch hcoord hπ hu x
  unfold istarArrow
  refine t2Graph_firstNeighbour_congr fun d => ?_
  constructor
  · rintro ⟨γ, hγ, h1⟩
    refine ⟨fun k => γ k + z, (key γ).1 hγ, ?_⟩
    simp only [h1]
    abel
  · rintro ⟨γ', hγ', h1⟩
    have hc : (fun k => (fun k => γ' k - z) k + z) = γ' := by funext k; simp
    refine ⟨fun k => γ' k - z, ?_, ?_⟩
    · rw [key, hc]
      exact hγ'
    · simp only [h1]
      abel

/-- `r_z` maps `K(ω) ∩ (0, 𝔏(ω))` into `K(θ_z ω) ∩ (0, 𝔏(θ_z ω))`. -/
theorem t2Graph_rParam_mem_domain (hω : T2GraphGood Ga Gb D F ω) {z : Vertex}
    (hnodes : rParam D.L D.b ω z '' D.nodes ω = D.nodes (latticeShift z ω))
    (hlen : rParam D.L D.b ω z (D.L ω) = D.L (latticeShift z ω)) {u : ℝ}
    (hu : u ∈ D.nodes ω ∩ Ioo 0 (D.L ω)) :
    rParam D.L D.b ω z u ∈ D.nodes (latticeShift z ω) ∩ Ioo 0 (D.L (latticeShift z ω)) := by
  have hmono : StrictMonoOn (rParam D.L D.b ω z) (Icc 0 (D.L ω)) :=
    nearestParams_strictMonoOn_rParam hω.path z
  have hLpos : 0 < D.L ω := hω.path.length_pos
  have h0I : (0 : ℝ) ∈ Icc 0 (D.L ω) := ⟨le_rfl, hLpos.le⟩
  have hLI : D.L ω ∈ Icc 0 (D.L ω) := ⟨hLpos.le, le_rfl⟩
  have huI : u ∈ Icc 0 (D.L ω) := ⟨hu.2.1.le, hu.2.2.le⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [← hnodes]
    exact mem_image_of_mem _ hu.1
  · have := hmono h0I huI hu.2.1
    rwa [rParam_zero] at this
  · have := hmono huI hLI hu.2.2
    rwa [hlen] at this

end Pointwise

/-- Almost surely, `𝓘_{r_z(u)}^*(x; θ_z ω) = 𝓘_u^*(x + z; ω) - z` for every `u ∈ K(ω) ∩ (0, 𝔏(ω))` and every
`x`. -/
theorem ae_tightInterval_covariant_route (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Ga Gb : Config → Vertex → Ray}
    (hGa : IsCanonicalFamily P Ga a) (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {F : Config → ℕ → Vertex → Ray}
    (hF : IsFusionCollection P Ga Gb F) (z : Vertex) :
    ∀ᵐ ω ∂P, ∀ u ∈ D.nodes ω ∩ Ioo 0 (D.L ω), ∀ x : Vertex,
      tightInterval Ga D F (latticeShift z ω) (rParam D.L D.b ω z u) x =
        (fun γ : Ray => fun k => γ k - z) '' tightInterval Ga D F ω u (x + z) := by
  obtain ⟨π, hπ⟩ := hF.2.1 z
  have hgood := ae_t2GraphGood P hP hab hGa hGb hD hF
  have hgood' : ∀ᵐ ω ∂P, T2GraphGood Ga Gb D F (latticeShift z ω) :=
    (hP.ergodic.1 z).quasiMeasurePreserving.ae hgood
  filter_upwards [hgood, hgood', ae_rParam_tau_match_route P hP hGa hGb hD z,
    hD.family.coordinate_covariant z] with ω hω hω' hmatch hcoord u hu x
  exact t2Graph_tightInterval_covariant hω hω' (hD.covariant_rays z ω) hmatch hcoord (hπ ω)
    ⟨hu.2.1.le, hu.2.2.le⟩ x

end AhlbergHoffman.A2.PartE
