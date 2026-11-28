/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.PalmSystem.Q0AcMeasurable
public import AhlbergHoffman.A2.PartF.Route.JumpDiverge.TInt2Recurrence

/-!
# Measurable lattice displacements

The neighbor characterization of ordered sites gives measurable fibers.
Covariance then extends measurability to every site index.
-/

@[expose] public section
open MeasureTheory Filter Set
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace JumpDivergeAux

/-- The two neighboring original Palm sites are a.e. measurable. -/
theorem aemeasurable_palm_neighbors (hF500 : Stmt.F500) (hF503 : Stmt.F503)
    (hF506 : Stmt.F506) (hF508 : Stmt.F508) :
∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {t₀ δ₀ γ : ℝ}
    (_ : IsA2Constants P t₀ δ₀ γ) (H₀ : ℕ) (_ : 1 ≤ H₀)
    (_ : 0 < P (heavyEventA μ C J t₀ (H₀ : ℝ) 0))
    {X : Config → Slope → ℤ → Vertex} (_ : IsSiteData μ C J t₀ (H₀ : ℝ) X)
    {R : Config × Slope → Config × Slope} (_ : IsPalmInverse P μ C J t₀ (H₀ : ℝ) X R)
    {Q₀ : Measure (Config × Slope)} (_ : IsPalmMeasure P μ C J t₀ (H₀ : ℝ) Q₀),
    ∀ n : ℤ, n = 1 ∨ n = -1 → AEMeasurable (fun z : Config × Slope => X z.1 z.2 n) Q₀ := by
  classical
  intro P _ hP μ hμ Q hQ C hC J hJ t₀ δ₀ γ hc H₀ hH₀ hA X hX R hR Q₀ hQ₀
  obtain ⟨Ω, hΩ, hΩae, hspace⟩ := hF503 P hP hμ hQ hC hJ hc H₀ hH₀
  obtain ⟨_, hsupp, _, _, _, _, hac⟩ := hF506 P hP hμ hQ hC hJ hc H₀ hH₀ hA hQ₀
  have lift_ae {p : Config → Prop} (h : ∀ᵐ ω ∂P, p ω) : ∀ᵐ z ∂Q₀, p z.1 :=
    ae_of_ae_map measurable_fst.aemeasurable (hac.ae_le h)
  have hΩshift : ∀ᵐ ω ∂P, ∀ y : Vertex, latticeShift y ω ∈ Ω := by
    apply ae_all_iff.mpr
    intro y
    have hm : MeasurePreserving (latticeShift y) P P := by
      rw [latticeShift_eq_shift]
      exact hP.ergodic.1.measurePreserving_shift y
    exact hm.quasiMeasurePreserving.ae hΩae
  obtain ⟨hheavy, hcov⟩ := hF500 P hP hμ hQ hC hJ (t₀ := t₀)
  let E : Vertex → Set (Config × Slope) := fun y =>
    {z | y ∈ horizLattice (H₀ : ℝ) ∧ latticeShift y z.1 ∈ Ω ∧
      (latticeShift y z.1, z.2) ∈ palmSpace μ C J t₀ (H₀ : ℝ)}
  have hEm (y : Vertex) : MeasurableSet (E y) := by
    have hf : Measurable (fun z : Config × Slope => (latticeShift y z.1, z.2)) :=
      ((measurable_latticeShift y).comp measurable_fst).prodMk measurable_snd
    exact (MeasurableSet.const _).inter (hspace.preimage hf)
  have hE : ∀ᵐ z ∂Q₀, ∀ y : Vertex,
      z ∈ E y ↔ y ∈ horizontalSet μ C J t₀ (H₀ : ℝ) 0 z.2 z.1 := by
    filter_upwards [lift_ae hΩshift, lift_ae hcov] with z hΩz hcz y
    change (y ∈ horizLattice (H₀ : ℝ) ∧ _ ∧ _) ↔ _
    constructor
    · rintro ⟨hy, _, hmem⟩
      exact ⟨by simpa only [sub_zero] using hy,
        (hcz (H₀ : ℝ) y).1.mpr hmem.2.1,
        by rw [← hheavy]; exact hmem.2.2⟩
    · rintro ⟨hy, ha, hρ⟩
      refine ⟨by simpa only [sub_zero] using hy, hΩz y, ?_⟩
      exact ⟨hρ.1, (hcz (H₀ : ℝ) y).1.mp ha, by rw [hheavy]; exact hρ⟩
  have henum : ∀ᵐ z ∂Q₀, IsOrderedEnumeration
      (horizontalSet μ C J t₀ (H₀ : ℝ) 0 z.2 z.1) (X z.1 z.2) := by
    filter_upwards [lift_ae (hF508 P hP hμ hQ hC hJ hc H₀ hH₀ hX),
      (show ∀ᵐ z ∂Q₀, z ∈ palmSpace μ C J t₀ (H₀ : ℝ) from ae_iff.mpr hsupp)] with z hz hmem
    exact hz z.2 hmem
  have hm (n : ℤ) (hn : n = 1 ∨ n = -1) :
      AEMeasurable (fun z : Config × Slope => X z.1 z.2 n) Q₀ := by
    apply PalmSystemAux.aemeasurable_of_nullMeasurable_fibers
    intro a
    let F : Set (Config × Slope) := E a ∩
      {z | (if n = 1 then 0 < a.1 else a.1 < 0) ∧ ∀ b : Vertex,
        z ∈ E b → ¬ (if n = 1 then 0 < b.1 ∧ b.1 < a.1 else a.1 < b.1 ∧ b.1 < 0)}
    have hFm : MeasurableSet F := by
      apply (hEm a).inter
      apply (MeasurableSet.const _).inter
      have hh := MeasurableSet.iInter fun b : Vertex => (hEm b).compl.union
        (MeasurableSet.const (α := Config × Slope)
          (¬ (if n = 1 then 0 < b.1 ∧ b.1 < a.1 else a.1 < b.1 ∧ b.1 < 0)))
      have heq : {z : Config × Slope | ∀ b : Vertex, z ∈ E b →
          ¬ (if n = 1 then 0 < b.1 ∧ b.1 < a.1 else a.1 < b.1 ∧ b.1 < 0)} =
          ⋂ b : Vertex, (E b)ᶜ ∪ {z : Config × Slope |
            ¬ (if n = 1 then 0 < b.1 ∧ b.1 < a.1 else a.1 < b.1 ∧ b.1 < 0)} := by
        ext z
        simp only [mem_ofPred_eq, mem_iInter, mem_union, mem_compl_iff, imp_iff_not_or]
      exact (congrArg (fun s : Set (Config × Slope) => MeasurableSet s) heq).mpr hh
    apply hFm.nullMeasurableSet.congr
    filter_upwards [hE, henum] with z hEz henz
    apply propext
    simpa only [F, mem_preimage, mem_inter_iff, mem_ofPred_eq, hEz, mem_singleton_iff] using
      (PalmSystemAux.orderedEnumeration_neighbor_iff henz n hn a).symm
  exact hm


/-- Composition with every iterate of an a.e. measure preserving map is a.e. measurable. -/
theorem aemeasurable_comp_iterate {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {ν : Measure α} {T : α → α} (hT : AEMeasurable T ν)
    (hmap : Measure.map T ν = ν) {f : α → β} (hf : AEMeasurable f ν) (n : ℕ) :
    AEMeasurable (fun x => f (T^[n] x)) ν := by
  have hmk : MeasurePreserving (hT.mk T) ν ν :=
    ⟨hT.measurable_mk, (Measure.map_congr hT.ae_eq_mk).symm.trans hmap⟩
  apply (hf.comp_quasiMeasurePreserving (hmk.iterate n).quasiMeasurePreserving).congr
  filter_upwards [ae_iterate_eq_mk hT hmap] with x hx
  exact congrArg f (hx n).symm

/-- Negative integer iterates are the iterates of the specified inverse. -/
theorem zIter_neg_natCast_eq {α : Type*} (T R : α → α) (n : ℕ) (z : α) :
    zIter T R (-(n : ℤ)) z = R^[n] z := by
  cases n <;> rfl

/-- Every original Palm site has an a.e. measurable displacement. -/
theorem aemeasurable_palm_sites (hF500 : Stmt.F500) (hF503 : Stmt.F503)
    (hF506 : Stmt.F506) (hF508 : Stmt.F508) (hF509 : Stmt.F509)
    (hF511 : Stmt.F511) (hF512 : Stmt.F512) (hF513 : Stmt.F513) :
∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {t₀ δ₀ γ : ℝ}
    (_ : IsA2Constants P t₀ δ₀ γ) (H₀ : ℕ) (_ : 1 ≤ H₀)
    (_ : 0 < P (heavyEventA μ C J t₀ (H₀ : ℝ) 0))
    {X : Config → Slope → ℤ → Vertex} (_ : IsSiteData μ C J t₀ (H₀ : ℝ) X)
    {R : Config × Slope → Config × Slope} (_ : IsPalmInverse P μ C J t₀ (H₀ : ℝ) X R)
    {Q₀ : Measure (Config × Slope)} (_ : IsPalmMeasure P μ C J t₀ (H₀ : ℝ) Q₀),
    ∀ n : ℤ, AEMeasurable (fun z : Config × Slope => X z.1 z.2 n) Q₀ := by
  intro P _ hP μ hμ Q hQ C hC J hJ t₀ δ₀ γ hc H₀ hH₀ hA X hX R hR Q₀ hQ₀
  obtain ⟨_, hsupp, _, _, _, _, hac⟩ := hF506 P hP hμ hQ hC hJ hc H₀ hH₀ hA hQ₀
  have lift_ae {p : Config → Prop} (h : ∀ᵐ ω ∂P, p ω) : ∀ᵐ z ∂Q₀, p z.1 :=
    ae_of_ae_map measurable_fst.aemeasurable (hac.ae_le h)
  have hs : ∀ᵐ z ∂Q₀, z ∈ palmSpace μ C J t₀ (H₀ : ℝ) := ae_iff.2 hsupp
  have hneighbor := aemeasurable_palm_neighbors hF500 hF503 hF506 hF508
    P hP hμ hQ hC hJ hc H₀ hH₀ hA hX hR hQ₀
  obtain ⟨hT, hRm⟩ := hF512 P hP hμ hQ hC hJ hc H₀ hH₀ hA hX hR hQ₀
  obtain ⟨hTm, hRmap⟩ := hF513 P hP hμ hQ hC hJ hc H₀ hH₀ hA hX hR hQ₀
  have hz : AEMeasurable (fun z : Config × Slope => X z.1 z.2 0) Q₀ := by
    apply (aemeasurable_const (b := (0 : Vertex))).congr
    filter_upwards [hs, lift_ae (hF508 P hP hμ hQ hC hJ hc H₀ hH₀ hX)] with z hs hz
    exact (hz z.2 hs).1.symm
  have hstep : ∀ᵐ z ∂Q₀, ∀ m k : ℤ,
      X (zIter (siteShift X) R m z).1 (zIter (siteShift X) R m z).2 k =
        X z.1 z.2 (m + k) - X z.1 z.2 m := by
    filter_upwards [hs, lift_ae (hF509 P hP hμ hQ hC hJ hc H₀ hH₀ hX),
      lift_ae (hF511 P hP hμ hQ hC hJ hc H₀ hH₀ hX hR)] with z hs hc hi m k
    rw [hi z.2 hs m]
    exact (hc z.2 hs m).2 k
  have hpos (n : ℕ) : AEMeasurable (fun z : Config × Slope => X z.1 z.2 (n : ℤ)) Q₀ := by
    induction n with
    | zero => exact hz
    | succ n ih =>
      apply ((aemeasurable_comp_iterate hT hTm (hneighbor 1 (Or.inl rfl)) n).add ih).congr
      filter_upwards [hstep] with z hz
      have h := hz (n : ℤ) 1
      rw [zIter_natCast] at h
      change X ((siteShift X)^[n] z).1 ((siteShift X)^[n] z).2 1 + X z.1 z.2 (n : ℤ) =
        X z.1 z.2 ((n + 1 : ℕ) : ℤ)
      rw [h, sub_add_cancel]
      congr 1
  have hneg (n : ℕ) : AEMeasurable (fun z : Config × Slope => X z.1 z.2 (-(n : ℤ))) Q₀ := by
    induction n with
    | zero => exact hz
    | succ n ih =>
      apply ((aemeasurable_comp_iterate hRm hRmap (hneighbor (-1) (Or.inr rfl)) n).add ih).congr
      filter_upwards [hstep] with z hz
      have h := hz (-(n : ℤ)) (-1)
      rw [zIter_neg_natCast_eq] at h
      change X (R^[n] z).1 (R^[n] z).2 (-1) + X z.1 z.2 (-(n : ℤ)) =
        X z.1 z.2 (-((n + 1 : ℕ) : ℤ))
      rw [h, sub_add_cancel]
      congr 1
      omega
  intro n
  cases n with
  | ofNat n => exact hpos n
  | negSucc n => exact hneg (n + 1)


/-- Null measurable sets pull back along all iterates of an a.e. invariant map. -/
theorem nullMeasurable_iterate_preimage {α : Type*} [MeasurableSpace α]
    {ν : Measure α} {T : α → α} (hT : AEMeasurable T ν)
    (hmap : Measure.map T ν = ν) {U : Set α} (hU : NullMeasurableSet U ν) (n : ℕ) :
    NullMeasurableSet {z | T^[n] z ∈ U} ν := by
  have hmk : MeasurePreserving (hT.mk T) ν ν :=
    ⟨hT.measurable_mk, (Measure.map_congr hT.ae_eq_mk).symm.trans hmap⟩
  apply (hU.preimage (hmk.iterate n).quasiMeasurePreserving).congr
  filter_upwards [ae_iterate_eq_mk hT hmap] with z hz
  exact congrArg (fun x => x ∈ U) (hz n).symm

/-- The neighbors of an a.e. ordered enumeration of a measurable family of sets are measurable. -/
theorem aemeasurable_neighbors_of_membership {α : Type*} [MeasurableSpace α]
    {ν : Measure α} {S : α → Set Vertex} {d : α → ℤ → Vertex}
    (hS : ∀ y, NullMeasurableSet {z | y ∈ S z} ν)
    (hd : ∀ᵐ z ∂ν, IsOrderedEnumeration (S z) (d z))
    (n : ℤ) (hn : n = 1 ∨ n = -1) : AEMeasurable (fun z => d z n) ν := by
  classical
  apply PalmSystemAux.aemeasurable_of_nullMeasurable_fibers
  intro a
  let F : Set α := {z | a ∈ S z ∧
    (if n = 1 then 0 < a.1 else a.1 < 0) ∧ ∀ b : Vertex,
      b ∈ S z → ¬ (if n = 1 then 0 < b.1 ∧ b.1 < a.1 else a.1 < b.1 ∧ b.1 < 0)}
  have hF : NullMeasurableSet F ν := by
    apply (hS a).inter
    apply (MeasurableSet.const _).nullMeasurableSet.inter
    have hh := NullMeasurableSet.iInter fun b : Vertex => (hS b).compl.union
      (MeasurableSet.const (α := α)
        (¬ (if n = 1 then 0 < b.1 ∧ b.1 < a.1 else a.1 < b.1 ∧ b.1 < 0))).nullMeasurableSet
    have heq : {z : α | ∀ b : Vertex, b ∈ S z →
        ¬ (if n = 1 then 0 < b.1 ∧ b.1 < a.1 else a.1 < b.1 ∧ b.1 < 0)} =
        ⋂ b : Vertex, {z : α | b ∈ S z}ᶜ ∪ {z : α |
          ¬ (if n = 1 then 0 < b.1 ∧ b.1 < a.1 else a.1 < b.1 ∧ b.1 < 0)} := by
      ext z
      simp only [mem_ofPred_eq, mem_iInter, mem_union, mem_compl_iff, imp_iff_not_or]
    change NullMeasurableSet {z : α | ∀ b : Vertex, b ∈ S z →
      ¬ (if n = 1 then 0 < b.1 ∧ b.1 < a.1 else a.1 < b.1 ∧ b.1 < 0)} ν
    rw [heq]
    exact hh
  apply hF.congr
  filter_upwards [hd] with z hz
  exact propext ((PalmSystemAux.orderedEnumeration_neighbor_iff hz n hn a).symm)

end JumpDivergeAux
end AhlbergHoffman.A2.PartF
