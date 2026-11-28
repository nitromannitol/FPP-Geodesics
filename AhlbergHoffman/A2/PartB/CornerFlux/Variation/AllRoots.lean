/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.CornerFlux.Variation.Nonempty
public import AhlbergHoffman.A2.PartB.CornerFlux.Variation.Selections

/-!
# Measurable interior selections at all roots

Take all translates of a measurable selection at the origin. The resulting
countable set is exactly covariant, without choosing a representative of an
end at a different root. Prefix density is asserted at each original root.
-/

@[expose] public section

open MeasureTheory Filter Set

namespace AhlbergHoffman.A2.PartB.CornerFlux

/-- Taking all rooted translates makes the range of any countable family
exactly covariant. No geometric or almost-sure premise is needed here. -/
theorem exists_measurable_allRoot_translates (S : Config → ℕ → Ray)
    (hS : ∀ n, Measurable (fun ω => S ω n)) :
    ∃ σ : Config → ℕ → Ray, (∀ n, Measurable (fun ω => σ ω n)) ∧
      (∀ ω, Set.range (σ ω) =
        {g | ∃ x n, g = fun k => S (latticeShift x ω) n k + x}) ∧
      ∀ z ω, Set.range (fun n k => σ (latticeShift z ω) n k + z) =
        Set.range (σ ω) := by
  classical
  obtain ⟨enum, henum⟩ := exists_surjective_nat (Vertex × ℕ)
  let σ : Config → ℕ → Ray := fun ω n k =>
    S (latticeShift (enum n).1 ω) (enum n).2 k + (enum n).1
  have hrange (ω : Config) : Set.range (σ ω) =
      {g | ∃ x n, g = fun k => S (latticeShift x ω) n k + x} := by
    ext g
    constructor
    · rintro ⟨n, rfl⟩
      exact ⟨(enum n).1, (enum n).2, rfl⟩
    · rintro ⟨x, n, rfl⟩
      obtain ⟨i, hi⟩ := henum (x, n)
      exact ⟨i, by simp only [σ, hi]⟩
  refine ⟨σ, ?_, hrange, ?_⟩
  · intro n
    apply measurable_pi_iff.mpr
    intro k
    exact (((measurable_pi_apply k).comp (hS (enum n).2)).comp
      (measurable_latticeShift (enum n).1)).add_const _
  · intro z ω
    ext g
    constructor
    · rintro ⟨n, rfl⟩
      rw [hrange]
      refine ⟨(enum n).1 + z, (enum n).2, ?_⟩
      funext k
      simp only [σ, latticeShift_latticeShift]
      rw [add_comm z (enum n).1, add_assoc]
    · intro hg
      rw [hrange] at hg
      obtain ⟨x, n, rfl⟩ := hg
      obtain ⟨i, hi⟩ := henum (x - z, n)
      refine ⟨i, ?_⟩
      funext k
      simp only [σ, hi, latticeShift_latticeShift]
      simp only [show z + (x - z) = x by abel, add_assoc, sub_add_cancel]

/-- In the nonempty branch there is a measurable, exactly covariant countable
set of interior rays which is prefix dense separately at every root. -/
theorem exists_measurable_covariant_interiorSelections
    (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} {Ga Gb : Config → Vertex → Ray}
    (hGa : IsCanonicalFamily P Ga a) (hGb : IsCanonicalFamily P Gb b)
    (hfacts : GapFacts P Ga Gb)
    (hnonempty : 0 < P {ω | ∃ x g, Interior Ga Gb ω x g}) :
    ∃ σ : Config → ℕ → Ray, (∀ n, Measurable (fun ω => σ ω n)) ∧
      (∀ z ω, Set.range (fun n k => σ (latticeShift z ω) n k + z) =
        Set.range (σ ω)) ∧
      ∀ᵐ ω ∂P,
        (∀ n, Interior Ga Gb ω (σ ω n 0) (σ ω n)) ∧
        ∀ x g, Interior Ga Gb ω x g → ∀ m,
          ∃ n, σ ω n 0 = x ∧ AgreeUpTo (σ ω n) g m := by
  obtain ⟨S, hSm, hS⟩ :=
    exists_measurable_interior_prefixDense 0 hGa.1.1 hGb.1.1
  have hfull := ae_interior_nonempty_of_pos P hP hGa hGb hnonempty
  have hroot : ∀ᵐ ω ∂P,
      (∀ n, Interior Ga Gb ω 0 (S ω n)) ∧
      ∀ g, Interior Ga Gb ω 0 g → ∀ m, ∃ n, AgreeUpTo (S ω n) g m := by
    filter_upwards [hfacts.metric, hGa.1.2.1, hGb.1.2.1, hfacts.inward, hfull]
      with ω hω ha hb hin hne
    have hi := hin hne
    have hex : ∃ g, Interior Ga Gb ω 0 g := by
      obtain ⟨g, hg, ho, _⟩ := (hi 0 0).1
      exact ⟨g, hg, ho⟩
    exact hS hω (ha 0) (hb 0) hex
  have hshift : ∀ᵐ ω ∂P, ∀ x,
      IsMetricConfig (latticeShift x ω) ∧
      Ga (latticeShift x ω) 0 ∈ rays (latticeShift x ω) 0 ∧
      Gb (latticeShift x ω) 0 ∈ rays (latticeShift x ω) 0 ∧
      (∀ n, Interior Ga Gb (latticeShift x ω) 0 (S (latticeShift x ω) n)) ∧
      ∀ g, Interior Ga Gb (latticeShift x ω) 0 g → ∀ m,
        ∃ n, AgreeUpTo (S (latticeShift x ω) n) g m := by
    apply ae_all_iff.mpr
    intro x
    have hgood : ∀ᵐ ω ∂P, IsMetricConfig ω ∧ Ga ω 0 ∈ rays ω 0 ∧
        Gb ω 0 ∈ rays ω 0 ∧
        (∀ n, Interior Ga Gb ω 0 (S ω n)) ∧
        ∀ g, Interior Ga Gb ω 0 g → ∀ m, ∃ n, AgreeUpTo (S ω n) g m := by
      filter_upwards [hfacts.metric, hGa.1.2.1, hGb.1.2.1, hroot]
        with ω hω ha hb hs
      exact ⟨hω, ha 0, hb 0, hs⟩
    exact (hP.ergodic.1 x).quasiMeasurePreserving.ae hgood
  obtain ⟨σ, hσm, hrange, hcov⟩ := exists_measurable_allRoot_translates S hSm
  refine ⟨σ, hσm, hcov, ?_⟩
  filter_upwards [hfacts.metric, hshift, hGa.1.2.2.1, hGb.1.2.2.1]
    with ω hω hs hca hcb
  have hGaω (x : Vertex) :
      (fun k => Ga (latticeShift x ω) 0 k + x) = Ga ω x := by
    funext k
    rw [hca 0 x]
    simp only [zero_add, sub_add_cancel]
  have hGbω (x : Vertex) :
      (fun k => Gb (latticeShift x ω) 0 k + x) = Gb ω x := by
    funext k
    rw [hcb 0 x]
    simp only [zero_add, sub_add_cancel]
  have htranslate (x : Vertex) (g : Ray)
      (hg : Interior Ga Gb (latticeShift x ω) 0 g) :
      Interior Ga Gb ω x (fun k => g k + x) := by
    constructor
    · simpa only [zero_add] using (Ideal.mem_rays_latticeShift_iff x ω 0 g).mp hg.1
    · have ho := (Ideal.endsCCW_add_iff hω (hs x).1 (hs x).2.1 hg.1
        (hs x).2.2.1).mpr hg.2
      rwa [hGaω x, hGbω x] at ho
  constructor
  · intro i
    have hi : σ ω i ∈ Set.range (σ ω) := ⟨i, rfl⟩
    rw [hrange] at hi
    obtain ⟨x, n, heq⟩ := hi
    have ht := htranslate x (S (latticeShift x ω) n) ((hs x).2.2.2.1 n)
    rw [← heq] at ht
    rwa [ht.1.1]
  · intro x g hg m
    let g' : Ray := fun k => g k - x
    have hg' : g' ∈ rays (latticeShift x ω) 0 := by
      apply (Ideal.mem_rays_latticeShift_iff x ω 0 g').mpr
      simpa only [g', sub_add_cancel, zero_add] using hg.1
    have hgo : Interior Ga Gb (latticeShift x ω) 0 g' := by
      refine ⟨hg', ?_⟩
      apply (Ideal.endsCCW_add_iff hω (hs x).1 (hs x).2.1 hg' (hs x).2.2.1).mp
      simpa only [hGaω x, hGbω x, g', sub_add_cancel] using hg.2
    obtain ⟨n, hn⟩ := (hs x).2.2.2.2 g' hgo m
    have hmem : (fun k => S (latticeShift x ω) n k + x) ∈ Set.range (σ ω) := by
      rw [hrange]
      exact ⟨x, n, rfl⟩
    obtain ⟨i, hi⟩ := hmem
    refine ⟨i, ?_, ?_⟩
    · rw [hi]
      change S (latticeShift x ω) n 0 + x = x
      have hn0 := hn 0 (Nat.zero_le m)
      simp only [g', hg.1.1] at hn0
      rw [hn0]
      simp only [sub_self, zero_add]
    · intro k hk
      rw [hi]
      change S (latticeShift x ω) n k + x = g k
      rw [hn k hk]
      exact sub_add_cancel _ _

end AhlbergHoffman.A2.PartB.CornerFlux
