/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartE.Core
public import AhlbergHoffman.A2.PartE.Route.Bridge
public import AhlbergHoffman.A2.PartE.Infra.Excess.Measurable

/-!
# Proofs of the first claims on the divergent excess

* `excessPsi_eq_iInf_iSup_route`: `Ψ = inf_k sup_v f_k(v)` in `EReal`, by the exchange of `sup` and `inf`
  over the compact cylinder, in a complete densely ordered linear order (`excessBorel_iSup_iInf_eq_iInf_iSup`);
* `measurable_excessPsi_excessPhi_route`: from `measurable_iSup_cyl_rayExcess` and
  `measurable_iSup_iSup_cyl_rayExcess` through `excessPsi_eq_iSup_rayExcess`;
* `excess_monotone_along_ray_route`: from `rayExcess_mono_along_ray` and `rayBusemann_eq_limBusemann`.
-/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal NNReal

namespace AhlbergHoffman.A2.PartE

open PartB.CornerFlux PartB.CornerFlux.Contour PartD

/-! ### The compact exchange of `sup` and `inf` -/

/-- The exchange of `sup` over a compact set with `inf` over a nonincreasing sequence of functions with closed
superlevel sets, in a complete densely ordered linear order. -/
theorem excessBorel_iSup_iInf_eq_iInf_iSup {X β : Type*} [TopologicalSpace X] [T2Space X] [CompleteLinearOrder β]
    [DenselyOrdered β] {C : Set X} (hC : IsCompact C) {g : ℕ → X → β}
    (hg : ∀ k, ∀ y ∈ C, g (k + 1) y ≤ g k y) (hcl : ∀ k (r : β), IsClosed {y | r ≤ g k y}) :
    ⨆ y ∈ C, ⨅ k, g k y = ⨅ k, ⨆ y ∈ C, g k y := by
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun y hy => le_iInf fun k => ?_
    exact le_iSup₂_of_le y hy (iInf_le _ k)
  · refine le_of_forall_lt fun r hr => ?_
    obtain ⟨r', hrr', hr'⟩ := exists_between hr
    let t : ℕ → Set X := fun k => C ∩ {y | r' ≤ g k y}
    have htd : ∀ k, t (k + 1) ⊆ t k := fun k y hy => ⟨hy.1, (le_trans hy.2 (hg k y hy.1))⟩
    have htn : ∀ k, (t k).Nonempty := by
      intro k
      have := lt_of_lt_of_le hr' (iInf_le _ k)
      obtain ⟨y, hy, hyr⟩ := by simpa only [lt_iSup_iff, exists_prop] using this
      exact ⟨y, hy, hyr.le⟩
    have ht0 : IsCompact (t 0) := hC.inter_right (hcl 0 r')
    obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed t htd htn
      ht0 (fun k => hC.isClosed.inter (hcl k r'))
    have hyC : y ∈ C := (mem_iInter.1 hy 0).1
    exact lt_of_lt_of_le hrr' (le_iSup₂_of_le y hyC (le_iInf fun k => (mem_iInter.1 hy k).2))

/-! ### The infimum-supremum form of `Ψ` -/

/-- A cylinder is compact (a closed subset of the compact space of rays). -/
private theorem excessBorel_isCompact_cyl (ω : Config) (x : Vertex) (P₁ : List Vertex) :
    IsCompact (cyl ω x P₁) := by
  have hcl : IsClosed {ρ : Ray | ∀ i (hi : i < P₁.length), ρ (i + 1) = P₁[i]} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun hi =>
      isClosed_eq (continuous_apply (i + 1)) continuous_const
  exact (PartA.isCompact_rays ω x).inter_right hcl

/-- The `k`-th term of the excess sequence at a vertex, in `EReal`. -/
private noncomputable def excessBorelTerm (ω : Config) (x z v : Vertex) : EReal :=
  (((passageTime ω x z : ℝ) + passageTime ω z v - passageTime ω x v : ℝ) : EReal)

/-- The excess of `z` over a ray, in `EReal`, is the infimum of the excess sequence. -/
private theorem excessBorel_coe_rayExcess {ω : Config} {x z : Vertex} {ρ : Ray} (hρ : ρ ∈ rays ω x) :
    ((rayExcess ω x z ρ : ℝ) : EReal) = ⨅ k : ℕ, excessBorelTerm ω x z (ρ k) := by
  have hbdd : BddBelow (Set.range fun k : ℕ => (passageTime ω x z : ℝ) +
      passageTime ω z (ρ k) - passageTime ω x (ρ k)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨k, rfl⟩
    have := R418.passageTime_tri ω x z (ρ k)
    linarith
  rw [rayExcess_eq_iInf hρ]
  exact Monotone.map_ciInf_of_continuousAt (f := ((↑) : ℝ → EReal)) continuous_coe_real_ereal.continuousAt
    (fun _ _ h => EReal.coe_le_coe_iff.2 h) hbdd

theorem excessPsi_eq_iInf_iSup_route (ω : Config) (x : Vertex) (P₁ : List Vertex) (z : Vertex) :
    excessPsi ω x P₁ z =
      ⨅ k : ℕ, ⨆ v ∈ {v : Vertex | ∃ ρ ∈ cyl ω x P₁, ρ k = v},
        (((passageTime ω x z : ℝ) + passageTime ω z v - passageTime ω x v : ℝ) : EReal) := by
  rw [excessPsi_eq_iSup_rayExcess]
  have h1 : (⨆ (ρ : Ray) (_ : ρ ∈ cyl ω x P₁), ((rayExcess ω x z ρ : ℝ) : EReal)) =
      ⨆ ρ ∈ cyl ω x P₁, ⨅ k : ℕ, excessBorelTerm ω x z (ρ k) :=
    iSup_congr fun ρ => iSup_congr fun hρ => excessBorel_coe_rayExcess hρ.1
  rw [h1, excessBorel_iSup_iInf_eq_iInf_iSup (excessBorel_isCompact_cyl ω x P₁)]
  · refine iInf_congr fun k => ?_
    have himg : {v : Vertex | ∃ ρ ∈ cyl ω x P₁, ρ k = v} = (fun ρ : Ray => ρ k) '' cyl ω x P₁ := rfl
    rw [himg, iSup_image]
    rfl
  · intro k ρ hρ
    refine EReal.coe_le_coe_iff.2 ?_
    exact antitone_excessSeq hρ.1 z (Nat.le_succ k)
  · intro k r
    have hcont : Continuous fun ρ : Ray => excessBorelTerm ω x z (ρ k) :=
      (continuous_of_discreteTopology (f := fun v : Vertex => excessBorelTerm ω x z v)).comp
        (continuous_apply k)
    exact isClosed_le continuous_const hcont

/-! ### Measurability of `Ψ` and `Φ` -/

theorem measurable_excessPsi_excessPhi_route {Ga : Config → Vertex → Ray} (hGa : Measurable Ga) (x : Vertex)
    (P₁ : List Vertex) :
    (∀ z : Vertex, Measurable fun ω => excessPsi ω x P₁ z) ∧
      Measurable fun ω => excessPhi Ga ω x P₁ := by
  refine ⟨fun z => ?_, ?_⟩
  · simp_rw [excessPsi_eq_iSup_rayExcess]
    exact measurable_iSup_cyl_rayExcess x P₁ z
  · have h : (fun ω => excessPhi Ga ω x P₁) = fun ω =>
        ⨆ (m : ℕ) (ρ : Ray) (_ : ρ ∈ cyl ω x P₁), ((rayExcess ω x (Ga ω x m) ρ : ℝ) : EReal) :=
      funext fun ω => iSup_congr fun m => excessPsi_eq_iSup_rayExcess ω x P₁ (Ga ω x m)
    rw [h]
    exact measurable_iSup_iSup_cyl_rayExcess hGa x P₁

/-! ### Monotonicity of the excess along a ray -/

theorem excess_monotone_along_ray_route {ω : Config} {x : Vertex} {g : Ray} (hg : g ∈ rays ω x)
    (P₁ : List Vertex) :
    (∀ (ρ : Ray) (hρ : ρ ∈ rays ω x),
        Monotone fun m : ℕ => (passageTime ω x (g m) : ℝ) - rayBusemann ω ρ x (g m) hρ) ∧
      Monotone fun m : ℕ => excessPsi ω x P₁ (g m) := by
  refine ⟨fun ρ hρ => ?_, ?_⟩
  · have h := rayExcess_mono_along_ray hg hρ
    intro a b hab
    have := h hab
    simp only [rayExcess] at this
    simp only [rayBusemann_eq_limBusemann _ hρ]
    exact this
  · intro a b hab
    show excessPsi ω x P₁ (g a) ≤ excessPsi ω x P₁ (g b)
    rw [excessPsi_eq_iSup_rayExcess, excessPsi_eq_iSup_rayExcess]
    exact iSup₂_mono fun ρ hρ => EReal.coe_le_coe_iff.2 (rayExcess_mono_along_ray hg hρ.1 hab)

end AhlbergHoffman.A2.PartE
