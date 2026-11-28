/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Part2.SelectorAux10

/-!
# Selector helpers 11: the selector (topic `Selector`, P2-13, step S3)
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology NNReal

namespace AhlbergHoffman.Bigeo.Part2

variable {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)}

theorem measurable_local_fun {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] [Inhabited α] [MeasurableSpace β] (r : Ω → ℕ → α)
    (hr : ∀ n, Measurable fun ω => r ω n) (m : ℕ) (f : (ℕ → α) → β)
    (hf : ∀ x y : ℕ → α, (∀ j ≤ m, x j = y j) → f x = f y) : Measurable fun ω => f (r ω) := by
  let ext : (Fin (m + 1) → α) → ℕ → α := fun t j => if h : j < m + 1 then t ⟨j, h⟩ else default
  let tr : Ω → Fin (m + 1) → α := fun ω j => r ω j
  have htr : Measurable tr := measurable_pi_iff.2 fun j => hr (j : ℕ)
  have : (fun ω => f (r ω)) = (fun t => f (ext t)) ∘ tr := by
    funext ω
    refine hf _ _ fun j hj => ?_
    have : j < m + 1 := by omega
    simp [ext, tr, hj]
  rw [this]
  exact (measurable_of_countable _).comp htr

theorem exists_selector_of_facts {P : Measure Config} {Ω₀ : Set Config} (J : Chart μ D₀)
    (DJ : ChartPartition J) (H₀ : ℕ)
    (h12 : ∀ F : Config → Set (ℕ → Fin 16), IsFClosed F →
      ∃ ξ : Config → ℕ → Fin 16, (∀ n, Measurable fun x => ξ x n) ∧
        ∀ x, (F x).Nonempty → ξ x ∈ F x)
    (a b : Config → ℕ → ℤ × ℤ) (ha : ∀ n, Measurable fun ω => a ω n)
    (hb : ∀ n, Measurable fun ω => b ω n) (hF : ∀ᵐ ω ∂P, SelFacts J DJ ω (a ω) (b ω)) :
    ∃ (sel : Config → ℤ → ℤ × ℤ) (lab : Config → Plane →L[ℝ] ℝ), IsSelector P Ω₀ J DJ H₀ sel lab := by
  obtain ⟨ξ, hξm, hξ⟩ := h12 (selF16 J H₀ a b) (isFClosed_selF16 J H₀ ha hb)
  obtain ⟨cd, hcd⟩ : ∃ cd : Config → ℤ → ℤ × ℤ, cd = fun ω => decode 0 (fun n => alph (ξ ω n)) :=
    ⟨_, rfl⟩
  have hcdm : ∀ n, Measurable fun ω => cd ω n := by
    intro n
    rw [hcd]
    refine measurable_local_fun (fun ω => ξ ω) hξm n.natAbs
      (fun x => decode 0 (fun m => alph (x m)) n) ?_
    intro x y hxy
    refine decode_congr 0 (k := n.natAbs) (fun j hj => ?_) (by omega) (by omega)
    rw [hxy j (by omega)]
  have hup : Measurable fun ω => upperArm (cd ω) :=
    measurable_pi_iff.2 fun n => hcdm (n : ℕ)
  refine ⟨cd, fun ω => labelOf ω (upperArm (cd ω)), hcdm, ?_, ?_⟩
  · have h2 : Measurable fun ω : Config => (ω, upperArm (cd ω)) := measurable_id.prodMk hup
    have h3 := measurable_labelOf.comp h2
    exact h3
  · filter_upwards [hF] with ω hFω hB
    obtain ⟨-, p0, hp0inj, hp0big, hp00, hp0up, hp0lo, ρ0, hρ0, hρ0l⟩ := hB
    have hcone0 : ∀ n : ℕ, toPlane (p0 n) ∈ upperCone J 0 H₀ := by
      intro n; have := hp0up n; simpa [upperArm, hp00] using this
    have hp0 : p0 0 = 0 := hp00
    have hcone0 : ∀ n : ℕ, toPlane (p0 n) ∈ upperCone J 0 H₀ := by
      intro n; have := hp0up n; simpa [upperArm, hp00] using this
    have hexists : ∃ ρ ∈ J.arc \ DJ.all, BusemannLinearTo ω (upperArm p0) ρ := ⟨ρ0, hρ0, hρ0l⟩
    have hw0 : WBtw J (a ω) (upperArm p0) (b ω) := hFω.forward hp0big hp0 hcone0 hexists
    have hne : (selF16 J H₀ a b ω).Nonempty := by
      obtain ⟨η, hη⟩ := exists_code (((isBigeodesic_iff ω p0).1 hp0big).1)
      have hpη : p0 = decode 0 η := by
        have := hη
        rwa [hp00] at this
      refine ⟨fun n => alph.symm (η n), ?_⟩
      show (fun n => alph (alph.symm (η n))) ∈ selF J H₀ a b ω
      simp only [Equiv.apply_symm_apply]
      subst hpη
      have hg := upperArm_mem_rays_of_zero hp0big hp0
      refine ⟨⟨hp0inj, hp0big⟩, fun k n _ => ⟨?_, ?_⟩, ?_⟩
      · exact hcone0 n
      · exact hp0lo n
      · exact (wBtw_iff_wCyc J (hFω.planar hFω.ha) (hFω.planar hg) (hFω.planar hFω.hb)
          (by simp [upperArm, hp0, (hFω.ha).1]) (by simp [(hFω.hb).1, (hFω.ha).1]) hFω.ne_ab).1 hw0
    obtain ⟨⟨hc1, hc2⟩, hcone, hwc⟩ := hξ ω hne
    have hq : cd ω = decode 0 (fun n => alph (ξ ω n)) := by rw [hcd]
    rw [hq] at *
    set q := decode 0 (fun n => alph (ξ ω n)) with hqdef
    have hq0 : q 0 = 0 := decode_zero _ _
    have hconeq : ∀ n : ℕ, toPlane (q n) ∈ upperCone J 0 H₀ := fun n => (hcone n n (by omega)).1
    have hg := upperArm_mem_rays_of_zero hc2 hq0
    have hwq : WBtw J (a ω) (upperArm q) (b ω) :=
      (wBtw_iff_wCyc J (hFω.planar hFω.ha) (hFω.planar hg) (hFω.planar hFω.hb)
          (by simp [upperArm, hq0, (hFω.ha).1]) (by simp [(hFω.hb).1, (hFω.ha).1]) hFω.ne_ab).2 hwc
    obtain ⟨ρ, hρ, hρl⟩ := hFω.backward hc1 hc2 hq0 hconeq hwq
    refine ⟨⟨hc1, hc2, hq0, fun n => by simpa [upperArm] using hconeq n,
      fun n => (hcone n n (by omega)).2, ρ, hρ, hρl⟩, ?_⟩
    exact ((busemannLinearTo_iff_labelOf (isRay_upperArm hc2)).1 hρl).2

end AhlbergHoffman.Bigeo.Part2
