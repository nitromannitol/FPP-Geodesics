/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Core
public import AhlbergHoffman.Statements.AssumptionA1

/-!
# Helpers for the shift covariance of `B(k)` (`bigeoEvent_shift`)

The two Part 1 shift statements enter as explicit hypotheses.
-/

@[expose] public section

open MeasureTheory Set

namespace AhlbergHoffman.Bigeo.Part2

variable {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)}

theorem confinedBigeodesics_shift
    (h01 : ∀ (ω : Config) (v : ℤ × ℤ) (g : ℤ → ℤ × ℤ),
      IsBigeodesic (R418.envAct v ω) g ↔ IsBigeodesic ω (fun n => g n + v))
    (h03 : ∀ (ω : Config) (v : ℤ × ℤ) (g : ℕ → ℤ × ℤ) (ρ : Plane →L[ℝ] ℝ),
      BusemannLinearTo (R418.envAct v ω) g ρ ↔ BusemannLinearTo ω (fun n => g n + v) ρ)
    (J : Chart μ D₀) (DJ : ChartPartition J) (H₀ : ℕ) (k : ℤ × ℤ) (ω : Config) (g : ℤ → ℤ × ℤ) :
    g ∈ confinedBigeodesics J DJ H₀ (R418.envAct k ω) 0 ↔
      (fun n => g n + k) ∈ confinedBigeodesics J DJ H₀ ω k := by
  have hinj : Function.Injective (fun n => g n + k) ↔ Function.Injective g :=
    ⟨fun h a b hab => h (by simp [hab]), fun h a b hab => h (add_right_cancel hab)⟩
  have hp : ∀ a : ℤ × ℤ, toPlane (a + k) - toPlane k = toPlane a := fun a => by
    rw [R418.toPlane_add]; abel
  have hup : ∀ a : ℤ × ℤ, ∀ H : ℝ, toPlane (a + k) ∈ upperCone J k H ↔ toPlane a ∈ upperCone J 0 H :=
    fun a H => by
      simp only [mem_upperCone, hp, Shape.toPlane_zero, sub_zero]
  have hlo : ∀ a : ℤ × ℤ, ∀ H : ℝ, toPlane (a + k) ∈ lowerCone J k H ↔ toPlane a ∈ lowerCone J 0 H :=
    fun a H => by
      simp only [mem_lowerCone, hp, Shape.toPlane_zero, sub_zero]
  simp only [confinedBigeodesics, mem_ofPred_eq, hinj, h01, h03 _ _ (upperArm g)]
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr ?_ (and_congr ?_ (and_congr ?_ Iff.rfl))))
  · simp
  · exact forall_congr' fun n => (hup _ _).symm
  · exact forall_congr' fun n => (hlo _ _).symm

theorem bigeoEvent_shift_eq
    (h01 : ∀ (ω : Config) (v : ℤ × ℤ) (g : ℤ → ℤ × ℤ),
      IsBigeodesic (R418.envAct v ω) g ↔ IsBigeodesic ω (fun n => g n + v))
    (h03 : ∀ (ω : Config) (v : ℤ × ℤ) (g : ℕ → ℤ × ℤ) (ρ : Plane →L[ℝ] ℝ),
      BusemannLinearTo (R418.envAct v ω) g ρ ↔ BusemannLinearTo ω (fun n => g n + v) ρ)
    {Ω₀ : Set Config} (hΩ : ∀ v : ℤ × ℤ, R418.envAct v ⁻¹' Ω₀ = Ω₀)
    (J : Chart μ D₀) (DJ : ChartPartition J) (H₀ : ℕ) (k : ℤ × ℤ) :
    bigeoEvent Ω₀ J DJ H₀ k = R418.envAct k ⁻¹' bigeoEvent Ω₀ J DJ H₀ 0 := by
  ext ω
  simp only [mem_bigeoEvent, mem_preimage]
  have hm : R418.envAct k ω ∈ Ω₀ ↔ ω ∈ Ω₀ := by rw [← mem_preimage, hΩ k]
  rw [hm]
  refine and_congr Iff.rfl ⟨fun ⟨g, hg⟩ => ⟨fun n => g n - k, ?_⟩, fun ⟨g, hg⟩ => ⟨fun n => g n + k, ?_⟩⟩
  · rw [confinedBigeodesics_shift h01 h03]; simpa using hg
  · exact (confinedBigeodesics_shift h01 h03 J DJ H₀ k ω g).1 hg

theorem measure_envAct_preimage (P : Measure Config) (hP : AssumptionA1 P) (k : ℤ × ℤ)
    (s : Set Config) : P (R418.envAct k ⁻¹' s) = P s := by
  obtain ⟨F, hF, hiid, -, -⟩ := hP
  exact (Shape.measurePreserving_shift hiid k).measure_preimage_equiv s
