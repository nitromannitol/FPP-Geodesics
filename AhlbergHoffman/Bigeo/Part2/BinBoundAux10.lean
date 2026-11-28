/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Part2.BinBoundAux9

/-!
# The per-bin bound for the edge–label multiplicity

`measure_binEvent_le_of`: `P(A_e^{α,β}(H)) ≤ l(H) (r(β) - r(α)) / ((b₀ - a₀) p_a)` for every edge `e`.
The statements of the earlier results that it consumes enter as explicit hypotheses `h01`, `h03`, `h05`,
`h07`, `h26`, `h32`, `h201` (at `Ω' = Config × Config`) and `h202` (at `Ω' = Config × Config`).
-/

@[expose] public section

open Filter Set MeasureTheory
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.Bigeo.Part2

theorem measure_binEvent_le_of
    (h01 : ∀ (ω : Config) (v : ℤ × ℤ) (g : ℤ → ℤ × ℤ),
      IsBigeodesic (R418.envAct v ω) g ↔ IsBigeodesic ω (fun n => g n + v))
    (h03 : ∀ (ω : Config) (v : ℤ × ℤ) (g : ℕ → ℤ × ℤ) (ρ : Plane →L[ℝ] ℝ),
      BusemannLinearTo (R418.envAct v ω) g ρ ↔ BusemannLinearTo ω (fun n => g n + v) ρ)
    (h05 : ∀ (ω ω' : Config) (F : Finset Edge), (∀ e ∉ F, ω' e = ω e) → ∀ x y : ℤ × ℤ,
      |(passageTime ω' x y : ℝ) - passageTime ω x y| ≤ ∑ e ∈ F, |(ω' e : ℝ) - ω e|)
    (h07 : ∀ (ω ω' : Config), (∀ e, ω e ≤ ω' e) → ∀ g : ℕ → ℤ × ℤ, IsRay ω g →
      (∀ (n : ℕ) (e : Edge), (e : Sym2 (ℤ × ℤ)) = s(g n, g (n + 1)) → ω' e = ω e) → IsRay ω' g)
    (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA1 P) (μ : PlaneNorm)
    (D₀ : Set (Plane →L[ℝ] ℝ)) (S : CanonicalData μ D₀)
    (hS : IsCanonicalData P μ D₀ S) (J : Chart μ D₀)
    (h26 : ∀ᵐ ω ∂P, ∀ g : ℤ → ℤ × ℤ, Function.Injective g → IsBigeodesic ω g →
      ∃ ρ : Plane →L[ℝ] ℝ, IsSupporting μ ρ ∧ BusemannLinearTo ω (upperArm g) ρ ∧
        BusemannLinearTo ω (lowerArm g) (-ρ))
    (h32 : ∀ᵐ ω ∂P, ∀ (z : ℤ × ℤ) (H : ℝ), 1 ≤ H → (ω ∈ S.tildeR J z H ↔ Confined J ω z H))
    (a₀ b₀ : ℝ≥0) (hab : IsUsableThresholds (edgeLaw P) a₀ b₀) (α β : Plane →L[ℝ] ℝ)
    (hα : α ∈ J.arc) (hβ : β ∈ J.arc)
    (h201 : ∀ (P' : Measure (Config × Config)) (X Y : Config × Config → Config) (_ : Measurable X)
      (_ : Measurable Y) (_ : P'.map X ≪ P) (_ : P'.map Y ≪ P),
      ∀ᵐ ω' ∂P', GainStmt J α β (X ω') (Y ω'))
    (h202 : ∀ (l : ℕ), 1 ≤ l → ∀ (b : ℝ), 0 < b → ∀ (P' : Measure (Config × Config))
      [IsProbabilityMeasure P'] (X : Config × Config → Config), Measurable X → P'.map X ≪ P →
      ∀ (mark : ℤ → Set (Config × Config)), (∀ m, NullMeasurableSet (mark m) P') → ∀ (q : ℝ),
      (∀ m, (P' (mark m)).toReal = q) →
      (∀ᵐ ω' ∂P', ∀ m m' : ℤ, m < m' → ω' ∈ mark m → ω' ∈ mark m' →
        (∀ i : ℤ, m < i → i < m' → ω' ∉ mark i) →
          GainBound (X ω') α β (J.site (m' * l)) (J.site (m * l)) b) →
      b / l * q ≤ J.r β - J.r α)
    (e : Edge) (H : ℕ) (hH : 1 ≤ H) :
    (P (binEvent S J b₀ H e α β)).toReal ≤
      (binSpacing J H : ℝ) * (J.r β - J.r α) / (((b₀ : ℝ) - a₀) * (edgeLaw P (Iic a₀)).toReal) := by
  obtain ⟨⟨a, b⟩, hab'⟩ := Quot.exists_rep (e : Sym2 (ℤ × ℤ))
  have hea : (e : Sym2 (ℤ × ℤ)) = s(a, b) := hab'.symm
  set e0 : Edge := Bridge.edgeShift (-a) e with he0def
  have he0 : (e0 : Sym2 (ℤ × ℤ)) = s(0, b + -a) := by
    rw [he0def, Bridge.coe_edgeShift, hea]; simp
  have hback : Bridge.edgeShift a e0 = e := by
    apply Subtype.ext
    rw [Bridge.coe_edgeShift, he0, hea]; simp
  have hP0 := hP
  have hEq : P (binEvent S J b₀ H e α β) = P (binEvent S J b₀ H e0 α β) := by
    conv_lhs => rw [← hback]
    rw [binEvent_shift hS h01 h03 J b₀ H e0 α β a]
    exact measure_envAct_preimage P hP0 a _
  rw [hEq]
  exact measure_binEvent_le_core h01 h03 h05 h07 P hP μ D₀ S hS J h26 h32 a₀ b₀ hab α β hα hβ e0
    (b + -a) he0 H hH h201 h202

end AhlbergHoffman.Bigeo.Part2
