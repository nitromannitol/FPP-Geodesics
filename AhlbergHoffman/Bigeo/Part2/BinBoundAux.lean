/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Core
public import AhlbergHoffman.Bigeo.Part2.EdgeMultMeasAux
public import AhlbergHoffman.Bigeo.Part2.BigeoShiftAux
public import AhlbergHoffman.Statements.AssumptionA1
public import AhlbergHoffman.Statements.IsShapeNorm

/-!
# Helpers: the bin event `A_e^{α,β}(H)` and its basic properties

The event of the paragraph before the bound on the expected edge–label multiplicity, its
null-measurability (projection of a Borel set) and its stationarity.
-/

@[expose] public section

open Filter Set MeasureTheory
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.Bigeo.Part2

variable {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)}

/-- The bin event `A_e^{α,β}(H)`, used in the bound on the expected edge–label multiplicity. -/
def binEvent {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)} (S : CanonicalData μ D₀) (J : Chart μ D₀)
    (b₀ : ℝ≥0) (H : ℝ) (e : Edge) (α β : Plane →L[ℝ] ℝ) : Set Config :=
  {ω | (ω ∈ S.Ω₀ ∧ (∀ w ∈ (e : Sym2 (ℤ × ℤ)), ω ∈ S.tildeR J w H) ∧ b₀ ≤ ω e) ∧
    ∃ g : ℤ → ℤ × ℤ, Function.Injective g ∧ IsBigeodesic ω g ∧ Traverses g e ∧
      ∃ ρ ∈ J.openBin α β, BusemannLinearTo ω (upperArm g) ρ}

/-- The grid spacing `l(H)` of the proof of the bound on the expected edge–label multiplicity
(`lintegral_edgeMult_le`). -/
noncomputable def binSpacing {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)} (J : Chart μ D₀) (H : ℕ) : ℕ :=
  ⌈(2 * (H : ℝ) + 3) / J.s⌉₊ + 3

/-! ### Stationarity -/

theorem toPlane_sub' (a z : ℤ × ℤ) : toPlane (a - z) = toPlane a - toPlane z := by
  have := R418.toPlane_add (a - z) z
  rw [sub_add_cancel] at this
  rw [this]; abel

theorem tildeR_shift {P : Measure Config} {S : CanonicalData μ D₀} (hS : IsCanonicalData P μ D₀ S)
    (J : Chart μ D₀) (w z : ℤ × ℤ) (H : ℝ) (ω : Config) :
    ω ∈ S.tildeR J (w + z) H ↔ R418.envAct z ω ∈ S.tildeR J w H := by
  have hl : J.ρl ∈ S.Qall := CanonicalData.mem_Qall_of_mem_D₀ J.ρl_mem
  have hr : J.ρr ∈ S.Qall := CanonicalData.mem_Qall_of_mem_D₀ J.ρr_mem
  have hl' : -J.ρl ∈ S.Qall := CanonicalData.mem_Qall_of_mem_D₀ (hS.1.2.2.1 _ J.ρl_mem)
  have hr' : -J.ρr ∈ S.Qall := CanonicalData.mem_Qall_of_mem_D₀ (hS.1.2.2.1 _ J.ρr_mem)
  have hG : ∀ γ ∈ S.Qall, ∀ n, S.G γ (R418.envAct z ω) w n = S.G γ ω (w + z) n - z :=
    fun γ hγ n => (hS.canonicalTree hγ).2.2.2.2.1 ω z w n
  have hu : ∀ a : ℤ × ℤ, ∀ n : ℤ × ℤ, toPlane (a - z) ∈ upperCone J w H ↔
      toPlane a ∈ upperCone J (w + z) H := fun a _ => by
    simp only [mem_upperCone, toPlane_sub', R418.toPlane_add]
    rw [show toPlane a - toPlane z - toPlane w = toPlane a - (toPlane w + toPlane z) by abel]
  have hlo : ∀ a : ℤ × ℤ, toPlane (a - z) ∈ lowerCone J w H ↔
      toPlane a ∈ lowerCone J (w + z) H := fun a => by
    simp only [mem_lowerCone, toPlane_sub', R418.toPlane_add]
    rw [show toPlane a - toPlane z - toPlane w = toPlane a - (toPlane w + toPlane z) by abel]
  simp only [CanonicalData.tildeR, mem_ofPred_eq, hG _ hl, hG _ hr, hG _ hl', hG _ hr']
  refine and_congr (forall_congr' fun n => (hu _ n).symm) (and_congr (forall_congr' fun n => (hu _ n).symm)
    (and_congr (forall_congr' fun n => (hlo _).symm) (forall_congr' fun n => (hlo _).symm)))

theorem coe_edgeShift_eq_iff (z : ℤ × ℤ) (e : Edge) (a b : ℤ × ℤ) :
    ((Bridge.edgeShift z e : Edge) : Sym2 (ℤ × ℤ)) = s(a, b) ↔ (e : Sym2 (ℤ × ℤ)) = s(a - z, b - z) := by
  rw [Bridge.coe_edgeShift]
  have : s(a, b) = Sym2.map (· + z) s(a - z, b - z) := by simp
  rw [this]
  exact (Sym2.map.injective (add_left_injective z)).eq_iff

theorem traverses_shift (z : ℤ × ℤ) (e : Edge) (g : ℤ → ℤ × ℤ) :
    Traverses g (Bridge.edgeShift z e) ↔ Traverses (fun n => g n - z) e := by
  unfold Traverses
  exact exists_congr fun n => coe_edgeShift_eq_iff z e _ _

theorem binEvent_shift
    {P : Measure Config} {S : CanonicalData μ D₀} (hS : IsCanonicalData P μ D₀ S)
    (h01 : ∀ (ω : Config) (v : ℤ × ℤ) (g : ℤ → ℤ × ℤ),
      IsBigeodesic (R418.envAct v ω) g ↔ IsBigeodesic ω (fun n => g n + v))
    (h03 : ∀ (ω : Config) (v : ℤ × ℤ) (g : ℕ → ℤ × ℤ) (ρ : Plane →L[ℝ] ℝ),
      BusemannLinearTo (R418.envAct v ω) g ρ ↔ BusemannLinearTo ω (fun n => g n + v) ρ)
    (J : Chart μ D₀) (b₀ : ℝ≥0) (H : ℝ) (e : Edge) (α β : Plane →L[ℝ] ℝ) (z : ℤ × ℤ) :
    binEvent S J b₀ H (Bridge.edgeShift z e) α β = R418.envAct z ⁻¹' binEvent S J b₀ H e α β := by
  ext ω
  simp only [binEvent, mem_ofPred_eq, mem_preimage]
  have hm : R418.envAct z ω ∈ S.Ω₀ ↔ ω ∈ S.Ω₀ := by rw [← mem_preimage, hS.preimage_envAct_Ω₀ z]
  have hE : (R418.envAct z ω) e = ω (Bridge.edgeShift z e) := Shape.shift_apply_apply z ω e
  have hT : (∀ w ∈ ((Bridge.edgeShift z e : Edge) : Sym2 (ℤ × ℤ)), ω ∈ S.tildeR J w H) ↔
      ∀ w ∈ (e : Sym2 (ℤ × ℤ)), R418.envAct z ω ∈ S.tildeR J w H := by
    rw [Bridge.coe_edgeShift]
    constructor
    · intro h w hw
      exact (tildeR_shift hS J w z H ω).1 (h _ (Sym2.mem_map.2 ⟨w, hw, rfl⟩))
    · intro h w hw
      obtain ⟨w', hw', rfl⟩ := Sym2.mem_map.1 hw
      exact (tildeR_shift hS J w' z H ω).2 (h _ hw')
  rw [hm, hE, hT]
  refine and_congr Iff.rfl ⟨fun ⟨g, hg⟩ => ⟨fun n => g n - z, ?_⟩, fun ⟨g, hg⟩ => ⟨fun n => g n + z, ?_⟩⟩
  · obtain ⟨h1, h2, h3, ρ, h4, h5⟩ := hg
    refine ⟨fun a b hab => h1 (by simpa using hab), ?_, (traverses_shift z e g).1 h3, ρ, h4, ?_⟩
    · rw [h01]; simpa using h2
    · refine (h03 ω z (upperArm fun n => g n - z) ρ).2 ?_
      have e : (fun n : ℕ => upperArm (fun n => g n - z) n + z) = upperArm g := by
        funext n; simp [upperArm]
      rw [e]; exact h5
  · obtain ⟨h1, h2, h3, ρ, h4, h5⟩ := hg
    refine ⟨fun a b hab => h1 (add_right_cancel hab), ?_, ?_, ρ, h4, ?_⟩
    · exact (h01 ω z g).1 h2
    · have := (traverses_shift z e (fun n => g n + z)).2 (by simpa using h3)
      exact this
    · exact (h03 ω z (upperArm g) ρ).1 h5

end AhlbergHoffman.Bigeo.Part2
