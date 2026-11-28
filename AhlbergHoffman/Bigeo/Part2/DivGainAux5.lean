/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Core
public import AhlbergHoffman.Bigeo.Part2.DivGainAux4

/-!
# Helpers for P2-17: deterministic consequences of the selected-bigeodesic conclusions
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal

namespace AhlbergHoffman.Bigeo.Part2

variable {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)}

/-- The conclusion of P2-16 at one point, site and radius. -/
def SelProp (S : PertSetup μ D₀) (P : Measure Config) (k : ℤ) (R : ℕ) (ω : TripleConfig) : Prop :=
  S.path P k R ω ∈ confinedBigeodesics S.J S.DJ S.H₀ (S.env P k R ω) (S.J.site k) ∧
      BusemannLinearTo (S.env P k R ω) (upperArm (S.path P k R ω)) (S.label P k R ω) ∧
      S.label P k R ω ∈ S.J.arc \ S.DJ.all ∧
      (∀ (n : ℤ) (e : Edge), (e : Sym2 (ℤ × ℤ)) = s(S.path P k R ω n, S.path P k R ω (n + 1)) →
        S.height e ≤ R → e ∈ S.region k R) ∧
      (segEdges (upperArm (S.path P k R ω)) R).ncard = R ∧
      (∀ (n : ℕ) (e : Edge), n < R →
        (e : Sym2 (ℤ × ℤ)) = s(upperArm (S.path P k R ω) n, upperArm (S.path P k R ω) (n + 1)) →
          S.height e ≤ n + 1 ∧ e ∈ S.region k R) ∧
      ∀ d : ℕ, S.n₀ ≤ d → d ≤ R →
        d ≤ 2 * {e | e ∈ segEdges (upperArm (S.path P k R ω)) d ∧ S.b₀ ≤ S.env P k R ω e}.ncard

theorem armEdge_injective {π : ℕ → ℤ × ℤ} (hinj : Function.Injective π)
    (hadj : ∀ n, grid.Adj (π n) (π (n + 1))) : Function.Injective (armEdge π hadj) := fun _ _ h =>
  sym2_step_injective hinj (congrArg Subtype.val h)

theorem segEdges_eq_image {π : ℕ → ℤ × ℤ} (hadj : ∀ n, grid.Adj (π n) (π (n + 1))) (d : ℕ) :
    segEdges π d = ↑((Finset.range d).image (armEdge π hadj)) := by
  ext e
  simp only [segEdges, mem_ofPred_eq, Finset.coe_image, Finset.coe_range, mem_image, mem_Iio]
  constructor
  · rintro ⟨n, hn, he⟩; exact ⟨n, hn, Subtype.ext he.symm⟩
  · rintro ⟨n, hn, rfl⟩; exact ⟨n, hn, rfl⟩

/-- The deterministic arm facts used for the lower bound on the posterior sums. -/
theorem arm_facts (S : PertSetup μ D₀) (P : Measure Config) {k : ℤ} {R : ℕ} {ω : TripleConfig}
    (h : SelProp S P k R ω) :
    ∃ hadj : ∀ n, grid.Adj (upperArm (S.path P k R ω) n) (upperArm (S.path P k R ω) (n + 1)),
      Function.Injective (upperArm (S.path P k R ω)) ∧
      (∀ n, n < R → S.height (armEdge _ hadj n) ≤ n + 1 ∧ armEdge _ hadj n ∈ S.region k R) ∧
      ∀ m, S.n₀ ≤ m → m ≤ R →
        m ≤ 2 * ((Finset.range m).filter fun j => S.b₀ ≤ S.env P k R ω (armEdge _ hadj j)).card := by
  classical
  obtain ⟨⟨hinj, hbig, -⟩, -, -, -, -, harm, husable⟩ := h
  have hadj := adj_upperArm hbig
  have hinj' : Function.Injective (upperArm (S.path P k R ω)) := injective_upperArm hinj
  refine ⟨hadj, hinj', fun n hn => harm n _ hn rfl, fun m h1 h2 => ?_⟩
  have h3 := husable m h1 h2
  have e1 : {e | e ∈ segEdges (upperArm (S.path P k R ω)) m ∧ S.b₀ ≤ S.env P k R ω e} =
      ↑(((Finset.range m).filter fun j => S.b₀ ≤ S.env P k R ω (armEdge _ hadj j)).image
        (armEdge _ hadj)) := by
    ext e
    simp only [mem_ofPred_eq, segEdges_eq_image hadj, Finset.coe_image, Finset.mem_coe,
      Finset.mem_filter, Finset.mem_range, mem_image]
    constructor
    · rintro ⟨⟨n, hn, rfl⟩, hb⟩; exact ⟨n, ⟨by simpa using hn, hb⟩, rfl⟩
    · rintro ⟨n, ⟨hn, hb⟩, rfl⟩; exact ⟨⟨n, by simpa using hn, rfl⟩, hb⟩
  rw [e1, Set.ncard_coe_finset, Finset.card_image_of_injective _ (armEdge_injective hinj' hadj)] at h3
  exact h3

end AhlbergHoffman.Bigeo.Part2
