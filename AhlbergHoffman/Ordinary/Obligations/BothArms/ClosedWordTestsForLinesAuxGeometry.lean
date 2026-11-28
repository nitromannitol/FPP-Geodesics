/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.AssumptionA1
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.BiDir
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsBigeodesic
public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Ordinary.Core.Law
public import AhlbergHoffman.Ordinary.Core.Terminal
public import AhlbergHoffman.Ordinary.Core.Excess
public import AhlbergHoffman.Bigeo.Part2.BigeoEventAux
public import AhlbergHoffman.Bigeo.Core.Konig

/-!
# Helpers: closed word tests for lines through a site

The finite window of length `2k + 2` around the site of a coded path carries every test of the family: the
minimality and injectivity tests of the template `Bigeo.Part2.codeE`, the tests (12.1) at the indices
`n₀ ≤ j ≤ k + 1`, the excess tests at the indices `N ≤ k + 1`, and the avoidance tests at the steps `m ≤ k`.
Each is measurable in the weights, the passage times being measurable, and the family of full words is the
intersection over `k` of the windows.
-/

@[expose] public section

open MeasureTheory Set

namespace AhlbergHoffman.Ordinary.ClosedWordTestsForLinesAux

section Window

variable (μ : PlaneNorm) (J : Set (Plane →L[ℝ] ℝ)) (o : ℤ × ℤ) (n₀ : ℕ) (I : Set ℤ) (δ c : ℝ) (i₁ : ℤ)
  (Λ : Set Edge) (nΛ : ℕ)

/-- The finite tests of the window of length `2k + 2` of the path `p` through `o`: (12.1) at the indices
`n₀ ≤ j ≤ k + 1`, the excess bounds `δ` on `I` and `c` from `i₁` at the indices `N ≤ k + 1`, and the avoidance
of `Λ` among the steps `m ≤ k` with `m < nΛ`. -/
def Window (k : ℕ) (p : ℤ → ℤ × ℤ) (ω : Config) : Prop :=
  (∀ j : ℕ, n₀ ≤ j → j ≤ k + 1 →
      fderiv ℝ (⇑μ.1) (toPlane (p j - o)) ∈ J ∧ fderiv ℝ (⇑μ.1) (-toPlane (p (-(j : ℤ)) - o)) ∈ J) ∧
  (∀ i ∈ I, ∀ N : ℕ, N ≤ k + 1 → δ ≤ passExcess ω (o + (i, 0)) (p (-(N : ℤ))) (p N)) ∧
  (∀ i : ℤ, i₁ ≤ i → ∀ N : ℕ, N ≤ k + 1 → c ≤ passExcess ω (o + (i, 0)) (p (-(N : ℤ))) (p N)) ∧
  (∀ e ∈ Λ, ∀ m : ℕ, m < nΛ → m ≤ k →
    (e : Sym2 (ℤ × ℤ)) ≠ s(p (m : ℤ), p ((m : ℤ) + 1)) ∧
      (e : Sym2 (ℤ × ℤ)) ≠ s(p (-(m : ℤ)), p (-(m : ℤ) - 1)))

theorem measurable_passExcess (x b z : ℤ × ℤ) : Measurable fun ω : Config => passExcess ω x b z := by
  unfold passExcess
  exact ((Shape.measurable_passageTime_real b x).add (Shape.measurable_passageTime_real x z)).sub
    (Shape.measurable_passageTime_real b z)

/-- The window tests are measurable in the weights. -/
theorem measurableSet_window (k : ℕ) (p : ℤ → ℤ × ℤ) :
    MeasurableSet {ω : Config | Window μ J o n₀ I δ c i₁ Λ nΛ k p ω} := by
  unfold Window
  simp only [ofPred_and]
  refine (MeasurableSet.const _).inter (MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_))
  · simp only [ofPred_forall]
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun hi => MeasurableSet.iInter fun N =>
      MeasurableSet.iInter fun hN => ?_
    exact measurableSet_le measurable_const (measurable_passExcess _ _ _)
  · simp only [ofPred_forall]
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun hi => MeasurableSet.iInter fun N =>
      MeasurableSet.iInter fun hN => ?_
    exact measurableSet_le measurable_const (measurable_passExcess _ _ _)
  · exact MeasurableSet.const _

/-- The window tests depend only on the vertices at the indices `-(k+1), …, k+1`. -/
theorem window_congr_mp (k : ℕ) {p q : ℤ → ℤ × ℤ}
    (h : ∀ i : ℤ, -((k : ℤ) + 1) ≤ i → i ≤ (k : ℤ) + 1 → p i = q i) (ω : Config)
    (hw : Window μ J o n₀ I δ c i₁ Λ nΛ k p ω) : Window μ J o n₀ I δ c i₁ Λ nΛ k q ω := by
  have h1 : ∀ j : ℕ, j ≤ k + 1 → p (j : ℤ) = q (j : ℤ) := fun j hj => h j (by omega) (by omega)
  have h2 : ∀ j : ℕ, j ≤ k + 1 → p (-(j : ℤ)) = q (-(j : ℤ)) := fun j hj => h _ (by omega) (by omega)
  have h3 : ∀ m : ℕ, m ≤ k → p ((m : ℤ) + 1) = q ((m : ℤ) + 1) := fun m hm => h _ (by omega) (by omega)
  have h4 : ∀ m : ℕ, m ≤ k → p (-(m : ℤ) - 1) = q (-(m : ℤ) - 1) := fun m hm =>
    h _ (by omega) (by omega)
  obtain ⟨a, b, c', d⟩ := hw
  refine ⟨fun j hj1 hj2 => ?_, fun i hi N hN => ?_, fun i hi N hN => ?_, fun e he m hm hmk => ?_⟩
  · rw [← h1 j hj2, ← h2 j hj2]
    exact a j hj1 hj2
  · rw [← h1 N hN, ← h2 N hN]
    exact b i hi N hN
  · rw [← h1 N hN, ← h2 N hN]
    exact c' i hi N hN
  · rw [← h1 m (by omega), ← h3 m hmk, ← h2 m (by omega), ← h4 m hmk]
    exact d e he m hm hmk

theorem window_congr (k : ℕ) {p q : ℤ → ℤ × ℤ}
    (h : ∀ i : ℤ, -((k : ℤ) + 1) ≤ i → i ≤ (k : ℤ) + 1 → p i = q i) (ω : Config) :
    Window μ J o n₀ I δ c i₁ Λ nΛ k p ω ↔ Window μ J o n₀ I δ c i₁ Λ nΛ k q ω :=
  ⟨window_congr_mp μ J o n₀ I δ c i₁ Λ nΛ k h ω,
    window_congr_mp μ J o n₀ I δ c i₁ Λ nΛ k (fun i h1 h2 => (h i h1 h2).symm) ω⟩

/-- The finite condition of the word `u` of length `k + 1`: the template condition of `codeE` (the symmetric
segment is self-avoiding and geodesic) together with the window tests. -/
def E (k : ℕ) (u : Fin (k + 1) → Fin 4 × Fin 4) : Set Config :=
  Bigeo.Part2.codeE o k u ∩
    {ω | Window μ J o n₀ I δ c i₁ Λ nΛ k (Bigeo.Part2.decode o (Bigeo.Part2.extWord k u)) ω}

theorem measurableSet_E (k : ℕ) (u : Fin (k + 1) → Fin 4 × Fin 4) :
    MeasurableSet (E μ J o n₀ I δ c i₁ Λ nΛ k u) :=
  (Bigeo.Part2.measurableSet_codeE o k u).inter (measurableSet_window μ J o n₀ I δ c i₁ Λ nΛ k _)

theorem mem_E_iff (k : ℕ) (ξ : ℕ → Fin 4 × Fin 4) (ω : Config) :
    ω ∈ E μ J o n₀ I δ c i₁ Λ nΛ k (fun i => ξ i) ↔
      (Bigeo.Part2.InjSeg (Bigeo.Part2.decode o ξ) k ∧
        Bigeo.Part2.segCost ω (Bigeo.Part2.decode o ξ) (-((k : ℤ) + 1)) (2 * k + 2) =
          passageTime ω (Bigeo.Part2.decode o ξ (-((k : ℤ) + 1))) (Bigeo.Part2.decode o ξ ((k : ℤ) + 1))) ∧
      Window μ J o n₀ I δ c i₁ Λ nΛ k (Bigeo.Part2.decode o ξ) ω := by
  have hag : ∀ n < k + 1, Bigeo.Part2.extWord k (fun i => ξ i) n = ξ n := fun n hn => by
    simp [Bigeo.Part2.extWord, hn]
  have hp : ∀ i, -((k : ℤ) + 1) ≤ i → i ≤ (k : ℤ) + 1 →
      Bigeo.Part2.decode o (Bigeo.Part2.extWord k fun i => ξ i) i = Bigeo.Part2.decode o ξ i :=
    fun i h1 h2 => Bigeo.Part2.decode_congr o hag h1 h2
  unfold E
  rw [Set.mem_inter_iff, Bigeo.Part2.mem_codeE_iff, Set.mem_ofPred_eq,
    window_congr μ J o n₀ I δ c i₁ Λ nΛ k hp ω]

/-- **Closed word tests for lines through a site**: the family of coded paths through `o` with the stated
tests is `𝓕`-closed. -/
theorem isFClosed_aux :
    Bigeo.IsFClosed (fun ω : Config => {ξ : ℕ → Fin 4 × Fin 4 |
      Function.Injective (Bigeo.Part2.decode o ξ) ∧ IsBigeodesic ω (Bigeo.Part2.decode o ξ) ∧
      (∀ j : ℕ, n₀ ≤ j → fderiv ℝ (⇑μ.1) (toPlane ((Bigeo.Part2.decode o ξ) j - o)) ∈ J ∧
        fderiv ℝ (⇑μ.1) (-toPlane ((Bigeo.Part2.decode o ξ) (-(j : ℤ)) - o)) ∈ J) ∧
      (∀ i ∈ I, ∀ N : ℕ, δ ≤ passExcess ω (o + (i, 0)) ((Bigeo.Part2.decode o ξ) (-(N : ℤ))) ((Bigeo.Part2.decode o ξ) N)) ∧
      (∀ i : ℤ, i₁ ≤ i → ∀ N : ℕ,
        c ≤ passExcess ω (o + (i, 0)) ((Bigeo.Part2.decode o ξ) (-(N : ℤ))) ((Bigeo.Part2.decode o ξ) N)) ∧
      (∀ e ∈ Λ, ∀ m : ℕ, m < nΛ →
        (e : Sym2 (ℤ × ℤ)) ≠ s((Bigeo.Part2.decode o ξ) (m : ℤ), (Bigeo.Part2.decode o ξ) ((m : ℤ) + 1)) ∧
          (e : Sym2 (ℤ × ℤ)) ≠ s((Bigeo.Part2.decode o ξ) (-(m : ℤ)), (Bigeo.Part2.decode o ξ) (-(m : ℤ) - 1)))}) := by
  refine ⟨E μ J o n₀ I δ c i₁ Λ nΛ, measurableSet_E μ J o n₀ I δ c i₁ Λ nΛ, fun ω => ?_⟩
  ext ξ
  simp only [Set.mem_ofPred_eq]
  have hcode : (Function.Injective (Bigeo.Part2.decode o ξ) ∧ IsBigeodesic ω (Bigeo.Part2.decode o ξ)) ↔
      ∀ k : ℕ, ω ∈ Bigeo.Part2.codeE o k (fun i => ξ i) := by
    have := Set.ext_iff.1 (Bigeo.Part2.codeSet_eq o ω) ξ
    exact this
  constructor
  · rintro ⟨hinj, hbg, hC, hD, hE, hF⟩ k
    rw [mem_E_iff]
    refine ⟨(Bigeo.Part2.mem_codeE_iff o k ξ ω).1 (hcode.1 ⟨hinj, hbg⟩ k),
      fun j hj _ => hC j hj, fun i hi N _ => hD i hi N, fun i hi N _ => hE i hi N,
      fun e he m hm _ => hF e he m hm⟩
  · intro h
    have h' := fun k => (mem_E_iff μ J o n₀ I δ c i₁ Λ nΛ k ξ ω).1 (h k)
    obtain ⟨hinj, hbg⟩ := hcode.2 fun k => (Bigeo.Part2.mem_codeE_iff o k ξ ω).2 (h' k).1
    refine ⟨hinj, hbg, fun j hj => ?_, fun i hi N => ?_, fun i hi N => ?_, fun e he m hm => ?_⟩
    · exact (h' j).2.1 j hj (by omega)
    · exact (h' N).2.2.1 i hi N (by omega)
    · exact (h' N).2.2.2.1 i hi N (by omega)
    · exact (h' m).2.2.2.2 e he m hm (le_refl _)

end Window

end AhlbergHoffman.Ordinary.ClosedWordTestsForLinesAux
