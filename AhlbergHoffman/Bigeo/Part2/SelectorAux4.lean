/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Part2.SelectorAux3
public import AhlbergHoffman.Bigeo.Part2.BigeoEventAux

/-!
# Selector helpers 4: the `𝓕`-closed family of codes (topic `Selector`, P2-13)

`selF J H₀ a b ω`: codes `ξ` of injective bigeodesics `p` of `ω` through `0` whose arms lie in the cones
`Q^±(0, H₀)` and whose upper arm is weakly between the reference rays `a ω`, `b ω` (as a weak circular order of
the ray codes in the chart coordinates). It is `𝓕`-closed (display `eq:F-closed`): every condition is decided by
a finite prefix of `ξ`.
-/

@[expose] public section

open Set Filter
open scoped NNReal

namespace AhlbergHoffman.Bigeo.Part2

variable {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)}

/-- The digit sequence of the code of a ray in the chart coordinates. -/
def tdig (J : Chart μ D₀) (r : ℕ → ℤ × ℤ) : ℕ → Fin 4 := Planar.turnDigit (chartT J ∘ r)

theorem tdig_congr (J : Chart μ D₀) {r r' : ℕ → ℤ × ℤ} {k : ℕ} (h : ∀ i ≤ k + 1, r i = r' i) {i : ℕ}
    (hi : i ≤ k) : tdig J r i = tdig J r' i :=
  Planar.turnDigit_eq_of_agree (m := k + 1) (fun j hj => by simp [h j hj]) (by omega)

theorem measurableSet_local {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] [Inhabited α] (r : Ω → ℕ → α) (hr : ∀ n, Measurable fun ω => r ω n)
    (m : ℕ) (P : (ℕ → α) → Prop) (hP : ∀ x y : ℕ → α, (∀ j ≤ m, x j = y j) → (P x ↔ P y)) :
    MeasurableSet {ω | P (r ω)} := by
  let ext : (Fin (m + 1) → α) → ℕ → α := fun t j => if h : j < m + 1 then t ⟨j, h⟩ else default
  let tr : Ω → Fin (m + 1) → α := fun ω j => r ω j
  have htr : Measurable tr := measurable_pi_iff.2 fun j => hr (j : ℕ)
  have : {ω | P (r ω)} = tr ⁻¹' {t | P (ext t)} := by
    ext ω
    simp only [mem_ofPred_eq, mem_preimage]
    refine hP _ _ fun j hj => ?_
    have hj' : j < m + 1 := by omega
    simp [ext, tr, hj]
  rw [this]
  exact htr (Set.to_countable _).measurableSet

/-- The cone conditions on the arms of `p` up to index `k + 1`. -/
def ConeOK (J : Chart μ D₀) (H₀ : ℕ) (p : ℤ → ℤ × ℤ) (k : ℕ) : Prop :=
  ∀ n : ℕ, n ≤ k + 1 → toPlane (p n) ∈ upperCone J 0 H₀ ∧ toPlane (p (-(n : ℤ))) ∈ lowerCone J 0 H₀

/-- **The family of codes** of confined bigeodesics whose upper arm is weakly between `a ω` and `b ω`. -/
def selF (J : Chart μ D₀) (H₀ : ℕ) (a b : Config → ℕ → ℤ × ℤ) (ω : Config) :
    Set (ℕ → Fin 4 × Fin 4) :=
  {ξ | ξ ∈ codeSet 0 ω ∧ (∀ k, ConeOK J H₀ (decode 0 ξ) k) ∧
    WCyc (tdig J (a ω)) (tdig J (upperArm (decode 0 ξ))) (tdig J (b ω))}

/-- The finite conditions. -/
def selE (J : Chart μ D₀) (H₀ : ℕ) (a b : Config → ℕ → ℤ × ℤ) (k : ℕ)
    (u : Fin (k + 1) → Fin 4 × Fin 4) : Set Config :=
  codeE 0 k u ∩ {_ω | ConeOK J H₀ (decode 0 (extWord k u)) k} ∩
    {ω | WCycK k (tdig J (a ω)) (tdig J (upperArm (decode 0 (extWord k u)))) (tdig J (b ω))}

theorem measurableSet_selE (J : Chart μ D₀) (H₀ : ℕ) {a b : Config → ℕ → ℤ × ℤ}
    (ha : ∀ n, Measurable fun ω => a ω n) (hb : ∀ n, Measurable fun ω => b ω n) (k : ℕ)
    (u : Fin (k + 1) → Fin 4 × Fin 4) : MeasurableSet (selE J H₀ a b k u) := by
  refine ((measurableSet_codeE 0 k u).inter (MeasurableSet.const _)).inter ?_
  have := measurableSet_local (fun ω n => (a ω n, b ω n)) (fun n => (ha n).prodMk (hb n)) (k + 1)
    (fun x => WCycK k (tdig J (fun n => (x n).1)) (tdig J (upperArm (decode 0 (extWord k u))))
      (tdig J (fun n => (x n).2))) (by
      intro x y hxy
      refine WCycK.congr ?_ (fun i _ => rfl) ?_
      · intro i hi
        exact tdig_congr J (fun j hj => by simp [hxy j hj]) hi
      · intro i hi
        exact tdig_congr J (fun j hj => by simp [hxy j hj]) hi)
  exact this

theorem selF_eq (J : Chart μ D₀) (H₀ : ℕ) (a b : Config → ℕ → ℤ × ℤ) (ω : Config) :
    selF J H₀ a b ω = {ξ | ∀ k : ℕ, ω ∈ selE J H₀ a b k (fun i => ξ i)} := by
  ext ξ
  simp only [selF, selE, mem_ofPred_eq, mem_inter_iff, forall_and]
  have hag : ∀ k : ℕ, ∀ n < k + 1, ξ n = extWord k (fun i => ξ i) n := fun k n hn => by
    simp [extWord, hn]
  have hp : ∀ k : ℕ, ∀ i : ℤ, -((k : ℤ) + 1) ≤ i → i ≤ (k : ℤ) + 1 →
      decode 0 (extWord k fun i => ξ i) i = decode 0 ξ i := fun k i h1 h2 =>
    (decode_congr 0 (hag k) h1 h2).symm
  have hcone : ∀ k : ℕ, ConeOK J H₀ (decode 0 (extWord k fun i => ξ i)) k ↔ ConeOK J H₀ (decode 0 ξ) k := by
    intro k
    unfold ConeOK
    refine forall_congr' fun n => forall_congr' fun hn => ?_
    rw [hp k n (by omega) (by omega), hp k (-(n : ℤ)) (by omega) (by omega)]
  have hw : ∀ k : ℕ, WCycK k (tdig J (a ω)) (tdig J (upperArm (decode 0 (extWord k fun i => ξ i))))
      (tdig J (b ω)) ↔ WCycK k (tdig J (a ω)) (tdig J (upperArm (decode 0 ξ))) (tdig J (b ω)) := by
    intro k
    refine WCycK.congr (fun i _ => rfl) (fun i hi => ?_) (fun i _ => rfl)
    refine tdig_congr J (fun j hj => ?_) hi
    simp only [upperArm_apply]
    exact hp k j (by omega) (by omega)
  have hc : ξ ∈ codeSet 0 ω ↔ ∀ k : ℕ, ω ∈ codeE 0 k (fun i => ξ i) := by
    have := codeSet_eq 0 ω
    rw [this]; rfl
  simp only [← hc, hcone, hw]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1, h2⟩, (wCyc_iff_forall _ _ _).1 h3⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, h2, (wCyc_iff_forall _ _ _).2 h3⟩

theorem isFClosed_selF (J : Chart μ D₀) (H₀ : ℕ) {a b : Config → ℕ → ℤ × ℤ}
    (ha : ∀ n, Measurable fun ω => a ω n) (hb : ∀ n, Measurable fun ω => b ω n) :
    IsFClosed (fun ω => selF J H₀ a b ω) :=
  ⟨selE J H₀ a b, measurableSet_selE J H₀ ha hb, selF_eq J H₀ a b⟩

end AhlbergHoffman.Bigeo.Part2
