/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.MarkedCoalescence.PlusSideSymmetric
public import AhlbergHoffman.A2.PartE.Route.Trap

/-!
# Finite marked traps

The nonzero winding support together with the two
finite ray prefixes is a finite set closed under the successor in its phase.
-/

@[expose] public section
open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux PartB.CornerFlux.Contour OneCorner
namespace MarkedCoalescenceAux

/-- The two strict phases are disjoint. -/
theorem phase_not_both {a : Vertex → ℝ} {s : ℝ} {σ : Bool} {y : Vertex}
    (h : if σ then a y < s else s < a y)
    (h' : if !σ then a y < s else s < a y) : False := by
  cases σ <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true,
    ite_false, ite_true] at h h' <;> exact (lt_asymm h h')

/-- Two vertices in the same strict phase satisfy the winding constancy premise. -/
theorem phase_same {a : Vertex → ℝ} {s : ℝ} {σ : Bool} {y y' : Vertex}
    (h : if σ then a y < s else s < a y)
    (h' : if σ then a y' < s else s < a y') :
    (s < a y ∧ s < a y') ∨ (a y < s ∧ a y' < s) := by
  cases σ
  · exact Or.inl ⟨h, h'⟩
  · exact Or.inr ⟨h, h'⟩

/-- A finite winding support and two ray prefixes give a finite successor trap. -/
theorem finite_trap_of_winding (a : Vertex → ℝ) (s : ℝ)
    (r : Bool → ℤ → ℕ → Vertex) (f : Bool → Vertex → Vertex)
    (hphase : ∀ (σ : Bool) n k, if σ then a (r σ n k) < s else s < a (r σ n k))
    (hstep : ∀ σ n k, f σ (r σ n k) = r σ n (k + 1))
    (hadj : ∀ σ y, Planar.squareLattice.Adj y (f σ y))
    (hfphase : ∀ (σ : Bool) y, (if σ then a y < s else s < a y) →
      if σ then a (f σ y) < s else s < a (f σ y))
    (hinj : ∀ σ n, Function.Injective (r σ n))
    (σ : Bool) (m₁ m₂ : ℤ) (i j : ℕ) (hij : r σ m₁ i = r σ m₂ j)
    (W : Vertex → ℤ) (R : ℤ) (hR : ∀ y, R ≤ max |y.1| |y.2| → W y = 0)
    (hconst : ∀ y y', Planar.squareLattice.Adj y y' →
      y ∉ r σ m₁ '' Iic i ∪ r σ m₂ '' Iic j →
      y' ∉ r σ m₁ '' Iic i ∪ r σ m₂ '' Iic j →
      ((s < a y ∧ s < a y') ∨ (a y < s ∧ a y' < s)) → W y = W y')
    (hjump : ∀ k, m₁ < k → k < m₂ →
      r σ k 0 ∉ r σ m₁ '' Iic i ∪ r σ m₂ '' Iic j → W (r σ k 0) ≠ W (r (!σ) k 0)) :
    ∃ B : Finset Vertex, r σ m₁ i ∈ B ∧
      (∀ n, m₁ < n → n < m₂ → r σ n 0 ∈ B) ∧
      ∀ y ∈ B, y ≠ r σ m₁ i → (if σ then a y < s else s < a y) → f σ y ∈ B := by
  classical
  let S := r σ m₁ '' Iic i ∪ r σ m₂ '' Iic j
  have hSph : ∀ y ∈ S, if σ then a y < s else s < a y := by
    rintro y (⟨l, -, rfl⟩ | ⟨l, -, rfl⟩)
    · exact hphase σ m₁ l
    · exact hphase σ m₂ l
  have hSfin : S.Finite := ((Set.finite_Iic i).image _).union ((Set.finite_Iic j).image _)
  have hbox : {y | W y ≠ 0} ⊆ Set.Icc ((-R, -R) : Vertex) (R, R) := by
    intro y hy
    by_contra hnot
    apply hy
    apply hR
    have e1 := abs_cases y.1
    have e2 := abs_cases y.2
    simp only [Set.mem_Icc, Prod.le_def, not_and_or, not_le] at hnot
    rw [le_max_iff]
    omega
  have hfin : ({y | W y ≠ 0} ∪ S).Finite := ((Set.finite_Icc _ _).subset hbox).union hSfin
  have hwS : r σ m₁ i ∈ S := Or.inl ⟨i, Set.mem_Iic.2 le_rfl, rfl⟩
  refine ⟨hfin.toFinset, hfin.mem_toFinset.2 (Or.inr hwS), ?_, ?_⟩
  · intro n hn1 hn2
    refine hfin.mem_toFinset.2 ?_
    by_cases hx : r σ n 0 ∈ S
    · exact Or.inr hx
    · refine Or.inl ?_
      have hne := hjump n hn1 hn2 hx
      have hnS : ∀ k, r (!σ) n k ∉ S := fun k hk =>
        phase_not_both (hSph _ hk) (hphase (!σ) n k)
      have hconst' : ∀ k, W (r (!σ) n k) = W (r (!σ) n 0) := by
        intro k
        induction k with
        | zero => rfl
        | succ k ih =>
          rw [← ih]
          exact (hconst _ _ (by rw [← hstep]; exact hadj _ _)
            (hnS k) (hnS (k + 1)) (phase_same (hphase _ _ _) (hphase _ _ _))).symm
      obtain ⟨k, hk⟩ := PartE.trap_exists_far (hinj (!σ) n) R
      have h0 : W (r (!σ) n 0) = 0 := by
        rw [← hconst' k]
        exact hR _ hk
      intro hW0
      exact hne (hW0.trans h0.symm)
  · intro y hyB hyw hph
    have hy := hfin.mem_toFinset.1 hyB
    refine hfin.mem_toFinset.2 ?_
    by_cases hyS : y ∈ S
    · refine Or.inr ?_
      rcases hyS with ⟨l, hl, rfl⟩ | ⟨l, hl, rfl⟩
      · have hli : l < i := lt_of_le_of_ne hl (fun h => hyw (h ▸ rfl))
        rw [hstep]
        exact Or.inl ⟨l + 1, hli, rfl⟩
      · have hlj : l < j := lt_of_le_of_ne hl (fun h => hyw (by rw [hij, h]))
        rw [hstep]
        exact Or.inr ⟨l + 1, hlj, rfl⟩
    · have hWy : W y ≠ 0 := hy.resolve_right hyS
      by_cases hy'S : f σ y ∈ S
      · exact Or.inr hy'S
      · refine Or.inl ?_
        show W (f σ y) ≠ 0
        rw [← hconst y _ (hadj _ _) hyS hy'S (phase_same hph (hfphase _ _ hph))]
        exact hWy

end MarkedCoalescenceAux

/-- Conditional on winding, phase preservation and simplicity, the marked trap is finite. -/
theorem Route.F825 (hF824 : Stmt.F824) (hF807 : Stmt.F807)
    (hF806 : Stmt.F806) (hF870 : Stmt.F870) : Stmt.F825 := by
  intro P inst hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc A₀ Ms hMs hA₀
    H₀ hH₀ hA X hX R hR Q₀ hQ₀ Xb hXb D hD G hG
  have hw := hF824 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG
  have hp := hF807 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG
  have hd := hF806 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD
  have hi := hF870 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG
  filter_upwards [hw, hp, hd, hi] with ω hw hp hd hi
  intro ξ hω hξ σ h m₁ m₂ hm i j hij hfirst
  subst ω
  obtain ⟨hl, hu⟩ := hd ξ rfl hξ.2.1
  have hdom (τ : Bool) : markedSideDomain C J O D τ ξ := by
    cases τ
    · exact hu
    · exact hl
  let r := fun τ n => markedSideRay C J O D G τ ξ n (hdom τ)
  let f := fun τ => markedLineSucc C J O D G τ ξ (hdom τ)
  have hfield (τ : Bool) y (hy : if τ then Profile (D.bAt ξ.ρ) ξ.ω ξ.t y < ξ.s
      else ξ.s < Profile (D.bAt ξ.ρ) ξ.ω ξ.t y) (k : ℕ) :
      if τ then Profile (D.bAt ξ.ρ) ξ.ω ξ.t
        (markedRay G ξ.ω ξ.ρ (markedSideTime C J O D τ ξ (hdom τ)) y k) < ξ.s
      else ξ.s < Profile (D.bAt ξ.ρ) ξ.ω ξ.t
        (markedRay G ξ.ω ξ.ρ (markedSideTime C J O D τ ξ (hdom τ)) y k) := by
    cases τ
    · exact (hp ξ rfl hξ hl hu y).1 hy k
    · exact (hp ξ rfl hξ hl hu y).2 hy k
  have hphase (τ : Bool) n k : if τ then Profile (D.bAt ξ.ρ) ξ.ω ξ.t (r τ n k) < ξ.s
      else ξ.s < Profile (D.bAt ξ.ρ) ξ.ω ξ.t (r τ n k) := by
    cases τ
    · exact hfield false (markedXMinus D ξ n)
        (profile_markedXPlus_lt_lt_markedXMinus ξ n).2 k
    · exact hfield true (markedXPlus D ξ n)
        (profile_markedXPlus_lt_lt_markedXMinus ξ n).1 k
  have hadj τ y : Planar.squareLattice.Adj y (f τ y) := by
    rw [← AhlbergHoffman.Glue.grid_eq_squareLattice]
    exact PartE.fieldRay_adj (fun ω u => G ω ξ.ρ u) ξ.ω _ y 0
  have hinj τ n : Function.Injective (r τ n) := by
    cases τ
    · exact (hi ξ rfl hξ false (hdom false) (markedXMinus D ξ n)).2.2
    · exact (hi ξ rfl hξ true (hdom true) (markedXPlus D ξ n)).2.2
  obtain ⟨W, ⟨R₀, hR₀⟩, hconst, hjump⟩ := hw ξ rfl hξ σ h (hdom (!σ)) m₁ m₂ hm i j hij hfirst
    (r σ m₁ '' Iic i ∪ r σ m₂ '' Iic j) rfl
  exact MarkedCoalescenceAux.finite_trap_of_winding _ ξ.s r f hphase
    (fun τ n k => MarkedCoalescenceAux.markedSideRay_succ C J O D G τ ξ n (hdom τ) k)
    hadj (fun τ y hy => hfield τ y hy 1) hinj σ m₁ m₂ i j hij W R₀ hR₀ hconst hjump

end AhlbergHoffman.A2.PartF
