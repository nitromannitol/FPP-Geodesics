/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Part2.ForkCountAux2
public import AhlbergHoffman.Bigeo.Part2.ForkCountAux5

/-!
# Fork counting helpers: one group of fork sites with a common label

For fork sites with a common witnessing label `ρ`: the lower rays coalesce, a common past vertex `o` exists,
and the geodesics from `o` form a tree.
-/

@[expose] public section

open Filter AhlbergHoffman AhlbergHoffman.R418 AhlbergHoffman.Bigeo
open scoped NNReal

namespace AhlbergHoffman.Bigeo.Part2.ForkCount

variable {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)}

theorem group_credit (J : Chart μ D₀) {ω : Config} {b₀ : ℝ≥0} {n : ℕ} (hn : 2 ≤ n)
    (huniq : ∀ u v : ℤ × ℤ, ∃! p : grid.Walk u v, IsGeodesic ω p)
    (hcoal : ∀ ρ ∈ exceptional J ω, ∀ x y : ℤ × ℤ, ∀ g ∈ rays ω x, ∀ h ∈ rays ω y,
      BusemannLinearTo ω g (-ρ) → BusemannLinearTo ω h (-ρ) → R418.Coalesce g h)
    (hlab : ∀ g : ℤ → ℤ × ℤ, Function.Injective g → IsBigeodesic ω g →
      ∃ ρ : Plane →L[ℝ] ℝ, BusemannLinearTo ω (upperArm g) ρ ∧ BusemannLinearTo ω (lowerArm g) (-ρ))
    (hU : ω ∈ usableBox b₀ n) {ρ : Plane →L[ℝ] ℝ} (hρ : ρ ∈ J.arc) (G : Finset (ℤ × ℤ))
    (hG : ∀ x ∈ G, |x.1| ≤ n ∧ |x.2| ≤ n ∧ ∃ p q : ℤ → ℤ × ℤ, Function.Injective p ∧
      IsBigeodesic ω p ∧ Function.Injective q ∧ IsBigeodesic ω q ∧
      BusemannLinearTo ω (upperArm p) ρ ∧ BusemannLinearTo ω (upperArm q) ρ ∧
      (∀ k : ℤ, k ≤ 0 → p k = q k) ∧ p 0 = x ∧ p 1 ≠ q 1) :
    ∃ E : Finset Edge, n * G.card ≤ 4 * E.card ∧ ∀ e ∈ E, b₀ ≤ ω e ∧
      (∀ w ∈ (e : Sym2 (ℤ × ℤ)), |w.1| ≤ 2 * (n : ℤ) ∧ |w.2| ≤ 2 * (n : ℤ)) ∧
      ρ ∈ edgeLabels J ω e := by
  classical
  rcases G.eq_empty_or_nonempty with rfl | ⟨x0, hx0⟩
  · exact ⟨∅, by simp, by simp⟩
  have hG' : ∀ x ∈ G, ∃ p q : ℤ → ℤ × ℤ, Function.Injective p ∧
      IsBigeodesic ω p ∧ Function.Injective q ∧ IsBigeodesic ω q ∧
      BusemannLinearTo ω (upperArm p) ρ ∧ BusemannLinearTo ω (upperArm q) ρ ∧
      (∀ k : ℤ, k ≤ 0 → p k = q k) ∧ p 0 = x ∧ p 1 ≠ q 1 := fun x hx => (hG x hx).2.2
  choose! P Q hPi hPb hQi hQb hPl hQl hag hP0 hne using hG'
  have hQ0 : ∀ x ∈ G, Q x 0 = x := fun x hx => by rw [← hag x hx 0 le_rfl, hP0 x hx]
  have hlow : ∀ x ∈ G, BusemannLinearTo ω (lowerArm (P x)) (-ρ) := by
    intro x hx
    obtain ⟨ρ', hu, hl⟩ := hlab (P x) (hPi x hx) (hPb x hx)
    rw [label_unique (hPl x hx) hu]; exact hl
  have hrayP : ∀ x ∈ G, upperArm (P x) ∈ rays ω x := fun x hx => by
    have := upperArm_mem_rays (hPb x hx); rwa [hP0 x hx] at this
  have hrayQ : ∀ x ∈ G, upperArm (Q x) ∈ rays ω x := fun x hx => by
    have := upperArm_mem_rays (hQb x hx); rwa [hQ0 x hx] at this
  have hexc : ρ ∈ exceptional J ω := by
    refine ⟨hρ, Or.inl ⟨x0, upperArm (P x0), hrayP x0 hx0, upperArm (Q x0), hrayQ x0 hx0, ?_,
      hPl x0 hx0, hQl x0 hx0⟩⟩
    intro h
    exact hne x0 hx0 (by simpa [upperArm] using congrFun h 1)
  have hco : ∀ x ∈ G, R418.Coalesce (lowerArm (P x0)) (lowerArm (P x)) := by
    intro x hx
    refine hcoal ρ hexc x0 x _ ?_ _ ?_ (hlow x0 hx0) (hlow x hx)
    · have := lowerArm_mem_rays (hPb x0 hx0); rwa [hP0 x0 hx0] at this
    · have := lowerArm_mem_rays (hPb x hx); rwa [hP0 x hx] at this
  choose! aa bb hab using hco
  set A : ℕ := ∑ x ∈ G, aa x with hA
  have hAle : ∀ x ∈ G, aa x ≤ A := fun x hx => Finset.single_le_sum (f := aa) (fun _ _ => Nat.zero_le _) hx
  set o : ℤ × ℤ := P x0 (-(A : ℤ)) with ho
  let k : ℤ × ℤ → ℕ := fun x => bb x + (A - aa x)
  have hk : ∀ x ∈ G, P x (-(k x : ℤ)) = o := by
    intro x hx
    have := hab x hx (A - aa x)
    simp only [lowerArm] at this
    rw [Nat.add_sub_cancel' (hAle x hx)] at this
    exact this.symm
  have hkQ : ∀ x ∈ G, Q x (-(k x : ℤ)) = o := fun x hx => by
    rw [← hag x hx _ (by omega)]; exact hk x hx
  let r : ↥G × Bool → ℤ → ℤ × ℤ := fun i => if i.2 then P i.1.1 else Q i.1.1
  have hri : ∀ i, Function.Injective (r i) := by
    rintro ⟨x, b⟩; cases b
    · exact hQi x.1 x.2
    · exact hPi x.1 x.2
  have hrb : ∀ i, IsBigeodesic ω (r i) := by
    rintro ⟨x, b⟩; cases b
    · exact hQb x.1 x.2
    · exact hPb x.1 x.2
  have hrl : ∀ i, BusemannLinearTo ω (upperArm (r i)) ρ := by
    rintro ⟨x, b⟩; cases b
    · exact hQl x.1 x.2
    · exact hPl x.1 x.2
  have hr0 : ∀ i, r i 0 = i.1.1 := by
    rintro ⟨x, b⟩; cases b
    · exact hQ0 x.1 x.2
    · exact hP0 x.1 x.2
  have hrk : ∀ i, r i (-(k i.1.1 : ℤ)) = o := by
    rintro ⟨x, b⟩; cases b
    · exact hkQ x.1 x.2
    · exact hk x.1 x.2
  let a : ↥G × Bool → ℕ → ℤ × ℤ := fun i t => r i (-(k i.1.1 : ℤ) + t)
  let K : ↥G × Bool → ℕ := fun i => k i.1.1 + 1
  have hroot : ∀ i, a i 0 = o := fun i => by simp [a, hrk]
  have hray : ∀ i, a i ∈ rays ω o := fun i => ⟨hroot i, hrb i _⟩
  have hT : TreeData a o :=
    ⟨hroot, fun i j m m' h => Glue.treeLike_of_mem_rays huniq (hray i) (hray j) m m' h⟩
  have hrel : ∀ i (j : ℕ), a i (K i + j) = r i (1 + j) := by
    intro i j
    simp only [a, K]
    congr 1; push_cast; ring
  have ha1 : ∀ i, a i (k i.1.1 + 1) = r i 1 := by
    intro i; simpa using hrel i 0
  have haS : ∀ i, a i (k i.1.1) = r i 0 := by
    intro i; simp [a]
  have hbox : ∀ i, |(r i 1).1| ≤ n + 1 ∧ |(r i 1).2| ≤ n + 1 := by
    intro i
    obtain ⟨hadj, -⟩ := hrb i 0
    have h0 := hadj 0
    simp only [zero_add, Nat.cast_zero, Nat.cast_one, add_zero] at h0
    obtain ⟨c1, c2⟩ := adj_coords h0
    have hx := hG i.1.1 i.1.2
    rw [hr0 i] at c1 c2
    obtain ⟨hx1, hx2, -⟩ := hx
    rw [abs_le] at c1 c2 hx1 hx2
    constructor <;> rw [abs_le] <;> constructor <;> omega
  have : Nonempty (↥G × Bool) := ⟨(⟨x0, hx0⟩, true)⟩
  refine credit_edges J hn hU hρ hT r hri hrb hrl hrel hbox G ?_
  intro s hs
  refine ⟨mem_verts.2 ⟨(⟨s, hs⟩, true), k s, Nat.le_succ _, ?_⟩,
    a (⟨s, hs⟩, true) (k s + 1), a (⟨s, hs⟩, false) (k s + 1), ?_,
    ⟨(⟨s, hs⟩, true), k s, Nat.lt_succ_self _, ?_, rfl⟩,
    ⟨(⟨s, hs⟩, false), k s, Nat.lt_succ_self _, ?_, rfl⟩⟩
  · rw [haS]; exact hP0 s hs
  · rw [ha1, ha1]
    exact hne s hs
  · rw [haS]; exact hP0 s hs
  · rw [haS]; exact hQ0 s hs
end AhlbergHoffman.Bigeo.Part2.ForkCount
