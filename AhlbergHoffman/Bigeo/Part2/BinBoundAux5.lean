/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Part2.BinBoundAux4
public import AhlbergHoffman.Infra.RayGlue

/-!
# Helpers for the expected edge–label multiplicity: confinement of base rays across a raised edge

Rays are injective when finite geodesics are unique; a base ray of `X` from `y` which crosses the raised edge
only as its first step stays in the enlarged cone, using confinement in the raised environment `Y`.
-/

@[expose] public section

open Filter Set MeasureTheory
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.Bigeo.Part2

variable {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)}

theorem isRay_injective_of_unique {ω : Config}
    (hu : ∀ u v : ℤ × ℤ, ∃! p : grid.Walk u v, IsGeodesic ω p) {g : ℕ → ℤ × ℤ} (hg : IsRay ω g) :
    Function.Injective g := by
  have key : ∀ i j : ℕ, i < j → g i ≠ g j := by
    intro i j hij hgij
    have hr := isRay_tail hg i
    obtain ⟨hadj, hgeo⟩ := hr
    set g' : ℕ → ℤ × ℤ := fun n => g (n + i) with hg'
    have e : g' (j - i) = g' 0 := by
      simp only [hg']
      have : j - i + i = j := by omega
      rw [this, zero_add]; exact hgij.symm
    have hq : IsGeodesic ω ((Glue.rayPrefix g' hadj (j - i)).copy rfl e) := by
      have h1 := Glue.isGeodesic_rayPrefix hadj hgeo (j - i)
      unfold IsGeodesic at h1 ⊢
      rw [Glue.walkCost_copy, h1, e]
    have hnil : IsGeodesic ω (SimpleGraph.Walk.nil : grid.Walk (g' 0) (g' 0)) := by
      unfold IsGeodesic
      rw [Shape.passageTime_self]; rfl
    have := (hu _ _).unique hq hnil
    have hl := congrArg SimpleGraph.Walk.length this
    rw [SimpleGraph.Walk.length_copy, Glue.length_rayPrefix] at hl
    simp at hl
    omega
  intro a b hab
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact key a b h hab
  · exact key b a h hab.symm

/-- A base ray of `X` from `y`, with `Y ≥ X` equal to `X` off the edge `{y, y'}`, stays in the enlarged
cone if every injective ray of `Y` from `y` or `y'` with the same label is confined. -/
theorem base_ray_confined
    (h05 : ∀ (ω ω' : Config) (F : Finset Edge), (∀ e ∉ F, ω' e = ω e) → ∀ x y : ℤ × ℤ,
      |(passageTime ω' x y : ℝ) - passageTime ω x y| ≤ ∑ e ∈ F, |(ω' e : ℝ) - ω e|)
    (h07 : ∀ (ω ω' : Config), (∀ e, ω e ≤ ω' e) → ∀ g : ℕ → ℤ × ℤ, IsRay ω g →
      (∀ (n : ℕ) (e : Edge), (e : Sym2 (ℤ × ℤ)) = s(g n, g (n + 1)) → ω' e = ω e) → IsRay ω' g)
    {X Y : Config} (hu : ∀ u v : ℤ × ℤ, ∃! p : grid.Walk u v, IsGeodesic X p)
    (hle : ∀ e, X e ≤ Y e) {y y' : ℤ × ℤ} (hadj : grid.Adj y y') (e' : Edge)
    (he' : (e' : Sym2 (ℤ × ℤ)) = s(y, y')) (hEq : ∀ e : Edge, e ≠ e' → Y e = X e)
    (cone : ℤ × ℤ → ℝ → Set Plane) (H Hc : ℝ) (lam : Plane →L[ℝ] ℝ)
    (hcone : cone y' H ⊆ cone y Hc) (hmono : cone y H ⊆ cone y Hc) (hself : toPlane y ∈ cone y Hc)
    (hY : ∀ z, (z = y ∨ z = y') → ∀ g : ℕ → ℤ × ℤ, g 0 = z → Function.Injective g → IsRay Y g →
      BusemannLinearTo Y g lam → ∀ n, toPlane (g n) ∈ cone z H)
    {g : ℕ → ℤ × ℤ} (hg0 : g 0 = y) (hg : IsRay X g) (hl : BusemannLinearTo X g lam) :
    ∀ n, toPlane (g n) ∈ cone y Hc := by
  classical
  have hinj := isRay_injective_of_unique hu hg
  have hF : ∀ e ∉ ({e'} : Finset Edge), Y e = X e := fun e he =>
    hEq e (by simpa using he)
  by_cases hav : ∀ n : ℕ, (e' : Sym2 (ℤ × ℤ)) ≠ s(g n, g (n + 1))
  · have hrY : IsRay Y g := h07 X Y hle g hg fun n e hne => hEq e fun h => hav n (by rw [← h]; exact hne)
    have hbY := blt_of_finite_diff h05 {e'} hF hrY hl
    exact fun n => hmono (hY y (Or.inl rfl) g hg0 hinj hrY hbY n)
  · have hav' : ∃ n : ℕ, (e' : Sym2 (ℤ × ℤ)) = s(g n, g (n + 1)) := by
      by_contra hc; exact hav fun n h => hc ⟨n, h⟩
    obtain ⟨n0, hn0⟩ := hav'
    rw [he'] at hn0
    have hn0' : n0 = 0 := by
      have : y = g n0 ∨ y = g (n0 + 1) :=
        Sym2.mem_iff.1 (show y ∈ s(g n0, g (n0 + 1)) from hn0 ▸ Sym2.mem_mk_left y y')
      rcases this with h | h
      · exact hinj (h.symm.trans hg0.symm)
      · have := hinj (h.symm.trans hg0.symm); omega
    subst hn0'
    have hg1 : g 1 = y' := by
      have h2 : s(y, y') = s(g 0, g 1) := hn0
      rw [hg0] at h2
      rcases Sym2.eq_iff.1 h2 with ⟨_, h⟩ | ⟨h1, h2'⟩
      · exact h.symm
      · exact absurd h2'.symm hadj.ne
    have hgt : IsRay X (fun n => g (n + 1)) := isRay_tail hg 1
    have hbt : BusemannLinearTo X (fun n => g (n + 1)) lam := (busemannLinearTo_tail_iff 1).2 hl
    have hav2 : ∀ n : ℕ, (e' : Sym2 (ℤ × ℤ)) ≠ s(g (n + 1), g (n + 1 + 1)) := by
      intro n h
      rw [he'] at h
      have : y = g (n + 1) ∨ y = g (n + 1 + 1) :=
        Sym2.mem_iff.1 (show y ∈ s(g (n + 1), g (n + 1 + 1)) from h ▸ Sym2.mem_mk_left y y')
      rcases this with h | h
      · have := hinj (h.symm.trans hg0.symm); omega
      · have := hinj (h.symm.trans hg0.symm); omega
    have hrY : IsRay Y (fun n => g (n + 1)) := h07 X Y hle _ hgt fun n e hne =>
      hEq e fun h => hav2 n (by rw [← h]; exact hne)
    have hbY := blt_of_finite_diff h05 {e'} hF hrY hbt
    have hconf := hY y' (Or.inr rfl) (fun n => g (n + 1)) hg1
      (fun a b hab => by have := hinj hab; omega) hrY hbY
    intro n
    cases n with
    | zero => rw [hg0]; exact hself
    | succ n => exact hcone (hconf n)

end AhlbergHoffman.Bigeo.Part2
