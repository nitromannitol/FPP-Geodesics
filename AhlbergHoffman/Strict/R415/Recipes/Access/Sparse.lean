/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Access.Selected
import Mathlib.Tactic

/-! # Sparse residue classes of the site lattice

A site `z` is written uniquely as
`z = ρ_v + S w`, with residue `v ∈ (ℤ/S)²` and quotient `w`. A thin sequence of
sites in one residue class becomes, after the quotient map, a thin sequence for
the matrix `S⁻¹E` with enlarged constants. These bounds persist on every type
and sparse-residue subsequence.
-/

@[expose] public noncomputable section

open Set Matrix

namespace AhlbergHoffman.Strict.R415.Recipes.Access

/-- The ℤ-basis of the site lattice. -/
def siteBasis : Module.Basis (Fin 2) ℤ Site := (Pi.basisFun ℝ (Fin 2)).restrictScalars ℤ

/-- Integer coordinates of a site. -/
def siteCoord (z : Site) (i : Fin 2) : ℤ := siteBasis.repr z i

theorem siteCoord_cast (z : Site) (i : Fin 2) : (siteCoord z i : ℝ) = (z : P4.Plane) i := by
  have h := (Pi.basisFun ℝ (Fin 2)).restrictScalars_repr_apply ℤ z i
  simp only [eq_intCast, Pi.basisFun_repr] at h
  exact h

/-- The site with prescribed integer coordinates. -/
def siteOfInt (v : Fin 2 → ℤ) : Site := siteBasis.equivFun.symm v

theorem siteCoord_siteOfInt (v : Fin 2 → ℤ) (i : Fin 2) : siteCoord (siteOfInt v) i = v i := by
  have h : siteBasis.equivFun (siteOfInt v) = v := siteBasis.equivFun.apply_symm_apply v
  simpa only [siteCoord, Module.Basis.equivFun_apply] using congrFun h i

theorem coe_siteOfInt (v : Fin 2 → ℤ) : ((siteOfInt v : Site) : P4.Plane) = fun i => (v i : ℝ) := by
  funext i
  rw [← siteCoord_cast, siteCoord_siteOfInt]

variable (S : ℕ+)

/-- The representative `ρ_v` of a residue class `v ∈ (ℤ/S)²`. -/
def residueSite (v : Fin 2 → Fin (S : ℕ)) : Site := siteOfInt fun i => ((v i : ℕ) : ℤ)

/-- The residue class of a site modulo `S`. -/
def residue (z : Site) : Fin 2 → Fin (S : ℕ) := fun i =>
  ⟨(siteCoord z i % (S : ℤ)).toNat, by
    have h0 : (0 : ℤ) ≤ siteCoord z i % (S : ℤ) := Int.emod_nonneg _ (by exact_mod_cast S.ne_zero)
    have h1 : siteCoord z i % (S : ℤ) < (S : ℤ) := Int.emod_lt_of_pos _ (by exact_mod_cast S.pos)
    omega⟩

/-- The quotient coordinate `w` of `z = ρ_v + S w`. -/
def quotientSite (z : Site) : Site := siteOfInt fun i => siteCoord z i / (S : ℤ)

/-- The sparse copy `ρ_v + S w` of the quotient site `w`. -/
def sparseSite (v : Fin 2 → Fin (S : ℕ)) (w : Site) : Site := residueSite S v + (S : ℤ) • w

theorem coe_sparseSite (v : Fin 2 → Fin (S : ℕ)) (w : Site) :
    (sparseSite S v w : P4.Plane) = (residueSite S v : P4.Plane) + (S : ℝ) • (w : P4.Plane) := by
  simp only [sparseSite, Submodule.coe_add, Submodule.coe_smul_of_tower]
  congr 1
  rw [← Int.cast_smul_eq_zsmul ℝ]
  simp

theorem sparseSite_injective (v : Fin 2 → Fin (S : ℕ)) : Function.Injective (sparseSite S v) := by
  intro w w' h
  have h' := congrArg (fun z : Site => (z : P4.Plane)) h
  simp only [coe_sparseSite, add_right_inj] at h'
  apply Subtype.ext
  exact smul_right_injective _ (by exact_mod_cast S.ne_zero : (S : ℝ) ≠ 0) h'

theorem sparseSite_residue_quotient (z : Site) :
    sparseSite S (residue S z) (quotientSite S z) = z := by
  apply Subtype.ext
  rw [coe_sparseSite]
  funext i
  simp only [residueSite, quotientSite, coe_siteOfInt, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    residue]
  rw [← siteCoord_cast]
  have h0 : (0 : ℤ) ≤ siteCoord z i % (S : ℤ) := Int.emod_nonneg _ (by exact_mod_cast S.ne_zero)
  have hx := Int.emod_add_mul_ediv (siteCoord z i) (S : ℤ)
  have hc : (((siteCoord z i % (S : ℤ)).toNat : ℕ) : ℤ) = siteCoord z i % (S : ℤ) :=
    Int.toNat_of_nonneg h0
  have hc' : ((((siteCoord z i % (S : ℤ)).toNat : ℕ) : ℤ) : ℝ) = ((siteCoord z i % (S : ℤ) : ℤ) : ℝ) :=
    congrArg (fun x : ℤ => (x : ℝ)) hc
  push_cast at hc' ⊢
  rw [hc']
  exact_mod_cast hx

/-- The residue representatives have sup norm at most `S`. -/
theorem norm_residueSite_le (v : Fin 2 → Fin (S : ℕ)) :
    ‖(residueSite S v : P4.Plane)‖ ≤ (S : ℝ) := by
  rw [residueSite, coe_siteOfInt]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  rw [Real.norm_eq_abs, abs_le]
  have h := (v i).isLt
  constructor
  · have : (0 : ℝ) ≤ (((v i : ℕ) : ℤ) : ℝ) := by positivity
    linarith
  · have : (((v i : ℕ) : ℤ) : ℝ) ≤ (S : ℝ) := by
      push_cast
      exact_mod_cast h.le
    exact this

theorem sub_quotientSite {v : Fin 2 → Fin (S : ℕ)} {z z' : Site}
    (hz : residue S z = v) (hz' : residue S z' = v) :
    (quotientSite S z' : P4.Plane) - (quotientSite S z : P4.Plane) =
      (S : ℝ)⁻¹ • ((z' : P4.Plane) - (z : P4.Plane)) := by
  have hS : (S : ℝ) ≠ 0 := by exact_mod_cast S.ne_zero
  conv_rhs => rw [← sparseSite_residue_quotient S z, ← sparseSite_residue_quotient S z']
  rw [coe_sparseSite, coe_sparseSite, hz, hz', add_sub_add_left_eq_sub, ← smul_sub, smul_smul,
    inv_mul_cancel₀ hS, one_smul]

theorem quotientSite_coe {v : Fin 2 → Fin (S : ℕ)} {z : Site} (hz : residue S z = v) :
    (quotientSite S z : P4.Plane) =
      (S : ℝ)⁻¹ • ((z : P4.Plane) - (residueSite S v : P4.Plane)) := by
  have hS : (S : ℝ) ≠ 0 := by exact_mod_cast S.ne_zero
  conv_rhs => rw [← sparseSite_residue_quotient S z]
  rw [coe_sparseSite, hz, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hS, one_smul]

/-! ### Thin sequences on residue classes -/

section Thin

variable {S}

theorem scaled_inv_mulVec {E : P4.PlaneMatrix} (hE : IsUnit E.det) (x : P4.Plane) :
    ((S : ℝ)⁻¹ • E)⁻¹ *ᵥ x = (S : ℝ) • (E⁻¹ *ᵥ x) := by
  have hS : (S : ℝ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast S.ne_zero)
  let _ : Invertible ((S : ℝ)⁻¹) := invertibleOfNonzero hS
  rw [Matrix.inv_smul E ((S : ℝ)⁻¹) hE, invOf_eq_inv, inv_inv, Matrix.smul_mulVec]

theorem scaled_inv_mulVec_quotient {E : P4.PlaneMatrix} (hE : IsUnit E.det) (x : P4.Plane) :
    ((S : ℝ)⁻¹ • E)⁻¹ *ᵥ ((S : ℝ)⁻¹ • x) = E⁻¹ *ᵥ x := by
  have hS : (S : ℝ) ≠ 0 := by exact_mod_cast S.ne_zero
  rw [scaled_inv_mulVec hE, Matrix.mulVec_smul, smul_smul, mul_inv_cancel₀ hS, one_smul]

/-- Changing the start point of a visiting tour costs at most the displacement. -/
theorem latticeVisitLength_le_start {Λ : Submodule ℤ P4.Plane} (x a : Λ) (l : List Λ) :
    P4.latticeVisitLength x l ≤ ‖(a : P4.Plane) - x‖ + P4.latticeVisitLength a l := by
  cases l with
  | nil => simp only [P4.latticeVisitLength, add_zero]; exact norm_nonneg _
  | cons z l =>
    simp only [P4.latticeVisitLength]
    have h : ‖(z : P4.Plane) - x‖ ≤ ‖(a : P4.Plane) - x‖ + ‖(z : P4.Plane) - a‖ := by
      calc ‖(z : P4.Plane) - x‖ = ‖((a : P4.Plane) - x) + ((z : P4.Plane) - a)‖ := by
            congr 1; abel
        _ ≤ _ := norm_add_le _ _
    linarith

/-- Omitting sites from a visiting tour does not increase its length. -/
theorem latticeVisitLength_filter_le {Λ : Submodule ℤ P4.Plane} (p : Λ → Bool) (l : List Λ) :
    ∀ x : Λ, P4.latticeVisitLength x (l.filter p) ≤ P4.latticeVisitLength x l := by
  induction l with
  | nil => intro x; exact le_rfl
  | cons a l ih =>
    intro x
    rw [List.filter_cons]
    split_ifs
    · simp only [P4.latticeVisitLength]
      linarith [ih a]
    · exact (ih x).trans (latticeVisitLength_le_start x a l)

theorem latticeVisitLength_map_quotient {v : Fin 2 → Fin (S : ℕ)} (l : List Site)
    (hl : ∀ z ∈ l, residue S z = v) :
    ∀ z₀ : Site, residue S z₀ = v →
      P4.latticeVisitLength (quotientSite S z₀) (l.map (quotientSite S)) =
        (S : ℝ)⁻¹ * P4.latticeVisitLength z₀ l := by
  induction l with
  | nil => intro z₀ _; simp only [List.map_nil, P4.latticeVisitLength, mul_zero]
  | cons a l ih =>
    intro z₀ hz₀
    have ha : residue S a = v := hl a (List.mem_cons_self ..)
    simp only [List.map_cons, P4.latticeVisitLength]
    rw [ih (fun z hz => hl z (List.mem_cons_of_mem _ hz)) a ha, sub_quotientSite S hz₀ ha,
      norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), mul_add]

theorem latticeVisitLength_map_quotient_zero {v : Fin 2 → Fin (S : ℕ)} (l : List Site)
    (hl : ∀ z ∈ l, residue S z = v) :
    P4.latticeVisitLength 0 (l.map (quotientSite S)) ≤
      (S : ℝ)⁻¹ * (‖(residueSite S v : P4.Plane)‖ + P4.latticeVisitLength 0 l) := by
  cases l with
  | nil =>
    simp only [List.map_nil, P4.latticeVisitLength, add_zero]
    positivity
  | cons a l =>
    have ha : residue S a = v := hl a (List.mem_cons_self ..)
    simp only [List.map_cons, P4.latticeVisitLength, ZeroMemClass.coe_zero, sub_zero]
    rw [latticeVisitLength_map_quotient l (fun z hz => hl z (List.mem_cons_of_mem _ hz)) a ha,
      quotientSite_coe S ha, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have h : ‖(a : P4.Plane) - (residueSite S v : P4.Plane)‖ ≤
        ‖(residueSite S v : P4.Plane)‖ + ‖(a : P4.Plane)‖ := by
      calc _ ≤ ‖(a : P4.Plane)‖ + ‖(residueSite S v : P4.Plane)‖ := norm_sub_le _ _
        _ = _ := add_comm _ _
    have hS : (0 : ℝ) ≤ (S : ℝ)⁻¹ := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h hS]

theorem isThinSequence_sublist {Λ : Submodule ℤ P4.Plane} {E : P4.PlaneMatrix} {H c δ : ℝ}
    {m₀ N : ℕ} {l l' : List Λ} (h : l'.Sublist l) (hl : P4.IsThinSequence E H c m₀ N δ l) :
    P4.IsThinSequence E H c m₀ N δ l' := by
  classical
  obtain ⟨horder, hbox, hcount, tour, htour, hcover⟩ := hl
  refine ⟨horder.sublist h, fun z hz => hbox z (h.subset hz), fun z => (h.count_le z).trans (hcount z),
    tour, htour, ?_⟩
  intro z hz
  exact hcover (List.mem_toFinset.2 (h.subset (List.mem_toFinset.1 hz)))

theorem isThinSequence_mono {Λ : Submodule ℤ P4.Plane} {E : P4.PlaneMatrix} {H H' c c' δ : ℝ}
    {m₀ m₀' N : ℕ} {l : List Λ} (hH : H ≤ H') (hc : c ≤ c') (hm : m₀ ≤ m₀')
    (hl : P4.IsThinSequence E H c m₀ N δ l) : P4.IsThinSequence E H' c' m₀' N δ l := by
  classical
  obtain ⟨horder, hbox, hcount, tour, htour, hcover⟩ := hl
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hN1 : (0 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  refine ⟨horder.imp fun hzw i => by linarith [hzw i], fun z hz => ?_, fun z => (hcount z).trans hm,
    tour, htour.trans (mul_le_mul_of_nonneg_right hc hN1), hcover⟩
  obtain ⟨h1, h2, h3, h4⟩ := hbox z hz
  refine ⟨by linarith, ?_, by linarith, by linarith⟩
  nlinarith [mul_le_mul_of_nonneg_right hc hN]

/-- A thin sequence inside one residue class is thin on the quotient lattice for
the matrix `S⁻¹E`, with the order/box error enlarged by the residue offset and
the length constant enlarged by `S`. -/
theorem isThinSequence_quotient {E : P4.PlaneMatrix} (hE : IsUnit E.det) {H c δ B : ℝ}
    {m₀ N : ℕ} (v : Fin 2 → Fin (S : ℕ))
    (hB : ∀ i, |(E⁻¹ *ᵥ (residueSite S v : P4.Plane)) i| ≤ B)
    {l : List Site} (hres : ∀ z ∈ l, residue S z = v)
    (hl : P4.IsThinSequence E H c m₀ N δ l) :
    P4.IsThinSequence ((S : ℝ)⁻¹ • E) (H + B) (c + S) m₀ N δ (l.map (quotientSite S)) := by
  classical
  obtain ⟨horder, hbox, hcount, tour, htour, hcover⟩ := hl
  have hS0 : (0 : ℝ) < S := by exact_mod_cast S.pos
  have hS1 : (1 : ℝ) ≤ S := Nat.one_le_cast.2 S.pos
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hcoord (z : Site) (hz : residue S z = v) :
      ((S : ℝ)⁻¹ • E)⁻¹ *ᵥ (quotientSite S z : P4.Plane) =
        E⁻¹ *ᵥ (z : P4.Plane) - E⁻¹ *ᵥ (residueSite S v : P4.Plane) := by
    rw [quotientSite_coe S hz, scaled_inv_mulVec_quotient hE, Matrix.mulVec_sub]
  refine ⟨?_, ?_, ?_, (tour.filter fun z => residue S z = v).map (quotientSite S), ?_, ?_⟩
  · rw [List.pairwise_map]
    refine horder.imp_of_mem fun {z z'} hz hz' hzz' i => ?_
    rw [sub_quotientSite S (hres z hz) (hres z' hz'), scaled_inv_mulVec_quotient hE]
    have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
    linarith [hzz' i]
  · intro w hw
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hw
    obtain ⟨h1, h2, h3, h4⟩ := hbox z hz
    have hb0 := abs_le.1 (hB 0)
    have hb1 := abs_le.1 (hB 1)
    simp only [P4.InThinBox, hcoord z (hres z hz), Pi.sub_apply]
    refine ⟨by linarith, ?_, by linarith, by linarith⟩
    nlinarith [mul_nonneg hS0.le hN]
  · intro w
    have hinj := sparseSite_injective S v
    have hmap : (l.map (quotientSite S)).map (sparseSite S v) = l := by
      rw [List.map_map]
      conv_rhs => rw [← List.map_id l]
      refine List.map_congr_left fun z hz => ?_
      simp only [Function.comp_apply, id]
      rw [← hres z hz]
      exact sparseSite_residue_quotient S z
    have h := List.count_map_of_injective (l.map (quotientSite S)) (sparseSite S v) hinj w
    rw [hmap] at h
    rw [← h]
    exact hcount _
  · have hfilter := latticeVisitLength_filter_le (fun z => decide (residue S z = v)) tour 0
    have hmapv := latticeVisitLength_map_quotient_zero (S := S) (v := v)
      (tour.filter fun z => residue S z = v) (fun z hz => by
        simpa only [List.mem_filter, decide_eq_true_eq] using (List.mem_filter.1 hz).2)
    have hρ := norm_residueSite_le S v
    have hinv : (S : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hS1
    have hv0 : 0 ≤ P4.latticeVisitLength 0 tour := P4.latticeVisitLength_nonneg 0 tour
    have hsum : 0 ≤ ‖(residueSite S v : P4.Plane)‖ + P4.latticeVisitLength 0
        (tour.filter fun z => residue S z = v) :=
      add_nonneg (norm_nonneg _) (P4.latticeVisitLength_nonneg _ _)
    calc P4.latticeVisitLength 0 ((tour.filter fun z => residue S z = v).map (quotientSite S))
        ≤ (S : ℝ)⁻¹ * (‖(residueSite S v : P4.Plane)‖ +
            P4.latticeVisitLength 0 (tour.filter fun z => residue S z = v)) := hmapv
      _ ≤ 1 * (‖(residueSite S v : P4.Plane)‖ +
            P4.latticeVisitLength 0 (tour.filter fun z => residue S z = v)) :=
          mul_le_mul_of_nonneg_right hinv hsum
      _ ≤ S + c * (N + 1 : ℕ) := by linarith
      _ ≤ (c + S) * (N + 1 : ℕ) := by
          push_cast
          nlinarith
  · intro w hw
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hw)
    have hzt : z ∈ tour := List.mem_toFinset.1 (hcover (List.mem_toFinset.2 hz))
    exact List.mem_toFinset.2 (List.mem_map.2 ⟨z, List.mem_filter.2 ⟨hzt, by
      simpa only [decide_eq_true_eq] using hres z hz⟩, rfl⟩)

end Thin

end AhlbergHoffman.Strict.R415.Recipes.Access
