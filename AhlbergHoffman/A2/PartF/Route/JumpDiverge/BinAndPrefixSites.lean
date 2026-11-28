/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.JumpDiverge
public import AhlbergHoffman.A2.PartF.Stmt.PalmSystem
public import AhlbergHoffman.A2.PartF.Route.JumpDiverge.TInt
public import AhlbergHoffman.A2.PartF.Route.Telescoping.BasicShift
public import Mathlib.Order.SuccPred.LinearLocallyFinite

/-!
# Ordered sites in the recurrent restriction

Returns along the original integer orbit produce a
subset of the integer indices unbounded in both directions. Its ordered
enumeration supplies the interior sites; translation and uniqueness give covariance.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace JumpDivergeAux

theorem exists_ordered_subsequence {S : Set Vertex} {x : ℤ → Vertex}
    (hx : IsOrderedEnumeration S x) (I : Set ℤ) (h0 : 0 ∈ I)
    (hplus : ∀ i : ℤ, ∃ j ∈ I, i < j) (hminus : ∀ i : ℤ, ∃ j ∈ I, j < i) :
    ∃ y : ℤ → Vertex, IsOrderedEnumeration (x '' I) y := by
  classical
  let : Nonempty I := ⟨⟨0, h0⟩⟩
  let : NoMaxOrder I := ⟨fun i => by
    obtain ⟨j, hj, hij⟩ := hplus i
    exact ⟨⟨j, hj⟩, hij⟩⟩
  let : NoMinOrder I := ⟨fun i => by
    obtain ⟨j, hj, hij⟩ := hminus i
    exact ⟨⟨j, hj⟩, hij⟩⟩
  let := LinearLocallyFiniteOrder.succOrder I
  let := LinearLocallyFiniteOrder.predOrder I
  let e : I ≃o ℤ := orderIsoIntOfLinearSuccPredArch
  let f : ℤ → I := fun k => e.symm (k + e ⟨0, h0⟩)
  have hf0 : (f 0 : ℤ) = 0 := by simp only [f, zero_add, OrderIso.symm_apply_apply]
  have hfm : StrictMono (fun k => (f k : ℤ)) := by
    intro a b hab
    exact e.symm.strictMono ((by omega))
  have hfs : Function.Surjective f := by
    intro i
    exact ⟨e i - e ⟨0, h0⟩, by simp only [f, sub_add_cancel, OrderIso.symm_apply_apply]⟩
  refine ⟨fun k => x (f k), ?_, ?_, ?_⟩
  · change x (f 0) = 0
    rw [hf0, hx.1]
  · intro k
    exact (strictMono_int_of_lt_succ hx.2.1) (hfm (by omega))
  · ext v
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨f k, (f k).2, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨k, hk⟩ := hfs ⟨i, hi⟩
      exact ⟨k, congrArg (fun j : I => x j) hk⟩

/-- Iteration on an integer orbit is addition, in the two time directions. -/
theorem iterate_integer_orbit {α : Type*} {T R : α → α} {a : ℤ → α}
    (hT : ∀ i, T (a i) = a (i + 1)) (hR : ∀ i, R (a i) = a (i - 1)) :
    ∀ (n : ℕ) (i : ℤ), T^[n] (a i) = a (i + n) ∧ R^[n] (a i) = a (i - n) := by
  intro n
  induction n with
  | zero => intro i; simp only [Function.iterate_zero, id_eq, Nat.cast_zero, add_zero, sub_zero, and_self]
  | succ n ih =>
    intro i
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', (ih i).1, (ih i).2, hT, hR]
    constructor <;> congr 1 <;> omega

/-- Every visit of a recurrent integer orbit is recurrent. -/
theorem recurrent_integer_orbit {α : Type*} {T R : α → α} {a : ℤ → α} {A : Set α}
    (hT : ∀ i, T (a i) = a (i + 1)) (hR : ∀ i, R (a i) = a (i - 1))
    (hrec : a 0 ∈ PartE.recurrentPart T R A) :
    ∀ i : ℤ, a i ∈ A → a i ∈ PartE.recurrentPart T R A := by
  have hit := iterate_integer_orbit hT hR
  intro i hi
  refine ⟨hi, ?_, ?_⟩
  · rw [frequently_atTop]
    intro n
    obtain ⟨k, hk, hka⟩ := (frequently_atTop.mp hrec.2.1) (n + i.natAbs)
    refine ⟨((k : ℤ) - i).toNat, ?_, ?_⟩
    · omega
    · rw [(hit _ i).1]
      have he : i + (((k : ℤ) - i).toNat : ℤ) = k := by omega
      rw [he]
      simpa only [(hit k 0).1, zero_add] using hka
  · rw [frequently_atTop]
    intro n
    obtain ⟨k, hk, hka⟩ := (frequently_atTop.mp hrec.2.2) (n + i.natAbs)
    refine ⟨((k : ℤ) + i).toNat, ?_, ?_⟩
    · omega
    · rw [(hit _ i).2]
      have he : i - (((k : ℤ) + i).toNat : ℤ) = -(k : ℤ) := by omega
      rw [he]
      simpa only [(hit k 0).2, zero_sub] using hka

/-- Translation of the selected horizontal sites, for any selection set. -/
theorem intHorizontalSet_shift {μ : PlaneNorm} {C : Canon} {J : Chart} {t H : ℝ}
    {ω : Config} {ρ : Slope} (S : Set (Config × Slope)) {x : Vertex}
    (hx : x ∈ horizLattice H)
    (hs : horizontalSet μ C J t H x ρ ω =
      (fun y : Vertex => y + x) '' horizontalSet μ C J t H 0 ρ (latticeShift x ω))
    (v : Vertex) :
    v ∈ intHorizontalSet μ C J t H S (latticeShift x ω) ρ ↔
      v + x ∈ intHorizontalSet μ C J t H S ω ρ := by
  have he : horizontalSet μ C J t H x ρ ω = horizontalSet μ C J t H 0 ρ ω := by
    ext y
    change (y - x ∈ horizLattice H ∧ _ ∧ _) ↔ (y - 0 ∈ horizLattice H ∧ _ ∧ _)
    rw [sub_zero]
    have hh : y - x ∈ horizLattice H ↔ y ∈ horizLattice H := by
      constructor
      · intro hy
        simpa only [sub_add_cancel] using TelescopingAux.horizLattice_add hy hx
      · intro hy
        exact TelescopingAux.horizLattice_sub hy hx
    rw [hh]
  have hh : v ∈ horizontalSet μ C J t H 0 ρ (latticeShift x ω) ↔
      v + x ∈ horizontalSet μ C J t H 0 ρ ω := by
    rw [← he, hs]
    constructor
    · intro hv; exact ⟨v, hv, rfl⟩
    · rintro ⟨w, hw, hwv⟩
      have : w = v := add_right_cancel hwv
      exact this ▸ hw
  change (_ ∧ _) ↔ (_ ∧ _)
  rw [hh, latticeShift_latticeShift, add_comm x v]

/-- Translating a normalized enumeration and recentering its index. -/
theorem intEnumeration_shift {μ : PlaneNorm} {C : Canon} {J : Chart} {t H : ℝ}
    {ω : Config} {ρ : Slope} {S : Set (Config × Slope)} {y : ℤ → Vertex}
    (hy : IsIntSiteEnumeration μ C J t H S ω ρ y) (m : ℤ)
    (hs : ∀ v : Vertex,
      v ∈ intHorizontalSet μ C J t H S (latticeShift (y m) ω) ρ ↔
        v + y m ∈ intHorizontalSet μ C J t H S ω ρ) :
    IsIntSiteEnumeration μ C J t H S (latticeShift (y m) ω) ρ
      (fun k => y (m + k) - y m) := by
  refine ⟨by simp only [add_zero, sub_self], ?_, ?_⟩
  · intro k
    change (y (m + k)).1 - (y m).1 < (y (m + (k + 1))).1 - (y m).1
    have hh := hy.2.1 (m + k)
    simpa only [add_assoc] using sub_lt_sub_right hh (y m).1
  · ext v
    rw [hs v, ← hy.2.2]
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨m + k, (sub_add_cancel _ _).symm⟩
    · rintro ⟨j, hj⟩
      refine ⟨j - m, ?_⟩
      change y (m + (j - m)) - y m = v
      rw [add_sub_cancel, hj, add_sub_cancel_right]

end JumpDivergeAux

theorem Route.F546 (hF500 : Stmt.F500) (hF508 : Stmt.F508)
    (hF509 : Stmt.F509) (hF511 : Stmt.F511) : Stmt.F546 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc H₀ hH₀ X hX R hR Y hY
  have hall : ∀ᵐ ω ∂P, ∀ u : Vertex, ∀ ρ : Slope,
      (latticeShift u ω, ρ) ∈ palmSpace μ C J t₀ (H₀ : ℝ) → ∀ m : ℤ,
      zIter (siteShift X) R m (latticeShift u ω, ρ) =
        (latticeShift (X (latticeShift u ω) ρ m) (latticeShift u ω), ρ) := by
    apply ae_all_iff.mpr
    intro u
    have hm : MeasurePreserving (latticeShift u) P P := by
      rw [latticeShift_eq_shift]
      exact hP.ergodic.1.measurePreserving_shift u
    exact hm.quasiMeasurePreserving.ae (hF511 P hP hμ hQ hC hJ hc H₀ hH₀ hX hR)
  filter_upwards [(hF500 P hP hμ hQ hC hJ (t₀ := t₀)).2,
    hF508 P hP hμ hQ hC hJ hc H₀ hH₀ hX,
    hF509 P hP hμ hQ hC hJ hc H₀ hH₀ hX, hall] with ω hcov hen hsh hit
  intro ρ hz
  have hpalm := palmIntPlus_subset (palmIntPlusRec_subset hz)
  have hx := hen ρ hpalm
  let a : ℤ → Config × Slope := fun i => (latticeShift (X ω ρ i) ω, ρ)
  have ha0 : a 0 = (ω, ρ) := by simp only [a, hx.1, latticeShift_zero]
  have hat (i : ℤ) : siteShift X (a i) = a (i + 1) := by
    have hh := hit (X ω ρ i) ρ (hsh ρ hpalm i).1 1
    change siteShift X (a i) = _ at hh
    rw [(hsh ρ hpalm i).2 1, latticeShift_latticeShift] at hh
    simpa only [a, add_sub_cancel] using hh
  have har (i : ℤ) : R (a i) = a (i - 1) := by
    have hh := hit (X ω ρ i) ρ (hsh ρ hpalm i).1 (-1)
    change R (a i) = _ at hh
    rw [(hsh ρ hpalm i).2 (-1), latticeShift_latticeShift] at hh
    simpa only [a, ← sub_eq_add_neg, add_sub_cancel] using hh
  have hrec : a 0 ∈ PartE.recurrentPart (siteShift X) R (palmIntPlus μ C J t₀ (H₀ : ℝ) O) := by
    rw [ha0]; exact hz
  have hvisit := JumpDivergeAux.recurrent_integer_orbit hat har hrec
  have hiter := JumpDivergeAux.iterate_integer_orbit hat har
  let I : Set ℤ := {i | a i ∈ palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R}
  have hI0 : 0 ∈ I := hrec
  have hIplus : ∀ i : ℤ, ∃ j ∈ I, i < j := by
    intro i
    obtain ⟨n, hn, hna⟩ := (frequently_atTop.mp hrec.2.1) (i.natAbs + 1)
    have hna' : a (n : ℤ) ∈ palmIntPlus μ C J t₀ (H₀ : ℝ) O := by
      simpa only [(hiter n 0).1, zero_add] using hna
    exact ⟨n, hvisit _ hna', by omega⟩
  have hIminus : ∀ i : ℤ, ∃ j ∈ I, j < i := by
    intro i
    obtain ⟨n, hn, hna⟩ := (frequently_atTop.mp hrec.2.2) (i.natAbs + 1)
    have hna' : a (-(n : ℤ)) ∈ palmIntPlus μ C J t₀ (H₀ : ℝ) O := by
      simpa only [(hiter n 0).2, zero_sub] using hna
    exact ⟨-(n : ℤ), hvisit _ hna', by omega⟩
  have hset : X ω ρ '' I = intHorizontalSet μ C J t₀ (H₀ : ℝ)
      (palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R) ω ρ := by
    ext v
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨hx.2.2 ▸ mem_range_self i, hi⟩
    · intro hv
      obtain ⟨i, rfl⟩ := (hx.2.2.symm ▸ hv.1 : v ∈ range (X ω ρ))
      exact ⟨i, hv.2, rfl⟩
  obtain ⟨y, hy⟩ := JumpDivergeAux.exists_ordered_subsequence hx I hI0 hIplus hIminus
  rw [hset] at hy
  have heq := hY ω ρ y hy
  have hyY : IsIntSiteEnumeration μ C J t₀ (H₀ : ℝ)
      (palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R) ω ρ (Y ω ρ) := by rw [heq]; exact hy
  refine ⟨hyY, ?_⟩
  intro m
  have hm : Y ω ρ m ∈ intHorizontalSet μ C J t₀ (H₀ : ℝ)
      (palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R) ω ρ := hyY.2.2 ▸ mem_range_self m
  refine ⟨hm.2, ?_⟩
  have hl : Y ω ρ m ∈ horizLattice (H₀ : ℝ) := by simpa only [sub_zero] using hm.1.1
  have hyshift := JumpDivergeAux.intEnumeration_shift hyY m
    (JumpDivergeAux.intHorizontalSet_shift _ hl ((hcov (H₀ : ℝ) (Y ω ρ m)).2 ρ))
  intro k
  exact congrFun (hY _ _ _ hyshift) k

end AhlbergHoffman.A2.PartF
