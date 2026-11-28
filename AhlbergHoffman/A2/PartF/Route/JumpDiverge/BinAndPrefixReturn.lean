/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.JumpDiverge
public import AhlbergHoffman.A2.PartF.Stmt.PalmSystem

/-!
# The interior shift is the first-return map

The first positive return in the original enumeration
is the first positive site in the selected enumeration. Reversing the index
and the coordinate order proves the backward assertion.
-/

@[expose] public section
open MeasureTheory Filter Set
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace JumpDivergeAux

theorem first_return_of_enumerations {α β γ : Type*} [LinearOrder β]
    {T : γ → γ} {z : γ} {U : Set γ} {a : α → γ} {x y : ℤ → α} {key : α → β}
    (hx : StrictMono (fun i => key (x i))) (hy : StrictMono (fun i => key (y i)))
    (h0 : x 0 = y 0) (hsub : range y ⊆ range x)
    (hret : ∀ n : ℕ, T^[n] z ∈ U ↔ x (n : ℤ) ∈ range y)
    (hit : ∀ n : ℕ, T^[n] z = a (x (n : ℤ))) :
    PartE.inducedMap T U z = a (y 1) := by
  obtain ⟨i, hi⟩ := hsub (mem_range_self 1)
  have hip : 0 < i := hx.lt_iff_lt.mp (by rw [hi, h0]; exact hy (by norm_num))
  have hreturn : T^[i.toNat] z ∈ U := (hret _).mpr (by
    rw [Int.toNat_of_nonneg hip.le, hi]; exact mem_range_self 1)
  let r := PartE.returnTime T U z
  have hr := PartE.returnTime_spec ⟨i.toNat, by omega, hreturn⟩
  have hri : r ≤ i.toNat := PartE.returnTime_le (by omega) hreturn
  obtain ⟨j, hj⟩ := (hret r).mp hr.2
  have hjp : 0 < j := hy.lt_iff_lt.mp (by
    rw [← h0, hj]; exact hx (by exact_mod_cast hr.1))
  have hle : key (y j) ≤ key (y 1) := by
    rw [hj, ← hi]
    apply hx.monotone
    omega
  have hje : j = 1 := by
    have hh := hy.le_iff_le.mp hle
    omega
  change T^[r] z = a (y 1)
  rw [hit, ← hj, hje]

end JumpDivergeAux

theorem Route.F871 (hF508 : Stmt.F508) (hF511 : Stmt.F511)
    (hF546 : Stmt.F546) : Stmt.F871 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc H₀ hH₀ X hX R hR Y hY
  filter_upwards [hF508 P hP hμ hQ hC hJ hc H₀ hH₀ hX,
    hF511 P hP hμ hQ hC hJ hc H₀ hH₀ hX hR,
    hF546 P hP hμ hQ hC hJ hO hc H₀ hH₀ hX hR hY] with ω hen hit hint
  intro ρ hz
  have hpalm := palmIntPlus_subset (palmIntPlusRec_subset hz)
  have hx := hen ρ hpalm
  obtain ⟨hy, _⟩ := hint ρ hz
  have hxm := strictMono_int_of_lt_succ hx.2.1
  have hym := strictMono_int_of_lt_succ hy.2.1
  have hsub : range (Y ω ρ) ⊆ range (X ω ρ) := by
    rw [hx.2.2, hy.2.2]
    exact intHorizontalSet_subset
  have hmembership (i : ℤ) :
      (latticeShift (X ω ρ i) ω, ρ) ∈ palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R ↔
        X ω ρ i ∈ range (Y ω ρ) := by
    rw [hy.2.2]
    exact ⟨fun h => ⟨hx.2.2 ▸ mem_range_self i, h⟩, fun h => h.2⟩
  constructor
  · have ht (n : ℕ) : (siteShift X)^[n] (ω, ρ) = (latticeShift (X ω ρ n) ω, ρ) :=
      hit ρ hpalm n
    have hh := JumpDivergeAux.first_return_of_enumerations
      (a := fun v => (latticeShift v ω, ρ)) hxm hym
      (hx.1.trans hy.1.symm) hsub
      (fun n => by rw [ht]; exact hmembership n) ht
    exact hh.symm
  · have ht (n : ℕ) : R^[n] (ω, ρ) = (latticeShift (X ω ρ (-(n : ℤ))) ω, ρ) := by
      cases n with
      | zero => simp only [Function.iterate_zero, id_eq, Nat.cast_zero, neg_zero, hx.1, latticeShift_zero]
      | succ n => exact hit ρ hpalm (Int.negSucc n)
    have hxm' : StrictMono (fun i : ℤ => -(X ω ρ (-i)).1) :=
      fun _ _ hij => neg_lt_neg (hxm (neg_lt_neg hij))
    have hym' : StrictMono (fun i : ℤ => -(Y ω ρ (-i)).1) :=
      fun _ _ hij => neg_lt_neg (hym (neg_lt_neg hij))
    have hrange (f : ℤ → Vertex) : range (fun i => f (-i)) = range f := by
      ext v
      constructor
      · rintro ⟨i, rfl⟩; exact mem_range_self (-i)
      · rintro ⟨i, rfl⟩; exact ⟨-i, by dsimp only; rw [neg_neg]⟩
    have hh := JumpDivergeAux.first_return_of_enumerations
      (x := fun i => X ω ρ (-i)) (y := fun i => Y ω ρ (-i))
      (a := fun v => (latticeShift v ω, ρ))
      (key := fun v : Vertex => -v.1) hxm' hym'
      (by simpa only [neg_zero] using hx.1.trans hy.1.symm)
      (by simpa only [hrange] using hsub)
      (fun n => by rw [ht, hrange]; exact hmembership (-(n : ℤ))) ht
    exact hh.symm

end AhlbergHoffman.A2.PartF
