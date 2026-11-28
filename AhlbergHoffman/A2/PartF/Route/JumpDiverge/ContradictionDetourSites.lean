/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.JumpDiverge.ContradictionDetour

/-!
# Summable horizontal jumps form null sets

Ordered sites escape in both directions;
zero jumps give tightness, contradicting the rational-bin detour exclusion.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace JumpDivergeAux

theorem enumeration_coordinate_bounds {S : Set Vertex} {y : ℤ → Vertex}
    (hy : IsOrderedEnumeration S y) :
    (∀ m : ℕ, (m : ℤ) ≤ (y (m : ℤ)).1) ∧
    (∀ m : ℕ, (y (-(m : ℤ))).1 ≤ -(m : ℤ)) := by
  have hmono := strictMono_int_of_lt_succ hy.2.1
  constructor
  · intro m
    induction m with
    | zero => simp only [Nat.cast_zero, hy.1, Prod.fst_zero, le_refl]
    | succ m ih =>
      have hh := hy.2.1 (m : ℤ)
      simp only [Nat.cast_add, Nat.cast_one] at *
      omega
  · intro m
    induction m with
    | zero => simp only [Nat.cast_zero, neg_zero, hy.1, Prod.fst_zero, le_refl]
    | succ m ih =>
      have hh := hmono (show -((m + 1 : ℕ) : ℤ) < -(m : ℤ) by omega)
      dsimp only at hh
      simp only [Nat.cast_add, Nat.cast_one] at *
      omega

end JumpDivergeAux

theorem Route.F555 (hF506 : Stmt.F506) (hF546 : Stmt.F546)
    (hF549 : Stmt.F549) (hF550 : Stmt.F550) (hF551 : Stmt.F551)
    (hF552 : Stmt.F552) (hF553 : Stmt.F553) (hF554 : Stmt.F554)
    (hF423 : Stmt.F423) (hF203 : Stmt.F203) (hF220 : Stmt.F220) : Stmt.F555 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc H₀ hH₀ hA X hX R hR Q₀ hQ₀ Y hY φ hφ
  have hac := (hF506 P hP hμ hQ hC hJ hc H₀ hH₀ hA hQ₀).2.2.2.2.2.2
  have transfer : ∀ {Ψ : Config → Prop}, (∀ᵐ ω ∂P, Ψ ω) → ∀ᵐ z ∂Q₀, Ψ z.1 :=
    fun h => ae_of_ae_map measurable_fst.aemeasurable (hac.ae_le h)
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [hF549 P hP hμ hQ hC hJ hO hc H₀ hH₀ hA hX hR hQ₀ hY φ hφ,
    transfer (hF546 P hP hμ hQ hC hJ hO hc H₀ hH₀ hX hR hY),
    transfer (hF550 P hP hμ hQ hC hJ hO),
    transfer (JumpDivergeAux.ae_no_tight_extremal hF551 hF552 hF553 hF554 hF423 hF203 hF220
      P hP hμ hQ hC hJ hO), transfer (hF203 P hP hμ hQ)]
    with z hz hy ht hn hsm hmem
  obtain ⟨ω, ρ⟩ := z
  obtain ⟨hrec, hsum⟩ := hmem
  have hjump := hz hrec hsum
  have hen := (hy ρ hrec).1
  have hplus := palmIntPlusRec_subset hrec
  have hspace := hplus.1
  have hρ : ρ ∈ slopeSet P ∩ J.int μ :=
    ⟨(hsm 0 (JumpDivergeAux.heavy_slope_mem_bigeo hspace.2.2)).1, hspace.1⟩
  have hheight := JumpDivergeAux.heavy_height hspace.2.1
  have hb := JumpDivergeAux.enumeration_coordinate_bounds hen
  let L : ℕ := ell (H₀ : ℝ)
  let y : ℕ → Vertex := fun m => Y ω ρ ((m + L : ℕ) : ℤ)
  have hsites (m : ℕ) : y m ∈ horizontalSet μ C J t₀ (H₀ : ℝ) 0 ρ ω := by
    apply intHorizontalSet_subset
    rw [← hen.2.2]
    exact mem_range_self _
  have hcoord (m : ℕ) : ((m + L : ℕ) : ℤ) ≤ (y m).1 := hb.1 (m + L)
  have hgeom (m : ℕ) : (y m).2 = 0 ∧ (ell (H₀ : ℝ) : ℤ) ≤ (y m).1 ∧
      coneHeight C J ω (y m) ≤ ((H₀ : ℝ) : EReal) := by
    have hlattice := (hsites m).1
    rw [sub_zero] at hlattice
    obtain ⟨k, hk⟩ := hlattice
    refine ⟨by rw [hk], ?_, JumpDivergeAux.heavy_height (hsites m).2.1⟩
    have hh := hcoord m
    change (L : ℤ) ≤ (y m).1
    omega
  have hlim : Tendsto (fun m => (y m).1) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop b.natAbs] with m hm
    have hh := hcoord m
    have hab : b ≤ (b.natAbs : ℤ) := Int.le_natAbs
    omega
  have heq (m : ℕ) : O.Bp ρ ω 0 (y m) = O.Bm ρ ω 0 (y m) := hjump (m + L)
  have htight := (ht H₀ hH₀ hheight ρ hρ).1 y hgeom hlim heq
  apply hn ρ hplus (O.Gp ρ ω 0) (Or.inl rfl)
  intro n
  exact ⟨(htight n).2, (htight n).1⟩

theorem Route.F874 (hF506 : Stmt.F506) (hF546 : Stmt.F546)
    (hF873 : Stmt.F873) (hF550 : Stmt.F550) (hF551 : Stmt.F551)
    (hF552 : Stmt.F552) (hF553 : Stmt.F553) (hF554 : Stmt.F554)
    (hF423 : Stmt.F423) (hF203 : Stmt.F203) (hF220 : Stmt.F220) : Stmt.F874 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc H₀ hH₀ hA X hX R hR Q₀ hQ₀ Y hY φ hφ
  have hac := (hF506 P hP hμ hQ hC hJ hc H₀ hH₀ hA hQ₀).2.2.2.2.2.2
  have transfer : ∀ {Ψ : Config → Prop}, (∀ᵐ ω ∂P, Ψ ω) → ∀ᵐ z ∂Q₀, Ψ z.1 :=
    fun h => ae_of_ae_map measurable_fst.aemeasurable (hac.ae_le h)
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [hF873 P hP hμ hQ hC hJ hO hc H₀ hH₀ hA hX hR hQ₀ hY φ hφ,
    transfer (hF546 P hP hμ hQ hC hJ hO hc H₀ hH₀ hX hR hY),
    transfer (hF550 P hP hμ hQ hC hJ hO),
    transfer (JumpDivergeAux.ae_no_tight_extremal hF551 hF552 hF553 hF554 hF423 hF203 hF220
      P hP hμ hQ hC hJ hO), transfer (hF203 P hP hμ hQ)]
    with z hz hy ht hn hsm hmem
  obtain ⟨ω, ρ⟩ := z
  obtain ⟨hrec, hsum⟩ := hmem
  have hjump := hz hrec hsum
  have hen := (hy ρ hrec).1
  have hplus := palmIntPlusRec_subset hrec
  have hspace := hplus.1
  have hρ : ρ ∈ slopeSet P ∩ J.int μ :=
    ⟨(hsm 0 (JumpDivergeAux.heavy_slope_mem_bigeo hspace.2.2)).1, hspace.1⟩
  have hheight := JumpDivergeAux.heavy_height hspace.2.1
  have hb := JumpDivergeAux.enumeration_coordinate_bounds hen
  let L : ℕ := ell (H₀ : ℝ)
  let y : ℕ → Vertex := fun m => Y ω ρ (-((m + L : ℕ) : ℤ))
  have hsites (m : ℕ) : y m ∈ horizontalSet μ C J t₀ (H₀ : ℝ) 0 ρ ω := by
    apply intHorizontalSet_subset
    rw [← hen.2.2]
    exact mem_range_self _
  have hcoord (m : ℕ) : (y m).1 ≤ -((m + L : ℕ) : ℤ) := hb.2 (m + L)
  have hgeom (m : ℕ) : (y m).2 = 0 ∧ (y m).1 ≤ -(ell (H₀ : ℝ) : ℤ) ∧
      coneHeight C J ω (y m) ≤ ((H₀ : ℝ) : EReal) := by
    have hlattice := (hsites m).1
    rw [sub_zero] at hlattice
    obtain ⟨k, hk⟩ := hlattice
    refine ⟨by rw [hk], ?_, JumpDivergeAux.heavy_height (hsites m).2.1⟩
    have hh := hcoord m
    change (y m).1 ≤ -(L : ℤ)
    omega
  have hlim : Tendsto (fun m => (y m).1) atTop atBot := by
    apply tendsto_atBot.2
    intro b
    filter_upwards [eventually_ge_atTop b.natAbs] with m hm
    have hh := hcoord m
    have hab : -b ≤ (b.natAbs : ℤ) := by simpa only [Int.natAbs_neg] using (Int.le_natAbs (a := -b))
    omega
  have heq (m : ℕ) : O.Bp ρ ω (y m) 0 = O.Bm ρ ω (y m) 0 := hjump (m + L)
  have htight := (ht H₀ hH₀ hheight ρ hρ).2 y hgeom hlim heq
  apply hn ρ hplus (O.Gm ρ ω 0) (Or.inr rfl)
  intro n
  exact htight n

end AhlbergHoffman.A2.PartF
