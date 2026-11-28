/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.MarkedRecord
public import AhlbergHoffman.A2.PartF.Stmt.MarkedCrossing
public import AhlbergHoffman.A2.PartF.Route.MarkedRecord.RecordReturnsMeasure
public import AhlbergHoffman.A2.PartE.Route.ReturnIndexAe
public import AhlbergHoffman.A2.PartF.Route.MarkedRecord.BigeodesicLstarSigma

/-!
# Marked record returns

Apply first-return theory for a.e. inverse maps,
identify nested return times, and use positivity of the signed step distance.
-/

@[expose] public section
open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal Classical
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux PartB.CornerFlux.Contour OneCorner
namespace MarkedRecordAux
open PartE
theorem marked_returnTime_nested (D : MarkedVarData) {U V : Set (MarkedState D)} (hVU : V ⊆ U)
    {ξ : MarkedState D}
    (hmono : StrictMono (returnIndex (markedStep D) (markedBack D) U ξ))
    (hbd : ∀ m : ℕ, (m : ℤ) ≤ returnIndex (markedStep D) (markedBack D) U ξ m)
    (hiff : ∀ n : ℤ, markedIter D n ξ ∈ U ↔
      ∃ m : ℤ, returnIndex (markedStep D) (markedBack D) U ξ m = n)
    (hiter : ∀ m : ℕ, (inducedMap (markedStep D) U)^[m] ξ =
      markedIter D (returnIndex (markedStep D) (markedBack D) U ξ m) ξ)
    (hex : ∃ k : ℕ, 1 ≤ k ∧ (inducedMap (markedStep D) U)^[k] ξ ∈ V) :
    1 ≤ returnTime (inducedMap (markedStep D) U) V ξ ∧
      ((returnTime (markedStep D) V ξ : ℕ) : ℤ) = returnIndex (markedStep D) (markedBack D) U ξ
        (returnTime (inducedMap (markedStep D) U) V ξ : ℕ) ∧
      inducedMap (markedStep D) V ξ =
        (inducedMap (markedStep D) U)^[returnTime (inducedMap (markedStep D) U) V ξ] ξ := by
  obtain ⟨hm1, hmV⟩ := returnTime_spec hex
  generalize hm : returnTime (inducedMap (markedStep D) U) V ξ = m at hm1 hmV ⊢
  have hN1 : (1 : ℤ) ≤ returnIndex (markedStep D) (markedBack D) U ξ m :=
    le_trans (by exact_mod_cast hm1) (hbd m)
  generalize hN : returnIndex (markedStep D) (markedBack D) U ξ m = N at hN1 ⊢
  have hNV : (markedStep D)^[N.toNat] ξ ∈ V := by
    rw [← markedIter_of_nonneg (by omega : 0 ≤ N), ← hN, ← hiter m]
    exact hmV
  have hex2 : ∃ k : ℕ, 1 ≤ k ∧ (markedStep D)^[k] ξ ∈ V := ⟨N.toNat, by omega, hNV⟩
  obtain ⟨hr1, hrV⟩ := returnTime_spec hex2
  have hle : returnTime (markedStep D) V ξ ≤ N.toNat := returnTime_le (by omega) hNV
  have hind : inducedMap (markedStep D) V ξ = (markedStep D)^[returnTime (markedStep D) V ξ] ξ := rfl
  generalize hr : returnTime (markedStep D) V ξ = r at hr1 hrV hle hind ⊢
  have hrU : markedIter D (r : ℤ) ξ ∈ U := by
    rw [markedIter_of_nonneg (by omega : (0 : ℤ) ≤ r), Int.toNat_natCast]
    exact hVU hrV
  obtain ⟨m', hm'⟩ := (hiff _).1 hrU
  have hm'pos : 0 < m' := by
    by_contra hneg
    have h1 := hmono.monotone (not_lt.1 hneg)
    rw [hm', (returnIndex_zero : returnIndex (markedStep D) (markedBack D) U ξ 0 = 0)] at h1
    omega
  obtain ⟨k, hk⟩ : ∃ k : ℕ, m' = (k : ℤ) := ⟨m'.toNat, by omega⟩
  subst hk
  have hkV : (inducedMap (markedStep D) U)^[k] ξ ∈ V := by
    rw [hiter k, hm', markedIter_of_nonneg (by omega : (0 : ℤ) ≤ r), Int.toNat_natCast]
    exact hrV
  have hmk : m ≤ k := by
    have h := returnTime_le (T := inducedMap (markedStep D) U) (U := V) (x := ξ) (k := k)
      (by omega) hkV
    rwa [hm] at h
  have hNr : N ≤ (r : ℤ) := by
    rw [← hN, ← hm']
    exact hmono.monotone (by exact_mod_cast hmk)
  have hrN : (r : ℤ) = N := by omega
  have hrnat : r = N.toNat := by omega
  refine ⟨hm1, hrN, ?_⟩
  rw [hind, hiter m, hN, markedIter_of_nonneg (by omega : 0 ≤ N), hrnat]

theorem arrowPath_stepDist_of_pos (d : Vertex → Vertex) (x y : Vertex)
    (hpos : 1 ≤ stepDist d x y) : arrowPath d x (stepDist d x y).toNat = y := by
  unfold stepDist at hpos ⊢
  split_ifs at hpos ⊢ with h h'
  · simpa only [Int.toNat_natCast] using Nat.find_spec h
  · have hn : (0 : ℤ) ≤ Nat.find h' := Int.natCast_nonneg _
    omega
  · omega

end MarkedRecordAux

theorem Route.F862 (hF861 : Stmt.F861) (hF858 : Stmt.F858)
    (hF859 : Stmt.F859) (hF856 : Stmt.F856) : Stmt.F862 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc A₀ Ms hMs hA₀ H₀ hH₀ hA
    X hX R hR Q₀ hQ₀ Xb hXb D hD G hG M hM ι σ hσ R₀ hR₀
  have hside := hF856 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀
    Xb hXb hD hG hM ι σ hσ
  let := hside.1
  have hmeas := hF859 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀
    Xb hXb hD hG hM ι σ hσ R₀ hR₀
  have hspec := MarkedRecordAux.firstReturn_ae_spec hside.2.2.1.1 hside.2.2.1.2.1
    hside.2.2.1.2.2.1 hside.2.2.1.2.2.2 hside.2.2.2.1 hmeas.2.2.1
  have hrec := (hF861 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀
    Xb hXb hD hG hM ι σ hσ R₀ hR₀).1
  have hidx := (hF858 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀
    Xb hXb hD hG hM ι σ hσ R₀ hR₀).2.2
  refine ⟨hspec.2.1, hspec.2.2.1, ?_, hspec.2.2.2.2, ?_⟩
  · simpa only [measure_univ] using hspec.2.2.2.1
  · filter_upwards [hrec, hidx] with ξ hr hi hU
    obtain ⟨_, hmono, hbd, hiff, hiter, _⟩ := hi hU.1
    obtain ⟨hex, _⟩ := hr hU.1
    obtain ⟨k, hk, hk1⟩ := (hex.and_eventually (eventually_ge_atTop 1)).exists
    obtain ⟨hm1, htime, hind⟩ := MarkedRecordAux.marked_returnTime_nested D
      (fun x hx => hx.1) hmono (fun m => (hbd m).1) hiff hiter ⟨k, hk1, hk⟩
    refine ⟨hm1, hind, htime, fun h => ?_⟩
    have hK : 1 ≤ markedRecordStep P μ C J O Ms Xb D G ι σ R₀ ξ h :=
      hU.2.choose_spec _ hm1
    refine ⟨hK, ?_⟩
    rw [htime]
    exact (MarkedRecordAux.arrowPath_stepDist_of_pos
      (fun v => PartE.unitStep (G ξ.ω ξ.ρ (markedSideTime C J O D σ ξ h) v))
      (markedW C J O D G σ ξ 0) _ hK).symm

end AhlbergHoffman.A2.PartF
