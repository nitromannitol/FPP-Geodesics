/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Core
public import AhlbergHoffman.Statements.AssumptionA1

/-!
# Absence of forks, helpers 1

* a lower fork of `J` is an upper fork of the reflected chart `J.flip`;
* translation covariance of upper forks (`IsUpperFork J (θ_x ω) 0 ↔ IsUpperFork J ω x`);
* the number of edges in the box `[-2n, 2n]²` is at most `2 (4n+1)²`.

The shift covariance of bigeodesics and of `BusemannLinearTo` enters as explicit hypotheses.
-/

@[expose] public section

open MeasureTheory Set

namespace AhlbergHoffman.Bigeo.Part2

variable {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)}

theorem isUpperFork_flip_of_isLowerFork (J : Chart μ D₀) (hD : ∀ ρ ∈ D₀, -ρ ∈ D₀) {ω : Config}
    {x : ℤ × ℤ} (h : IsLowerFork J ω x) : IsUpperFork (J.flip hD) ω x := by
  obtain ⟨p, q, hp, hpb, hq, hqb, ⟨ρ, hρ, hpl, hql⟩, hag, hp0, hne⟩ := h
  refine ⟨fun n => p (-n), fun n => q (-n), ?_, R418.Sector.isBigeodesic_neg hpb, ?_,
    R418.Sector.isBigeodesic_neg hqb, ⟨-ρ, ?_, hpl, hql⟩, ?_, ?_, ?_⟩
  · intro a b hab; simpa using hp hab
  · intro a b hab; simpa using hq hab
  · rw [Chart.flip_arc]; simpa [Chart.negArc] using hρ
  · intro n hn; exact hag (-n) (by omega)
  · simpa using hp0
  · simpa using hne

theorem isUpperFork_envAct_iff
    (h01 : ∀ (ω : Config) (v : ℤ × ℤ) (g : ℤ → ℤ × ℤ),
      IsBigeodesic (R418.envAct v ω) g ↔ IsBigeodesic ω (fun n => g n + v))
    (h03 : ∀ (ω : Config) (v : ℤ × ℤ) (g : ℕ → ℤ × ℤ) (ρ : Plane →L[ℝ] ℝ),
      BusemannLinearTo (R418.envAct v ω) g ρ ↔ BusemannLinearTo ω (fun n => g n + v) ρ)
    (J : Chart μ D₀) (ω : Config) (x : ℤ × ℤ) :
    IsUpperFork J (R418.envAct x ω) 0 ↔ IsUpperFork J ω x := by
  constructor
  · rintro ⟨p, q, hp, hpb, hq, hqb, ⟨ρ, hρ, hpl, hql⟩, hag, hp0, hne⟩
    refine ⟨fun n => p n + x, fun n => q n + x, ?_, (h01 ω x p).1 hpb, ?_, (h01 ω x q).1 hqb,
      ⟨ρ, hρ, (h03 ω x _ ρ).1 hpl, (h03 ω x _ ρ).1 hql⟩, ?_, ?_, ?_⟩
    · intro a b hab; exact hp (add_right_cancel hab)
    · intro a b hab; exact hq (add_right_cancel hab)
    · intro n hn; simp [hag n hn]
    · simp [hp0]
    · intro h; exact hne (add_right_cancel h)
  · rintro ⟨p, q, hp, hpb, hq, hqb, ⟨ρ, hρ, hpl, hql⟩, hag, hp0, hne⟩
    refine ⟨fun n => p n - x, fun n => q n - x, ?_, ?_, ?_, ?_, ⟨ρ, hρ, ?_, ?_⟩, ?_, ?_, ?_⟩
    · intro a b hab; exact hp (sub_left_injective hab)
    · rw [h01]; simpa using hpb
    · intro a b hab; exact hq (sub_left_injective hab)
    · rw [h01]; simpa using hqb
    · rw [h03]; convert hpl using 2; simp [upperArm]
    · rw [h03]; convert hql using 2; simp [upperArm]
    · intro n hn; simp [hag n hn]
    · simp [hp0]
    · intro h; exact hne (sub_left_injective h)

/-- The edges of the box `[-2n, 2n]²` (both endpoints inside): at most `2 (4n+1)²`. -/
theorem exists_edge_box (n : ℕ) :
    ∃ Eb : Finset Edge, (∀ e : Edge, (∀ w ∈ (e : Sym2 (ℤ × ℤ)), |w.1| ≤ 2 * (n : ℤ) ∧ |w.2| ≤ 2 * (n : ℤ)) →
      e ∈ Eb) ∧ Eb.card ≤ 2 * (4 * n + 1) ^ 2 := by
  classical
  let Bx : Finset (ℤ × ℤ) := Finset.Icc (-(2 * (n : ℤ))) (2 * n) ×ˢ Finset.Icc (-(2 * (n : ℤ))) (2 * n)
  let φ : (ℤ × ℤ) × Bool → Sym2 (ℤ × ℤ) := fun c => s(c.1, c.1 + if c.2 then (1, 0) else (0, 1))
  let Im : Finset (Sym2 (ℤ × ℤ)) := (Bx ×ˢ (Finset.univ : Finset Bool)).image φ
  have hBx : Bx.card = (4 * n + 1) ^ 2 := by
    simp only [Bx, Finset.card_product, Int.card_Icc]
    have : (2 * (n : ℤ) + 1 - -(2 * (n : ℤ))).toNat = 4 * n + 1 := by omega
    rw [this]; ring
  have hIm : Im.card ≤ 2 * (4 * n + 1) ^ 2 := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, hBx]; simp [mul_comm]
  have hT : ∀ e : Edge, (∀ w ∈ (e : Sym2 (ℤ × ℤ)), |w.1| ≤ 2 * (n : ℤ) ∧ |w.2| ≤ 2 * (n : ℤ)) →
      (e : Sym2 (ℤ × ℤ)) ∈ Im := by
    rintro ⟨e, he⟩ hb
    induction e using Sym2.ind with
    | h u v =>
      have hadj : grid.Adj u v := by simpa using he
      have hu := hb u (Sym2.mem_mk_left _ _)
      have hv := hb v (Sym2.mem_mk_right _ _)
      rw [Glue.grid_eq_squareLattice, Planar.squareLattice_adj_iff] at hadj
      have mem : ∀ y : ℤ × ℤ, |y.1| ≤ 2 * (n : ℤ) → |y.2| ≤ 2 * (n : ℤ) → y ∈ Bx := by
        intro y h1 h2
        rw [abs_le] at h1 h2
        simp only [Bx, Finset.mem_product, Finset.mem_Icc]
        omega
      simp only [Im, Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true]
      rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine ⟨(u, true), mem u hu.1 hu.2, ?_⟩
        simp [φ, Prod.ext_iff, h1, h2]
      · refine ⟨(u, false), mem u hu.1 hu.2, ?_⟩
        simp [φ, Prod.ext_iff, h1, h2]
      · refine ⟨(v, true), mem v hv.1 hv.2, ?_⟩
        simp only [φ, ite_true]
        rw [Sym2.eq_swap]
        congr 1
        ext <;> simp <;> omega
      · refine ⟨(v, false), mem v hv.1 hv.2, ?_⟩
        simp only [φ, Bool.false_eq_true, ite_false]
        rw [Sym2.eq_swap]
        congr 1
        ext <;> simp <;> omega
  have hfin : {e : Edge | (e : Sym2 (ℤ × ℤ)) ∈ Im}.Finite := by
    refine Set.Finite.preimage (Subtype.val_injective.injOn) (Im.finite_toSet)
  refine ⟨hfin.toFinset, fun e he => by simpa using hT e he, ?_⟩
  refine le_trans ?_ hIm
  refine Finset.card_le_card_of_injOn (fun e => (e : Sym2 (ℤ × ℤ))) (fun e he => ?_)
    (Subtype.val_injective.injOn)
  simpa using he

end AhlbergHoffman.Bigeo.Part2
