/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.LateAux.Assembly
public import AhlbergHoffman.A2.PartB.GapSetAux.B10Order

/-!
# Translating confined witnesses between roots

The root-zero conclusion of the assembly (`Late.LateZero`) holds almost surely at every translate of
the environment. Recentring by the root `x` gives the conclusion at root `x`, with the sector
confinement carried along: the sector region of two rays, the end order and the box avoidance
are translation invariant.
-/

@[expose] public section

namespace AhlbergHoffman.A2.PartB.Late

open AhlbergHoffman AhlbergHoffman.A2 AhlbergHoffman.Planar

theorem isRightOf_add_of {ℓ : ℤ → ℤ × ℤ} {z v : ℤ × ℤ} (h : IsRightOf ℓ z) :
    IsRightOf (fun n => ℓ n + v) (z + v) := by
  obtain ⟨n, y, ⟨h1, h2, h3⟩, p, hp⟩ := h
  obtain ⟨q, hq⟩ := exists_walk_map_avoid (f := fun x => x + v) (translateHom v) rfl
    (add_left_injective v) (ℓ' := fun n => ℓ n + v) rfl p hp
  refine ⟨n, y + v, ⟨squareLattice_adj_add_iff.2 h1, ?_, ?_⟩, q, hq⟩
  · exact notMem_range_map (f := fun x => x + v) (add_left_injective v) h2
  · simpa only [add_sub_add_right_eq_sub] using h3

theorem lineOfRays_add (L U : ℕ → ℤ × ℤ) (v : ℤ × ℤ) :
    lineOfRays (fun k => L k + v) (fun k => U k + v) = fun n => lineOfRays L U n + v := by
  have hs : splitIndex (fun k => L k + v) (fun k => U k + v) = splitIndex L U := by
    unfold splitIndex
    congr 1
    ext n
    simp only [Set.mem_ofPred_eq, ne_eq, add_left_inj]
  funext n
  unfold lineOfRays
  rw [hs]
  split_ifs <;> rfl

theorem inSector_add {L U : ℕ → ℤ × ℤ} {z : ℤ × ℤ} (v : ℤ × ℤ) (h : InSector L U z) :
    InSector (fun k => L k + v) (fun k => U k + v) (z + v) := by
  rcases h with ⟨k, rfl⟩ | ⟨k, rfl⟩ | h
  · exact Or.inl ⟨k, rfl⟩
  · exact Or.inr (Or.inl ⟨k, rfl⟩)
  · refine Or.inr (Or.inr ?_)
    rw [lineOfRays_add]
    exact isRightOf_add_of h

theorem endsIcc_shift {ω : Config} {x : ℤ × ℤ} (hθ : IsMetricConfig (latticeShift x ω))
    {a b g : ℕ → ℤ × ℤ} (ha : a ∈ rays (latticeShift x ω) (a 0))
    (hb : b ∈ rays (latticeShift x ω) (b 0)) (hg : g ∈ rays (latticeShift x ω) (g 0))
    (h : EndsIcc a b g) :
    EndsIcc (fun k => a k + x) (fun k => b k + x) (fun k => g k + x) := by
  rcases h with h | h | h
  · exact Or.inl (B10.coalesce_add x h)
  · exact Or.inr (Or.inl (B10.coalesce_add x h))
  · exact Or.inr (Or.inr ((B10.endsCCW_shift_iff hθ ha hg hb).mpr h))

theorem lt_max_of_lt_max_shift {R : ℕ} {x z : ℤ × ℤ}
    (h : ((R + (|x.1| + |x.2|).toNat : ℕ) : ℤ) < max |z.1| |z.2|) :
    (R : ℤ) < max |(z + x).1| |(z + x).2| := by
  have e1 : |z.1| ≤ |(z + x).1| + |x.1| := by
    have := abs_sub (z.1 + x.1) x.1
    simpa using this
  have e2 : |z.2| ≤ |(z + x).2| + |x.2| := by
    have := abs_sub (z.2 + x.2) x.2
    simpa using this
  have e3 : ((|x.1| + |x.2|).toNat : ℤ) = |x.1| + |x.2| :=
    Int.toNat_of_nonneg (by positivity)
  push_cast at h
  rw [e3] at h
  rcases lt_max_iff.mp h with h | h
  · exact lt_max_of_lt_left (by linarith [abs_nonneg x.2])
  · exact lt_max_of_lt_right (by linarith [abs_nonneg x.1])

/-- One witness transferred by the recentring. -/
theorem shift_witness {ω : Config} {x : ℤ × ℤ} (hθ : IsMetricConfig (latticeShift x ω))
    {a b g : ℕ → ℤ × ℤ} {R : ℕ} (ha : a ∈ rays (latticeShift x ω) (a 0))
    (hb : b ∈ rays (latticeShift x ω) (b 0)) (hg : g ∈ rays (latticeShift x ω) (g 0))
    (hsect : EndsIcc a b g)
    (havoid : ∀ i, ((R + (|x.1| + |x.2|).toNat : ℕ) : ℤ) < max |(g i).1| |(g i).2|)
    (hsec : ∀ i, InSector a b (g i)) :
    EndsIcc (fun k => a k + x) (fun k => b k + x) (fun k => g k + x) ∧
      (∀ i, (R : ℤ) < max |(g i + x).1| |(g i + x).2|) ∧
      ∀ i, InSector (fun k => a k + x) (fun k => b k + x) (g i + x) :=
  ⟨endsIcc_shift hθ ha hb hg hsect, fun i => lt_max_of_lt_max_shift (havoid i),
    fun i => inSector_add x (hsec i)⟩

theorem lateZero_transfer {ω : Config} {FL FU : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    {C Pr : Config → Set (ℕ → ℤ × ℤ)} (x : ℤ × ℤ) (hz : LateZero (latticeShift x ω) FL FU C Pr)
    (hLe : FL (latticeShift x ω) 0 = fun k => FL ω x k - x)
    (hUe : FU (latticeShift x ω) 0 = fun k => FU ω x k - x)
    (hC : ∀ g : ℕ → ℤ × ℤ, g ∈ C (latticeShift x ω) ↔ (fun k => g k + x) ∈ C ω)
    (hP : ∀ g : ℕ → ℤ × ℤ, g ∈ Pr (latticeShift x ω) ↔ (fun k => g k + x) ∈ Pr ω) :
    ∀ R M : ℕ,
      (∃ k ≥ M, ∃ g ∈ C ω, g ∈ Pr ω ∧ g 0 = FL ω x k ∧ EndsIcc (FL ω x) (FU ω x) g ∧
        (∀ i, (R : ℤ) < max |(g i).1| |(g i).2|) ∧
        ∀ i, InSector (FL ω x) (FU ω x) (g i)) ∧
      ∃ k ≥ M, ∃ g ∈ C ω, g ∈ Pr ω ∧ g 0 = FU ω x k ∧ EndsIcc (FL ω x) (FU ω x) g ∧
        (∀ i, (R : ℤ) < max |(g i).1| |(g i).2|) ∧ ∀ i, InSector (FL ω x) (FU ω x) (g i) := by
  obtain ⟨hθ, hrL, hrU, hray, hmain⟩ := hz
  have hLx : FL ω x = fun k => FL (latticeShift x ω) 0 k + x := by
    funext k; rw [hLe]; simp
  have hUx : FU ω x = fun k => FU (latticeShift x ω) 0 k + x := by
    funext k; rw [hUe]; simp
  have hrL' : FL (latticeShift x ω) 0 ∈ rays (latticeShift x ω) (FL (latticeShift x ω) 0 0) := by
    rw [hrL.1]; exact hrL
  have hrU' : FU (latticeShift x ω) 0 ∈ rays (latticeShift x ω) (FU (latticeShift x ω) 0 0) := by
    rw [hrU.1]; exact hrU
  intro R M
  obtain ⟨⟨k, hk, g, hgC, hgP, hg0, hs, hav, hsec⟩, ⟨k', hk', g', hgC', hgP', hg0', hs', hav',
    hsec'⟩⟩ := hmain (R + (|x.1| + |x.2|).toNat) M
  obtain ⟨e1, e2, e3⟩ := shift_witness hθ hrL' hrU' (hray g hgC) hs hav hsec
  obtain ⟨e1', e2', e3'⟩ := shift_witness hθ hrL' hrU' (hray g' hgC') hs' hav' hsec'
  rw [← hLx, ← hUx] at e1 e3 e1' e3'
  refine ⟨⟨k, hk, fun i => g i + x, (hC g).1 hgC, (hP g).1 hgP, ?_, e1, e2, e3⟩,
    ⟨k', hk', fun i => g' i + x, (hC g').1 hgC', (hP g').1 hgP', ?_, e1', e2', e3'⟩⟩
  · show g 0 + x = _
    rw [hg0, hLe]; simp
  · show g' 0 + x = _
    rw [hg0', hUe]; simp

end AhlbergHoffman.A2.PartB.Late
