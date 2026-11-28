/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Faces.Obligations.Area.PositiveCommonSlopeAux

/-!
# The common part of the positive area (`exists_faceArea_pos_of_common_slope`)

From the choice of the edge and offsets and the joined line, a three-colour face exists as soon
as the `d`-coloured sites of the far side of the joined line are finite in number
(Part II, Section 5.3).  The finiteness is a hypothesis of the lemma here (its form is that of
the conclusion of `commonSlopeAux_finite_of_cone` for case (b)).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Faces

/-- **Three-colour face from finiteness on the far side.**  For three pairwise non-coalescing
represented ends, if the `d`-coloured sites on the side of the joined line away from the `d`-tail
are always finite in number, then some unit face has positive area of offsets giving three strict
colours. -/
lemma commonSlopeAux_exists_face (ω : Config) (hω : IsMetricConfig ω)
    (H : Fin 3 → ℤ × ℤ → ℕ → ℤ × ℤ) (B : Fin 3 → ℤ × ℤ → ℤ × ℤ → ℝ)
    (hH : ∀ i, IsRepresentedEnd ω (H i)) (hB : ∀ i, IsBusemann ω (H i 0) (B i))
    (h01 : ¬ Coalesce (H 0 0) (H 1 0)) (h12 : ¬ Coalesce (H 1 0) (H 2 0))
    (h02 : ¬ Coalesce (H 0 0) (H 2 0))
    (hfin : ∀ (x y : ℤ × ℤ) (S : Fin 3 → ℤ × ℤ → ℝ) (c : Fin 3 → ℝ) (col : ℤ × ℤ → Fin 3)
      (Rp : ℕ → ℤ × ℤ) (V T : ℤ × ℤ → Prop),
      Rp = (fun k : ℕ => if k = 0 then x else H 1 y (k - 1)) → Rp ∈ rays ω x → H 0 x ≠ Rp →
      Planar.splitIndex (H 0 x) Rp = 0 →
      (range (H 2 0) ∩ range (Planar.lineOfRays (H 0 x) Rp)).Finite →
      (∀ i w, S i w = B i 0 w + c i) → (∀ w, IsStrictColor S (col w) w) →
      {w : ℤ × ℤ | w ∈ range (Planar.lineOfRays (H 0 x) Rp) ∧ col w = 2}.Finite →
      ((V = Planar.IsRightOf (Planar.lineOfRays (H 0 x) Rp) ∧
          T = Planar.IsLeftOf (Planar.lineOfRays (H 0 x) Rp)) ∨
        (V = Planar.IsLeftOf (Planar.lineOfRays (H 0 x) Rp) ∧
          T = Planar.IsRightOf (Planar.lineOfRays (H 0 x) Rp))) →
      (∀ᶠ k in atTop, T (H 2 0 k)) → {z : ℤ × ℤ | V z ∧ col z = 2}.Finite) :
    ∃ c : ℤ × ℤ, 0 < faceArea (B 0 0) (B 1 0) (B 2 0) (unitFace c) := by
  classical
  obtain ⟨x, y, s, t, S, htight, hy, hSdef, hA, hBc, hstrict, hd, hlateA, hlateB⟩ :=
    exists_edge_and_offsets ω hω H B hH hB h01 h12 h02
  have hdisj : Disjoint (range (H 0 x)) (range (H 1 y)) := by
    rw [Set.disjoint_left]
    rintro v ⟨k, rfl⟩ ⟨k', hk'⟩
    have h1 := hA k
    have h2 := hBc k'
    rw [hk'] at h2
    linarith
  obtain ⟨hRp, hne, hsplit, hfinline⟩ := joinedLine_rays ω hω H B hH hB h12 h02 x y htight hy hdisj
  set Rp : ℕ → ℤ × ℤ := fun k : ℕ => if k = 0 then x else H 1 y (k - 1) with hRpdef
  set ℓ : ℤ → ℤ × ℤ := Planar.lineOfRays (H 0 x) Rp with hℓdef
  have hRm : H 0 x ∈ rays ω x := (hH 0).mem_rays x
  have h0 : H 0 x 0 = Rp 0 := hRm.1.trans hRp.1.symm
  have hℓ : Planar.IsLine Planar.squareLattice ℓ :=
    Planar.isLine_lineOfRays (Glue.isRay_planar hω.1 hRm.2) (Glue.isRay_planar hω.1 hRp.2) h0
      (Glue.treeLike_of_mem_rays hω.2.2 hRm hRp) hne
  -- the colour of each vertex
  let col : ℤ × ℤ → Fin 3 := fun w => (hstrict w).choose
  have hcol : ∀ w, IsStrictColor S (col w) w := fun w => (hstrict w).choose_spec
  have hcolEq : ∀ i w, IsStrictColor S i w → col w = i := fun i w hw => (hcol w).eq hw
  -- the line, index by index
  have hlneg : ∀ m : ℕ, ℓ (-(m : ℤ)) = H 0 x m := fun m => by
    rw [hℓdef, Planar.lineOfRays_neg' h0 hne m, hsplit, zero_add]
  have hlpos : ∀ m : ℕ, 1 ≤ m → ℓ (m : ℤ) = H 1 y (m - 1) := fun m hm => by
    rw [hℓdef, Planar.lineOfRays_natCast, hsplit, zero_add, hRpdef]
    simp only [show m ≠ 0 by omega, ite_false]
  have hl0 : ℓ 0 = x := by
    have := hlneg 0
    simpa only [Nat.cast_zero, neg_zero, (hH 0).apply_zero] using this
  have hl1 : ℓ 1 = y := by
    have := hlpos 1 le_rfl
    simpa only [Nat.cast_one, Nat.sub_self, (hH 1).apply_zero] using this
  have hA' : ∀ n : ℤ, n ≤ 0 → col (ℓ n) ≠ 1 := by
    intro n hn hc
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -(m : ℤ) := ⟨n.natAbs, by omega⟩
    rw [hlneg] at hc
    have h1 := hcol (H 0 x m)
    rw [hc] at h1
    have := h1 0 (by decide)
    linarith [hA m]
  have hB' : ∀ n : ℤ, 1 ≤ n → col (ℓ n) ≠ 0 := by
    intro n hn hc
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = (m : ℤ) := ⟨n.toNat, by omega⟩
    rw [hlpos m (by omega)] at hc
    have h1 := hcol (H 1 y (m - 1))
    rw [hc] at h1
    have := h1 1 (by decide)
    linarith [hBc (m - 1)]
  obtain ⟨KA, hKA⟩ := hlateA
  obtain ⟨KB, hKB⟩ := hlateB
  have hAt : ∀ n : ℤ, n ≤ -(KA : ℤ) → col (ℓ n) = 0 := by
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -(m : ℤ) := ⟨n.natAbs, by omega⟩
    rw [hlneg]
    exact hcolEq 0 _ (hKA m (by omega))
  have hBt : ∀ n : ℤ, (KB : ℤ) + 1 ≤ n → col (ℓ n) = 1 := by
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = (m : ℤ) := ⟨n.toNat, by omega⟩
    rw [hlpos m (by omega)]
    exact hcolEq 1 _ (hKB (m - 1) (by omega))
  have hdcol : col (ℓ 0) = 2 ∨ col (ℓ 1) = 2 := by
    rw [hl0, hl1]
    rcases hd with hx | hy'
    · exact Or.inl (hcolEq 2 _ hx)
    · exact Or.inr (hcolEq 2 _ hy')
  have hWf : {w : ℤ × ℤ | w ∈ range ℓ ∧ col w = 2}.Finite := by
    refine ((Set.finite_Icc (-(KA : ℤ)) ((KB : ℤ) + 1)).image ℓ).subset ?_
    rintro _ ⟨⟨n, rfl⟩, hn⟩
    refine ⟨n, ?_, rfl⟩
    constructor
    · by_contra hlt
      have := hAt n (by omega)
      rw [this] at hn
      exact absurd hn (by decide)
    · by_contra hlt
      have := hBt n (by omega)
      rw [this] at hn
      exact absurd hn (by decide)
  -- the side of the `d`-tail
  have hray2 : Planar.IsRay Planar.squareLattice (H 2 0) := Glue.isRay_planar hω.1 ((hH 2).isRay 0)
  have hout : ∀ᶠ n in atTop, H 2 0 n ∉ range ℓ := by
    filter_upwards [hray2.tendsto_cofinite hfinline.compl_mem_cofinite] with n hn
    exact fun hz => hn ⟨⟨n, rfl⟩, hz⟩
  have hcs : ∀ i w, S i w = B i 0 w + ![0, -s, t] i := by
    intro i w
    subst hSdef
    fin_cases i <;> simp [offsetScores, sub_eq_add_neg]
  have hset : ∃ V : ℤ × ℤ → Prop, ((∀ z, V z ↔ Planar.IsRightOf ℓ z) ∨ (∀ z, V z ↔ Planar.IsLeftOf ℓ z)) ∧
      {z : ℤ × ℤ | V z ∧ col z = 2}.Finite := by
    rcases Planar.eventually_isLeftOf_or_eventually_isRightOf hℓ hray2.adj hout with hL | hR
    · refine ⟨Planar.IsRightOf ℓ, Or.inl fun z => Iff.rfl, ?_⟩
      exact hfin x y S ![0, -s, t] col Rp (Planar.IsRightOf ℓ) (Planar.IsLeftOf ℓ) hRpdef hRp hne
        hsplit hfinline hcs hcol hWf (Or.inl ⟨rfl, rfl⟩) hL
    · refine ⟨Planar.IsLeftOf ℓ, Or.inr fun z => Iff.rfl, ?_⟩
      exact hfin x y S ![0, -s, t] col Rp (Planar.IsLeftOf ℓ) (Planar.IsRightOf ℓ) hRpdef hRp hne
        hsplit hfinline hcs hcol hWf (Or.inr ⟨rfl, rfl⟩) hR
  obtain ⟨V, hV, hVfin⟩ := hset
  obtain ⟨c, hc⟩ := exists_face_hasThreeStrictColors_of_finite ω hω hRm hRp hne S col hcol
    hA' (fun n hn => hB' n hn) ⟨KA, hAt⟩ ⟨(KB : ℤ) + 1, hBt⟩ hdcol V hV hVfin
  refine ⟨c, ?_⟩
  rw [hSdef] at hc
  exact faceArea_pos_of_hasThreeStrictColors (B 0 0) (B 1 0) (B 2 0) (unitFace c) s t hc

end AhlbergHoffman.A2.Faces
