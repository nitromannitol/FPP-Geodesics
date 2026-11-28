/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.Barrier.SupportLine
public import AhlbergHoffman.A2.PartC.MidpointAux.CornerGeometry
public import AhlbergHoffman.A2.Core.Corners
public import Mathlib.Data.Finset.Sort

/-! # Finite supporting slopes at a sparse corner

The transverse coordinate orders the supporting set. Consecutive members of its finite
intersection with the canonical slope set bound actual complementary gaps.
-/

@[expose] public section

open Set

namespace AhlbergHoffman.A2.PartC.Barrier

/-- On the short arc between two normals on the line `re = 1`, the positive-real chart
has its usual increasing order. -/
theorem positive_re_ratios_of_argCCW {a b c : ℂ} (ha : a.re = 1) (hb : b.re = 1)
    (hab : a.im < b.im) (h : ArgCCW a c b) :
    0 < c.re ∧ a.im < c.im / c.re ∧ c.im / c.re < b.im := by
  have haarg : a.arg ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by rw [ha]; norm_num)))
  have hbarg : b.arg ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by rw [hb]; norm_num)))
  have harg : a.arg < b.arg :=
    (Real.strictMonoOn_tan.lt_iff_lt haarg hbarg).mp (by simpa [Complex.tan_arg, ha, hb] using hab)
  have hacb : a.arg < c.arg ∧ c.arg < b.arg := by
    rcases h.2.2.2 with h | h | h
    · exact h
    · exact False.elim ((not_lt_of_ge harg.le) h.2)
    · exact False.elim ((not_lt_of_ge harg.le) h.1)
  have hcarg : c.arg ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨haarg.1.trans hacb.1, hacb.2.trans hbarg.2⟩
  have hcre : 0 < c.re :=
    (Complex.abs_arg_lt_pi_div_two_iff.mp (abs_lt.mpr hcarg)).resolve_right h.2.1
  refine ⟨hcre, ?_, ?_⟩
  · have ht := Real.strictMonoOn_tan haarg hcarg hacb.1
    simpa [Complex.tan_arg, ha] using ht
  · have ht := Real.strictMonoOn_tan hcarg hbarg hacb.2
    simpa [Complex.tan_arg, hb] using ht

/-- Every supporting normal between two ordered supports at `p` still supports `p`, and
its transverse coordinate lies strictly between theirs. -/
theorem mem_supportSet_of_slopeCCW {μ : PlaneNorm} {p : Plane} (hp : μ.1 p = 1)
    {a b r : Plane →L[ℝ] ℝ} (ha : a ∈ supportSet μ p) (hb : b ∈ supportSet μ p)
    (hab : cornerSupportParam p a < cornerSupportParam p b) (hr : IsSupporting μ r)
    (h : SlopeCCW a r b) : r ∈ supportSet μ p ∧
      cornerSupportParam p a < cornerSupportParam p r ∧
      cornerSupportParam p r < cornerSupportParam p b := by
  have hp0 : p ≠ 0 := by
    intro he
    rw [he, map_zero] at hp
    exact zero_ne_one hp
  have hk : star (InnerCone.complexOfPlane p) ≠ 0 := by
    apply star_ne_zero.mpr
    exact fun he => hp0 (InnerCone.complexOfPlane.injective
      (he.trans InnerCone.complexOfPlane.map_zero.symm))
  have hrot := (argCCW_mul_left hk h.1 h.2.1 h.2.2.1).mpr h
  change ArgCCW
    (star (InnerCone.complexOfPlane p) * slopeNormal a)
    (star (InnerCone.complexOfPlane p) * slopeNormal r)
    (star (InnerCone.complexOfPlane p) * slopeNormal b) at hrot
  rw [← supportFrame_eq_rotated_slopeNormal, ← supportFrame_eq_rotated_slopeNormal,
    ← supportFrame_eq_rotated_slopeNormal] at hrot
  obtain ⟨hrpos, hlo, hhi⟩ := positive_re_ratios_of_argCCW
    (show (supportFrame p a).re = 1 from ha.2)
    (show (supportFrame p b).re = 1 from hb.2) hab hrot
  change 0 < r p at hrpos
  change cornerSupportParam p a < r (planeRot p) / r p at hlo
  change r (planeRot p) / r p < cornerSupportParam p b at hhi
  let t := (r (planeRot p) / r p - cornerSupportParam p a) /
    (cornerSupportParam p b - cornerSupportParam p a)
  have hd : 0 < cornerSupportParam p b - cornerSupportParam p a := sub_pos.mpr hab
  have ht0 : 0 < t := div_pos (sub_pos.mpr hlo) hd
  have ht1 : t < 1 := (div_lt_one hd).mpr (sub_lt_sub_right hhi _)
  let s : Plane →L[ℝ] ℝ := (1 - t) • a + t • b
  have hs : s ∈ supportSet μ p :=
    (convex_supportSet μ hp) ha hb (sub_nonneg.mpr ht1.le) ht0.le (by ring)
  have hratio : r (planeRot p) / r p = s (planeRot p) / s p := by
    rw [hs.2]
    simp only [s, add_apply, smul_apply, smul_eq_mul, div_one]
    change r (planeRot p) / r p =
      (1 - t) * cornerSupportParam p a + t * cornerSupportParam p b
    dsimp only [t]
    field_simp
    ring
  have heq : r = s := support_ratio_injective hp0 hr hs.1 hrpos
    (by rw [hs.2]; norm_num) hratio
  have hrS : r ∈ supportSet μ p := heq ▸ hs
  exact ⟨hrS, by simpa only [hrS.2, div_one, cornerSupportParam] using hlo,
    by simpa only [hrS.2, div_one, cornerSupportParam] using hhi⟩

/-- Finiteness of the interior suffices for finiteness of the closed supporting interval. -/
theorem finite_inter_supportSet {D : Set (Plane →L[ℝ] ℝ)} {μ : PlaneNorm} {p : Plane}
    (hp : μ.1 p = 1) (hfin : (D ∩ supportInterior μ p).Finite)
    {a b : Plane →L[ℝ] ℝ} (ha : a ∈ (supportSet μ p).extremePoints ℝ)
    (hb : b ∈ (supportSet μ p).extremePoints ℝ) (hab : a ≠ b) :
    (D ∩ supportSet μ p).Finite := by
  apply (hfin.union ((finite_singleton b).insert a)).subset
  intro r hr
  by_cases hra : r = a
  · exact Or.inr (by simp only [mem_insert_iff, mem_singleton_iff]; exact Or.inl hra)
  by_cases hrb : r = b
  · exact Or.inr (by simp only [mem_insert_iff, mem_singleton_iff]; exact Or.inr hrb)
  exact Or.inl ⟨hr.1, supportInterior_of_ne_extreme_endpoints hp ha hb hab hr.2 hra hrb⟩

/-- Enumerate a finite set by an injective real coordinate, including its two prescribed
extreme elements. -/
theorem exists_finite_ordered_enumeration {α : Type*} {S : Set α} (hS : S.Finite)
    (f : α → ℝ) (hf : S.InjOn f) {a b : α} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b)
    (hmin : ∀ r ∈ S, f a ≤ f r) (hmax : ∀ r ∈ S, f r ≤ f b) :
    ∃ n : ℕ, 1 ≤ n ∧ ∃ s : Fin (n + 1) → α,
      (∀ i, s i ∈ S) ∧ s 0 = a ∧ s (Fin.last n) = b ∧
      StrictMono (fun i => f (s i)) ∧ ∀ r ∈ S, ∃ i, s i = r := by
  classical
  let : Fintype S := hS.fintype
  have hfi : Function.Injective (fun r : S => f r) := by
    intro r t h
    exact Subtype.ext (hf r.2 t.2 h)
  let : LinearOrder S := LinearOrder.lift' (fun r : S => f r) hfi
  have : Nontrivial S := ⟨⟨⟨a, ha⟩, ⟨b, hb⟩, fun h => hab (congrArg Subtype.val h)⟩⟩
  have hcard : 2 ≤ Fintype.card S := Fintype.one_lt_card
  let n := Fintype.card S - 1
  have hn : 1 ≤ n := by dsimp only [n]; omega
  let e : Fin (n + 1) ≃o S := Fintype.orderIsoFinOfCardEq S (by dsimp only [n]; omega)
  let s : Fin (n + 1) → α := fun i => (e i).1
  have hs (i : Fin (n + 1)) : s i ∈ S := (e i).2
  have hmono : StrictMono (fun i => f (s i)) := e.strictMono
  have hsurj (r : α) (hr : r ∈ S) : ∃ i, s i = r := by
    refine ⟨e.symm ⟨r, hr⟩, ?_⟩
    exact congrArg Subtype.val (e.apply_symm_apply ⟨r, hr⟩)
  have h0 : s 0 = a := by
    apply hf (hs 0) ha
    obtain ⟨i, hi⟩ := hsurj a ha
    exact le_antisymm (hi ▸ hmono.monotone (Fin.zero_le i)) (hmin _ (hs 0))
  have hlast : s (Fin.last n) = b := by
    apply hf (hs _) hb
    obtain ⟨i, hi⟩ := hsurj b hb
    exact le_antisymm (hmax _ (hs _)) (hi ▸ hmono.monotone (Fin.le_last i))
  exact ⟨n, hn, s, hs, h0, hlast, hmono, hsurj⟩

/-- The canonical slopes in the closed supporting interval of a sparse corner admit a
finite enumeration in the positive transverse-coordinate order. -/
theorem exists_sparse_support_enumeration {P : MeasureTheory.Measure Config} {μ : PlaneNorm}
    {p : Plane} (hsp : IsSparseCorner P μ p)
    {a b : Plane →L[ℝ] ℝ} (ha : a ∈ (supportSet μ p).extremePoints ℝ)
    (hb : b ∈ (supportSet μ p).extremePoints ℝ) (hab : a ≠ b)
    (haD : a ∈ slopeSet P) (hbD : b ∈ slopeSet P)
    (hmin : ∀ r ∈ supportSet μ p, cornerSupportParam p a ≤ cornerSupportParam p r)
    (hmax : ∀ r ∈ supportSet μ p, cornerSupportParam p r ≤ cornerSupportParam p b) :
    ∃ n : ℕ, 1 ≤ n ∧ ∃ s : Fin (n + 1) → Plane →L[ℝ] ℝ,
      (∀ i, s i ∈ slopeSet P ∩ supportSet μ p) ∧ s 0 = a ∧ s (Fin.last n) = b ∧
      StrictMono (fun i => cornerSupportParam p (s i)) ∧
      ∀ r ∈ slopeSet P ∩ supportSet μ p, ∃ i, s i = r := by
  apply exists_finite_ordered_enumeration
    (finite_inter_supportSet hsp.1.1 hsp.2.1 ha hb hab) (cornerSupportParam p)
    (fun r hr t ht h => cornerSupportParam_injective hsp.1.1 hr.2 ht.2 h)
    ⟨haD, ha.1⟩ ⟨hbD, hb.1⟩ hab
  · exact fun r hr => hmin r hr.2
  · exact fun r hr => hmax r hr.2

/-- Consecutive members of the finite canonical supporting interval bound a complementary
gap, whose full open supporting arc remains in the original supporting interval. -/
theorem isGap_of_consecutive_supports {D : Set (Plane →L[ℝ] ℝ)} {μ : PlaneNorm}
    {p : Plane} (hp : μ.1 p = 1) (hDs : ∀ r ∈ D, IsSupporting μ r) {n : ℕ} {s : Fin (n + 1) → Plane →L[ℝ] ℝ}
    (hs : ∀ i, s i ∈ D ∩ supportSet μ p)
    (hmono : StrictMono (fun i => cornerSupportParam p (s i)))
    (hcover : ∀ r ∈ D ∩ supportSet μ p, ∃ i, s i = r) (j : Fin n) :
    IsGap D (s j.castSucc) (s j.succ) ∧
      ∀ r : Plane →L[ℝ] ℝ, IsSupporting μ r → SlopeCCW (s j.castSucc) r (s j.succ) →
        r ∈ supportSet μ p := by
  have hscope (r : Plane →L[ℝ] ℝ) := mem_supportSet_of_slopeCCW (r := r) hp
    (hs j.castSucc).2 (hs j.succ).2 (hmono (Fin.castSucc_lt_succ (i := j)))
  refine ⟨⟨(hs _).1, (hs _).1, ?_, ?_⟩, fun r hr ho => (hscope r hr ho).1⟩
  · intro he
    have hh : cornerSupportParam p (s j.castSucc) < cornerSupportParam p (s j.succ) :=
      hmono (Fin.castSucc_lt_succ (i := j))
    rw [he] at hh
    exact lt_irrefl _ hh
  · intro r hr ho
    have hrS := hscope r (hDs r hr) ho
    obtain ⟨i, hi⟩ := hcover r ⟨hr, hrS.1⟩
    have hlow : j.castSucc < i := hmono.lt_iff_lt.mp (hi ▸ hrS.2.1)
    have hhigh : i < j.succ := hmono.lt_iff_lt.mp (hi ▸ hrS.2.2)
    have hlow' : j.val < i.val := hlow
    have hhigh' : i.val < j.val + 1 := hhigh
    omega

/-- Sparsity supplies empty global end intervals for each consecutive pair in the finite
supporting enumeration. The endpoints and every quantifier in `GapEmpty` are retained. -/
theorem gapEmpty_of_consecutive_sparse_supports {P : MeasureTheory.Measure Config} {μ : PlaneNorm}
    {p : Plane} (hsp : IsSparseCorner P μ p)
    (hDs : ∀ r ∈ slopeSet P, IsSupporting μ r)
    {n : ℕ} {s : Fin (n + 1) → Plane →L[ℝ] ℝ}
    (hs : ∀ i, s i ∈ slopeSet P ∩ supportSet μ p)
    (hmono : StrictMono (fun i => cornerSupportParam p (s i)))
    (hcover : ∀ r ∈ slopeSet P ∩ supportSet μ p, ∃ i, s i = r) (j : Fin n) :
    IsGap (slopeSet P) (s j.castSucc) (s j.succ) ∧ GapEmpty P (s j.castSucc) (s j.succ) := by
  obtain ⟨hgap, hscope⟩ := isGap_of_consecutive_supports hsp.1.1 hDs hs hmono hcover j
  exact ⟨hgap, hsp.2.2 _ _ hgap hscope⟩

end AhlbergHoffman.A2.PartC.Barrier
