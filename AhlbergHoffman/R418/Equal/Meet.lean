/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R418.Basic.Geodesic

/-!
# The `equal` lemma: the pathwise part

Fix a frame `F`; coordinates `(s, t) = F.R z`. A root `x` is **good at radius `R`** for two rays
`a, b` from `x` (`Equal.Good`) if they differ within their first `R` steps and both stay in the
half-plane `s ≥ s(x) - R`, and in the transverse window `|t - t(x)| ≤ R` wherever `s < s(x)`.

* `Equal.exists_meet`: for good `x, y` on one transverse line with `t(y) - t(x) > 2R`, the upper ray
  from `x` meets the lower ray from `y` (the straight backward rays become horizontal segments,
  and the strip-crossing lemma `Planar.exists_mem_support_of_strip` replaces the general
  proper-line separation and the lattice staircase).
* `Equal.sub_pos_of_meet`: then the difference of the two Busemann cocycles is positive,
  `B_up(x, y) - B_lo(x, y) > 0`.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace AhlbergHoffman.R418.Equal

open Trap

variable {ω : Config} {F : Frame}

/-- `z` is within the radius-`R` region of the root `x`: `s(z) ≥ s(x) - R`, and
`|t(z) - t(x)| ≤ R` whenever `s(z) < s(x)`. -/
def Bnd (F : Frame) (R : ℕ) (x z : ℤ × ℤ) : Prop :=
  (F.R x).1 - R ≤ (F.R z).1 ∧ ((F.R z).1 < (F.R x).1 → |(F.R z).2 - (F.R x).2| ≤ R)

/-- **Good roots.** Two rays `a, b` from `x` differ within their first `R` steps and stay in the
radius-`R` region of `x`. -/
def Good (F : Frame) (R : ℕ) (x : ℤ × ℤ) (a b : ℕ → ℤ × ℤ) : Prop :=
  (∃ k ≤ R, a k ≠ b k) ∧ ∀ n, Bnd F R x (a n) ∧ Bnd F R x (b n)

theorem bnd_sub_iff (R : ℕ) (x z w : ℤ × ℤ) : Bnd F R x z ↔ Bnd F R (x - w) (z - w) := by
  simp only [Bnd, map_sub, Prod.fst_sub, Prod.snd_sub]
  constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨by omega, fun h => ?_⟩
  · have := h2 (by omega); rwa [show (F.R z).2 - (F.R w).2 - ((F.R x).2 - (F.R w).2) =
      (F.R z).2 - (F.R x).2 by ring]
  · have := h2 (by omega); rwa [show (F.R z).2 - (F.R w).2 - ((F.R x).2 - (F.R w).2) =
      (F.R z).2 - (F.R x).2 by ring] at this

theorem good_sub_iff (R : ℕ) (x w : ℤ × ℤ) (a b : ℕ → ℤ × ℤ) :
    Good F R x a b ↔ Good F R (x - w) (fun n => a n - w) (fun n => b n - w) := by
  simp only [Good, ← bnd_sub_iff, ne_eq, sub_left_inj]

/-- The prepended sequence: a horizontal segment of length `R` ending at `f 0`, then `f`. -/
def prep (R : ℕ) (f : ℕ → ℤ × ℤ) (n : ℕ) : ℤ × ℤ :=
  if n < R then ((f 0).1 - R + n, (f 0).2) else f (n - R)

theorem prep_of_lt (R : ℕ) (f : ℕ → ℤ × ℤ) {i : ℕ} (hi : i < R) :
    prep R f i = ((f 0).1 - R + i, (f 0).2) := ite_eq_left hi

theorem prep_of_ge (R : ℕ) (f : ℕ → ℤ × ℤ) {i : ℕ} (hi : R ≤ i) : prep R f i = f (i - R) :=
  ite_eq_right (by omega)

theorem prep_adj (R : ℕ) {f : ℕ → ℤ × ℤ} (hf : ∀ n, Planar.squareLattice.Adj (f n) (f (n + 1)))
    (n : ℕ) : Planar.squareLattice.Adj (prep R f n) (prep R f (n + 1)) := by
  by_cases h1 : n + 1 < R
  · rw [prep_of_lt R f (by omega), prep_of_lt R f h1, Planar.squareLattice_adj_iff]
    refine Or.inl ⟨?_, rfl⟩
    dsimp only
    push_cast
    ring
  · by_cases h2 : n < R
    · rw [prep_of_lt R f h2, prep_of_ge R f (by omega), show n + 1 - R = 0 by omega,
        Planar.squareLattice_adj_iff]
      refine Or.inl ⟨?_, rfl⟩
      dsimp only
      omega
    · rw [prep_of_ge R f (by omega), prep_of_ge R f (by omega),
        show n + 1 - R = n - R + 1 by omega]
      exact hf _

theorem prep_zero (R : ℕ) (f : ℕ → ℤ × ℤ) :
    (prep R f 0).1 = (f 0).1 - R ∧ (prep R f 0).2 = (f 0).2 := by
  by_cases h : 0 < R
  · rw [prep_of_lt R f h]; simp
  · rw [prep_of_ge R f (by omega)]; simp [show R = 0 by omega]

/-- **The meeting lemma.** For roots `x, y` on one transverse line with `t(y) - t(x) > 2R`, a ray
`up` from `x` and a ray `lo` from `y`, both going to `s = +∞`, staying in the radius-`R` regions of
their roots, and with `lo` eventually below `up`, meet. -/
theorem exists_meet {x y : ℤ × ℤ} {up lo : ℕ → ℤ × ℤ} (hup0 : up 0 = x) (hlo0 : lo 0 = y)
    (hupa : ∀ n, grid.Adj (up n) (up (n + 1))) (hloa : ∀ n, grid.Adj (lo n) (lo (n + 1)))
    (hups : Tendsto (fun n => (F.R (up n)).1) atTop atTop)
    (hlos : Tendsto (fun n => (F.R (lo n)).1) atTop atTop) (hbelow : Below F lo up) {R : ℕ}
    (hbx : ∀ n, Bnd F R x (up n)) (hby : ∀ n, Bnd F R y (lo n))
    (h1 : (F.R x).1 = (F.R y).1) (h2 : (F.R x).2 + 2 * R < (F.R y).2) :
    ∃ i j, up i = lo j := by
  have hfa : ∀ n, Planar.squareLattice.Adj ((F.R ∘ up) n) ((F.R ∘ up) (n + 1)) :=
    fun n => F.adj_grid (hupa n)
  have hga : ∀ n, Planar.squareLattice.Adj ((F.R ∘ lo) n) ((F.R ∘ lo) (n + 1)) :=
    fun n => F.adj_grid (hloa n)
  have hf0 : (F.R ∘ up) 0 = F.R x := by simp [hup0]
  have hg0 : (F.R ∘ lo) 0 = F.R y := by simp [hlo0]
  obtain ⟨M, hM, hMN⟩ := (hbelow.and (eventually_ge_atTop (F.R x).1)).exists
  obtain ⟨μ, hμ1, hμ2, hμ3⟩ := Planar.firstHit_spec hfa hups (M := M) (by rw [hf0]; exact hMN)
  obtain ⟨ν, hν1, hν2, hν3⟩ := Planar.firstHit_spec hga hlos (M := M)
    (by rw [hg0, ← h1]; exact hMN)
  have hfg : ((F.R ∘ lo) ν).2 < ((F.R ∘ up) μ).2 := by rw [← hμ1, ← hν1]; exact hM
  have hPa := prep_adj R hfa
  have hQa := prep_adj R hga
  have hP0 := prep_zero R (F.R ∘ up)
  have hQ0 := prep_zero R (F.R ∘ lo)
  rw [hf0] at hP0
  rw [hg0] at hQ0
  have hPend : prep R (F.R ∘ up) (0 + (R + μ)) = (F.R ∘ up) μ := by
    rw [prep_of_ge R _ (by omega)]; congr 1; omega
  have hQend : prep R (F.R ∘ lo) (0 + (R + ν)) = (F.R ∘ lo) ν := by
    rw [prep_of_ge R _ (by omega)]; congr 1; omega
  -- the two walks lie in the strip `s(x) - R ≤ s ≤ M`
  have hPs : ∀ v ∈ (Planar.seqWalk _ hPa 0 (R + μ)).support,
      (F.R x).1 - R ≤ v.1 ∧ v.1 ≤ M := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := (Planar.mem_support_seqWalk_iff _ hPa 0 (R + μ)).1 hv
    rw [zero_add]
    by_cases h : i < R
    · rw [prep_of_lt R _ h, hf0]; dsimp only; constructor <;> omega
    · rw [prep_of_ge R _ (by omega)]
      refine ⟨(hbx (i - R)).1, ?_⟩
      rcases (show i - R < μ ∨ i - R = μ by omega) with h' | h'
      · exact (hμ3 _ h').le
      · rw [h', hμ2]
  have hQs : ∀ v ∈ (Planar.seqWalk _ hQa 0 (R + ν)).support,
      (F.R x).1 - R ≤ v.1 ∧ v.1 ≤ M := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := (Planar.mem_support_seqWalk_iff _ hQa 0 (R + ν)).1 hv
    rw [zero_add]
    by_cases h : i < R
    · rw [prep_of_lt R _ h, hg0]; dsimp only; constructor <;> omega
    · rw [prep_of_ge R _ (by omega)]
      refine ⟨h1 ▸ (hby (i - R)).1, ?_⟩
      rcases (show i - R < ν ∨ i - R = ν by omega) with h' | h'
      · exact (hν3 _ h').le
      · rw [h', hν2]
  obtain ⟨v, hvP, hvQ⟩ := Planar.exists_mem_support_of_strip (Planar.seqWalk _ hPa 0 (R + μ))
    (Planar.seqWalk _ hQa 0 (R + ν)) hPs hQs hP0.1 (by rw [hQ0.1, h1]) (by rw [hPend, hμ2])
    (by rw [hQend, hν2]) (by rw [hP0.2, hQ0.2]; omega) (by rw [hPend, hQend]; exact hfg)
  obtain ⟨i, hi, hiv⟩ := (Planar.mem_support_seqWalk_iff _ hPa 0 (R + μ)).1 hvP
  obtain ⟨j, hj, hjv⟩ := (Planar.mem_support_seqWalk_iff _ hQa 0 (R + ν)).1 hvQ
  rw [← hjv, zero_add, zero_add] at hiv
  by_cases hiR : i < R <;> by_cases hjR : j < R
  · rw [prep_of_lt R _ hiR, prep_of_lt R _ hjR, hf0, hg0] at hiv
    have := congrArg Prod.snd hiv
    dsimp only at this
    omega
  · -- the segment point of `x` lies on the lower ray from `y`, behind `y`
    rw [prep_of_lt R _ hiR, prep_of_ge R _ (by omega), hf0] at hiv
    have e1 := congrArg Prod.fst hiv
    have e2 := congrArg Prod.snd hiv
    simp only [Function.comp_apply] at e1 e2
    have := (hby (j - R)).2 (by rw [← e1, ← h1]; omega)
    rw [← e2, abs_le] at this
    omega
  · rw [prep_of_ge R _ (by omega), prep_of_lt R _ hjR, hg0] at hiv
    have e1 := congrArg Prod.fst hiv
    have e2 := congrArg Prod.snd hiv
    simp only [Function.comp_apply] at e1 e2
    have := (hbx (i - R)).2 (by rw [e1, h1]; omega)
    rw [e2, abs_le] at this
    omega
  · rw [prep_of_ge R _ (by omega), prep_of_ge R _ (by omega)] at hiv
    exact ⟨i - R, j - R, F.injective hiv⟩

/-- **Strict positivity of the cocycle difference.** Let `up, lo` be rays from
`x` and `up', lo'` rays from `y` with Busemann functions `Bu` (common to `up, up'`) and `Bl`
(common to `lo, lo'`); let `up` meet `lo'`; let each pair differ within `R` steps; and let the
transverse distance of `x, y` exceed `2R`. Then `Bu(x, y) - Bl(x, y) > 0`. -/
theorem sub_pos_of_meet (hu : ∀ u v : ℤ × ℤ, ∃! p : grid.Walk u v, IsGeodesic ω p)
    {x y : ℤ × ℤ} {up lo up' lo' : ℕ → ℤ × ℤ} (hup : up ∈ rays ω x) (hlo : lo ∈ rays ω x)
    (hup' : up' ∈ rays ω y) (hlo' : lo' ∈ rays ω y) {Bu Bl : ℤ × ℤ → ℤ × ℤ → ℝ}
    (hBu : IsBusemann ω up Bu) (hBu' : IsBusemann ω up' Bu) (hBl : IsBusemann ω lo Bl)
    (hBl' : IsBusemann ω lo' Bl) (hcu : Coalesce up up') (hcl : Coalesce lo lo') {i j : ℕ}
    (hmeet : up i = lo' j) {R : ℕ} (hsx : ∃ k ≤ R, up k ≠ lo k) (hsy : ∃ k ≤ R, up' k ≠ lo' k)
    (hfar : 2 * (R : ℤ) < |(F.R x).2 - (F.R y).2|) : 0 < Bu x y - Bl x y := by
  obtain ⟨a, b, hab⟩ := hcu
  obtain ⟨a', b', hab'⟩ := hcl
  set z := up i
  set v := up (a + (i + 1))
  set u := lo' (b' + (j + 1))
  have hv' : up' (b + (i + 1)) = v := (hab (i + 1)).symm
  have hu' : lo (a' + (j + 1)) = u := hab' (j + 1)
  -- the two cocycles through calibrated vertices
  have hux : Bu x v = passageTime ω x v := by
    have := isBusemann_calibration hBu hup.2 (Nat.zero_le (a + (i + 1)))
    rwa [hup.1] at this
  have huy : Bu y v = passageTime ω y v := by
    have := isBusemann_calibration hBu' hup'.2 (Nat.zero_le (b + (i + 1)))
    rwa [hup'.1, hv'] at this
  have hlx : Bl x u = passageTime ω x u := by
    have := isBusemann_calibration hBl hlo.2 (Nat.zero_le (a' + (j + 1)))
    rwa [hlo.1, hu'] at this
  have hly : Bl y u = passageTime ω y u := by
    have := isBusemann_calibration hBl' hlo'.2 (Nat.zero_le (b' + (j + 1)))
    rwa [hlo'.1] at this
  have hBuxy : Bu x y = Bu x v - Bu y v := by rw [isBusemann_add hBu x y v]; ring
  have hBlxy : Bl x y = Bl x u - Bl y u := by rw [isBusemann_add hBl x y u]; ring
  -- additivity along `up` and along `lo'` at the meeting vertex
  have hxv : (passageTime ω x v : ℝ) = passageTime ω x z + passageTime ω z v := by
    have := passageTime_ray_add hup (Nat.zero_le i) (show i ≤ a + (i + 1) by omega)
    rwa [hup.1] at this
  have hyu : (passageTime ω y u : ℝ) = passageTime ω y z + passageTime ω z u := by
    have := passageTime_ray_add hlo' (Nat.zero_le j) (show j ≤ b' + (j + 1) by omega)
    rwa [hlo'.1, ← hmeet] at this
  have t1 := passageTime_tri ω y z v
  have t2 := passageTime_tri ω x z u
  rw [hBuxy, hBlxy, hux, huy, hlx, hly]
  by_contra hle
  have e1 : (passageTime ω y v : ℝ) = passageTime ω y z + passageTime ω z v := by linarith
  have e2 : (passageTime ω x u : ℝ) = passageTime ω x z + passageTime ω z u := by linarith
  -- `z` is on the common stem at `y`
  rw [← hv'] at e1
  obtain ⟨i₁, -, hi₁⟩ := exists_eq_of_passageTime_add hu hup' e1
  rw [hmeet] at hi₁
  obtain ⟨hij, hagy⟩ := Glue.treeLike_of_mem_rays hu hup' hlo' i₁ j hi₁
  have hjR : j < R := by
    obtain ⟨k, hkR, hk⟩ := hsy
    by_contra h
    exact hk (hagy k (by omega))
  rw [← hu'] at e2
  obtain ⟨j₁, -, hj₁⟩ := exists_eq_of_passageTime_add hu hlo e2
  obtain ⟨hji, hagx⟩ := Glue.treeLike_of_mem_rays hu hlo hup j₁ i hj₁
  have hiR : i < R := by
    obtain ⟨k, hkR, hk⟩ := hsx
    by_contra h
    exact hk (hagx k (by omega)).symm
  have dy := abs_frame_snd_sub_le F hlo'.2.1 j
  have dx : |(F.R z).2 - (F.R x).2| ≤ i := by
    have := abs_frame_snd_sub_le F hup.2.1 i
    rwa [hup.1] at this
  rw [hlo'.1, ← hmeet] at dy
  rw [abs_le] at dx dy
  rcases lt_abs.1 hfar with h | h <;> omega

end AhlbergHoffman.R418.Equal
