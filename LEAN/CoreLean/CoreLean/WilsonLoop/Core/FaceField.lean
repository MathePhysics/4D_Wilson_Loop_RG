module

public import CoreLean.BlockFormBumpAverage
public import CoreLean.WilsonLoop.Core.AverageOrderMoved
public import CoreLean.WilsonLoop.Core.FaceWeight
public import CoreLean.WilsonLoop.Core.CrossingBonds

/-!
# The field over the face between the two blocks of a bond

For a bond `c` of a layer `j ≥ 1`, a gauge transformation `u` and a matrix `w`, the *field over the
face* is the `1`-form on the fine bonds which join the two blocks of `c`, with the value
`faceWeight(x) Ad_{u(x)}⁻¹ w`: the constant matrix `w` in the gauge `u`, with the weight of
`Core/FaceWeight.lean`.  Its size is `L^j ‖w‖`.  But the weight changes slowly along the face and
vanishes at the edges of the face.  So, where the configuration has small logarithms in the gauge
`u`, the covariant exterior derivative is at most `7‖w‖/a₀`, and it lives on the plaquettes over the
face, whose corners lie in the two blocks.

## Main definitions

* `SequenceOperators.faceField c u`: the field, linear in `w`.
* `SequenceOperators.HasSmallLogs U c u ε`: in the gauge `u` the logarithms of `U` on the blocks of
  `c` are at most `ε L^{-j}`.

## Main statements

* `SequenceOperators.D1_faceField`, `SequenceOperators.sum_norm_D1_faceField_le`: the derivative.
* `SequenceOperators.Qat_oneC_AdF1_faceField`: the straight average.
-/

@[expose] public section

noncomputable section

open Finset

namespace CoreLean

open Lattices SeqDom Blocks SmallFieldBlocks SFBounds SFComponents SequenceIndex SequenceAverages
  BlockFormDirichlet.LayerBump LatticePaths BlockHolonomies
open scoped Matrix.Norms.L2Operator

namespace SequenceOperators

variable {S : SeqDom}

variable {N : ℕ} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "logM" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)

/-! ### The field over a face -/

/-- **The field over the face of a bond `c` of the layers**: the matrix `w`, given in the gauge `u`,
on the fine bonds over the face with the weight `faceWeight`. -/
def faceField (c : LBond S) (u : Site (SequenceAverages.N0 S) → GLN) :
    Mat →ₗ[ℂ] Form1 N (SequenceAverages.N0 S) where
  toFun w i x := if i = c.1.2.2 then
    ((faceWeight S c.1.1 (initialFine S c) c.1.2.2 x : ℝ) : ℂ) • Ad (u x)⁻¹ w else 0
  map_add' w w' := by
    funext i x
    simp only [Pi.add_apply]
    split_ifs
    · rw [Ad_add, smul_add]
    · rw [add_zero]
  map_smul' z w := by
    funext i x
    simp only [Pi.smul_apply, RingHom.id_apply]
    split_ifs
    · rw [Ad_smul, smul_comm]
    · rw [smul_zero]

variable {c : LBond S}
  {u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ} {w : Matrix (Fin N) (Fin N) ℂ}

theorem faceField_apply (i : Fin 4) (x : Site (SequenceAverages.N0 S)) :
    faceField c u w i x = if i = c.1.2.2 then
      ((faceWeight S c.1.1 (initialFine S c) c.1.2.2 x : ℝ) : ℂ) • Ad (u x)⁻¹ w else 0 :=
  rfl

theorem faceField_ne_zero {i : Fin 4} {x : Site (SequenceAverages.N0 S)}
    (h : faceField c u w i x ≠ 0) :
    i = c.1.2.2 ∧ faceWeight S c.1.1 (initialFine S c) c.1.2.2 x ≠ 0 := by
  rw [faceField_apply] at h
  split_ifs at h with hi
  · exact ⟨hi, fun h0 ↦ h (by rw [h0, Complex.ofReal_zero, zero_smul])⟩
  · exact absurd rfl h

/-- The field over the face lives on the fine bonds which join the two blocks. -/
theorem faceField_crosses (hc : 1 ≤ c.1.1) {i : Fin 4} {x : Site (SequenceAverages.N0 S)}
    (h : faceField c u w i x ≠ 0) : S.ef x ∈ S.Δy (c.1.1, c.1.2.1) ∧
      S.bend 0 (S.ef x) i ∈ S.Δy (c.1.1, S.bend c.1.1 c.1.2.1 c.1.2.2) := by
  have hy := initialFine_inLat S c
  obtain ⟨rfl, h'⟩ := faceField_ne_zero h
  obtain ⟨h1, h2⟩ := mem_Blk_of_mem_faceSites (j := c.scale) c.2.1 hy
    (mem_faceSites_of_ne_zero hc h')
  have h1 := (mem_Blk_iff S (j := c.scale) c.2.1 hy x).1 h1
  have h2 := (mem_Blk_iff S (j := c.scale) c.2.1 (inLat_ynext S hy _) _).1 h2
  rw [ef_initialFine] at h1
  rw [ef_add_unit, ef_ynext, ef_initialFine] at h2
  exact ⟨h1, h2⟩

theorem AdF1_faceField : AdF1 u (faceField c u w) = fun i x ↦
    if i = c.1.2.2 then
      ((faceWeight S c.1.1 (initialFine S c) c.1.2.2 x : ℝ) : ℂ) • w else 0 := by
  funext i x
  rw [AdF1, faceField_apply]
  split_ifs
  · rw [Ad_smul, ← Ad_mul, mul_inv_cancel, Ad_one]
  · simp [Ad]

theorem faceField_mem_lie (hu : ∀ x, u x ∈ G.carrier) (hw : w ∈ G.lie) (i : Fin 4)
    (x : Site (SequenceAverages.N0 S)) : faceField c u w i x ∈ G.lie := by
  rw [faceField_apply]
  split_ifs
  · exact G.smul_mem_lie (GaugeGroup.Ad_mem_lie (G.carrier.inv_mem (hu x)) hw) _
  · exact G.zero_mem_lie

/-- The configuration in the gauge `u` is near the trivial one on the blocks of `c`: the logarithms
of its bonds are at most `ε L^{-j}`. -/
def HasSmallLogs (U : Config N (SequenceAverages.N0 S)) (c : LBond S)
    (u : Site (SequenceAverages.N0 S) → GLN) (ε : ℝ) : Prop :=
  ∀ i x, x ∈ Xc S c.1.1 (initialFine S c) c.1.2.2 →
    x + unit _ i ∈ Xc S c.1.1 (initialFine S c) c.1.2.2 →
    ∃ X : Mat, (U.gauge u) i x = expU (Complex.I • X) ∧ ‖X‖ ≤ ε * ((S.L : ℝ) ^ c.1.1)⁻¹

variable {U : Config N (SequenceAverages.N0 S)} {ε : ℝ}

/-- The covariant difference of the field over the face in a transverse direction is at most
`7‖w‖/a₀`, although the field has the size `L^j ‖w‖`. -/
theorem norm_Dfw_faceField_le [NeZero N] (hu : ∀ x, u x ∈ G.carrier)
    (hU : LatticeKappa.IsGField G U) (hc : 1 ≤ c.1.1) (hε : ε ≤ 1) (hlog : HasSmallLogs U c u ε)
    {ν : Fin 4} (hν : ν ≠ c.1.2.2) (x : Site (SequenceAverages.N0 S)) :
    a0 S * ‖Dfw (a0 S : ℂ) U ν (faceField c u w c.1.2.2) x‖ ≤ 7 * ‖w‖ := by
  have hy := initialFine_inLat S c
  have ha := a0_pos S
  have hn : (0 : ℝ) < (S.L : ℝ) ^ c.1.1 := pow_pos (Nat.cast_pos.2 S.Lpos) _
  have hAd : AdF0 u (faceField c u w c.1.2.2) = fun x ↦
      ((faceWeight S c.1.1 (initialFine S c) c.1.2.2 x : ℝ) : ℂ) • w := by
    have h := congrFun (AdF1_faceField (c := c) (u := u) (w := w)) c.1.2.2
    simp only [ite_true] at h
    exact h
  have h1 : ‖Dfw (a0 S : ℂ) U ν (faceField c u w c.1.2.2) x‖ =
      ‖Dfw (a0 S : ℂ) (U.gauge u) ν (AdF0 u (faceField c u w c.1.2.2)) x‖ := by
    rw [Dfw_gauge, AdF0, G.opNorm_Ad (hu x)]
  have hd := abs_faceWeight_add_unit_sub_le (S := S) (y := initialFine S c) (x := x) hc hν
  rw [h1, hAd, Dfw, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ha.le,
    mul_inv_cancel_left₀ ha.ne']
  set φ := faceWeight S c.1.1 (initialFine S c) c.1.2.2 with hφ
  have e : Ad (U.gauge u ν x) (((φ (x + unit _ ν) : ℝ) : ℂ) • w) - ((φ x : ℝ) : ℂ) • w =
      ((φ (x + unit _ ν) : ℝ) : ℂ) • (Ad (U.gauge u ν x) w - w) +
        ((φ (x + unit _ ν) - φ x : ℝ) : ℂ) • w := by
    rw [Ad_smul, smul_sub, Complex.ofReal_sub, sub_smul]
    abel
  have h3 : ‖((φ (x + unit _ ν) : ℝ) : ℂ) • (Ad (U.gauge u ν x) w - w)‖ ≤ 4 * ‖w‖ := by
    by_cases h0 : φ (x + unit _ ν) = 0
    · rw [h0, Complex.ofReal_zero, zero_smul, norm_zero]
      positivity
    obtain ⟨hx, hx'⟩ := mem_faceSites_of_faceWeight_ne_zero hc hν (.inr h0)
    obtain ⟨X, hX, hXn⟩ := hlog ν x
      (mem_union_left _ (mem_Blk_of_mem_faceSites (j := c.scale) c.2.1 hy hx).1)
      (mem_union_left _ (mem_Blk_of_mem_faceSites (j := c.scale) c.2.1 hy hx').1)
    have hV : U.gauge u ν x ∈ G.carrier :=
      G.carrier.mul_mem (G.carrier.mul_mem (hu x) (hU ν x)) (G.carrier.inv_mem (hu _))
    have hVi : ‖(((U.gauge u ν x)⁻¹ : GLN) : Mat)‖ ≤ 1 :=
      (CStarRing.norm_of_mem_unitary (G.unitary _ (G.carrier.inv_mem hV))).le
    have hn1 : (1 : ℝ) ≤ (S.L : ℝ) ^ c.1.1 := one_le_pow₀ (by exact_mod_cast S.Lpos)
    have hX1 : ‖X‖ ≤ ((S.L : ℝ) ^ c.1.1)⁻¹ :=
      hXn.trans (mul_le_of_le_one_left (by positivity) hε)
    have h4 : ‖((U.gauge u ν x : GLN) : Mat) - 1‖ ≤ 2 * ((S.L : ℝ) ^ c.1.1)⁻¹ := by
      rw [hX]
      exact (norm_expU_I_smul_sub_one_le_two_mul (hX1.trans (inv_le_one_of_one_le₀ hn1))).trans
        (by gcongr)
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg faceWeight_nonneg]
    calc _ ≤ (S.L : ℝ) ^ c.1.1 * (2 * (2 * ((S.L : ℝ) ^ c.1.1)⁻¹) * ‖w‖ * 1) := by
          gcongr
          · exact faceWeight_le
          · exact (norm_Ad_sub_le _ _).trans (by gcongr)
      _ = 4 * ‖w‖ := by field_simp; ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul (_ : ℂ) w, Complex.norm_real, Real.norm_eq_abs]
  nlinarith [mul_le_mul_of_nonneg_right hd (norm_nonneg w)]

/-- Where the covariant difference in a transverse direction does not vanish, the plaquette lies
over the face. -/
theorem Dfw_faceField_ne_zero (hc : 1 ≤ c.1.1) {ν : Fin 4} (hν : ν ≠ c.1.2.2)
    {x : Site (SequenceAverages.N0 S)}
    (h : Dfw (a0 S : ℂ) U ν (faceField c u w c.1.2.2) x ≠ 0) :
    x ∈ faceSites S c.1.1 (initialFine S c) c.1.2.2 ∧
      x + unit _ ν ∈ faceSites S c.1.1 (initialFine S c) c.1.2.2 := by
  refine mem_faceSites_of_faceWeight_ne_zero hc hν ?_
  by_contra! h0
  refine h ?_
  rw [Dfw, faceField_apply, faceField_apply, ite_eq_left rfl, ite_eq_left rfl, h0.1, h0.2]
  simp [Ad]

/-- The plaquettes over a face have their corners in the two blocks. -/
theorem plaqIn_of_mem_faceSites {ν : Fin 4} {x : Site (SequenceAverages.N0 S)}
    (hx : x ∈ faceSites S c.1.1 (initialFine S c) c.1.2.2)
    (hx' : x + unit _ ν ∈ faceSites S c.1.1 (initialFine S c) c.1.2.2) :
    PlaqIn (S.ef ⁻¹' S.blocks c.1.1 c.1.2.1 c.1.2.2) ν c.1.2.2 x ∧
      PlaqIn (S.ef ⁻¹' S.blocks c.1.1 c.1.2.1 c.1.2.2) c.1.2.2 ν x := by
  have hy := initialFine_inLat S c
  have h : ∀ z ∈ faceSites S c.1.1 (initialFine S c) c.1.2.2,
      z ∈ S.ef ⁻¹' S.blocks c.1.1 c.1.2.1 c.1.2.2 ∧
        z + unit _ c.1.2.2 ∈ S.ef ⁻¹' S.blocks c.1.1 c.1.2.1 c.1.2.2 := fun z hz ↦ by
    have hz := mem_Blk_of_mem_faceSites (j := c.scale) c.2.1 hy hz
    have h1 := (mem_Xc_iff S (j := c.scale) c.2.1 hy c.1.2.2 z).1 (mem_union_left _ hz.1)
    have h2 := (mem_Xc_iff S (j := c.scale) c.2.1 hy c.1.2.2 _).1 (mem_union_right _ hz.2)
    rw [ef_initialFine] at h1 h2
    exact ⟨h1, h2⟩
  have h1 := h x hx
  have h2 := h _ hx'
  exact ⟨⟨h1.1, h2.1, h1.2, h2.2⟩, h1.1, h1.2, h2.1, by rw [add_right_comm]; exact h2.2⟩

/-- **The covariant exterior derivative of the field over the face**: it lives on the plaquettes
over the face, with their corners in the two blocks, and is at most `7‖w‖/a₀`. -/
theorem D1_faceField [NeZero N] (hu : ∀ x, u x ∈ G.carrier) (hU : LatticeKappa.IsGField G U)
    (hc : 1 ≤ c.1.1) (hε : ε ≤ 1) (hlog : HasSmallLogs U c u ε) (i k : Fin 4)
    (x : Site (SequenceAverages.N0 S)) :
    a0 S * ‖D1 (a0 S : ℂ) U (faceField c u w) i k x‖ ≤ 7 * ‖w‖ ∧
      (D1 (a0 S : ℂ) U (faceField c u w) i k x ≠ 0 →
        x ∈ faceSites S c.1.1 (initialFine S c) c.1.2.2 ∧
          PlaqIn (S.ef ⁻¹' S.blocks c.1.1 c.1.2.1 c.1.2.2) i k x) := by
  have h0 : ∀ i' ≠ c.1.2.2, ∀ k', Dfw (a0 S : ℂ) U k' (faceField c u w i') x = 0 :=
    fun i' hi' k' ↦ by
      simp [Dfw, faceField_apply, ite_eq_right hi', Ad]
  have hw : 0 ≤ 7 * ‖w‖ := by positivity
  by_cases hi : i = c.1.2.2 <;> by_cases hk : k = c.1.2.2
  · rw [hi, hk, D1, sub_self, norm_zero, mul_zero]
    exact ⟨hw, fun h ↦ absurd rfl h⟩
  · rw [D1, h0 k hk, zero_sub, norm_neg, neg_ne_zero, hi]
    refine ⟨norm_Dfw_faceField_le hu hU hc hε hlog hk x, fun h ↦ ?_⟩
    obtain ⟨hx, hx'⟩ := Dfw_faceField_ne_zero hc hk h
    exact ⟨hx, (plaqIn_of_mem_faceSites hx hx').2⟩
  · rw [D1, h0 i hi, sub_zero, hk]
    refine ⟨norm_Dfw_faceField_le hu hU hc hε hlog hi x, fun h ↦ ?_⟩
    obtain ⟨hx, hx'⟩ := Dfw_faceField_ne_zero hc hi h
    exact ⟨hx, (plaqIn_of_mem_faceSites hx hx').1⟩
  · rw [D1, h0 i hi, h0 k hk, sub_self, norm_zero, mul_zero]
    exact ⟨hw, fun h ↦ absurd rfl h⟩

/-- The sum of the covariant exterior derivative of the field over the face is at most
`112 L^{3j} ‖w‖/a₀`. -/
theorem sum_norm_D1_faceField_le [NeZero N] (hu : ∀ x, u x ∈ G.carrier)
    (hU : LatticeKappa.IsGField G U) (hc : 1 ≤ c.1.1) (hε : ε ≤ 1) (hlog : HasSmallLogs U c u ε) :
    a0 S * ∑ x, ∑ i, ∑ k, ‖D1 (a0 S : ℂ) U (faceField c u w) i k x‖ ≤
      112 * ((S.L : ℝ) ^ c.1.1) ^ 3 * ‖w‖ := by
  have h := fun i k x ↦ D1_faceField (w := w) hu hU hc hε hlog i k x
  rw [← sum_subset (subset_univ (faceSites S c.1.1 (initialFine S c) c.1.2.2)) fun x _ hx ↦
    sum_eq_zero fun i _ ↦ sum_eq_zero fun k _ ↦ norm_eq_zero.2 <| by
      by_contra h0
      exact hx ((h i k x).2 h0).1, mul_sum]
  calc _ ≤ ∑ _x ∈ faceSites S c.1.1 (initialFine S c) c.1.2.2, 112 * ‖w‖ :=
        sum_le_sum fun x _ ↦ by
          simp only [mul_sum]
          refine (sum_le_sum fun i _ ↦ sum_le_sum fun k _ ↦ (h i k x).1).trans_eq ?_
          simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
    _ ≤ ((S.L ^ c.1.1) ^ 3 : ℕ) * (112 * ‖w‖) := by
        rw [sum_const, nsmul_eq_mul]
        gcongr
        exact card_face_le (j := c.scale) c.2.1 (initialFine_inLat S c)
    _ = _ := by push_cast; ring

end SequenceOperators

end CoreLean
