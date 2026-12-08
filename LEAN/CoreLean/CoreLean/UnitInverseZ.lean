import CoreLean.UnitInverseSchwarz
import CoreLean.BlockInverseZ

/-! # `lem:unit-inverse-walks`, the shift off the `𝔤^c`-valued functions on `S`

The parametrix runs on the functions on all the bonds of the layers (`SECTION10_PLAN.md`, design of UI4/UI5): the
operator `x + Γ_S` is shifted by `1 − π1_S`, written through the partition of unity as the terms
`𝒵^U_□f(c) = h_□(c₋)²(f(c) − [c ∈ S]πf(c))` (`zopU`) with the walks `((□, 0))`:

* `zopU_family`: a family with the constants `(1 + √N, 0, δ)` for every rate `δ ≥ 0` (as `zop_family`, with the
  exponent `0`: the term is pointwise, `‖X − [c ∈ S]πX‖ ≤ (1 + √N)‖X‖`, it vanishes off `□̃⁴`, and `π` commutes with
  `Ad_u`, `u ∈ G^c`);
* `zsumU_apply`: `Σ_□𝒵^U_□ = 1 − π1_S` on the torus (`Σ_□h_□² = 1`), and `zopU_expansion`;
* `zopU_walk_sub`: a term with a nonzero coefficient at a bond with the first end in `□̃⁰` has its walk inside
  `□̃^{32L}` (`zop_walk_sub`). -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal WalkBridge PartitionUnity BlockFormDirichlet.LayerBump

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))} {RW : ℕ} {G : GaugeGroup N} (hG : G.LieInput)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

open Classical in
/-- `X − [c ∈ S]πX`. -/
def shiftU (Sbs : Set (LBond S)) (c : LBond S) (X : Mat) : Mat := X - if c ∈ Sbs then piProj hG X else 0

lemma shiftU_add (Sbs : Set (LBond S)) (c : LBond S) (X Y : Mat) :
    shiftU hG Sbs c (X + Y) = shiftU hG Sbs c X + shiftU hG Sbs c Y := by
  classical
  unfold shiftU
  split_ifs
  · rw [proj_add]; abel
  · abel

lemma shiftU_smul (Sbs : Set (LBond S)) (c : LBond S) (a : ℂ) (X : Mat) :
    shiftU hG Sbs c (a • X) = a • shiftU hG Sbs c X := by
  classical
  unfold shiftU
  split_ifs
  · rw [proj_smul, smul_sub]
  · simp

lemma norm_shiftU_le (Sbs : Set (LBond S)) (c : LBond S) (X : Mat) :
    ‖shiftU hG Sbs c X‖ ≤ (1 + Real.sqrt N) * ‖X‖ := by
  classical
  unfold shiftU
  split_ifs
  · exact norm_sub_proj_le hG X
  · rw [sub_zero]
    have : 0 ≤ Real.sqrt N * ‖X‖ := by positivity
    linarith

lemma shiftU_Ad (Sbs : Set (LBond S)) (c : LBond S) {u : (Matrix (Fin N) (Fin N) ℂ)ˣ} (hu : u ∈ G.complexified)
    (X : Mat) : shiftU hG Sbs c (Ad u X) = Ad u (shiftU hG Sbs c X) := by
  classical
  unfold shiftU
  split_ifs
  · rw [piProj_Ad hG hu, ← Ad_sub]
  · simp [Ad]

/-- **The shift term** `𝒵^U_□f(c) = h_□(c₋)²(f(c) − [c ∈ S]πf(c))`. -/
def zopU (hD : GridDirichlet S hM hR ΩD) (Sbs : Set (LBond S)) (q : Cube S hM hR) :
    (LBond S → Mat) →L[ℂ] (LBond S → Mat) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun f c => ((hWDir S hM hR hD q (cm c) ^ 2 : ℝ) : ℂ) • shiftU hG Sbs c (f c)
      map_add' := fun f g => by
        funext c
        simp only [Pi.add_apply, shiftU_add, smul_add]
      map_smul' := fun a f => by
        funext c
        simp only [Pi.smul_apply, shiftU_smul, RingHom.id_apply, smul_comm a] }

lemma zopU_apply (hD : GridDirichlet S hM hR ΩD) (Sbs : Set (LBond S)) (q : Cube S hM hR) (f : LBond S → Mat)
    (c : LBond S) : zopU hG hD Sbs q f c = ((hWDir S hM hR hD q (cm c) ^ 2 : ℝ) : ℂ) • shiftU hG Sbs c (f c) := by
  simp only [zopU, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]

open Classical in
/-- **The shift terms form a family** with `(1 + √N, 0, δ)`. -/
theorem zopU_family (hD : GridDirichlet S hM hR ΩD) (hRM : S.L ≤ S.R * S.L ^ S.mM) (Sbs : Set (LBond S))
    (𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N))
    (ω : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q} → RWalk hD RW)
    (hω : ∀ q, (ω q).cubes = [(q.1, 0)]) {δ : ℝ} (hδ : 0 ≤ δ) :
    IsWalkFamily G (dataKind S) (dataKind S) 𝔔 (1 + Real.sqrt N) 0 δ ω (fun _ => 1 + Real.sqrt N)
      (fun q _ => zopU hG hD Sbs q.1) := by
  have hb : (0 : ℝ) ≤ 1 + Real.sqrt N := by positivity
  refine oneCube_family_self (dataKind S) (dataKind S) 𝔔 Subtype.val Subtype.val_injective ω hω _ hb 0 hδ
    (dataKind_blk_nonneg S) (fun q Φ _ f => ?_) (fun q Φ _ f y hy => ?_) (fun q Φ _ f y hy => ?_)
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => analyticAt_const) (fun q Φ u hu _ _ f => ?_)
  · -- the term reads its input on `□̃⁴`
    funext c
    simp only [zopU_apply, dataKind]
    by_cases hc : initialFine S c ∈ enl q.1 4
    · rw [if_pos hc]
    · rw [if_neg hc, hWDir_zero_of_not_mem hD hc]
      simp
  · -- it vanishes off `□̃⁴`
    refine le_antisymm (dataKind_blk_le S Φ.U _ y (fun c hc => ?_) le_rfl) (dataKind_blk_nonneg S Φ.U _ y)
    have hcy : cm c = y.1 := by rw [← hc]; exact (layerInitialCenter_val S hRM c).symm
    rw [zopU_apply, hWDir_zero_of_not_mem hD (by rw [hcy]; exact hy)]
    simp
  · -- the pointwise bound `[𝒵f]_y ≤ (1 + √N)[f]_y`
    refine dataKind_blk_le S Φ.U _ y (fun c hc => ?_) (mul_nonneg (mul_nonneg hb
      (zpow_nonneg (vectorBlockSpacing_pos S y.1).le _)) (dataKind_blk_nonneg S Φ.U f y))
    have hh := (toDomainsDirichlet S hM hR hD).pu_mem q.1 (WalkBridge.lift S (cm c))
    have hh' : 0 ≤ hWDir S hM hR hD q.1 (cm c) ∧ hWDir S hM hR hD q.1 (cm c) ≤ 1 := hh
    have hh2 : hWDir S hM hR hD q.1 (cm c) ^ 2 ≤ 1 := by nlinarith [hh'.1, hh'.2]
    have hz0 : 0 ≤ hWDir S hM hR hD q.1 (cm c) ^ 2 := sq_nonneg _
    rw [zopU_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg hz0, zpow_zero, mul_one]
    calc hWDir S hM hR hD q.1 (cm c) ^ 2 * ‖shiftU hG Sbs c (f c)‖ ≤ 1 * ((1 + Real.sqrt N) * ‖f c‖) :=
          mul_le_mul hh2 (norm_shiftU_le hG Sbs c _) (norm_nonneg _) zero_le_one
      _ ≤ (1 + Real.sqrt N) * (dataKind (N := N) S).blk Φ.U f y := by
          rw [one_mul]
          exact mul_le_mul_of_nonneg_left (le_dataKind_blk S Φ.U f hc) hb
  · -- covariance
    funext c
    simp only [zopU_apply, dataKind]
    rw [shiftU_Ad hG Sbs c (hu _), Ad_smul]

open Classical in
/-- The sum of the shift terms over the cubes of the Dirichlet domain. -/
def zsumU (hD : GridDirichlet S hM hR ΩD) (Sbs : Set (LBond S)) :
    (LBond S → Mat) →L[ℂ] (LBond S → Mat) :=
  ∑ q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}, zopU hG hD Sbs q.1

open Classical in
/-- **The shift terms are an expansion of their sum.** -/
lemma zopU_expansion (hD : GridDirichlet S hM hR ΩD) (Sbs : Set (LBond S)) (Φ : Quad S N) :
    IsWalkExpansion (fun (q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}) (_ : Quad S N) =>
      zopU hG hD Sbs q.1) Φ (zsumU hG hD Sbs) := fun f => by
  rw [zsumU, ContinuousLinearMap.sum_apply]
  exact hasSum_fintype _

open Classical in
/-- **`Σ_□𝒵^U_□ = 1 − π1_S`** at the bonds whose first end lies in `Ω_D`. -/
lemma zsumU_apply (hD : GridDirichlet S hM hR ΩD) (Sbs : Set (LBond S)) (f : LBond S → Mat) {c : LBond S}
    (hc : S.ef (cm c) ∈ ΩD) : zsumU hG hD Sbs f c = shiftU hG Sbs c (f c) := by
  rw [zsumU, ContinuousLinearMap.sum_apply, Finset.sum_apply]
  simp only [zopU_apply, ← Finset.sum_smul]
  rw [← Complex.ofReal_sum, hWDir_sum_D hD hc, Complex.ofReal_one, one_smul]

/-- **A shift term with a nonzero coefficient at a bond with `c₋ ∈ □̃⁰`** has `□̃'⁹ ⊂ □̃^{32L}`. -/
lemma zopU_walk_sub (hD : GridDirichlet S hM hR ΩD) (hsepR : (27 * ((20 + 2 * RW) * S.L) : ℝ) ≤ S.R)
    {q q' : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (hq' : (toDomainsDirichlet S hM hR hD).InD q') {c : LBond S} (hc : cm c ∈ enl q 0)
    (hne : hWDir S hM hR hD q' (cm c) ≠ 0) : enl q' 9 ⊆ enl q (32 * S.L) :=
  zop_walk_sub hD hsepR hq hq' hc hne

end WalkFamilies
end CoreLean

end
