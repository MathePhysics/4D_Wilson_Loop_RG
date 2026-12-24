module

public import CoreLean.BlockInverseProj
public import CoreLean.BlockWalksFinal

@[expose] public section

/-! # `lem:block-inverse-walks`, (P2), (P3): the complement terms

The block form `Y` lives on the `𝔤^c`-valued data (`BlockInverseProj`); to apply `lem:parametrix-walks` (stated on all
matrix-valued data) it is shifted by `m a_c²(1 − π)` on the data in `Ω_D`, `a_c = c.ac` the spacing of the bond `c` (the
spacing of the scaled kernels of the chart, so that the shift is `m(1 − π)` in the scaled form) and `m > 0` a number
(`m = γ_b` in the application, the coercivity constant of the chart), written through the partition of unity as the
terms `𝒵_□ = m h̄_□a_c²(1 − π)h̄_□` (`zop`) with the walks `((□, 0))`:

* `zop_family`: a family with the constants `((1 + √N)mL², 2, δ)` for every rate `δ ≥ 0` (`oneCube_family_self`: the
  term is pointwise, `‖(1 − π)X‖ ≤ (1 + √N)‖X‖`, `a_c ≤ La_{j(c₋)}` (`layer_scale`), it vanishes off `□̃⁴`, and it is
  covariant, `π` commuting with `Ad_u`, `u ∈ G^c`, `piProj_Ad`);
* `zsum_apply`: `Σ_□𝒵_□ = m a²(1 − π)` at the bonds whose first end lies in `Ω_D` (`Σ_□h_□² = 1` there);
* `zop_walk_sub` (P3): a term `𝒵_{□'}` with a nonzero entry at a bond `c` with `c₋ ∈ □̃⁰` has its walk inside
  `□̃^{32L}` (`far_of_long`). -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal WalkBridge PartitionUnity BlockFormDirichlet.LayerBump

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))} {RW : ℕ} {G : GaugeGroup N} (hG : G.LieInput)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The coefficient `m h̄_□(c)²a_c²` of the complement term, `a_c` the spacing of the bond `c`. -/
def zcoef (m : ℝ) (hD : GridDirichlet S hM hR ΩD) (q : Cube S hM hR) (c : LBond S) : ℝ :=
  m * hWDir S hM hR hD q (cm c) ^ 2 * c.ac ^ 2

/-- **The complement term** `𝒵_□f(c) = m h̄_□(c)²a_c²(f(c) − πf(c))`. -/
def zop (m : ℝ) (hD : GridDirichlet S hM hR ΩD) (q : Cube S hM hR) :
    (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond S → Matrix (Fin N) (Fin N) ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun f c => ((zcoef m hD q c : ℝ) : ℂ) • (f c - piProj hG (f c))
      map_add' := fun f g => by
        funext c
        simp only [Pi.add_apply, proj_add]
        rw [← smul_add]
        congr 1
        abel
      map_smul' := fun a f => by
        funext c
        simp only [Pi.smul_apply, proj_smul, RingHom.id_apply, ← smul_sub, smul_comm a] }

lemma zop_apply (m : ℝ) (hD : GridDirichlet S hM hR ΩD) (q : Cube S hM hR) (f : LBond S → Mat) (c : LBond S) :
    zop hG m hD q f c = ((zcoef m hD q c : ℝ) : ℂ) • (f c - piProj hG (f c)) := by
  simp only [zop, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]

lemma norm_sub_proj_le (X : Mat) : ‖X - piProj hG X‖ ≤ (1 + Real.sqrt N) * ‖X‖ := by
  have h1 := norm_sub_le X (piProj hG X)
  have h2 := WalkGSeries.norm_piProj_le hG X
  linarith

lemma zcoef_zero (m : ℝ) (hD : GridDirichlet S hM hR ΩD) {q : Cube S hM hR} {c : LBond S} (hc : cm c ∉ enl q 4) :
    zcoef m hD q c = 0 := by
  rw [zcoef, hWDir_zero_of_not_mem hD hc]
  ring

omit [NeZero N] in
/-- **The spacing of a bond of the layers is at most `L` times that of its first end**: `a_c ≤ La_{j(c₋)}`. -/
lemma ac_le_L_mul (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (c : LBond S) :
    c.ac ≤ S.L * vectorBlockSpacing S (cm c) := by
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  rw [ac_eq, vectorBlockSpacing, mul_left_comm, ← pow_succ']
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (layer_scale hRM c).2) (SequenceAverages.a0_pos S).le

open Classical in
/-- **The complement terms form a family** with `((1 + √N)mL², 2, δ)`. -/
theorem zop_family {m : ℝ} (hm : 0 ≤ m) (hD : GridDirichlet S hM hR ΩD) (hRM : S.L ≤ S.R * S.L ^ S.mM)
    (hRM2 : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N))
    (ω : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q} → RWalk hD RW)
    (hω : ∀ q, (ω q).cubes = [(q.1, 0)]) {δ : ℝ} (hδ : 0 ≤ δ) :
    IsWalkFamily G (dataKind S) (dataKind S) 𝔔 ((1 + Real.sqrt N) * m * (S.L : ℝ) ^ 2) 2 δ ω
      (fun _ => (1 + Real.sqrt N) * m * (S.L : ℝ) ^ 2) (fun q _ => zop hG m hD q.1) := by
  have hb : (0 : ℝ) ≤ (1 + Real.sqrt N) * m * (S.L : ℝ) ^ 2 := by positivity
  refine oneCube_family_self (dataKind S) (dataKind S) 𝔔 Subtype.val Subtype.val_injective ω hω _ hb 2 hδ
    (dataKind_blk_nonneg S) (fun q Φ _ f => ?_) (fun q Φ _ f y hy => ?_) (fun q Φ _ f y hy => ?_)
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => analyticAt_const) (fun q Φ u hu _ _ f => ?_)
  · -- the term reads its input on `□̃⁴`
    funext c
    simp only [zop_apply, dataKind]
    by_cases hc : initialFine S c ∈ enl q.1 4
    · rw [if_pos hc]
    · rw [if_neg hc, zcoef_zero m hD hc]
      simp
  · -- it vanishes off `□̃⁴`
    refine le_antisymm (dataKind_blk_le S Φ.U _ y (fun c hc => ?_) le_rfl) (dataKind_blk_nonneg S Φ.U _ y)
    have hcy : cm c = y.1 := by rw [← hc]; exact (layerInitialCenter_val S hRM c).symm
    rw [zop_apply, zcoef_zero m hD (by rw [hcy]; exact hy)]
    simp
  · -- the pointwise bound `[𝒵f]_y ≤ (1 + √N)mL²a_y²[f]_y`
    refine dataKind_blk_le S Φ.U _ y (fun c hc => ?_) (mul_nonneg (mul_nonneg hb
      (zpow_nonneg (vectorBlockSpacing_pos S y.1).le _)) (dataKind_blk_nonneg S Φ.U f y))
    have hcy : cm c = y.1 := by rw [← hc]; exact (layerInitialCenter_val S hRM c).symm
    have hh := (toDomainsDirichlet S hM hR hD).pu_mem q.1 (WalkBridge.lift S (cm c))
    have hh' : 0 ≤ hWDir S hM hR hD q.1 (cm c) ∧ hWDir S hM hR hD q.1 (cm c) ≤ 1 := hh
    have ha := zpow_nonneg (vectorBlockSpacing_pos S (cm c)).le (2 : ℤ)
    have hv : vectorBlockSpacing S (cm c) ^ (2 : ℤ) = vectorBlockSpacing S (cm c) ^ 2 := (zpow_two _).trans (sq _).symm
    have hz0 : 0 ≤ zcoef m hD q.1 c := mul_nonneg (mul_nonneg hm (sq_nonneg _)) (sq_nonneg _)
    have hmL : 0 ≤ m * (S.L : ℝ) ^ 2 := by positivity
    have hz1 : zcoef m hD q.1 c ≤ m * (S.L : ℝ) ^ 2 * vectorBlockSpacing S (cm c) ^ (2 : ℤ) := by
      have hh2 : hWDir S hM hR hD q.1 (cm c) ^ 2 ≤ 1 := by nlinarith [hh'.1, hh'.2]
      have hac : c.ac ^ 2 ≤ (S.L * vectorBlockSpacing S (cm c)) ^ 2 :=
        pow_le_pow_left₀ c.ac_pos.le (ac_le_L_mul hRM2 c) 2
      rw [zcoef, hv]
      calc m * hWDir S hM hR hD q.1 (cm c) ^ 2 * c.ac ^ 2 ≤ m * 1 * (S.L * vectorBlockSpacing S (cm c)) ^ 2 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hh2 hm) hac (sq_nonneg _) (by linarith)
        _ = m * (S.L : ℝ) ^ 2 * vectorBlockSpacing S (cm c) ^ 2 := by ring
    rw [zop_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg hz0, ← hcy]
    calc zcoef m hD q.1 c * ‖f c - piProj hG (f c)‖
        ≤ m * (S.L : ℝ) ^ 2 * vectorBlockSpacing S (cm c) ^ (2 : ℤ) * ((1 + Real.sqrt N) * ‖f c‖) :=
          mul_le_mul hz1 (norm_sub_proj_le hG _) (norm_nonneg _) (mul_nonneg hmL ha)
      _ ≤ m * (S.L : ℝ) ^ 2 * vectorBlockSpacing S (cm c) ^ (2 : ℤ) *
            ((1 + Real.sqrt N) * (dataKind (N := N) S).blk Φ.U f y) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_dataKind_blk S Φ.U f hc) (by positivity))
            (mul_nonneg hmL ha)
      _ = (1 + Real.sqrt N) * m * (S.L : ℝ) ^ 2 * vectorBlockSpacing S (cm c) ^ (2 : ℤ) *
            (dataKind (N := N) S).blk Φ.U f y := by ring
  · -- covariance
    funext c
    simp only [zop_apply, dataKind]
    rw [piProj_Ad hG (hu _), ← Ad_sub, Ad_smul]

open Classical in
/-- The sum of the complement terms over the cubes of the Dirichlet domain. -/
def zsum (m : ℝ) (hD : GridDirichlet S hM hR ΩD) :
    (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond S → Matrix (Fin N) (Fin N) ℂ) :=
  ∑ q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}, zop hG m hD q.1

open Classical in
/-- **The complement terms are an expansion of their sum.** -/
lemma zop_expansion (m : ℝ) (hD : GridDirichlet S hM hR ΩD) (Φ : Quad S N) :
    IsWalkExpansion (fun (q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}) (_ : Quad S N) =>
      zop hG m hD q.1) Φ (zsum hG m hD) := fun f => by
  rw [zsum, ContinuousLinearMap.sum_apply]
  exact hasSum_fintype _

open Classical in
/-- **`Σ_□𝒵_□ = m a²(1 − π)`** at the bonds whose first end lies in `Ω_D`. -/
lemma zsum_apply (m : ℝ) (hD : GridDirichlet S hM hR ΩD) (f : LBond S → Mat) {c : LBond S}
    (hc : S.ef (cm c) ∈ ΩD) :
    zsum hG m hD f c = ((m * c.ac ^ 2 : ℝ) : ℂ) • (f c - piProj hG (f c)) := by
  rw [zsum, ContinuousLinearMap.sum_apply, Finset.sum_apply]
  simp only [zop_apply, zcoef, ← Finset.sum_smul]
  congr 1
  rw [← Complex.ofReal_sum]
  congr 1
  rw [← Finset.sum_mul, ← Finset.mul_sum, hWDir_sum_D hD hc, mul_one]

/-- **(P3)**: a complement term `𝒵_{□'}` which does not vanish at a bond with `c₋ ∈ □̃⁰` has `□̃'⁹ ⊂ □̃^{32L}`. -/
lemma zop_walk_sub (hD : GridDirichlet S hM hR ΩD) (hsepR : (27 * ((20 + 2 * RW) * S.L) : ℝ) ≤ S.R)
    {q q' : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (hq' : (toDomainsDirichlet S hM hR hD).InD q') {c : LBond S} (hc : cm c ∈ enl q 0)
    (hne : hWDir S hM hR hD q' (cm c) ≠ 0) : enl q' 9 ⊆ enl q (32 * S.L) := by
  by_contra hsub
  obtain ⟨w₀, hw₀, hw₀'⟩ := Set.not_subset.1 hsub
  have hc9 : cm c ∈ enl q' 9 := tcube_mono S _ _ (by norm_num) (mem_enl4_of_hWDir hD q' hne)
  have hfar := far_of_long (hD := hD) (RW := RW) hsepR hq hq' hw₀ hw₀' hc9
  have hc0 : dist (S.ef (cm c)) (cubeC hM hR (q := q)) ≤ (((0 : ℕ) : ℝ) + 1) * sM S q.1 := hc
  have hs := sM_pos (S := S) q.1
  have hL : (0 : ℝ) ≤ ((11 * S.L : ℕ) : ℝ) := Nat.cast_nonneg _
  push_cast at hc0
  nlinarith

end WalkFamilies
end CoreLean

end
