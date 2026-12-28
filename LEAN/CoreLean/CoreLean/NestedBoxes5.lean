module

public import CoreLean.NestedBoxes3
public import CoreLean.NestedBoxes4
public import CoreLean.NearFunctionA

@[expose] public section

/-! # `lem:nested-boxes`(i): `‖𝓡(B)‖_∞ ⩽ C_{nb}τ`

BALABAN_CORE.tex (`959793639893`), proof of `lem:nested-boxes`(i), assembled: at a retained bond `c` of `Z`, the data of
`e^{ia₀𝓗(B)}` is `e^{iX}` with `‖X‖ ⩽ 10Kτ` (`zoneE_data_Z`), and the ends of `c` lie in `Z ⊂ Ω_j(Z')`, hence in the
blocks `Δ(p)` of points `p` of the top layer of the determining set of `Z'` (`topBlock`), whose points are within `a_j`
of the end (`cell_dist_le`), so that `t_p ⩽ τ` and `‖u(B) − id‖ ⩽ C_gτ` there (`zoneGauge_bound`); by `nestR_le_of`,
`‖𝓡(B)(c)‖ ⩽ 16(10K + C_g)τ`. Here `τ` bounds `a_j‖𝓗(B)‖` at the bonds whose first end is within `a_j` of `Z` (the set
`Z^+` of the core, up to its definition); the bound of `τ` by `σ(B)` is `prop:near-derivatives`(vi).
* `blockSize_le_of_near`, `nestR_bound`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex RetainedVariational StepCubes WalkLocal PairConcrete
  SequenceOperators LatticePaths RetainedGauge BlockFormDirichlet Logarithm RetainedAdmissiblePair

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

omit [NeZero N] in
/-- The block field size at a top-layer block near `Z` is at most `τ`. -/
lemma blockSize_le_of_near (T : SeqDom) {j : ℕ} (p : BPt T) (hp : p.val.1 = j) (x : Site (SequenceAverages.N0 T)) (hx : T.ef x ∈ T.Δy p.val)
    (H : Form1 N (SequenceAverages.N0 T)) {τ : ℝ} (hτ : 0 ≤ τ)
    (hH : ∀ μ y, dist (T.ef y) (T.ef x) ≤ sp T.L T.k j → sp T.L T.k j * ‖H μ y‖ ≤ τ) :
    admissibleBlockFieldSize T p H ≤ τ := by
  have hsp := Lattices.sp_pos (k := T.k) T.Lpos p.val.1
  unfold admissibleBlockFieldSize
  rw [mul_comm, ← le_div_iff₀ hsp]
  refine Real.sSup_le (fun r hr => ?_) (div_nonneg hτ hsp.le)
  obtain ⟨μ, y, hy, -, rfl⟩ := hr
  rw [le_div_iff₀ hsp, mul_comm]
  have hcell : ∀ z ∈ T.Δy p.val, z ∈ cell (sp T.L T.k p.val.1) p.val.2 := fun z hz => hz.1
  have hd : dist (T.ef y) (T.ef x) ≤ sp T.L T.k p.val.1 := cell_dist_le T (hcell _ hy) (hcell _ hx)
  rw [hp] at hd ⊢
  exact hH μ y hd

open Classical in
/-- **`‖𝓡(B)‖_∞ ⩽ C_{nb}τ`** (see the module documentation). -/
theorem nestR_bound (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats) (R₀ : SeqDom)
    (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ c Cn rg : ℝ, 0 < c ∧ 0 ≤ Cn ∧ 0 < rg ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ {Z Z' : Set (Tor (ellT S.L S.mT))} {j : ℕ} (_ : 1 ≤ j) (hj : j ≤ S.k),
      IsCubeUnion S (gridSide S (S.L ^ S.mM) (j - 1)) Z → IsCubeUnion S (gridSide S (S.L ^ S.mM) (j - 1)) Z' →
      Z ⊆ (zoneT S Q Z' j hj).Ω j →
    ∀ (c' : ZoneChart S Q Z' j hj) (B : LBond (zoneT S Q Z' j hj) → Mat),
      ‖B‖ < Q.P.C_d * cubeEps S Q → ‖B‖ ≤ rg → (∀ cb, B cb ∈ G.lieC) →
    ∀ τ : ℝ, 0 < τ → τ ≤ c →
      (∀ μ y, (∃ z ∈ Z, dist (S.ef y) z ≤ sp S.L S.k j) → sp S.L S.k j * ‖zoneH c' B μ y‖ ≤ τ) →
      ∀ cb, (cb ∈ retainedLayerBonds (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef '' ((zoneT S Q Z j hj).ef ⁻¹' Z)) →
          ‖((layerData (zoneT S Q Z j hj) (zoneW (S := S) c' B :
            Config N (SequenceAverages.N0 (zoneT S Q Z j hj))) cb : Matˣ) : Mat) - 1‖ ≤ Cn / 2 * τ) ∧
        ‖nestR c' Z B cb‖ ≤ Cn * τ := by
  classical
  obtain ⟨cE, KE, hcE, hKE, hEZ⟩ := zoneE_data_Z G hG hGc R₀ P₀ hP₀
  obtain ⟨rg, Cg, Pg, hrg, hCg, hPg, hGB⟩ := zoneGauge_bound G hG hGc R₀ P₀ hP₀
  refine ⟨min (cE / 10) (min (1 / Pg) (1 / (16 * (10 * KE + Cg + 1)))), 16 * (10 * KE + Cg), rg,
    lt_min (by positivity) (lt_min (by positivity) (by positivity)), by positivity, hrg, ?_⟩
  intro S Q hSL hSame hϱ hM Z Z' j hj1 hj hZ hZ' hZtop c' B hBr hBg hBl τ hτ hτc hH cb
  have hc1 : 10 * τ ≤ cE := by
    have := hτc.trans (min_le_left _ _); linarith only [this]
  have hc2 : Pg * τ ≤ 1 := by
    have := hτc.trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ hPg] at this; linarith only [this]
  have hc3 : (10 * KE + Cg) * τ ≤ 1 / 16 := by
    have := hτc.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at this
    nlinarith only [this, hτ]
  have hZb : ∀ μ x, x ∈ bondsOf (fineSet S Z) μ → sp S.L S.k j * ‖zoneH c' B μ x‖ ≤ τ := fun μ x hx =>
    hH μ x ⟨S.ef x, hx.1, by rw [dist_self]; exact (Lattices.sp_pos (k := S.k) S.Lpos j).le⟩
  obtain ⟨hXn, hdata⟩ := hEZ S Q hSL hSame hϱ hM hj1 hj hZ c' B hBr hBl τ hτ hc1 hZb
  by_cases hcb : cb ∈ retainedLayerBonds (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef '' ((zoneT S Q Z j hj).ef ⁻¹' Z))
  · -- the ends of `cb` lie in `Z ⊂ Ω_j(Z')`
    have hT : (zoneT S Q Z' j hj).Ω (j + 1) = ∅ := zoneT_Ω_empty Q Z' hj (Nat.lt_succ_self j)
    obtain ⟨⟨x₁, hx₁, e₁⟩, ⟨x₂, hx₂, e₂⟩⟩ := hcb
    have hm : (zoneT S Q Z j hj).ef (bondMinus (zoneT S Q Z j hj) cb) ∈ Z := by
      rw [ef_bondMinus, ← e₁]; exact hx₁
    have hp : (zoneT S Q Z j hj).ef (bondPlus (zoneT S Q Z j hj) cb) ∈ Z := by
      have e3 : (zoneT S Q Z j hj).ef (bondPlus (zoneT S Q Z j hj) cb) = (zoneT S Q Z j hj).ef x₂ :=
        ((ef_bondPlus _ cb).trans (SFBounds.bend_eq_step _ _ _ _).symm).trans e₂.symm
      exact e3 ▸ hx₂
    -- the gauge near the ends
    have hu : ∀ x : Site (SequenceAverages.N0 (zoneT S Q Z' j hj)), (zoneT S Q Z' j hj).ef x ∈ Z →
        ‖((zoneGauge c' B x : Matˣ) : Mat) - 1‖ ≤ Cg * τ := fun x hxZ => by
      have hxΩ := hZtop hxZ
      set p := topBlock (zoneT S Q Z' j hj) hj hT x hxΩ with hpdef
      have hpj : p.val.1 = j := rfl
      have hxp := topBlock_mem (zoneT S Q Z' j hj) hj hT x hxΩ
      have ht : admissibleBlockFieldSize (zoneT S Q Z' j hj) p (zoneH c' B) ≤ τ :=
        blockSize_le_of_near (zoneT S Q Z' j hj) p hpj x hxp (zoneH c' B) hτ.le fun μ y hy =>
          hH μ y ⟨(zoneT S Q Z' j hj).ef x, hxZ, hy⟩
      have hP1 : Pg * admissibleBlockFieldSize (zoneT S Q Z' j hj) p (zoneH c' B) ≤ 1 :=
        (mul_le_mul_of_nonneg_left ht hPg.le).trans hc2
      exact (hGB S Q hSL hSame hϱ hM hj1 hj hZ' c' B hBr hBg hBl p (by rw [hpj]; exact hj1) hP1 x hxp).trans
        (mul_le_mul_of_nonneg_left ht hCg)
    have hs0 : 0 ≤ (10 * KE + Cg) * τ := by positivity
    have hX : ‖boxB Q Z j hj (zoneH c' B) 0 cb‖ ≤ (10 * KE + Cg) * τ :=
      (norm_le_pi_norm _ cb).trans (hXn.trans (by nlinarith only [hCg, hτ]))
    have hu₁ := (hu _ hm).trans (by nlinarith only [hKE, hτ] : Cg * τ ≤ (10 * KE + Cg) * τ)
    have hu₂ := (hu _ hp).trans (by nlinarith only [hKE, hτ] : Cg * τ ≤ (10 * KE + Cg) * τ)
    have hres := nestR_le_of Q hj c' B cb hs0 hc3 (hdata cb ⟨⟨x₁, hx₁, e₁⟩, ⟨x₂, hx₂, e₂⟩⟩) hX hu₁ hu₂
    exact ⟨fun _ => by linarith only [hres.1], by linarith only [hres.2]⟩
  · refine ⟨fun h => absurd h hcb, ?_⟩
    unfold nestR
    rw [ite_eq_right_of_eq_false _ _ (eq_false hcb), norm_zero]
    positivity

end RetainedSmallField
end CoreLean

end
