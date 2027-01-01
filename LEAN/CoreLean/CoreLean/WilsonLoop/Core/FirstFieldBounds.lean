module

public import CoreLean.WilsonLoop.Core.ChainFieldDecay
public import CoreLean.WilsonLoop.Core.ChainFirstSetting

/-!
# The values of the first field of a chain

Core, `prop:parameter-field`(iii), (v), `prop:first-configuration`: the field `𝐇₃` of a chain has its values in `𝔤^c`, and on every bond of the lattice it is at most a multiple of the bound of its constraint field.

## Main statements

* `Label.AreSmallOld.firstField_mem_lieC`: the values.
* `Label.AreSmallOld.spacing_mul_norm_firstField_le`: the bound on every bond.
* `LocalisedSetting.unitHolder_congr_field`: the Hölder number reads the gauge field near the site.
* `Label.AreSmallOld.mem_firstSetting_X_of_dinf_le`: the sites near the domain of the first link lie in the set on which its fields are given.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedVariational Transports Lattices SeqDom SequenceAverages PairConcrete WalkFamilies WalkLocal Blocks

open scoped Label

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {hG : G.LieInput} {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {eW : ℕ} {hw : eW ≤ C.eM}
  {𝔫 : StageNumbers C G} {ϱ : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s₀ : ℝ} {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G} {κ : ℝ} {E : ParameterFamilies newWalkSeq[h𝒳, hL, hw].toSeqDom hG C.eM n κ} {Y : Finset (C.pi n ℓ.ord_le).Idx} {s : (C.pi n ℓ.ord_le).Idx → ℂ} {F : PairFrame N C.size}

/-- **The first field has its values in `𝔤^c`** (Core, `prop:parameter-field`(iii)), in a frame with the transformation `1`. -/
theorem Label.AreSmallOld.firstField_mem_lieC (hF : F.gauge = 1) (μ : Fin 4) (x : Site C.size) : h𝒳.firstField hL 𝔫 ϱ s₀ z Y s E F μ x ∈ G.lieC := by
  have h₁ : F.toGauge newWalkSeq[h𝒳, hL, hw] = 1 := by
    funext y
    simp [PairFrame.toGauge, hF]
  rw [Label.AreSmallOld.firstField, DomainSeq.paramCubeField, Form1.cast_apply_eq, ParameterFamilies.framedField, h₁]
  simp only [AdF1, Pi.one_apply, Ad_one, ParameterFamilies.field, Pi.sub_apply]
  exact (G.lieCSubmodule hG).sub_mem (retainedTripleFineSpace_mem_lie hG _ _ μ _) (retainedTripleFineSpace_mem_lie hG _ _ μ _)

/-- **The first field on every bond** (Core, `prop:parameter-field`(v), `eq:summation`): if the constraint field is small with the room `a`, then `a₀‖𝐇₃(b)‖ ≤ 8C₁₉c₁(½, δ₅)c₁₂/a`. -/
theorem Label.AreSmallOld.spacing_mul_norm_firstField_le {V : Finset (C.pi n ℓ.ord_le).Idx} {a : ℝ} (hF : F.gauge = 1) (h : newWalkSeq[h𝒳, hL, hw].IsCubeFieldDefined E (ℓ.chainFieldCentre P.toOperationParams 𝒳 Y) s F V) (ha : 1 ≤ a)
    (h𝔟 : newWalkSeq[h𝒳, hL, hw].IsSmallCubeData E (ℓ.chainFieldCentre P.toOperationParams 𝒳 Y) s F a (h𝒳.firstFieldRows hL 𝔫 ϱ s₀ z hw F.pairConfig)) (μ : Fin 4) (x : Site C.size) :
    C.spacing 0 * ‖h𝒳.firstField hL 𝔫 ϱ s₀ z Y s E F μ x‖ ≤ E.C₁₉ * (8 * summationC1 C.L (1 / 2) (E.θ / 2) * (E.c₁₂ / a)) := by
  have h₁ := DomainSeq.decaysFrom_paramCubeField (T := univ) h ha h𝔟 (fun _ _ _ ↦ mem_univ _) (blkPt (x.cast (DomainSeq.size_eq_N0 newWalkSeq[h𝒳, hL, hw]))) 0 fun v _ ↦ SeqDom.dF_nonneg _ _ _
  change yNorm _ E.β (AdF1 (F.toGauge newWalkSeq[h𝒳, hL, hw])⁻¹ (Form1.cast _ (h𝒳.firstField hL 𝔫 ϱ s₀ z Y s E F))) _ ≤ _ at h₁
  have h₂ : AdF1 F.gauge⁻¹ (h𝒳.firstField hL 𝔫 ϱ s₀ z Y s E F) = h𝒳.firstField hL 𝔫 ϱ s₀ z Y s E F := by
    funext ν y
    simp [AdF1, Ad, hF]
  rw [← PairFrame.cast_AdF1_gauge_inv, h₂, mul_zero, neg_zero, Real.exp_zero, mul_one] at h₁
  have h₃ := (site_le_yNorm (F.config.cast (DomainSeq.size_eq_N0 newWalkSeq[h𝒳, hL, hw])) E.β (Form1.cast (DomainSeq.size_eq_N0 newWalkSeq[h𝒳, hL, hw]) (h𝒳.firstField hL 𝔫 ϱ s₀ z Y s E F)) (x.cast (DomainSeq.size_eq_N0 newWalkSeq[h𝒳, hL, hw]))).1
  rw [← DomainSeq.spacingAt_eq_vectorBlockSpacing] at h₃
  have h₄ : ‖h𝒳.firstField hL 𝔫 ϱ s₀ z Y s E F μ x‖ ≤ ‖fun i ↦ Form1.cast (DomainSeq.size_eq_N0 newWalkSeq[h𝒳, hL, hw]) (h𝒳.firstField hL 𝔫 ϱ s₀ z Y s E F) i (x.cast (DomainSeq.size_eq_N0 newWalkSeq[h𝒳, hL, hw]))‖ := by
    refine le_trans (le_of_eq ?_) (norm_le_pi_norm (fun i ↦ Form1.cast (DomainSeq.size_eq_N0 newWalkSeq[h𝒳, hL, hw]) (h𝒳.firstField hL 𝔫 ϱ s₀ z Y s E F) i (x.cast (DomainSeq.size_eq_N0 newWalkSeq[h𝒳, hL, hw]))) μ)
    rw [Form1.cast_apply_cast]
  have h₅ : C.spacing 0 ≤ newWalkSeq[h𝒳, hL, hw].spacingAt x := C.toScales.spacing_monotone (Nat.zero_le _)
  exact (mul_le_mul h₅ h₄ (norm_nonneg _) ((C.toScales.spacing_pos 0).le.trans h₅)).trans (h₃.trans h₁)

omit [NeZero N] in
/-- **The Hölder number `[c]_β(y)` reads the gauge field within the distance `a_m + 1` of `y`**, for `y` in the layer `m` (Core, `eq:unit-norms`). -/
theorem LocalisedSetting.unitHolder_congr_field {S : Scales} {e e' R R' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {𝔖 : LocalisedSetting he R he' R'} {β : ℝ} {U U' : Config N S.size} {c : Form1 N S.size} {y : Site S.size} {W : Finset (Site S.size)} (hU : EqOnBondsIn W U U')
    (hW : ∀ w : Site S.size, dinf y w ≤ S.L ^ 𝔖.D.toDomSeq.sc y + 1 → w ∈ W) : 𝔖.unitHolder β U c y = 𝔖.unitHolder β U' c y := by
  have hgrad {w : Site S.size} (hw : dinf y w ≤ S.L ^ 𝔖.D.toDomSeq.sc y) (i : Fin 4 × Fin 4) : gradU (S.spacing 0 : ℂ) U c i w = gradU (S.spacing 0 : ℂ) U' c i w :=
    gradU_congr_of_eqOnBondsIn (c := c) hU (S.spacing 0 : ℂ) (hW w (hw.trans (Nat.le_succ _))) (fun μ ↦ hW _ ((dinf_triangle y w _).trans (Nat.add_le_add hw (dinf_self_add_unit w μ)))) i
  have hhol {w : Site S.size} {γ : List (Bond S.size)} (hw : d1 y w ≤ S.L ^ 𝔖.D.toDomSeq.sc y) (hγ : IsShortest y w γ) : U.hol γ = U'.hol γ :=
    Config.hol_congr hU fun b hb ↦ by
      obtain ⟨h₁, h₂⟩ := between_of_shortest hγ b hb
      exact ⟨hW _ ((dinf_le_d1 _ _).trans (by omega)), hW _ ((dinf_le_d1 _ _).trans (by omega))⟩
  refine congrArg (fun T : Set ℝ ↦ 𝔖.D.spacingAt y ^ 2 * sSup T) (Set.ext fun t ↦ ?_)
  constructor <;> rintro ⟨i, w, hwX, γ, hne, hw, hγ, ht⟩ <;> refine ⟨i, w, hwX, γ, hne, hw, hγ, ht.trans ?_⟩ <;>
    rw [hgrad ((dinf_le_d1 _ _).trans hw) i, hgrad ((dinf_self y).trans_le (Nat.zero_le _)) i, hhol hw hγ]

omit [NeZero N] [CompactSpace G.carrier] in
/-- **The sites near the domain of the first link lie in the set `X = Y₃^∼ ∩ (W⁺ ∪ 𝒵)` on which its fields are given** (Core, `sec:chain-estimates`, (G2)): those within the distance `a_m + 1` of a site of `Y'^+` in the layer `m`. -/
theorem Label.AreSmallOld.mem_firstSetting_X_of_dinf_le (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) (𝔟 : BoundaryParams C G) {Y₀ : Finset (Site C.size)} {x w : Site C.size} (hx : x ∈ (h𝒳.firstSetting 𝔟 hL Y₀).plusSites)
    (hw : dinf x w ≤ C.L ^ (h𝒳.chainNewSeq hL).toDomSeq.sc x + 1) : w ∈ (h𝒳.firstSetting 𝔟 hL Y₀).X := by
  obtain ⟨y, hy, hxy⟩ := mem_siteNbhd.1 (mem_inter.1 hx).2
  change y ∈ Y₀ ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳) at hy
  obtain ⟨hy₁, hy₂⟩ := mem_inter.1 hy
  have hsc : (h𝒳.chainNewSeq hL).toDomSeq.sc x ≤ n := (h𝒳.chainNewSeq hL).sc_le_of_notMem (by simp [Label.AreSmallOld.chainNewSeq_Ω_succ (h𝒳 := h𝒳) (hL := hL)])
  have hwy : dinf w y ≤ C.L ^ (h𝒳.chainNewSeq hL).toDomSeq.sc x + 2 := by
    have h₁ := dinf_triangle w x y
    rw [dinf_comm w x] at h₁
    omega
  have hM : 28 ≤ C.M := hL.trans C.L_le_M
  have hp : C.L ^ (h𝒳.chainNewSeq hL).toDomSeq.sc x ≤ C.L ^ n := Nat.pow_le_pow_right C.L_pos hsc
  have hp₀ : 0 < C.L ^ n := Nat.pow_pos C.L_pos
  refine mem_inter.2 ⟨(siteNbhd_mono subset_rfl ?_).trans ((C.pi n ℓ.ord_le).siteNbhd_subset_enlargeSites 1 Y₀) (mem_siteNbhd.2 ⟨y, hy₁, hwy⟩), ?_⟩
  · rw [mul_one, CubeSystem.pi_side]
    have h₂ : 28 * C.L ^ n ≤ C.M * C.L ^ n := Nat.mul_le_mul_right _ hM
    omega
  rcases Nat.eq_zero_or_pos ((h𝒳.chainNewSeq hL).toDomSeq.sc x) with h₀ | h₀
  · refine h𝒳.mem_chainNewSupport_of_dinf_le hy₂ ?_
    rw [h₀, pow_zero] at hwy
    have h₂ : C.M * 28 ≤ C.M * C.L := Nat.mul_le_mul_left _ hL
    omega
  · refine union_subset_union_left ℓ.linkSupport_subset_supportPlus (h𝒳.mem_linkSupport_union_of_mem_chainNewSeq hL (e' := 1) (by have := C.eM₂_add_two_le; omega) h₀ (hsc.trans ℓ.ord_le) (x := x) ((h𝒳.chainNewSeq hL).toDomSeq.mem_sc x) ?_)
    rw [dinf_comm, pow_one]
    have h₂ : 28 * C.L ^ (h𝒳.chainNewSeq hL).toDomSeq.sc x ≤ C.L * C.L ^ (h𝒳.chainNewSeq hL).toDomSeq.sc x := Nat.mul_le_mul_right _ hL
    have h₃ : 0 < C.L ^ (h𝒳.chainNewSeq hL).toDomSeq.sc x := Nat.pow_pos C.L_pos
    omega

end CoreLean.WilsonLoop

end
