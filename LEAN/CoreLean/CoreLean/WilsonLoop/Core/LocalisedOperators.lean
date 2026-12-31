module

public import CoreLean.WilsonLoop.Core.BaseOperators
public import CoreLean.WilsonLoop.Core.ChangeOfBackground
public import CoreLean.WilsonLoop.Core.CriticalExpansion
public import CoreLean.WilsonLoop.Core.ReferenceSetting

/-!
# The operators of a localised sequence at a base

The existence clause of Core, `lem:collar-kernels`: for a reference field `U` with a small constant
`t` and a base `W` over it with a small constant `τ`, the operators of the localised sequence with the
Dirichlet domain `Y` (`Y'` in the text) exist at the pair `(W, J(W))`, with their bounds.

## Main definitions

* `CoreLean.WilsonLoop.LocalisedSetting.cutCurrent`: the current of a configuration, cut off at `Y`.

## Main statements

* `CoreLean.WilsonLoop.LocalisedSetting.exists_operators`: the existence clause.

## References

* Core, `lem:collar-kernels`, `lem:reference-setting`, `eq:base`, `eq:layer-condition-operators`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Transports WalkLocal SFBounds

variable {N : ℕ} {G : GaugeGroup N} {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT}
  {R R' : ℕ} {𝔖 : LocalisedSetting he R he' R'}

/-- **The current of a configuration, cut off at `Y`**: `J(W)` on the bonds with both ends in `Y`, and
`0` on the others. The operators with the Dirichlet domain `Y` read it on these bonds. -/
def LocalisedSetting.cutCurrent (𝔖 : LocalisedSetting he R he' R') (hG : G.LieInput)
    (W : Config N S.size) : Form1 N S.size :=
  fun μ x ↦ if x ∈ 𝔖.Y ∧ x + unit S.size μ ∈ 𝔖.Y then current (S.spacing 0 : ℂ) hG W μ x else 0

/-- The bonds at the sites of `Y` are inner bonds of `X`: the sites within the distance `2` of `x`
lie in the cube `Q(x)`. -/
theorem LocalisedSetting.mem_innerBondsIn_X {x : Site S.size} (hx : x ∈ 𝔖.Y) (μ : Fin 4) :
    (μ, x) ∈ innerBondsIn 𝔖.X := by
  have key : ∀ {w : Site S.size}, dinf w x ≤ 2 → w ∈ 𝔖.X := fun {w} hw ↦
    𝔖.unitCube_subset x hx ((DomainSeq.mem_unitCube 𝔖.D).2 (hw.trans
      (Nat.le_mul_of_pos_right 2 (pow_pos S.L_pos _))))
  have h₁ : ∀ (ν : Fin 4) (w : Site S.size), dinf (w + unit S.size ν) w ≤ 1 := fun ν w ↦ dinf_add_unit w ν
  have h₂ : ∀ (ν : Fin 4) (w : Site S.size), dinf (w - unit S.size ν) w ≤ 1 := fun ν w ↦ by
    have h := dinf_add_unit (w - unit S.size ν) ν
    rwa [sub_add_cancel, dinf_comm] at h
  refine mem_innerBondsIn.2 fun ν _ ↦ ⟨plaqCorners_subset_iff.2 ⟨key (by simp), key ?_, key ?_,
    key ?_⟩, plaqCorners_subset_iff.2 ⟨key ?_, key ?_, key ?_, key ?_⟩⟩
  · exact (h₁ _ _).trans (by omega)
  · exact (h₁ _ _).trans (by omega)
  · exact (dinf_triangle _ (x + unit S.size ν) _).trans (Nat.add_le_add (h₁ _ _) (h₁ _ _))
  · exact (h₂ _ _).trans (by omega)
  · simp
  · exact (dinf_triangle _ (x - unit S.size ν) _).trans (Nat.add_le_add (h₁ _ _) (h₂ _ _))
  · rw [sub_add_cancel]
    exact (h₁ _ _).trans (by omega)

/-- The current of a base has its values in `𝔤^c` at the sites of `Y`. -/
theorem IsBaseRep.cutCurrent_mem {hG : G.LieInput} {βd τ : ℝ} {U : SupportField G 𝔖.X}
    {A : Form1 N S.size} {W : Config N S.size} (hle : G.carrier ≤ G.complexified)
    (hW : IsBaseRep 𝔖 hG βd τ (U.extend 1).toConfig A W) (μ : Fin 4) (x : Site S.size) :
    𝔖.cutCurrent hG W μ x ∈ G.lieC := by
  unfold LocalisedSetting.cutCurrent
  split_ifs with h
  · refine SecondEntryForms.Ds2_mem_of_mem_innerBondsIn (X := 𝔖.X) hG (fun b hb ↦ ?_)
      (fun x μ ν _ ↦ (G.lieCSubmodule hG).smul_mem _ (proj_mem hG _))
      (b := (μ, x)) (𝔖.mem_innerBondsIn_X h.1 μ)
    rw [hW.eq b hb]
    exact G.complexified.mul_mem (expU_I_mul_smul_mem_complexified hG _ (hW.form_mem b hb))
      (hle (U.extend 1 b.1 b.2).2)
  · exact (G.lieCSubmodule hG).zero_mem

/-- The form of a base, cut off at `Y`, is not changed by the cut-off of the operators with the Dirichlet
domain `Y`. -/
theorem LocalisedSetting.truncD_cutForm [NeZero R'] (𝔖 : LocalisedSetting he R he' R') {e₁ : ℕ}
    (he₁ : e₁ ≤ e') (A : Form1 N S.size) :
    truncD (𝔖.D'.reblock e₁ he₁).toSeqDom ((𝔖.D'.reblock e₁ he₁).toSeqDom.ef ⁻¹' S.toTorus 𝔖.Y)
        ((𝔖.cutForm A).cast (𝔖.D'.reblock e₁ he₁).size_eq_N0) =
      (𝔖.cutForm A).cast (𝔖.D'.reblock e₁ he₁).size_eq_N0 := by
  have hsize := (𝔖.D'.reblock e₁ he₁).size_eq_N0
  funext μ x
  obtain ⟨x, rfl⟩ : ∃ y : Site S.size, y.cast hsize = x := ⟨x.cast hsize.symm, Site.cast_cast_symm hsize x⟩
  unfold truncD
  split_ifs with h
  · rfl
  · rw [Form1.cast_apply_cast]
    unfold LocalisedSetting.cutForm
    rw [ite_eq_right]
    intro hx
    refine h (mem_nearD_of_mem ?_)
    rw [DomainSeq.ef_preimage_toTorus]
    exact ⟨x, hx.1, rfl⟩

/-- **The operators of a localised sequence at a base** (Core, `lem:collar-kernels`, the existence, with
the bounds of `thm:propagators`, `thm:landau-operators` and `thm:fluctuation-propagator`): there are the
numbers `P` of the propagators, bounds, and numbers `ϱ` and `ϑ > 0`, which depend on `L`, `G` and a
Hölder exponent `β` only,
with the following property. Let `Y` be a support of the localised sequence for `M₁ = L^{m₁}` and
`R₂ > 5`, let `X` contain the sites within `M_c a_i` of the sites of `Y ∩ Ω_i` (the condition (G2)), and
let `(20 + 5R₁)M₁ + 5 ≤ M_c`, `10M₁ < L^{m_𝕋}` and `R'M_c ≥ ϱ`. Then for a reference field `U` with a
constant `t ≤ ϑ` and a base `W = e^{ia₀𝐒}U` with a constant `τ ≤ ϑ` the operators of the localised
sequence, taken with the block size `M₁` and the Dirichlet domain `Y`, exist at the pair `(W, J(W))`,
where the form `𝐒` and the current are cut off at `Y`. -/
theorem LocalisedSetting.exists_operators [NeZero N] [CompactSpace G.carrier]
    [ConnectedSpace G.carrier] (hG : G.LieInput) {L : ℕ} (hL : 3 ≤ L) (hodd : Odd L) {β : ℝ}
    (hβ : 0 < β) (hβ₁ : β < 1) :
    ∃ C : BaseConstants N L,
      ∀ {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ} [NeZero R']
        (𝔖 : LocalisedSetting he R he' R') (hSL : S.L = L) (he₁ : C.P.size.m₁ ≤ e')
        {heM₁ : C.P.size.m₁ ≤ S.mT + S.k} {R₂ : ℕ}, 5 < R₂ → 𝔖.IsSupport C.P.size.m₁ heM₁ R₂ →
        (∀ i, ∀ x ∈ 𝔖.Y, x ∈ 𝔖.D.Ω i → ∀ y, dinf y x ≤ S.L ^ e' * S.L ^ i → y ∈ 𝔖.X) →
        (20 + 5 * C.P.size.R_sf) * S.L ^ C.P.size.m₁ + 5 ≤ S.L ^ e' →
        10 * S.L ^ C.P.size.m₁ < S.L ^ S.mT → C.ϱ ≤ ((R' * S.L ^ e' : ℕ) : ℝ) →
        ∀ {βd t τ : ℝ}, 0 ≤ t → t ≤ C.ϑ → 0 ≤ τ → τ ≤ C.ϑ →
        ∀ {U : SupportField G 𝔖.X}, IsReferenceField 𝔖 hG t U →
        ∀ {A : Form1 N S.size} {W : Config N S.size}, IsBaseRep 𝔖 hG βd τ (U.extend 1).toConfig A W →
          HasBaseOperators hG C (𝔖.D'.reblock C.P.size.m₁ he₁).toSeqDom (S.toTorus 𝔖.Y)
            ((U.extend 1).toConfig.cast (𝔖.D'.reblock C.P.size.m₁ he₁).size_eq_N0)
            ((𝔖.cutForm A).cast (𝔖.D'.reblock C.P.size.m₁ he₁).size_eq_N0)
            ((𝔖.cutCurrent hG W).cast (𝔖.D'.reblock C.P.size.m₁ he₁).size_eq_N0) (3 * τ) β τ := by
  obtain ⟨C, H⟩ := exists_operators_at_base hG G.isClosed_mats G.isConnected_carrier hL hodd hβ hβ₁
  have hc : 0 < C.ϑ := C.ϑ_pos
  refine ⟨{ C with ϑ := C.ϑ / 3, ϑ_pos := by positivity }, ?_⟩
  dsimp only
  intro S e e' he he' R R' _ 𝔖 hSL he₁ heM₁ R₂ hR₂ hs hX hM hT hϱ βd t τ ht htc hτ hτc U hU A W hW
  obtain ⟨hwide, -, hcell⟩ := hs.toSupport.toSeqDom_reblock_conditions he₁ hR₂
  have hYΩ : 𝔖.D'.Ω 1 ⊆ 𝔖.Y := fun x hx ↦
    (LocalisedSetting.isSupport_iff.1 hs).2 x x hx (by rw [dinf_self]; exact Nat.zero_le _)
  have hcol : 𝔖.D'.HasCollar 𝔖.Y := fun x y hy hxy ↦
    (LocalisedSetting.isSupport_iff.1 hs).2 x y hy (hxy.trans (Nat.mul_le_mul_right S.L
      ((by omega : 2 ≤ R₂).trans (Nat.le_mul_of_pos_right R₂ (pow_pos S.L_pos _)))))
  have hsize := (𝔖.D'.reblock C.P.size.m₁ he₁).size_eq_N0
  -- the gauge field is `1` off the bonds of `X`
  have hext : retainedBaseGaugeExtension (S := (𝔖.D'.reblock C.P.size.m₁ he₁).toSeqDom)
      (Site.cast hsize '' (𝔖.X : Set (Site S.size))) ((U.extend 1).toConfig.cast hsize) =
      (U.extend 1).toConfig.cast hsize := by
    funext μ x
    obtain ⟨x, rfl⟩ : ∃ y : Site S.size, y.cast hsize = x := ⟨x.cast hsize.symm, Site.cast_cast_symm hsize x⟩
    unfold retainedBaseGaugeExtension
    split_ifs with h
    · rfl
    · rw [Config.cast_apply_cast]
      have hb : (μ, x) ∉ bondsIn 𝔖.X := fun hb ↦ h ⟨⟨x, (mem_bondsIn.1 hb).1, rfl⟩,
        ⟨x + unit S.size μ, (mem_bondsIn.1 hb).2, Site.cast_add_unit hsize x μ⟩⟩
      exact (congrArg (fun g : G.carrier ↦ (g : (Matrix (Fin N) (Fin N) ℂ)ˣ))
        (SupportField.extend_of_notMem 1 U hb)).symm
  have h := H (𝔖.D'.reblock C.P.size.m₁ he₁).toSeqDom hSL le_rfl le_rfl hT
    (hϱ.trans_eq (congrArg (Nat.cast (R := ℝ)) (DomainSeq.reblock_mul_pow S he₁ R').symm))
    (S.toTorus 𝔖.Y) (Set.biUnion_subset_biUnion_left hYΩ) hwide hcell
    (Site.cast hsize '' (𝔖.X : Set (Site S.size)))
    (𝔖.retainedBaseNeighbourhood he₁ hYΩ hX hM)
    ((U.extend 1).toConfig.cast hsize) t ht (htc.trans (by linarith only [hc]))
    (fun μ ↦ (Site.forall_cast hsize).2 fun x _ _ ↦ by
      rw [Config.cast_apply_cast]; exact (U.extend 1 μ x).2)
    (hU.retainedBaseFieldBounds ht he₁)
    ((𝔖.cutForm A).cast hsize) (3 * τ) (by positivity) (by linarith only [hτc])
    (hW.retainedBaseComplexBounds hτ hcol he₁)
    ((𝔖.cutCurrent hG W).cast hsize) τ hτ (hτc.trans (by linarith only [hc]))
    (fun μ ↦ (Site.forall_cast hsize).2 fun x ↦ by
      rw [Form1.cast_apply_cast]
      exact hW.cutCurrent_mem (GaugeGroup.carrier_le_complexified G) μ x)
    (fun μ ↦ (Site.forall_cast hsize).2 fun x ↦ by
      rw [Form1.cast_apply_cast, ← DomainSeq.spacingAt_eq_vectorBlockSpacing]
      unfold LocalisedSetting.cutCurrent
      split_ifs with hx
      · refine le_trans ?_ (hW.current_le x hx.1)
        exact mul_le_mul_of_nonneg_left
          (norm_le_pi_norm (fun μ ↦ current (S.spacing 0 : ℂ) hG W μ x) μ)
          (pow_nonneg (𝔖.D'.spacingAt_pos x).le 3)
      · rw [norm_zero, mul_zero]
        exact hτ)
  rw [hext] at h
  exact ⟨h.chart, h.witness, h.divergence⟩

end CoreLean.WilsonLoop
