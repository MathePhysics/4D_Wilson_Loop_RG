module

public import CoreLean.LayerPairMainStatement
public import CoreLean.LAPairRepMap

@[expose] public section

/-! # The representatives of the space of a cube under a grid map

BALABAN_CORE.tex, `def:cube-gauge` and the proof of `prop:localised-action`(ii), the grid maps: a representative of
`𝔘^c_j(□₀; α'₀, α'₁)` (`CubePairRep`: the conditions (i)–(iii) of `def:pair-space`, the condition (i) being the bound of
the plaquettes of the real part, and the condition (iv) at the order `j` and `Z = □₀`) is carried to a representative of
the transported pair on the transported union of cubes (`cubePairRep_push`). The proof is that of `pairSpaceRep_push` for
the conditions (i)–(iii) (`plaq_push`, `sup1On_map`, `supGradOn_map`, `DivergenceFormsOn.map`); the condition (iv) in the
second setting is the hypothesis `hdd`, `hdp`, `hdc` (`lem:derived-grid-maps`: `derived_grid_maps`, with the
bounds at `X'^{∼−2}` those at `X^{∼−2}`, as in `derivedBounds_map`).
* `cubePairRep_push`. -/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies WalkBridge PartitionUnity WalkLocal Transports RetainedSmallField LatticePaths
  SequenceOperators RetainedVariational RetainedGauge

variable {N : ℕ} [NeZero N]

namespace WGrid

variable {G : WGrid}

/-- **A representative of the space of a cube is carried** (see the module documentation). -/
theorem cubePairRep_push {GG : GaugeGroup N} {hG : GG.LieInput} {Q : PairSetting hG G.S} {Q' : PairSetting hG G.S'}
    (hβ : Q'.βd = Q.βd) {h : ℕ} {C : Set (Tor (ellT G.T.L G.T.mT))} {C' : Set (Tor (ellT G.T'.L G.T'.mT))}
    (hC : C ⊆ Lat (ellT G.T.L G.T.mT) (((2 * h + 1 : ℕ) : ℝ) * SequenceAverages.a0 G.T))
    (hC' : C' ⊆ Lat (ellT G.T'.L G.T'.mT) (((2 * h + 1 : ℕ) : ℝ) * SequenceAverages.a0 G.T'))
    {X : Set (Tor (ellT G.T.L G.T.mT))} {X' : Set (Tor (ellT G.T'.L G.T'.mT))}
    (hXc : X = cubesOf G.T (((2 * h + 1 : ℕ) : ℝ) * SequenceAverages.a0 G.T) C)
    (hXc' : X' = cubesOf G.T' (((2 * h + 1 : ℕ) : ℝ) * SequenceAverages.a0 G.T') C')
    (hXX : fineSet G.T X ⊆ G.X) (hXX' : G.τ.map '' fineSet G.T X = fineSet G.T' X')
    {j : ℕ} (hjk : j ≤ G.S.k) (hjk' : j ≤ G.S'.k) (hNj : 4 * (G.T.L ^ j + 2) < SequenceAverages.N0 G.T)
    (hNj' : 4 * (G.T.L ^ j + 2) < SequenceAverages.N0 G.T') {α₀ α₁ : ℝ}
    (q r : PairOn (N := N) G.T X) (hrep : CubePairRep Q j hjk X α₀ α₁ q r.1 r.2)
    -- the condition (iv) at the order `j` and `Z = X'` in the second setting (`lem:derived-grid-maps`)
    (hdd : DerivedHypotheses G.S' hG Q'.P Q'.mc j hjk' Q'.mc_le Q'.m₁_le X' (supportedConfigValue G.S' (fineSet G.S' X') (pairPush hXX hXX' r).1) (pairConfig G.S' (pairPush hXX hXX' q)))
    (hdp : ∀ μ ν x, μ ≠ ν → PlaqIn (fineSet G.S' (tildeNeg G.S' (gridSide G.S' (G.S'.L ^ G.S'.mM) (j - 1)) 2 X')) μ ν x →
      hs ((plaq (derivedMinimiser G.S' hG Q'.P Q'.mc j hjk' Q'.mc_le Q'.m₁_le X' (supportedConfigValue G.S' (fineSet G.S' X') (pairPush hXX hXX' r).1) (pairConfig G.S' (pairPush hXX hXX' q))) μ ν x : Matrix (Fin N) (Fin N) ℂ) - 1) ≤ α₀ * (SequenceAverages.a0 G.S' / sp G.S'.L G.S'.k j) ^ 2)
    (hdc : ∀ μ x, x ∈ bondsOf (fineSet G.S' (tildeNeg G.S' (gridSide G.S' (G.S'.L ^ G.S'.mM) (j - 1)) 2 X')) μ →
      sp G.S'.L G.S'.k j ^ 3 * ‖current (PairConcrete.aC G.S') hG (derivedMinimiser G.S' hG Q'.P Q'.mc j hjk' Q'.mc_le Q'.m₁_le X' (supportedConfigValue G.S' (fineSet G.S' X') (pairPush hXX hXX' r).1) (pairConfig G.S' (pairPush hXX hXX' q))) μ x‖ ≤ α₀) :
    CubePairRep Q' j hjk' X' α₀ α₁ (pairPush hXX hXX' q) (pairPush hXX hXX' r).1 (pairPush hXX hXX' r).2 := by
  have hN : 7 ≤ SequenceAverages.N0 G.T := by have := Nat.one_le_pow j G.T.L G.T.Lpos; omega
  have hN' : 7 ≤ SequenceAverages.N0 G.T' := by have := Nat.one_le_pow j G.T.L G.T.Lpos; omega
  have hsp : sp G.S'.L G.S'.k j = sp G.S.L G.S.k j := by rw [G.hL, G.hk]
  have ha0 : SequenceAverages.a0 G.S' = SequenceAverages.a0 G.S := a0_eq_real
  -- the values of the transported pairs at the images of the sites of `X̂`
  have hq := fun x (hx : x ∈ G.X) μ => pairConfig_push hXX hXX' q hx μ
  have hr := fun x (hx : x ∈ G.X) μ => pairConfig_push hXX hXX' r hx μ
  have hqf := fun x (hx : x ∈ G.X) μ => formValue_push hXX hXX' q hx μ
  have hrf := fun x (hx : x ∈ G.X) μ => formValue_push hXX hXX' r hx μ
  have hplaq : ∀ μ ν {x : Site (SequenceAverages.N0 G.T)}, x ∈ G.X →
      (PlaqIn (fineSet G.T' X') (G.τ.σ μ) (G.τ.σ ν) (G.τ.map x) ↔ PlaqIn (fineSet G.T X) μ ν x) := fun μ ν x hx => by
    have := plaqIn_ofs_mapW_iff G.τ hN hN' hXX hx μ (c := 0) (by norm_num) μ ν
    simp only [Pi.single_zero, ofs_zero] at this
    rw [← hXX']; exact this
  have pre : ∀ y ∈ fineSet G.T' X', ∃ x ∈ fineSet G.T X, G.τ.map x = y := fun y hy => by
    rw [← hXX'] at hy; exact hy
  refine ⟨fun b => ?_, fun b => ?_, fun b => ?_, fun μ ν y hμν hy => ?_, fun b => ?_, ?_, ?_,
    fun μ ν y hμν hy => ?_, ?_, hdd, hdp, hdc⟩
  · -- the second entry in `𝔤^c`
    obtain ⟨x, hx, hxe⟩ := xbond_pre hXX hXX' b
    have e := formValue_of_mem G.T' (pairPush hXX hXX' q).2 b
    have e' := hqf x (hXX hx.1) (G.τ.σ.symm b.val.1)
    rw [Equiv.apply_symm_apply, hxe, e] at e'
    rw [e']
    unfold formValue
    have hb : (G.τ.σ.symm b.val.1, x) ∈ supportBondSet G.T (fineSet G.T X) := hx
    rw [dif_pos hb]
    exact hrep.second_mem _
  · -- `𝐔 = e^{ia₀A'}U`
    obtain ⟨x, hx, hxe⟩ := xbond_pre hXX hXX' b
    have e1 := hq x (hXX hx.1) (G.τ.σ.symm b.val.1)
    have e2 := hr x (hXX hx.1) (G.τ.σ.symm b.val.1)
    have e3 := hrf x (hXX hx.1) (G.τ.σ.symm b.val.1)
    rw [Equiv.apply_symm_apply, hxe, pairConfig, scv_of_mem G.T' (pairPush hXX hXX' q).1 b] at e1
    rw [Equiv.apply_symm_apply, hxe, pairConfig, scv_of_mem G.T' (pairPush hXX hXX' r).1 b] at e2
    rw [Equiv.apply_symm_apply, hxe, formValue_of_mem G.T' (pairPush hXX hXX' r).2 b] at e3
    have hb : (G.τ.σ.symm b.val.1, x) ∈ supportBondSet G.T (fineSet G.T X) := hx
    have hac : PairConcrete.aC G.S' = PairConcrete.aC G.S := G.aC_eq
    rw [e1, e2, e3, hac]
    unfold pairConfig formValue supportedConfigValue
    rw [dif_pos hb, dif_pos hb, dif_pos hb]
    exact hrep.rep _
  · -- the real part in `G`
    obtain ⟨x, hx, hxe⟩ := xbond_pre hXX hXX' b
    have e2 := hr x (hXX hx.1) (G.τ.σ.symm b.val.1)
    rw [Equiv.apply_symm_apply, hxe, pairConfig, scv_of_mem G.T' (pairPush hXX hXX' r).1 b] at e2
    have hb : (G.τ.σ.symm b.val.1, x) ∈ supportBondSet G.T (fineSet G.T X) := hx
    rw [e2]
    unfold pairConfig supportedConfigValue
    rw [dif_pos hb]
    exact hrep.real_mem _
  · -- the plaquettes of the real part
    obtain ⟨x, hx, rfl⟩ := pre y hy.1
    obtain ⟨μ, rfl⟩ := G.τ.σ.surjective μ
    obtain ⟨ν, rfl⟩ := G.τ.σ.surjective ν
    have hμν' : μ ≠ ν := fun h => hμν (congrArg G.τ.σ h)
    have hpx := (hplaq μ ν (hXX hx)).1 hy
    change hs ((plaq (pairConfig G.T' (pairPush hXX hXX' r)) (G.τ.σ μ) (G.τ.σ ν) (G.τ.map x) : Matrix (Fin N) (Fin N) ℂ) - 1) ≤ _
    rw [plaq_push hXX (fun μ y hy => hr y hy μ) hpx, ha0, hsp]
    exact hrep.real_plaq μ ν x hμν' hpx
  · -- the form in `𝔤^c`
    obtain ⟨x, hx, hxe⟩ := xbond_pre hXX hXX' b
    have e := formValue_of_mem G.T' (pairPush hXX hXX' r).2 b
    have e' := hrf x (hXX hx.1) (G.τ.σ.symm b.val.1)
    rw [Equiv.apply_symm_apply, hxe, e] at e'
    rw [e']
    unfold formValue
    have hb : (G.τ.σ.symm b.val.1, x) ∈ supportBondSet G.T (fineSet G.T X) := hx
    rw [dif_pos hb]
    exact hrep.form_mem _
  · -- the supremum of the form
    rw [hsp]
    have := sup1On_map G.τ hN hN' hXX hXX' (A := formValue G.T X r.2)
      (A' := formValue G.T' X' (pairPush hXX hXX' r).2) fun μ y hy => hrf y (hXX hy.1) μ
    rw [show sup1On G.S' X' (formValue G.S' X' (pairPush hXX hXX' r).2) = sup1On G.S X (formValue G.S X r.2)
      from this]
    exact hrep.form_sup
  · -- the covariant differences of the form
    rw [hsp]
    have := supGradOn_map G.τ hN hN' hXX hXX' G.aC_eq (U := pairConfig G.T r)
      (U' := pairConfig G.T' (pairPush hXX hXX' r)) (fun μ y hy => hr y (hXX hy.1) μ)
      (A := formValue G.T X r.2) (A' := formValue G.T' X' (pairPush hXX hXX' r).2) fun ν y hy => hrf y (hXX hy) ν
    rw [show supGradOn G.S' X' (supportedConfigValue G.S' (fineSet G.S' X') (pairPush hXX hXX' r).1)
        (formValue G.S' X' (pairPush hXX hXX' r).2) =
      supGradOn G.S X (supportedConfigValue G.S (fineSet G.S X) r.1) (formValue G.S X r.2) from this]
    exact hrep.form_grad
  · -- the plaquettes of the pair
    obtain ⟨x, hx, rfl⟩ := pre y hy.1
    obtain ⟨μ, rfl⟩ := G.τ.σ.surjective μ
    obtain ⟨ν, rfl⟩ := G.τ.σ.surjective ν
    have hμν' : μ ≠ ν := fun h => hμν (congrArg G.τ.σ h)
    have hpx := (hplaq μ ν (hXX hx)).1 hy
    change hs ((plaq (pairConfig G.T' (pairPush hXX hXX' q)) (G.τ.σ μ) (G.τ.σ ν) (G.τ.map x) : Matrix (Fin N) (Fin N) ℂ) - 1) ≤ _
    rw [plaq_push hXX (fun μ y hy => hq y hy μ) hpx, ha0, hsp]
    exact hrep.plaq_bound μ ν x hμν' hpx
  · -- the second entry is of the size `γ₀`
    obtain ⟨hγ, K, ψ, p, hD⟩ := hrep.second_size
    refine ⟨hγ, fun μ ν => G.τ.transport (fineSet G.T X) 0 (K (G.τ.σ.symm μ) (G.τ.σ.symm ν)), G.τ.transport (fineSet G.T X) 0 ψ,
      fun μ => G.τ.transport (fineSet G.T X) 0 (p (G.τ.σ.symm μ)), ?_⟩
    rw [hβ]
    subst hXc hXc'
    exact divForms_toS' (DivergenceFormsOn.map G.τ hG Q.βd G.hL G.hk G.aC_eq hC hC' hXX hXX' j hNj hNj' α₀
      (fun μ y hy => hr y (hXX hy.1) μ) (fun μ y hy => hqf y (hXX hy.1.1) μ)
      (fun μ ν y hy => by
        simp only [Equiv.symm_apply_apply]
        exact G.τ.transport_map 0 (K μ ν) hy (hXX hy)) (fun y hy => G.τ.transport_map 0 ψ hy (hXX hy))
      (fun μ y hy => by
        simp only [Equiv.symm_apply_apply]
        exact G.τ.transport_map 0 (p μ) hy.1.1 (hXX hy.1.1)) (divForms_toT hD))

end WGrid

end GridMaps
end CoreLean
