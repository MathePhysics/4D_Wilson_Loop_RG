module

public import CoreLean.WilsonLoop.Core.ResponseIdentity
public import CoreLean.WilsonLoop.Core.SecondFormSeen
public import CoreLean.SecondEntry25

/-!
# The response to an affine form

For the affine form `g` of a field at a site `x` the difference `𝓡g - g` is the sum of the five terms of Core,
`eq:affine-terms`. Each of them has the factor `(b/a)³` in the norm of the operators, seen from `x`, where `a` is the
unit and `b` the spacing of `x`. This file adds them, with a constant which depends on the block size `L` and on the
constants of the operators only.

## Main statements

* `CoreLean.WilsonLoop.LocalisedSetting.exists_affineResponse_bound`.

## References

* Core, `lem:collar-response`, `eq:affine-terms`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Transports WalkLocal SFBounds SequenceOperators Lattices SequenceIndex SequenceAverages PairConcrete

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "logM" => (fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ))

/-- **The norm of the operators is monotone in the weight.** -/
theorem responseNorm_le_of_weight_le {S : SeqDom} (V : Config N (SequenceAverages.N0 S)) {w w' : Bp S → ℝ}
    (hw : ∀ y, 0 < w y) (hw' : ∀ y, 0 < w' y) (h : ∀ y, w' y ≤ w y) (β : ℝ)
    (u : Form1 N (SequenceAverages.N0 S)) :
    retainedDivergenceOperatorResponseNorm V w' β u ≤ retainedDivergenceOperatorResponseNorm V w β u := by
  have hval : ∀ {ι : Type} [Finite ι] [Nonempty ι] (σ : ℝ)
      (f : ι → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ),
      landauValueNorm w' σ f ≤ landauValueNorm w σ f := fun σ f ↦
    landauValueNorm_le w' σ f fun i x ↦ by
      refine le_trans ?_ (landauValue_sample_le w σ f i x)
      have h₁ : landauSiteWeight w' x ≤ landauSiteWeight w x := h _
      have h₂ : 0 ≤ vectorBlockSpacing S x ^ (-σ) := Real.rpow_nonneg (vectorBlockSpacing_pos S x).le _
      gcongr
  unfold retainedDivergenceOperatorResponseNorm landauFieldNorm retainedDivergenceOperatorGradientNorm
  refine add_le_add (max_le_max (hval (-1) u) (hval (-2) _)) ?_
  have h₁ := landauLocalHolderNorm_le_mul_of_weight_le V hw (fun y ↦ (hw' y).le) β (-2) (-2) (c := 1)
    (fun y ↦ by
      rw [one_mul]
      exact mul_le_mul_of_nonneg_right (h y)
        (Real.rpow_nonneg (mul_pos (SequenceAverages.a0_pos S) (aB_pos S y)).le _))
    (fun i : Fin 4 × Fin 4 ↦ Dfw (PairConcrete.aC S) V i.1 (u i.2))
  rwa [one_mul] at h₁

/-- **The constant of the response to an affine form**, which reads the block size of the sequence only
(`affineResponseConstant_congr`). -/
def affineResponseConstant {L : ℕ} (C : BaseConstants N L) (β δ : ℝ) (S : SeqDom) : ℝ :=
  2 * C.Bd * (1 + C.Bd * retainedAverageWeightLoss S C.P.rate) *
    (Real.exp (δ / 2 * (8 * S.L)) * ((S.L : ℝ) ^ 3 * 9600) +
      Real.exp (δ / 2 * (8 * S.L)) * ((S.L : ℝ) ^ 3 * (10 * N)) +
      4 * (1 + 4 * retainedHolderNeighbourConstant S C.P.rate *
          retainedGlobalBoundConstant S C.P.rate (C.P.coefficient N)) *
        retainedGlobalSourceHolderConstant S C.P.rate (C.P.coefficient N) (C.P.B_G_holder β) *
        (Real.exp (δ / 2 * (8 * S.L)) * ((S.L : ℝ) ^ 3 * 6450)) +
      (4 * (Real.exp (δ / 2 * (4 * S.L)) * (8 * (S.L : ℝ) ^ 5 * 2)) *
          (4 * retainedHolderNeighbourConstant S C.P.rate *
              retainedGlobalBoundConstant S C.P.rate (C.P.coefficient N) *
            (1 + 4 * retainedHolderNeighbourConstant S C.P.rate *
              retainedGlobalBoundConstant S C.P.rate (C.P.coefficient N)) * (S.L : ℝ) ^ 4 *
            (Real.exp (δ / 4 * (8 * S.L)) * (560 * (S.L : ℝ) ^ 2))) +
        (firstFormConstant S C.P.rate (C.P.coefficient N) (C.P.B_G_holder β) + 1) *
          (vertexConstant S C.P.rate (C.P.coefficient N) * Real.exp (6 * (δ / 2)) *
            (Real.exp (δ / 2 * (8 * S.L)) *
              ((51 * (S.L : ℝ) ^ 3 + 512 * N * (S.L : ℝ) ^ 2) * (S.L : ℝ) ^ 4 * 2)) *
            (Real.exp (δ / 4 * (8 * S.L)) * (100 * (S.L : ℝ) ^ 2)))) +
      (1 + 4 * (1 + 4 * retainedHolderNeighbourConstant S C.P.rate *
            retainedGlobalBoundConstant S C.P.rate (C.P.coefficient N)) *
          retainedGlobalSourceHolderConstant S C.P.rate (C.P.coefficient N) (C.P.B_G_holder β)) *
        (3 * √N * (32 * N * C.CQ * (retainedAverageWeightLoss S C.P.rate ^ 2 *
          (N * (36 * S.toContSeq.c1 (1 / 2) (C.θ / 2) * C.Bd * (Real.exp (δ / 2 * (8 * S.L)) *
            ((51 * (S.L : ℝ) ^ 3 + 512 * N * (S.L : ℝ) ^ 2) * (S.L : ℝ) ^ 4 * 2)))) *
          (|C.CP| * (Real.exp (δ / 4 * (8 * S.L)) * (100 * (S.L : ℝ) ^ 2)))))))

omit [NeZero N] in
theorem affineResponseConstant_congr {L : ℕ} (C : BaseConstants N L) (β δ : ℝ) {S S' : SeqDom} (h : S.L = S'.L) :
    affineResponseConstant C β δ S = affineResponseConstant C β δ S' := by
  have h₁ : ∀ α ρ : ℝ, S.toContSeq.c1 α ρ = S'.toContSeq.c1 α ρ := fun α ρ ↦ by
    unfold Summation.ContSeq.c1
    change 2 ^ 21 * (S.L : ℝ) ^ 8 * _ * _ = 2 ^ 21 * (S'.L : ℝ) ^ 8 * _ * _
    rw [h]
  unfold affineResponseConstant firstFormConstant vertexConstant retainedGlobalSourceHolderConstant
    retainedGlobalBoundConstant retainedHolderNeighbourConstant retainedAverageWeightLoss
  simp only [h, h₁]

/-- **A bound which is uniform in the lattice**: a function of the sequence which reads its block size only is bounded
on the sequences with one block size. -/
theorem exists_uniform_of_congr (F : SeqDom → ℝ) (hF : ∀ S S' : SeqDom, S.L = S'.L → F S = F S') (L : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ S : SeqDom, S.L = L → F S ≤ K := by
  by_cases h : ∃ S : SeqDom, S.L = L
  · obtain ⟨S₀, h₀⟩ := h
    exact ⟨|F S₀|, abs_nonneg _, fun S hS ↦ (hF S S₀ (hS.trans h₀.symm)).le.trans (le_abs_self _)⟩
  · exact ⟨0, le_rfl, fun S hS ↦ absurd ⟨S, hS⟩ h⟩

variable {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ} [NeZero R] [NeZero R']
  {𝔖 : LocalisedSetting he R he' R'} {hG : G.LieInput} {e₁ : ℕ} {he₁ : e₁ ≤ e'}
  {S₁ : SeqDom} {V' : Config N (SequenceAverages.N0 S₁)} {J' : Form1 N (SequenceAverages.N0 S₁)} {y : Bp S₁}
  {βd t τ T δ : ℝ} {U : SupportField G 𝔖.X} {W : Config N S.size} {A c g : Form1 N S.size} {x : Site S.size}

/-- **The response to an affine form** (Core, `eq:affine-terms`): in the weight of the rate `2δ` which decays from
`x`, the norm of `𝓡g - g` is at most a constant times `(b/a)³T`. -/
theorem LocalisedSetting.IsAffineFormAt.response_sub_le [CompactSpace G.carrier] [ConnectedSpace G.carrier]
    {L : ℕ} {C : BaseConstants N L} {α₁ β γ : ℝ}
    {ΩD : Set (Tor (ellT S₁.L S₁.mT))} {U' : Config N (SequenceAverages.N0 S₁)}
    {X' g' : Form1 N (SequenceAverages.N0 S₁)} (hg : 𝔖.IsAffineFormAt G (U.extend 1).toConfig c x T g)
    (hS₁ : S₁ = (𝔖.D'.reblock e₁ he₁).toSeqDom) (hn : S.size = SequenceAverages.N0 S₁)
    (hβd : β = (1 + βd) / 2) (h : HasBaseOperators hG C S₁ ΩD U' X' J' α₁ β γ)
    (hU' : LatticeKappa.IsGField G U') (hβ : 0 < β) (hβ₁ : β < 1)
    (hΩ : ∀ z : Site S.size, z.cast hn ∈ S₁.ef ⁻¹' ΩD ↔ z ∈ 𝔖.Y)
    (hV : AverageHolo.moveC U' (truncD S₁ (S₁.ef ⁻¹' ΩD) X') = V')
    (hV' : V' = (𝔖.cutConfig (U.extend 1).toConfig A).cast hn) (hg' : g' = g.cast hn)
    (hJ' : J' = (𝔖.cutCurrent hG W).cast hn) (hy : y.1 = SmallFieldBlocks.bc S₁.toDomSeq (x.cast hn))
    (hRM : S.L ≤ R * S.L ^ e) (hRM' : 10 * S.L ≤ R' * S.L ^ e') (hcol : 𝔖.D'.HasCollar 𝔖.Y) (hδ : 0 ≤ δ)
    (hδθ : 5 * δ / 4 ≤ C.θ / 2) (hlog : 8 * Real.log S.L ≤ δ * (R * (S.L : ℝ) ^ e))
    (hlog' : 8 * Real.log S.L ≤ δ * (R' * (S.L : ℝ) ^ e')) (h6 : 6 ≤ S.L ^ 𝔖.D.toDomSeq.sc x)
    (hsize : 1 < S.size) (hT : 0 ≤ T) (ht : 0 ≤ t) (ht₁ : t ≤ 1) (htN : √N * ((S.L : ℝ) ^ 2 * t) ≤ 1 / 512)
    (hτ : 0 ≤ τ) (hτ₁ : τ ≤ 1) (hτL : (S.L : ℝ) ^ 2 * τ ≤ 1 / 32) (hτN : (S.L : ℝ) ^ 2 * τ ≤ 1 / (48 * √N))
    (hsm : √N * ((S.L : ℝ) ^ 2 * ((S.L : ℝ) ^ 2 * t + 10 * τ)) ≤ 1 / 512) (hU : IsReferenceField 𝔖 hG t U)
    (hW : IsBaseRep 𝔖 hG βd τ (U.extend 1).toConfig A W) :
    retainedDivergenceOperatorResponseNorm V' (WalkFamilies.pfWeight S₁ (2 * δ) y) β
        (responseOperator hG ΩD V' J' (piF1 hG (S₁.ef ⁻¹' ΩD) g') - piF1 hG (S₁.ef ⁻¹' ΩD) g') ≤
      affineResponseConstant C β δ S₁ * ((𝔖.D'.spacingAt x / 𝔖.D.spacingAt x) ^ 3 * T) := by
  have hL₁ : (S₁.L : ℝ) = S.L := by rw [hS₁]; rfl
  obtain ⟨α₀, a, hc⟩ := h.chart
  have hresp := h.response
  have hcomplex := hc.complex
  have hscal := hc.scalarAverage
  rw [hV] at hresp hcomplex hscal
  have hθ := C.θ_pos
  have hrate := C.rate_pos
  have hθ' := C.θ_le
  have hδr : 3 * δ / 4 ≤ C.P.rate / 8 := by linarith only [hδθ, hδ, hθ', hrate]
  have hδ₁ : δ ≤ C.θ := by linarith only [hδθ, hθ, hδ]
  have hGc := GaugeGroup.carrier_le_complexified G
  have hRM₁ : S.L ≤ R' * S.L ^ e' := by omega
  have hgm : ∀ μ z, g' μ z ∈ G.lieC := fun μ z ↦ by
    obtain ⟨z, rfl⟩ : ∃ z₀ : Site S.size, z₀.cast hn = z := ⟨Site.cast hn.symm z, Site.cast_cast_symm _ _⟩
    rw [hg', Form1.cast_apply_cast]; exact hg.mem_lieC μ z
  have hdivm : ∀ z, Ds1 (PairConcrete.aC S₁) V' g' z ∈ G.lieC := fun z ↦
    (G.lieCSubmodule hG).sum_mem fun μ _ ↦ WalkFamilies.Dbw_mem_lieC hG (PairConcrete.aC S₁) hcomplex (hgm μ) μ z
  have hid := responseOperator_sub_eq (S := S₁) hresp hc.wide (by have h₁ := hc.sizeNat; omega) hc.wideFine hscal hgm
    hdivm
  have e₁ := hg.remainder_curl_le hS₁ hn h hV hV' hg' hy hRM hRM₁ hcol hδ hδ₁ hlog' h6 hT hτ hτL hW
  have e₂ := hg.remainder_plaquettes_le hS₁ hn h hV hV' hg' hy hRM hRM₁ hcol hδ hδ₁ hlog' h6 hsize hT ht hτ hτL hsm
    hU hW
  have e₃ := hg.remainder_divergence_le hS₁ hn h hU' hβ hβ₁ hV hV' hg' hcomplex hy hRM hRM₁ hcol hδ hδ₁ hlog' h6 hT
    ht hτ hτL hsm hU hW
  have e₄ := hg.remainder_firstForm_le hS₁ hn hβd h hU' hβ hβ₁ hc.wideFine hΩ hV hV' hg' hJ' hGc hy hRM (by omega)
    hcol hδ hδr hδθ hlog hlog' h6 hT ht htN hτ hτL hτN hU hW
  have e₅ := hg.remainder_secondForm_le hS₁ hn h hU' hβ hβ₁ hΩ hV hV' hg' hJ' hGc hy hRM (by omega) hcol hδ hδθ hlog
    hlog' h6 hT ht htN hτ hτL hτN hU hW
  -- one weight for the five terms
  have hmono : ∀ {r : ℝ}, r ≤ 2 * δ → ∀ u : Form1 N (SequenceAverages.N0 S₁),
      retainedDivergenceOperatorResponseNorm V' (WalkFamilies.pfWeight S₁ (2 * δ) y) β u ≤
        retainedDivergenceOperatorResponseNorm V' (WalkFamilies.pfWeight S₁ r y) β u := fun {r} hr u ↦
    responseNorm_le_of_weight_le V' (fun _ ↦ Real.exp_pos _) (fun _ ↦ Real.exp_pos _)
      (fun z ↦ Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hr (dB_nonneg S₁ z y)))) β u
  have k₁ := (hmono (by linarith only [hδ] : δ / 2 ≤ 2 * δ) _).trans e₁
  have k₂ := (hmono (by linarith only [hδ] : δ / 2 ≤ 2 * δ) _).trans e₂
  have k₃ := (hmono (by linarith only [hδ] : δ / 2 ≤ 2 * δ) _).trans e₃
  have k₄ := (hmono (by linarith only [hδ] : 5 * δ / 4 ≤ 2 * δ) _).trans e₄
  have k₅ := (hmono (by linarith only [hδ] : 5 * δ / 4 ≤ 2 * δ) _).trans e₅
  clear e₁ e₂ e₃ e₄ e₅
  have hsub := retained_divergence_response_norm_sub_le V' (WalkFamilies.pfWeight S₁ (2 * δ) y)
    (fun _ ↦ Real.exp_pos _) β
  rw [hid]
  have hsplit : ∀ a₁ a₂ a₃ a₄ a₅ : Form1 N (SequenceAverages.N0 S₁),
      -a₁ - a₂ - a₃ + a₄ + a₅ = (a₄ - a₁) - (a₂ - (a₅ - a₃)) := fun a₁ a₂ a₃ a₄ a₅ ↦ by abel
  rw [hsplit]
  have hsum : ∀ (a₁ a₂ a₃ a₄ a₅ : Form1 N (SequenceAverages.N0 S₁)) (m₁ m₂ m₃ m₄ m₅ : ℝ),
      retainedDivergenceOperatorResponseNorm V' (WalkFamilies.pfWeight S₁ (2 * δ) y) β a₁ ≤ m₁ →
      retainedDivergenceOperatorResponseNorm V' (WalkFamilies.pfWeight S₁ (2 * δ) y) β a₂ ≤ m₂ →
      retainedDivergenceOperatorResponseNorm V' (WalkFamilies.pfWeight S₁ (2 * δ) y) β a₃ ≤ m₃ →
      retainedDivergenceOperatorResponseNorm V' (WalkFamilies.pfWeight S₁ (2 * δ) y) β a₄ ≤ m₄ →
      retainedDivergenceOperatorResponseNorm V' (WalkFamilies.pfWeight S₁ (2 * δ) y) β a₅ ≤ m₅ →
      retainedDivergenceOperatorResponseNorm V' (WalkFamilies.pfWeight S₁ (2 * δ) y) β
        ((a₄ - a₁) - (a₂ - (a₅ - a₃))) ≤ m₁ + m₂ + m₃ + m₄ + m₅ := fun a₁ a₂ a₃ a₄ a₅ m₁ m₂ m₃ m₄ m₅ p₁ p₂ p₃ p₄ p₅ ↦ by
    have q₁ := hsub (a₄ - a₁) (a₂ - (a₅ - a₃))
    have q₂ := hsub a₄ a₁
    have q₃ := hsub a₂ (a₅ - a₃)
    have q₄ := hsub a₅ a₃
    linarith only [p₁, p₂, p₃, p₄, p₅, q₁, q₂, q₃, q₄]
  refine (hsum _ _ _ _ _ _ _ _ _ _ k₁ k₃ k₂ k₄ k₅).trans ?_
  clear k₁ k₂ k₃ k₄ k₅ hid hsum hsub hmono hsplit
  -- the constants
  have hB₀ := C.coefficient_nonneg
  have hBd : 0 ≤ C.Bd := zero_le_one.trans C.one_le_Bd
  have hCQ : 0 ≤ C.CQ := by linarith only [C.three_le_CQ]
  obtain ⟨hBβ, -, -⟩ := h.sources hU' hβ hβ₁ (WalkFamilies.pfWeight_rate (by positivity : 0 ≤ C.P.rate / 8) y)
  have hVC := vertexConstant_nonneg S₁ (r := C.P.rate) hB₀
  have hH : 0 ≤ retainedHolderNeighbourConstant S₁ C.P.rate := by
    unfold retainedHolderNeighbourConstant; positivity
  have hBg : 0 ≤ retainedGlobalBoundConstant S₁ C.P.rate (C.P.coefficient N) := by
    unfold retainedGlobalBoundConstant Summation.ContSeq.c1; positivity
  have hGs : 0 ≤ retainedGlobalSourceHolderConstant S₁ C.P.rate (C.P.coefficient N) (C.P.B_G_holder β) := by
    unfold retainedGlobalSourceHolderConstant retainedGlobalBoundConstant retainedHolderNeighbourConstant
      Summation.ContSeq.c1
    positivity
  have hFF : 0 ≤ firstFormConstant S₁ C.P.rate (C.P.coefficient N) (C.P.B_G_holder β) := by
    unfold firstFormConstant; positivity
  have hWL : 0 ≤ retainedAverageWeightLoss S₁ C.P.rate := by unfold retainedAverageWeightLoss; positivity
  have hc₁ : 0 ≤ S₁.toContSeq.c1 (1 / 2) (C.θ / 2) := by unfold Summation.ContSeq.c1; positivity
  have hq : 0 ≤ (𝔖.D'.spacingAt x / 𝔖.D.spacingAt x) ^ 3 * T :=
    mul_nonneg (pow_nonneg (div_nonneg (𝔖.D'.spacingAt_pos x).le (𝔖.D.spacingAt_pos x).le) 3) hT
  have hs : t + τ ≤ 2 := by linarith only [ht₁, hτ₁]
  have hs₀ : 0 ≤ t + τ := add_nonneg ht hτ
  have hτ₂ : τ ≤ 2 := by linarith only [hτ₁]
  unfold affineResponseConstant
  generalize (𝔖.D'.spacingAt x / 𝔖.D.spacingAt x) ^ 3 = q at hq ⊢
  generalize vertexConstant S₁ C.P.rate (C.P.coefficient N) = VC at hVC ⊢
  generalize firstFormConstant S₁ C.P.rate (C.P.coefficient N) (C.P.B_G_holder β) = FF at hFF ⊢
  generalize retainedGlobalSourceHolderConstant S₁ C.P.rate (C.P.coefficient N) (C.P.B_G_holder β) = Gs at hGs ⊢
  generalize retainedGlobalBoundConstant S₁ C.P.rate (C.P.coefficient N) = Bg at hBg ⊢
  generalize retainedHolderNeighbourConstant S₁ C.P.rate = Hn at hH ⊢
  generalize retainedAverageWeightLoss S₁ C.P.rate = WL at hWL ⊢
  generalize S₁.toContSeq.c1 (1 / 2) (C.θ / 2) = c₁ at hc₁ ⊢
  rw [hL₁]
  have hCP := abs_nonneg C.CP
  generalize |C.CP| = CP' at hCP ⊢
  have hB₁ : 0 ≤ 2 * C.Bd * (1 + C.Bd * WL) := by positivity
  generalize 2 * C.Bd * (1 + C.Bd * WL) = B₁ at hB₁ ⊢
  have p₄ : 4 * (Real.exp (δ / 2 * (4 * S.L)) * (8 * (S.L : ℝ) ^ 5 * τ)) *
        (4 * Hn * Bg * (1 + 4 * Hn * Bg) * (S.L : ℝ) ^ 4 * (Real.exp (δ / 4 * (8 * S.L)) * (560 * (S.L : ℝ) ^ 2))) +
      (FF + 1) * (VC * Real.exp (6 * (δ / 2)) * (Real.exp (δ / 2 * (8 * S.L)) *
        ((51 * (S.L : ℝ) ^ 3 + 512 * N * (S.L : ℝ) ^ 2) * (S.L : ℝ) ^ 4 * (t + τ))) *
          (Real.exp (δ / 4 * (8 * S.L)) * (100 * (S.L : ℝ) ^ 2))) ≤
      4 * (Real.exp (δ / 2 * (4 * S.L)) * (8 * (S.L : ℝ) ^ 5 * 2)) *
        (4 * Hn * Bg * (1 + 4 * Hn * Bg) * (S.L : ℝ) ^ 4 * (Real.exp (δ / 4 * (8 * S.L)) * (560 * (S.L : ℝ) ^ 2))) +
      (FF + 1) * (VC * Real.exp (6 * (δ / 2)) * (Real.exp (δ / 2 * (8 * S.L)) *
        ((51 * (S.L : ℝ) ^ 3 + 512 * N * (S.L : ℝ) ^ 2) * (S.L : ℝ) ^ 4 * 2)) *
          (Real.exp (δ / 4 * (8 * S.L)) * (100 * (S.L : ℝ) ^ 2))) := by gcongr
  have p₅ : (1 + 4 * (1 + 4 * Hn * Bg) * Gs) * (3 * √N * (32 * N * C.CQ * (WL ^ 2 *
        (N * (36 * c₁ * C.Bd * (Real.exp (δ / 2 * (8 * S.L)) * ((51 * (S.L : ℝ) ^ 3 + 512 * N * (S.L : ℝ) ^ 2) *
          (S.L : ℝ) ^ 4 * (t + τ))))) * (CP' * (Real.exp (δ / 4 * (8 * S.L)) * (100 * (S.L : ℝ) ^ 2)))))) ≤
      (1 + 4 * (1 + 4 * Hn * Bg) * Gs) * (3 * √N * (32 * N * C.CQ * (WL ^ 2 *
        (N * (36 * c₁ * C.Bd * (Real.exp (δ / 2 * (8 * S.L)) * ((51 * (S.L : ℝ) ^ 3 + 512 * N * (S.L : ℝ) ^ 2) *
          (S.L : ℝ) ^ 4 * 2)))) * (CP' * (Real.exp (δ / 4 * (8 * S.L)) * (100 * (S.L : ℝ) ^ 2)))))) := by gcongr
  refine le_trans (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left p₄ hB₁) hq))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left p₅ hB₁) hq)) (le_of_eq ?_)
  ring

end CoreLean.WilsonLoop
