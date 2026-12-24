module

public import CoreLean.RetainedLandauOperatorsRoughGaugeNorm
public import CoreLean.RetainedLandauOperatorsRoughVectorInput
public import CoreLean.RetainedLandauOperatorsRoughVertex
public import CoreLean.RetainedLandauOperatorsWeightedPair

@[expose] public section

/-! The first Landau correction on the uncorrected rough divergence response. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceOperators PairConcrete SmallFieldBlocks SFBounds
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Tensor" => Fin 4 → Forms
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)
local notation "spacing[" p "]" => (a0 S * aB S p)
local notation "wt[" ρ "," y "," p "]" => Real.exp (ρ * dB S y p)
set_option quotPrecheck false in
local notation "block[" p "]" => Blk S.toDomSeq (S.toDomSeq.sc (p : Bp S).1) p.1

-- The field norm is sampled through linear evaluations of the value and gradient.
private theorem dirichletWeightedFieldNorm_le_of_double
    (V : Config N (SequenceAverages.N0 S)) (ρ : ℝ) (base : Bp S) (A : Forms) {C : ℝ}
    (h : dirichletWeightedFieldNorm V ρ base ((2 : ℂ) • A) ≤ C) :
    dirichletWeightedFieldNorm V ρ base A ≤ C := by
  obtain ⟨hv, hd⟩ := (dirichletWeightedFieldNorm_le_iff V ρ base ((2 : ℂ) • A)).mp h
  apply (dirichletWeightedFieldNorm_le_iff V ρ base A).2
  constructor
  · intro p i x hx
    have hp := hv p i x hx
    simp only [Pi.smul_apply, norm_smul, Complex.norm_ofNat] at hp
    have h₀ : 0 ≤ wt[ρ,p,base] * spacing[p] * ‖A i x‖ := by
      exact mul_nonneg (mul_nonneg (Real.exp_pos _).le
        (mul_nonneg (a0_pos S).le (aB_pos S p).le)) (norm_nonneg _)
    linarith only [hp, h₀]
  · intro p b i κ x hx
    have hp := hd p b i κ x hx
    simp only [map_smul, Pi.smul_apply, norm_smul, Complex.norm_ofNat] at hp
    have h₀ : 0 ≤ wt[ρ,p,base] * spacing[p]^2 * ‖vectorSignedDiff b (aC S) V κ A i x‖ := by positivity
    linarith only [hp, h₀]

-- The input uses the weaker norm of the rough solution, while the output gains all first derivatives.
/-- The first correction after a bounded tensor divergence is bounded
in the full weighted field norm, although the uncorrected input need not be. -/
theorem retained_landau_first_rough_correction {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} {U V : Config N (SequenceAverages.N0 S)}
    {r ρ β₀ ε B₀ Bβ B'₀ B'β c C M α γ : ℝ}
    (hProp : PhysicalPropagatorBounds hG ΩD U V r β₀ ε B₀ Bβ B'₀ B'β)
    (hUnit : RetainedPropagatorInvertible hG ΩD V)
    (hr : 0 ≤ r) (hρ : 0 ≤ ρ) (hρr : ρ ≤ (r / 2) / 8)
    (hScale : 4 * Real.log S.L ≤ ((r / 2) / 8) * RM)
    (hSum : ∀ y : Bp S, (∑ p : Bp S, Real.exp (-((r / 2 - 2 * ((r / 2) / 8)) * dB S y p))) ≤ c)
    (hRM : 8 * (S.L : ℝ)^2 ≤ RM) (hTrans : ∀ p : Bp S, VectorBlockTransports S V p C)
    (hC : 1 ≤ C) (hB₀ : 0 ≤ B₀) (hBβ : 0 ≤ Bβ) (hB'₀ : 0 ≤ B'₀)
    (hε : 0 ≤ ε) (hεβ : ε ≤ β₀) (hε' : ε ≤ 1)
    (hWide : WideDom S (S.ef ⁻¹' ΩD)) (hU : LatticeKappa.IsGField G U)
    (X : Forms) (hα : 0 ≤ α) (hαs : 32 * (S.L : ℝ) * α ≤ 1)
    (hReg : RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) U X α)
    (hMove : V = AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X))
    (hV : ∀ i x, V i x ∈ G.complexified) (base : Bp S)
    (J : Forms) (hγ : 0 ≤ γ) (hJ : ∀ i x, J i x ∈ G.lieC)
    (hJw : ∀ (p : Bp S) i x, x ∈ block[p] → spacing[p]^3 * ‖J i x‖ ≤ γ)
    (k : Tensor) (hM : 0 ≤ M) (hk : ∀ ν i x, k ν i x ∈ G.lieC)
    (hWeight : ∀ p : Bp S, ∀ ν i x, x ∈ block[p] → wt[ρ,p,base] * ‖k ν i x‖ ≤ spacing[p]^(-2 : ℝ) * M)
    (b : Bool) :
    let F := GsD S hG (fun _ => True) logM V 1 (S.ef ⁻¹' ΩD) (aC_ne S)
    let A := F (physicalVectorDivergence b (aC S) V k)
    let d : Data S N := ⟨fun _ => True, logM, V, J, 1, S.ef ⁻¹' ΩD⟩
    let B := (S.L : ℝ) ^ (4 : ℝ) * B₀ * c
    let B' := (S.L : ℝ) ^ (4 : ℝ) * (2 * B'₀) * c
    let Z := 2 ^ 15 * (S.L : ℝ)^2
    let H := (S.L : ℝ) ^ (4 : ℝ) * (Bβ * (1 + Z)) * c
    let Nₐ := ((1 + B + 8 * B^2) * (768 * H) + B' * (1 + 12 * (S.L : ℝ) * α) * H) * M
    let Bcut := (1 + C * Z) * (S.L : ℝ)^2 + 1 * C^2 * (S.L : ℝ)^3
    let Kψ := (1 + 12 * (S.L : ℝ) * α) *
      (Real.exp (ρ * (8 * S.L + 2)) * Bcut * (B + 2 * B^2) + H) * 24
    let Kgrad := (S.L : ℝ) ^ (4 : ℝ) * max (768 * Bβ * (1 + Z)) (2 * B'₀) * c
    let l := dirichletGaugeFunction S hG d A
    let ψ := RsD S hG d.inN d.log V 1 d.ΩD (Gp S hG d.inN d.log V 1 d.ΩD (currentVertexSource S d A l))
    (∀ p : Bp S, ∀ i x, x ∈ block[p] → wt[ρ,p,base] * spacing[p] * ‖A i x‖ ≤ Nₐ) ∧
    (∀ p : Bp S, ∀ i x, x ∈ block[p] → wt[ρ,p,base] * spacing[p] * ‖Dfw (aC S) V i l x‖ ≤ Nₐ) ∧
    (∀ i x, fineAveragingWeight S ρ 3 base x * ‖mVert (aC S) V J l i x‖ ≤ 6 * γ * Nₐ) ∧
    (∀ p : Bp S, wt[ρ,p,base] * scalarCutoffNorm U p ε (determiningCutoff p) ψ ≤
      spacing[p]^(-2 : ℝ) * (Kψ * γ * Nₐ)) ∧
    (dirichletWeightedFieldNorm V ρ base (F (dirichletDeltaPi S hG d A)) ≤
      (6 * B + Kgrad * Kψ) * γ * Nₐ) := by
  intro F A d B B' Z H Nₐ Bcut Kψ Kgrad
  let l := dirichletGaugeFunction S hG d A
  let ψ := RsD S hG d.inN d.log V 1 d.ΩD (Gp S hG d.inN d.log V 1 d.ΩD (currentVertexSource S d A l))
  let m := mVert (aC S) V J l
  have hc : 0 ≤ c := (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans (hSum base)
  have hZ : 0 ≤ Z := by dsimp only [Z]; positivity
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hB' : 0 ≤ B' := by dsimp only [B']; positivity
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  have hNₐ : 0 ≤ Nₐ := by dsimp only [Nₐ]; positivity
  have hKψ : 0 ≤ Kψ := by dsimp only [Kψ, Bcut]; positivity
  have hKgrad : 0 ≤ Kgrad := by
    dsimp only [Kgrad]
    exact mul_nonneg (mul_nonneg (by positivity)
      ((mul_nonneg (by norm_num) hB'₀).trans (le_max_right _ _))) hc
  have hρr' : ρ ≤ r / 8 := hρr.trans (by linarith)
  have hScale' : 4 * Real.log S.L ≤ (r / 8) * RM := hScale.trans
    (mul_le_mul_of_nonneg_right (by linarith) S.RMS_pos.le)
  have hRM' : 3 * (S.L : ℝ) ≤ RM := by
    have hL : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
    nlinarith only [hRM, hL, mul_nonneg (Nat.cast_nonneg (α := ℝ) S.L) (sub_nonneg.mpr hL)]
  have hSum' (p : Bp S) : (∑ q : Bp S, Real.exp (-((r - 2 * (r / 8)) * dB S p q))) ≤ c := by
    refine (Finset.sum_le_sum fun q _ => ?_).trans (hSum p)
    exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (by linarith) (dB_nonneg S p q)))
  obtain ⟨hALie, hAval, hAhold⟩ := retained_landau_rough_vector_input_sizes hG hProp.vector hr hρ hρr'
    hScale' hRM hBβ hε hεβ hε' hWide hU X hα hαs hReg hMove hSum' base k hM hk hWeight b
  have hSize (p : Bp S) (x : Fine) (hx : x ∈ block[p]) :=
    retained_landau_gauge_rough_norm hG hProp hρ hρr hScale hr hB₀ hB'₀ hRM hSum p base x hx A J
      (by positivity : 0 ≤ 768 * H * M) (by positivity : 0 ≤ (1 + 12 * (S.L : ℝ) * α) * H * M)
      hALie hAval hAhold
  let Mv := 768 * H * M
  let Mh := (1 + 12 * (S.L : ℝ) * α) * H * M
  have hMv : 0 ≤ Mv := by dsimp only [Mv]; positivity
  have hMh : 0 ≤ Mh := by dsimp only [Mh]; positivity
  have hEnvelope : Nₐ = (1 + B + 8 * B^2) * Mv + B' * Mh := by
    dsimp only [Nₐ, Mv, Mh]
    ring
  have hAw (p : Bp S) (i : Fin 4) (x : Fine) (hx : x ∈ block[p]) :
      wt[ρ,p,base] * spacing[p] * ‖A i x‖ ≤ Nₐ := by
    have h := hAval p i x hx
    rw [Real.rpow_neg_one] at h
    have hs : 0 < spacing[p] := mul_pos (a0_pos S) (aB_pos S p)
    have hh := (le_inv_mul_iff₀ hs).1 h
    have hWeighted : wt[ρ,p,base] * spacing[p] * ‖A i x‖ ≤ Mv := by
      calc
        _ = spacing[p] * (wt[ρ,p,base] * ‖A i x‖) := by ring
        _ ≤ _ := hh
    exact hWeighted.trans (by
      rw [hEnvelope]
      have h₁ := mul_le_mul_of_nonneg_right (show 1 ≤ 1 + B + 8 * B^2 by
        nlinarith only [hB, sq_nonneg B]) hMv
      exact (by simpa only [one_mul] using h₁ : Mv ≤ (1 + B + 8 * B^2) * Mv).trans
        (le_add_of_nonneg_right (mul_nonneg hB' hMh)))
  have hL (p : Bp S) (x : Fine) (hx : x ∈ block[p]) : wt[ρ,p,base] * ‖l x‖ ≤ Nₐ := by
    refine (hSize p x hx).1.trans ?_
    change (B + 4 * B^2) * Mv ≤ Nₐ
    rw [hEnvelope]
    exact (mul_le_mul_of_nonneg_right (by nlinarith only [sq_nonneg B]) hMv).trans
      (le_add_of_nonneg_right (mul_nonneg hB' hMh))
  have hDL (p : Bp S) (i : Fin 4) (x : Fine) (hx : x ∈ block[p]) :
      wt[ρ,p,base] * spacing[p] * ‖Dfw (aC S) V i l x‖ ≤ Nₐ := by
    have h := (hSize p x hx).2 true i
    simp only [physicalScalarDifference_apply, ite_true] at h
    have hs : 0 < spacing[p] := mul_pos (a0_pos S) (aB_pos S p)
    have hh := (le_inv_mul_iff₀ hs).1 h
    have hWeighted : wt[ρ,p,base] * spacing[p] * ‖Dfw (aC S) V i l x‖ ≤ B' * Mh + 4 * B^2 * Mv := by
      calc
        _ = spacing[p] * (wt[ρ,p,base] * ‖Dfw (aC S) V i l x‖) := by ring
        _ ≤ _ := hh
    refine hWeighted.trans ?_
    rw [hEnvelope]
    rw [add_comm (B' * Mh)]
    apply add_le_add_left
    exact mul_le_mul_of_nonneg_right (show 4 * B^2 ≤ 1 + B + 8 * B^2 by
      nlinarith only [hB, sq_nonneg B]) hMv
  have hLie (x : Fine) : l x ∈ G.lieC := by
    let f := RsD S hG d.inN d.log V 1 d.ΩD (Ds1L (aC S) V A)
    change Gp S hG d.inN d.log V 1 d.ΩD f x ∈ G.lieC
    rw [← (Gp_supp S hG V 1 d.ΩD d.inN d.log f).1]
    by_cases hx : x ∈ d.ΩD
    · simp only [piF0, hx, Set.indicator_of_mem, LinearMap.coe_mk, AddHom.coe_mk]
      exact proj_mem hG _
    · simp only [piF0, Set.indicator_of_notMem hx, LinearMap.coe_mk, AddHom.coe_mk]
      exact (GaugeGroup.lieCSubmodule hG).zero_mem
  have hVertex (p : Bp S) := retained_landau_current_vertex_of_rough_input hG hProp hr hρ hρr hScale
    hSum hRM hTrans hC hB₀ hBβ hε hεβ hε' p base (determiningCutoff p) zero_le_one hZ
    (determiningCutoff_holder hRM p hε hε') A J hNₐ hγ hV hALie hJ hAw hJw hLie hL hDL
  have hψ (p : Bp S) : wt[ρ,p,base] * scalarCutoffNorm U p ε (determiningCutoff p) ψ ≤
      spacing[p]^(-2 : ℝ) * (Kψ * γ * Nₐ) := by
    have hUψ := scalarCutoffNorm_background_le G hWide hRM' U hU X hα hαs hReg p hε'
      (determiningCutoff p) (determiningCutoff_holder hRM p hε hε') ψ
    rw [← hMove] at hUψ
    refine (mul_le_mul_of_nonneg_left (hUψ.trans
      (mul_le_mul_of_nonneg_left (hVertex p).1 (by positivity))) (Real.exp_pos _).le).trans_eq ?_
    rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
    have hCancel (w K₁ s R : ℝ) (hw : w ≠ 0) : w * (K₁ * (s / w * R)) = K₁ * (s * R) := by
      field_simp
    rw [hCancel _ _ _ _ (Real.exp_pos _).ne']
    dsimp only [Kψ, H, Bcut, B, Z]
    ring
  have hm (i : Fin 4) (x : Fine) : fineAveragingWeight S ρ 3 base x * ‖m i x‖ ≤ 6 * γ * Nₐ := by
    let p : Bp S := ⟨bc S.toDomSeq x, bc_mem_detB S x⟩
    have hx : x ∈ block[p] := mem_blk_bc S x
    rw [fineAveragingWeight_eq_of_mem_block hx ρ 3 base, Real.rpow_ofNat]
    have h := (hVertex p).2 p i x hx
    rw [zpow_neg] at h
    have hh := (le_inv_mul_iff₀ (pow_pos (mul_pos (a0_pos S) (aB_pos S p)) 3)).1 h
    convert hh using 1 <;> ring
  have hMNorm := retained_landau_reference_green_weighted hG hProp hρ hρr' hScale' hB₀ hSum' base m
    (6 * γ * Nₐ) (mul_nonneg (mul_nonneg (by norm_num) hγ) hNₐ) hm
  have hKγN : 0 ≤ Kψ * γ * Nₐ := mul_nonneg (mul_nonneg hKψ hγ) hNₐ
  have hDNorm : dirichletWeightedFieldNorm V ρ base (F (D0L (aC S) V ψ)) ≤ Kgrad * (Kψ * γ * Nₐ) := by
    apply dirichletWeightedFieldNorm_of_pointwise
    intro p i x hx
    have h := retained_vector_scalar_gradient_weighted hG hProp.vector hρ hρr' hScale' hRM
      (hε.trans hεβ) hBβ hB'₀ p base x hx (hSum' p) ψ hKγN hψ i
    have hsp (j : ℝ) : 0 ≤ spacing[p]^j :=
      Real.rpow_nonneg (mul_nonneg (a0_pos S).le (aB_pos S p).le) j
    constructor
    · refine h.1.trans ?_
      have hle := le_max_left (768 * Bβ * (1 + 2 ^ 15 * (S.L : ℝ)^2)) (2 * B'₀)
      have hCoeff : (S.L : ℝ) ^ (4 : ℝ) * (768 * Bβ * (1 + Z)) * c ≤ Kgrad :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle (by positivity)) hc
      calc
        _ ≤ Kgrad * spacing[p]^(-1 : ℝ) * (Kψ * γ * Nₐ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCoeff (hsp (-1))) hKγN
        _ = _ := by ring
    · intro b κ
      refine (h.2 b κ).trans ?_
      have hle := le_max_right (768 * Bβ * (1 + 2 ^ 15 * (S.L : ℝ)^2)) (2 * B'₀)
      have hCoeff : (S.L : ℝ) ^ (4 : ℝ) * (2 * B'₀) * c ≤ Kgrad :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle (by positivity)) hc
      calc
        _ ≤ Kgrad * spacing[p]^(-2 : ℝ) * (Kψ * γ * Nₐ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCoeff (hsp (-2))) hKγN
        _ = _ := by ring
  refine ⟨hAw, hDL, hm, hψ, ?_⟩
  apply dirichletWeightedFieldNorm_le_of_double
  have hEq : (2 : ℂ) • F (dirichletDeltaPi S hG d A) = F m + F (D0L (aC S) V ψ) := by
    rw [← map_smul, dirichletDeltaPi_current_vertex S hG d hUnit.1 hUnit.2.1 A, map_add]
  rw [hEq]
  refine (dirichletWeightedFieldNorm_add_le V ρ base _ _).trans ((add_le_add hMNorm hDNorm).trans_eq ?_)
  dsimp only [B]
  ring

end

end CoreLean.WalkLocal
