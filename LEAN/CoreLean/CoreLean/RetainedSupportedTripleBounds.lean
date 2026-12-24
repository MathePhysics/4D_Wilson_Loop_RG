module

public import CoreLean.RetainedSupportedTripleOperators
public import CoreLean.RetainedDivergenceOperators

@[expose] public section

/-! The physical divergence bounds as T1 and T3 on a wide support. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators
  BlockFormDirichlet PairConcrete WalkLocal SFBounds SmallFieldBlocks LatticePaths Transports
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Dir[" Ω "]" => (retainedLayerBonds S Ω → Mat)
local notation "Sel[" Ω "]" => (retainedTripleSetRows Ω → Mat)

/-- Every positive-scale determining cube of the vector norm lies
in the wide domain. -/
theorem retained_supported_determining_cube (ΩD : Set Torus) (hΩ : S.IsWide ΩD)
    (hRM : 2*S.L ≤ S.R*S.L^S.mM) (y : Bp S) (x : Fine)
    (hj : 0 < S.toDomSeq.sc y.val) (hx : Blocks.dinf y.val x < S.L^(S.toDomSeq.sc y.val)) :
    S.ef x ∈ ΩD := by
  let j := S.toDomSeq.sc y.val
  have hy : S.ef y.val ∈ S.Ω j := S.ef_mem_sc y.val
  have hd : dist (S.ef x) (S.ef y.val) ≤ sp S.L S.k j := by
    rw [dist_eq_norm,norm_emb_sub S.Lpos (N0_eq S),Blocks.dinf_comm x y.val]
    change (Blocks.dinf y.val x : ℝ)*a0 S ≤ ((S.L : ℝ)^j)*a0 S
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hx.le) (a0_pos S).le
  by_cases h₁ : j = 1
  · rw [h₁] at hy hd
    exact retained_nested_wide_margin ΩD hΩ _ hy _ (hd.trans
      (le_mul_of_one_le_left (Lattices.sp_pos S.Lpos _).le (by norm_num)))
  · have hb : S.ef x ∈ S.Ω (j-1) :=
      S.layer_bonds_i_two hRM (S.toDomSeq.sc_le y.val) hy
        (hd.trans (le_mul_of_one_le_left (Lattices.sp_pos S.Lpos _).le (by norm_num)))
    have h := S.Ω_anti (show 1 ≤ j-1 by omega) hb
    exact retained_nested_wide_margin ΩD hΩ _ h _ (by rw [dist_self]; positivity [Lattices.sp_pos (k := S.k) S.Lpos 1])

/-- A source vanishing outside the enlargement has exactly the same
Hölder norm there. All cubes with at least two sites are retained. -/
theorem retained_supported_holder_norm_eq {ι : Type} (ΩD : Set Torus) (hΩ : S.IsWide ΩD)
    (hRM : 2*S.L ≤ S.R*S.L^S.mM) (U : Cfg) (w : Bp S → ℝ) (β σ : ℝ) (f : ι → Fine → Mat)
    (hf : ∀ i x, S.ef x ∉ retainedTripleSetEnlargement ΩD → f i x = 0) :
    landauLocalHolderNorm U w β σ f = retainedTripleSetHolder (retainedTripleSetEnlargement ΩD) U w β σ f := by
  let Y := retainedTripleSetEnlargement ΩD
  unfold landauLocalHolderNorm retainedTripleSetHolder
  apply iSup_congr
  intro y
  let j := S.toDomSeq.sc y.val
  let C : Set Fine := {z | Blocks.dinf y.val z < S.L^j}
  let C' : Set Fine := {z | S.ef z ∈ Y ∧ z ∈ C}
  let value (D : Set Fine) := sSup {t | ∃ i x, x ∈ D ∧ t = ‖f i x‖}
  let holder (D : Set Fine) := sSup {t | ∃ i x x' p, x ∈ D ∧ x' ∈ D ∧ x ≠ x' ∧
    Blocks.d1 x x' ≤ S.L^j ∧ IsShortest x x' p ∧
      t = ((Blocks.d1 x x' : ℝ)/(S.L : ℝ)^j)^(-β)*‖Ad (U.hol p) (f i x')-f i x‖}
  let W := w y*(a0 S*aB S y)^(-σ)
  change W*(value C+holder C) = W*(value C'+holder C')
  have h (hC : ∀ z ∈ C, S.ef z ∈ Y) : C = C' :=
    Set.ext fun z => ⟨fun hz => ⟨hC z hz,hz⟩,fun hz => hz.2⟩
  by_cases hj : 0 < j
  · rw [h (fun z hz => retainedTripleSet_mem_enlargement
      (retained_supported_determining_cube ΩD hΩ hRM y z hj hz)
      (by rw [dist_self]; exact (a0_pos S).le))]
  have hj₀ : j = 0 := Nat.eq_zero_of_not_pos hj
  have hC₀ (z : Fine) (hz : z ∈ C) : z = y.val := by
    change Blocks.dinf y.val z < S.L^j at hz
    have h₀ : Blocks.dinf y.val z < 1 := by simpa only [hj₀,pow_zero] using hz
    exact (eq_of_dinf_zero S (by omega : Blocks.dinf y.val z = 0)).symm
  by_cases hy : S.ef y.val ∈ Y
  · rw [h (fun z hz => by rw [hC₀ z hz]; exact hy)]
  have hz₀ (D : Set Fine) (hD : D ⊆ C) : value D = 0 := by
    apply le_antisymm
    · apply Real.sSup_le _ le_rfl
      rintro t ⟨i,z,hz,rfl⟩
      rw [hf i z (by rw [hC₀ z (hD hz)]; exact hy),norm_zero]
    · apply Real.sSup_nonneg
      rintro t ⟨i,z,hz,rfl⟩
      exact norm_nonneg _
  have hH₀ (D : Set Fine) (hD : D ⊆ C) : holder D = 0 := by
    unfold holder
    rw [show {t | ∃ i x x' p, x ∈ D ∧ x' ∈ D ∧ x ≠ x' ∧ Blocks.d1 x x' ≤ S.L^j ∧
      IsShortest x x' p ∧ t = ((Blocks.d1 x x' : ℝ)/(S.L : ℝ)^j)^(-β)*‖Ad (U.hol p) (f i x')-f i x‖} = ∅ from by
        apply Set.eq_empty_iff_forall_notMem.2
        rintro t ⟨i,z,z',p,hz,hz',hne,_⟩
        exact hne ((hC₀ z (hD hz)).trans (hC₀ z' (hD hz')).symm),Real.sSup_empty]
  rw [hz₀ C Set.Subset.rfl,hz₀ C' (fun _ h => h.2),hH₀ C Set.Subset.rfl,hH₀ C' (fun _ h => h.2)]

/-- The ambient value norm of a zero-extended source is its regional norm. -/
theorem retained_supported_value_norm_eq {ι : Type} [Finite ι] [Nonempty ι]
    (Y : Set Torus) (w : Bp S → ℝ) (hw : ∀ y, 0 < w y) (σ : ℝ) (f : ι → Fine → Mat)
    (hf : ∀ i x, S.ef x ∉ Y → f i x = 0) :
    landauValueNorm w σ f = retainedTripleSetValue Y w σ f := by
  apply le_antisymm _ (retainedTripleSet_value_le Y w hw σ f)
  apply landauValueNorm_le
  intro i x
  by_cases hx : S.ef x ∈ Y
  · exact retainedTripleSet_value_site Y w σ f i x hx
  · rw [hf i x hx,norm_zero,mul_zero]
    apply Real.sSup_nonneg
    rintro t ⟨i,x,hx,rfl⟩
    exact mul_nonneg (mul_nonneg (hw _).le (Real.rpow_nonneg (vectorBlockSpacing_pos S x).le _)) (norm_nonneg _)

/-- T1 and T3 are the checked Dirichlet divergence bounds, now in the
regional norm of point 26 and on the actual selected rows. -/
theorem retained_supported_triple_operator_bounds (hG : G.LieInput) (ΩD : Set Torus)
    (hΩ : S.IsWide ΩD) (hRM : 2*S.L ≤ S.R*S.L^S.mM) (U : Cfg) (J : Forms)
    {δ Bg θ Bd κ γb CT β γ CQ : ℝ} (hθ : 0 ≤ θ) (hBd : 0 ≤ Bd)
    (hOps : RetainedDivergenceOperatorsAt hG ΩD U 0 0 0 J δ Bg θ Bd κ γb CT 0 β γ CQ) :
    RetainedTripleSetOperatorBounds hG ΩD U (retainedSupportedTripleOperators hG ΩD U J) β Bd (θ/2) := by
  let op := retainedSupportedTripleOperators hG ΩD U J
  have hMove : AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) (0 : Forms)) = U := by
    have h : truncD S (S.ef ⁻¹' ΩD) (0 : Forms) = 0 := by
      funext i x
      by_cases hx : x ∈ bondsOf (S.ef ⁻¹' ΩD) i <;> simp [truncD,hx]
    rw [h,RelativeAverage.moveC_zero]
  have hJ (V : Cfg) : landauDivergenceCurrent V 0 0 J = J := by
    funext i x
    simp [landauDivergenceCurrent,Ds2,Dbw,Dfw,Ad,D0]
  have hLift := hOps.2.2.1
  have hGreen := hOps.2.2.2.1.1
  dsimp only at hLift hGreen
  rw [hMove,hJ] at hLift hGreen
  have hr : 0 ≤ θ/2 := div_nonneg hθ (by norm_num)
  constructor
  · intro w hw ν _
    let v := retainedSupportedSelectedRestrict ΩD ν
    let M := retainedTripleSetLayerNorm ΩD w ν
    have hM : 0 ≤ M := retainedTripleSetLayerNorm_nonneg ΩD w (fun y => (hw.1 y).le) ν
    have hv := (retainedLinearisingLayerNorm_le ΩD w v hM).1
      (retainedSupportedSelectedRestrict_norm ΩD w (fun y => (hw.1 y).le) ν)
    have h₁ := hLift (dirichletHpi hG ΩD U J) (by simp only [List.mem_cons,true_or]) w _ hr le_rfl hw v M hM hv
    have h₀ := hLift (dirichletH0 hG ΩD U) (by simp only [List.mem_cons,or_true,true_or]) w _ hr le_rfl hw v M hM hv
    change retainedTripleResponseNorm U w β ((retainedBackgroundTripleOperators hG ΩD U J).H v).val ≤ _ ∧
      retainedTripleResponseNorm U w β ((retainedBackgroundTripleOperators hG ΩD U J).H₀ v).val ≤ _
    rw [retained_background_triple_H,retained_background_triple_H₀]
    exact ⟨by simpa only [retainedLinearisingHpi,LinearMap.comp_apply,retainedLayerExtendL_eq,
      retainedTripleResponseNorm,retainedDivergenceOperatorGradientNorm] using h₁,
      by simpa only [retainedLayerExtendL_eq,retainedTripleResponseNorm,retainedDivergenceOperatorGradientNorm] using h₀⟩
  · intro w hw s hs
    have h := hGreen (retainedSecondProjectedGreen hG ΩD U J) (by simp only [List.mem_cons,true_or])
      w _ hr le_rfl hw s.1 s.2.1 s.2.2
    change retainedTripleResponseNorm U w β (op.green (retainedTripleCompress hG ΩD (retainedTripleSource U s))).val ≤ _
    rw [retained_supported_triple_green]
    change retainedTripleResponseNorm U w β (retainedSecondProjectedGreen hG ΩD U J (retainedTripleSource U s)) ≤ _
    have hNorm : retainedDivergenceOperatorSourceNorm U w β s.1 s.2.1 s.2.2 =
        retainedTripleSetSourceNorm (retainedTripleSetEnlargement ΩD) U w β s := by
      unfold retainedDivergenceOperatorSourceNorm retainedTripleSetSourceNorm
      rw [retained_supported_holder_norm_eq ΩD hΩ hRM U w β (-2) _
          (fun i x hx => (hs.2 x hx).1 i.1 i.2),
        retained_supported_holder_norm_eq ΩD hΩ hRM U w β (-2) _
          (fun _ x hx => (hs.2 x hx).2.1),
        retained_supported_value_norm_eq _ w hw.1 (-3) _ (fun i x hx => (hs.2 x hx).2.2 i)]
    exact h.trans_eq (congrArg (fun b : ℝ => Bd*b) hNorm)

end

end CoreLean.RetainedVariational

