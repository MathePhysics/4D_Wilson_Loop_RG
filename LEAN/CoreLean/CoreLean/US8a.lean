module

public import CoreLean.UnitFormAhat

@[expose] public section

/-! # `lem:unit-second-entry`, US8a: the term of the current, and `Γ_S(𝐔, 𝐉) - Γ_S(𝐔, 0)` as a product

BALABAN_CORE.tex, proof of `lem:unit-second-entry`, "The term of the current" and "(ii)". The current term of
`eq:unit-form` is `-2⟨H₁hC̃^{(2)}(B, B'), 𝐉⟩`; with `⟨H₁x, 𝐉⟩ = ⟨x, w⟩` (`h1_current`, `w = (QG₁Q^*)^{-1}QG₁𝐉 = H₁^T𝐉`) it
is the form `curW V w` of `(B, B') ↦ -2⟨Emb hC̃^{(2)}(B, B'), w⟩`, the datum `w` in place of `H₁^T𝐉`, `V = V^{(n)}`.
Its operator `curOpW` (`⟨B, curOpW B'⟩ = curW(B, B')`) and the operator `𝒥_w = liftF∘curOpW∘R_{𝖻(𝒪)}` on the data
(`jop`) are linear in `w` (`jopL`), so that an expansion of `w` gives an expansion of `𝒥_w` (`jop_hasSum`).

`Γ_S` for any operator `O` of the form (`gammaS_apply_gen`, `gammaS_dat_gen`: `eq:unit-form-zero` with `O` in place of
the operator at `𝐉 = 0`), and with the operator of the form at `𝐉` written as that at `0` plus
`Embᵀ X Emb + curOpW` (`unitBil_eq_gen`, `X = firstOp(𝐔, 𝐉) - firstOp(𝐔, 0)`):
`Γ_S(𝐔, 𝐉) - Γ_S(𝐔, 0) = 1_SπĈᵀ(a_n²1_{𝖻(𝒪)}X1_{𝖻(𝒪)} + 𝒥_w)Ĉ1_S` (`gammaS_diff`).
* `hmapV_add`, `hmapV_smul`, `curW`, `curWL`, `curOpW`, `curOpW_spec`, `pF_ext`, `jop`, `jopL`, `jop_hasSum`,
  `gammaS_apply_gen`, `ohat`, `gammaS_dat_gen`, `unitBil_eq_gen`, `ohat_diff`, `gammaS_diff`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge

open scoped Classical

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {S : SeqDom} {n : ℕ}

local notation "Fm" => Form1 N (nn (hS S) S.mT S.k n)
local notation "Dat" => (LBond (oldSeq S n) → Mat)
local notation "Bd" => Fin 4 × Site (nn (hS S) S.mT S.k n)

omit [NeZero N] in
lemma hmapV_add (V : Config N (nn (hS S) S.mT S.k n)) (D D' : Fin 4 × Site (nn (hS S) S.mT S.k (n + 1)) → Mat) :
    hmapV S n V (D + D') = hmapV S n V D + hmapV S n V D' := by
  simp only [hmapV, Pi.add_apply, map_add, Finset.sum_add_distrib]

omit [NeZero N] in
lemma hmapV_smul (V : Config N (nn (hS S) S.mT S.k n)) (a : ℂ)
    (D : Fin 4 × Site (nn (hS S) S.mT S.k (n + 1)) → Mat) : hmapV S n V (a • D) = a • hmapV S n V D := by
  simp only [hmapV, Pi.smul_apply, map_smul, Finset.smul_sum]

variable (S n)

/-- **The current term with a datum `w` in place of `H₁^T𝐉`**: `(B, B') ↦ -2⟨Emb hC̃^{(2)}(B, B'), w⟩`. -/
def curW (V : Config N (nn (hS S) S.mT S.k n)) (w : Dat) (B B' : Fm) : ℂ :=
  -(2 * pairLB (oldSeq S n) N
    (embB S n (hmapV S n V fun c => Ct2bil V B B' (RetainedUnit.cm (hS S) S.mT S.k n c) c.1 (hS S))) w)

/-- `curW` as a bilinear form. -/
def curWL (V : Config N (nn (hS S) S.mT S.k n)) (w : Dat) : Fm →ₗ[ℂ] Fm →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (curW S n V w)
    (fun B₁ B₂ B' => by
      have e : (fun c => Ct2bil V (B₁ + B₂) B' (RetainedUnit.cm (hS S) S.mT S.k n c) c.1 (hS S)) =
          (fun c => Ct2bil V B₁ B' (RetainedUnit.cm (hS S) S.mT S.k n c) c.1 (hS S)) +
            fun c => Ct2bil V B₂ B' (RetainedUnit.cm (hS S) S.mT S.k n c) c.1 (hS S) :=
        funext fun c => Ct2bil_add_left _ _ _ _ _ _ _
      simp only [curW]
      rw [e, hmapV_add, embB_add, map_add, LinearMap.add_apply]
      ring)
    (fun a B B' => by
      have e : (fun c => Ct2bil V (a • B) B' (RetainedUnit.cm (hS S) S.mT S.k n c) c.1 (hS S)) =
          a • fun c => Ct2bil V B B' (RetainedUnit.cm (hS S) S.mT S.k n c) c.1 (hS S) :=
        funext fun c => Ct2bil_smul_left _ _ _ _ _ _ _
      simp only [curW]
      rw [e, hmapV_smul, embB_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
      ring)
    (fun B B₁ B₂ => by
      have e : (fun c => Ct2bil V B (B₁ + B₂) (RetainedUnit.cm (hS S) S.mT S.k n c) c.1 (hS S)) =
          (fun c => Ct2bil V B B₁ (RetainedUnit.cm (hS S) S.mT S.k n c) c.1 (hS S)) +
            fun c => Ct2bil V B B₂ (RetainedUnit.cm (hS S) S.mT S.k n c) c.1 (hS S) :=
        funext fun c => Ct2bil_add_right _ _ _ _ _ _ _
      simp only [curW]
      rw [e, hmapV_add, embB_add, map_add, LinearMap.add_apply]
      ring)
    (fun a B B' => by
      have e : (fun c => Ct2bil V B (a • B') (RetainedUnit.cm (hS S) S.mT S.k n c) c.1 (hS S)) =
          a • fun c => Ct2bil V B B' (RetainedUnit.cm (hS S) S.mT S.k n c) c.1 (hS S) :=
        funext fun c => Ct2bil_smul_right _ _ _ _ _ _ _
      simp only [curW]
      rw [e, hmapV_smul, embB_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
      ring)

/-- **The operator of the current term**: `⟨B, curOpW B'⟩ = curW(B, B')`. -/
def curOpW (V : Config N (nn (hS S) S.mT S.k n)) (w : Dat) : Fm →ₗ[ℂ] Fm :=
  ((pF S n).toDual (pF_nondegenerate S n)).symm.toLinearMap ∘ₗ (curWL S n V w).flip

lemma curOpW_spec (V : Config N (nn (hS S) S.mT S.k n)) (w : Dat) (B B' : Fm) :
    pF S n B (curOpW S n V w B') = curW S n V w B B' := by
  show pairForm1 (1 : ℂ) B _ = _
  rw [pairForm1_symm]
  exact LinearMap.BilinForm.apply_toDual_symm_apply (hB := pF_nondegenerate S n) _ _

lemma pF_ext {X Y : Fm} (h : ∀ B, pF S n B X = pF S n B Y) : X = Y := by
  refine sub_eq_zero.1 ((pF_nondegenerate S n).1 (X - Y) fun B => ?_)
  show pairForm1 (1 : ℂ) (X - Y) B = 0
  rw [pairForm1_symm, map_sub, sub_eq_zero]
  exact h B

omit [NeZero N] in
lemma curW_add_w (V : Config N (nn (hS S) S.mT S.k n)) (w₁ w₂ : Dat) (B B' : Fm) :
    curW S n V (w₁ + w₂) B B' = curW S n V w₁ B B' + curW S n V w₂ B B' := by
  simp only [curW, map_add]
  ring

omit [NeZero N] in
lemma curW_smul_w (V : Config N (nn (hS S) S.mT S.k n)) (a : ℂ) (w : Dat) (B B' : Fm) :
    curW S n V (a • w) B B' = a * curW S n V w B B' := by
  simp only [curW, map_smul, smul_eq_mul]
  ring

lemma curOpW_add_w (V : Config N (nn (hS S) S.mT S.k n)) (w₁ w₂ : Dat) :
    curOpW S n V (w₁ + w₂) = curOpW S n V w₁ + curOpW S n V w₂ :=
  LinearMap.ext fun B' => pF_ext S n fun B => by
    rw [LinearMap.add_apply, map_add, curOpW_spec, curOpW_spec, curOpW_spec, curW_add_w]

lemma curOpW_smul_w (V : Config N (nn (hS S) S.mT S.k n)) (a : ℂ) (w : Dat) :
    curOpW S n V (a • w) = a • curOpW S n V w :=
  LinearMap.ext fun B' => pF_ext S n fun B => by
    rw [LinearMap.smul_apply, map_smul, curOpW_spec, curOpW_spec, curW_smul_w, smul_eq_mul]

/-- **The operator `𝒥_w` of the current term on the data**: `liftF ∘ curOpW ∘ R_{𝖻(𝒪)}`. -/
def jop (V : Config N (nn (hS S) S.mT S.k n)) (w : Dat) : Dat →L[ℂ] Dat :=
  LinearMap.toContinuousLinearMap (liftFL S n ∘ₗ curOpW S n V w ∘ₗ formOfDataL S n (bO S n))

lemma jop_add_w (V : Config N (nn (hS S) S.mT S.k n)) (w₁ w₂ : Dat) :
    jop S n V (w₁ + w₂) = jop S n V w₁ + jop S n V w₂ := by
  refine ContinuousLinearMap.ext fun ν => ?_
  show liftFL S n (curOpW S n V (w₁ + w₂) _) = liftFL S n (curOpW S n V w₁ _) + liftFL S n (curOpW S n V w₂ _)
  rw [curOpW_add_w, LinearMap.add_apply, map_add]

lemma jop_smul_w (V : Config N (nn (hS S) S.mT S.k n)) (a : ℂ) (w : Dat) :
    jop S n V (a • w) = a • jop S n V w := by
  refine ContinuousLinearMap.ext fun ν => ?_
  show liftFL S n (curOpW S n V (a • w) _) = a • liftFL S n (curOpW S n V w _)
  rw [curOpW_smul_w, LinearMap.smul_apply, map_smul]

/-- `w ↦ 𝒥_w` is linear. -/
def jopL (V : Config N (nn (hS S) S.mT S.k n)) : Dat →ₗ[ℂ] (Dat →L[ℂ] Dat) where
  toFun := jop S n V
  map_add' := jop_add_w S n V
  map_smul' := jop_smul_w S n V

/-- **An expansion of `w` gives an expansion of `𝒥_w`.** -/
lemma jop_hasSum (V : Config N (nn (hS S) S.mT S.k n)) {ι : Type*} {wκ : ι → Dat} {w : Dat} (h : HasSum wκ w)
    (ν : Dat) : HasSum (fun κ => jop S n V (wκ κ) ν) (jop S n V w ν) := by
  let L : Dat →ₗ[ℂ] Dat :=
    { toFun := fun w => jop S n V w ν
      map_add' := fun a b => by rw [jop_add_w]; rfl
      map_smul' := fun a b => by rw [jop_smul_w]; rfl }
  exact h.mapL (LinearMap.toContinuousLinearMap L)

variable {G : GaugeGroup N} (hG : G.LieInput)

/-- **`Γ_S` for an operator of the form** (`gammaS_zero_apply` with `O` in place of the operator at `𝐉 = 0`). -/
theorem gammaS_apply_gen (ΩD : Set (Tor (ellT S.L S.mT))) (U : Config N (SequenceAverages.N0 (oldSeq S n)))
    (J : Form1 N (SequenceAverages.N0 (oldSeq S n))) {rM : ℝ}
    (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n) (Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n)))
    (O : Fm →ₗ[ℂ] Fm) (hO : ∀ B B', unitBil hG S n ΩD U J σ B B' = pF S n B (O B'))
    (ν : Dat) (c : LBond (oldSeq S n)) :
    GammaS hG S n ΩD U J σ Sb ν c =
      if h : ∃ b ∈ Sb, ((n, levelPoint S n b.2, b.1) : ℕ × Tor (ellT S.L S.mT) × Fin 4) = c.1 then
        piProj hG ((cmapT S n σ) (O (CmapL σ (formOfDataL S n Sb ν))) h.choose.1 h.choose.2)
      else 0 := by
  simp only [GammaS, GammaSL, LinearMap.coe_toContinuousLinearMap', LinearMap.pi_apply]
  split_ifs with h
  · rw [← sum_ntr_smul_hsBasis_eq_proj hG]
    simp only [LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.comp_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    congr 1
    show unitBil hG S n ΩD U J σ _ _ = _
    rw [hO, pairForm1_symm]
    change pF S n _ (CmapL σ _) = _
    rw [← transpose_spec (pF S n) (pF S n) (pF_nondegenerate S n) (CmapL σ), pairForm1_apply']
    rw [Finset.sum_eq_single h.choose.1 (fun μ _ hμ => by
      simp [wpair_apply, deltaB_apply, hμ, ntr]) (by simp)]
    rw [wpair_apply, Finset.sum_eq_single h.choose.2 (fun z _ hz => by
      simp [deltaB_apply, hz, ntr]) (by simp)]
    simp [deltaB_apply, cmapT, ntr_mul_comm]
  · rfl

/-- **An operator of the form on the data**: `Ô = liftF ∘ O ∘ R_{𝖻(𝒪)}`. -/
def ohat (O : Fm →ₗ[ℂ] Fm) : Dat →L[ℂ] Dat :=
  LinearMap.toContinuousLinearMap (liftFL S n ∘ₗ O ∘ₗ formOfDataL S n (bO S n))

variable {S n}

/-- **`Γ_S = 1_SπĈᵀÔĈ1_S` for an operator `O` of the form** (`gammaS_zero_dat` with `O`). -/
theorem gammaS_dat_gen (hn : n < S.k) (ΩD : Set (Tor (ellT S.L S.mT)))
    (U : Config N (SequenceAverages.N0 (oldSeq S n))) (J : Form1 N (SequenceAverages.N0 (oldSeq S n))) {rM : ℝ}
    (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n) (hc : σ.cset = Finset.univ.filter (· ∈ cO S n))
    (hbs : ∀ b ∈ bStarO S n, b ∈ σ.bStar) {Sb : Set Bd} (hSb : Sb ⊆ bStarO S n)
    (O : Fm →ₗ[ℂ] Fm) (hO : ∀ B B', unitBil hG S n ΩD U J σ B B' = pF S n B (O B')) (ν : Dat) :
    GammaS hG S n ΩD U J σ Sb ν = restrS S n Sb (projD hG (oldSeq S n)
      (chatT S n σ.Vref (ohat S n O (chat S n σ.Vref (restrS S n Sb ν))))) := by
  have hSbO : Sb ⊆ bO S n := fun b hb => Set.sdiff_subset (hSb hb)
  have hX : ∀ μ z, (μ, z) ∉ bStarO S n → formOfDataL S n Sb ν μ z = 0 := fun μ z h =>
    formOfDataL_of_not ν (b := (μ, z)) fun h' => h (hSb h')
  have hÂĈ : ohat S n O (chat S n σ.Vref (restrS S n Sb ν)) =
      liftFL S n (O (CmapL σ (formOfDataL S n Sb ν))) := by
    show liftFL S n (O (formOfDataL S n (bO S n)
      (liftFL S n (CmapV S n σ.Vref (formOfDataL S n (bO S n) (restrS S n Sb ν)))))) = _
    have hW : formOfDataL S n (bO S n) (liftFL S n (CmapV S n σ.Vref (formOfDataL S n (bO S n)
        (restrS S n Sb ν)))) = CmapV S n σ.Vref (formOfDataL S n (bO S n) (restrS S n Sb ν)) := by
      funext μ z
      rw [formOfDataL_liftFL hn]
      split_ifs with h
      · rfl
      · exact (CmapV_supp hn σ.Vref _ μ z h).symm
    rw [hW, ← formOfDataL_restrS hn hSbO]
    show _ = liftFL S n (O (σ.Cmap (formOfDataL S n Sb ν)))
    rw [Cmap_eq_CmapV_of σ hc hbs _ hX]
  funext c
  rw [gammaS_apply_gen S n hG ΩD U J σ Sb O hO, restrS_apply]
  split_ifs with h
  · rw [projD_apply, hÂĈ]
    congr 1
    have hb := h.choose_spec.1
    rw [cmapT_eq_chatT hn σ hc hbs _ (hSb hb), lbOf_eq h.choose_spec.2]
  · rfl

variable (S n) in
/-- `Embᵀ` for the pairings `⟨·, ·⟩` of the forms and of the data. -/
abbrev embT' : (LBond (oldSeq S n) → Mat) →ₗ[ℂ] Fm :=
  transpose (pF S n) (pairLB (oldSeq S n) N) (pF_nondegenerate S n) (embBL S n)

/-- **The form at `𝐉` with the operator at `0` plus `EmbᵀX Emb + curOpW`**, where `firstOp(𝐔, 𝐉) = firstOp(𝐔, 0) + X`
and the current term is `curW V w`. -/
theorem unitBil_eq_gen (ΩD : Set (Tor (ellT S.L S.mT))) (U : Config N (SequenceAverages.N0 (oldSeq S n)))
    (J : Form1 N (SequenceAverages.N0 (oldSeq S n))) {rM : ℝ}
    (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n) (X : Module.End ℂ Dat)
    (hX : ∀ ν, firstOp hG S n ΩD U J ν = firstOp hG S n ΩD U 0 ν + X ν) (V : Config N (nn (hS S) S.mT S.k n))
    (w : Dat) (hcur : ∀ B B', curBil hG S n ΩD U J σ B B' = curW S n V w B B') (B B' : Fm) :
    unitBil hG S n ΩD U J σ B B' = pF S n B ((formOp hG S n ΩD U σ.Vref +
      (embT' S n ∘ₗ X ∘ₗ embBL S n + curOpW S n V w)) B') := by
  have e1 : pF S n B (formOp hG S n ΩD U σ.Vref B') = unitBil hG S n ΩD U 0 σ B B' :=
    (unitBil_zero_eq hG S n ΩD U σ B B').symm
  have e2 : pF S n B (embT' S n (X (embBL S n B'))) = pairLB (oldSeq S n) N (embB S n B) (X (embB S n B')) := by
    rw [pairForm1_symm, transpose_spec, pairLB_symm]
    rfl
  have e0 : curBil hG S n ΩD U 0 σ B B' = 0 := by simp [curBil]
  rw [LinearMap.add_apply, LinearMap.add_apply, map_add, map_add, e1, LinearMap.comp_apply, LinearMap.comp_apply, e2,
    curOpW_spec, ← hcur, unitBil_eq_cur, unitBil_eq_cur, e0, hX, map_add]
  ring

/-- **`Ô` of `EmbᵀX Emb + curOpW` on the data**: `a_n³1_{𝖻(𝒪)}X(a_n^{-1}1_{𝖻(𝒪)}ν) + 𝒥_wν`. -/
theorem ohat_diff (hn : n < S.k) (X : Module.End ℂ Dat) (V : Config N (nn (hS S) S.mT S.k n)) (w : Dat) (ν : Dat) :
    ohat S n (embT' S n ∘ₗ X ∘ₗ embBL S n + curOpW S n V w) ν =
      (((sp S.L S.k n ^ 3 : ℝ) : ℂ)) • restrS S n (bO S n) (X ((((sp S.L S.k n : ℝ) : ℂ))⁻¹ •
        restrS S n (bO S n) ν)) + jop S n V w ν := by
  funext c
  show liftFL S n ((embT' S n ∘ₗ X ∘ₗ embBL S n + curOpW S n V w) (formOfDataL S n (bO S n) ν)) c = _
  rw [LinearMap.add_apply, map_add, Pi.add_apply, Pi.add_apply]
  congr 1
  change liftFL S n (embT S n (X (embB S n (formOfDataL S n (bO S n) ν)))) c = _
  rw [liftFL_embT hn, embB_formOfData hn]
  rfl

/-- **`Γ_S(𝐔, 𝐉) - Γ_S(𝐔, 0) = 1_SπĈᵀ(a_n²1_{𝖻(𝒪)}X1_{𝖻(𝒪)} + 𝒥_w)Ĉ1_S`** at a setting of the step with `c' = 𝖼(𝒪)`,
`𝖻^*(𝒪) ⊆ b'^*` and `V^{ref} = V`, for `S ⊆ 𝖻^*(𝒪)`, where `firstOp(𝐔, 𝐉) = firstOp(𝐔, 0) + X` with `X` linear and
the current term is `curW V w`. -/
theorem gammaS_diff (hn : n < S.k) (ΩD : Set (Tor (ellT S.L S.mT)))
    (U : Config N (SequenceAverages.N0 (oldSeq S n))) (J : Form1 N (SequenceAverages.N0 (oldSeq S n))) {rM : ℝ}
    (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n) (hc : σ.cset = Finset.univ.filter (· ∈ cO S n))
    (hbs : ∀ b ∈ bStarO S n, b ∈ σ.bStar) {Sb : Set Bd} (hSb : Sb ⊆ bStarO S n)
    (V : Config N (nn (hS S) S.mT S.k n)) (hV : σ.Vref = V) (X : Dat →L[ℂ] Dat)
    (hX : ∀ ν, firstOp hG S n ΩD U J ν = firstOp hG S n ΩD U 0 ν + X ν)
    (w : Dat) (hcur : ∀ B B', curBil hG S n ΩD U J σ B B' = curW S n V w B B') :
    GammaS hG S n ΩD U J σ Sb - GammaS hG S n ΩD U 0 σ Sb =
      ((restrS S n Sb).comp (projD hG (oldSeq S n))).comp
        (((chatT S n V).comp
          ((((((sp S.L S.k n) ^ 2 : ℝ) : ℂ) • restrS S n (bO S n)).comp (X.comp (restrS S n (bO S n))) +
            jop S n V w).comp (chat S n V))).comp (restrS S n Sb)) := by
  have hOJ := unitBil_eq_gen hG ΩD U J σ (X : Module.End ℂ Dat) hX V w hcur
  have hO0 : ∀ B B', unitBil hG S n ΩD U 0 σ B B' = pF S n B (formOp hG S n ΩD U σ.Vref B') :=
    unitBil_zero_eq hG S n ΩD U σ
  have ha : (((sp S.L S.k n : ℝ) : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.2 sp_pos'.ne'
  refine ContinuousLinearMap.ext fun ν => ?_
  rw [ContinuousLinearMap.sub_apply, gammaS_dat_gen hG hn ΩD U J σ hc hbs hSb _ hOJ,
    gammaS_dat_gen hG hn ΩD U 0 σ hc hbs hSb _ hO0, ← map_sub, ← map_sub, ← map_sub]
  have hsplit : ∀ y : Dat, ohat S n (formOp hG S n ΩD U σ.Vref + (embT' S n ∘ₗ (X : Module.End ℂ Dat) ∘ₗ
      embBL S n + curOpW S n V w)) y - ohat S n (formOp hG S n ΩD U σ.Vref) y =
      ohat S n (embT' S n ∘ₗ (X : Module.End ℂ Dat) ∘ₗ embBL S n + curOpW S n V w) y := fun y => by
    show liftFL S n ((formOp hG S n ΩD U σ.Vref + _) _) - liftFL S n (formOp hG S n ΩD U σ.Vref _) = _
    rw [LinearMap.add_apply, map_add, add_sub_cancel_left]
    rfl
  rw [hsplit, ohat_diff hn, hV]
  have hlin : (X : Module.End ℂ Dat) ((((sp S.L S.k n : ℝ) : ℂ))⁻¹ • restrS S n (bO S n) (chat S n V (restrS S n Sb ν))) =
      (((sp S.L S.k n : ℝ) : ℂ))⁻¹ • (X : Module.End ℂ Dat) (restrS S n (bO S n) (chat S n V (restrS S n Sb ν))) :=
    map_smul _ _ _
  rw [hlin, map_smul, smul_smul]
  have e : (((sp S.L S.k n ^ 3 : ℝ) : ℂ)) * (((sp S.L S.k n : ℝ) : ℂ))⁻¹ = (((sp S.L S.k n ^ 2 : ℝ) : ℂ)) := by
    push_cast
    field_simp
  rw [e]
  rfl

end WalkFamilies
end CoreLean

end
