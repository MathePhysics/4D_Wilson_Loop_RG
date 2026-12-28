module

public import CoreLean.UnitFormCompose
public import CoreLean.UnitFormFirstOp

@[expose] public section

/-! # `lem:unit-form-walks`, (UF6): the family of `Γ_S(𝐔, 0)`

BALABAN_CORE.tex, proof of `lem:unit-form-walks`, "(i)". At a pair whose shifted operator `Y + Σ𝒵` has the
left inverse `Inv` (on the walk sequence `T`, whose bonds of the layers are those of the old sequence),

`Â = a_n²1_{𝖻(𝒪)}Inv π1_{𝖻(𝒪)} + (𝒢 - 1_{𝖻(𝒪)})` (`ahat_split`, from `ahat_apply` and `firstOp_zero_eq_T`),

so that `Γ_S(𝐔, 0) = 1_Sπ Ĉᵀ(a_n²1_{𝖻(𝒪)}Inv π1_{𝖻(𝒪)} + 𝒢 - 1_{𝖻(𝒪)})Ĉ 1_S` (`gammaS_split`, with
`gammaS_zero_dat`). The family of `Γ_S(𝐔, 0)` is the family of the products of a term `𝒞^T_□`, a term of the union of
`a_n²1_{𝖻(𝒪)}𝒴'_κπ1_{𝖻(𝒪)}` and `𝒦^U_□`, and a term `𝒞^U_{□'}`, composed with `1_Sπ` at the left and `1_S` at the right
(`gamma_family`). -/

open scoped Matrix.Norms.L2Operator
open Filter Topology

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "logM" => fun W : Matˣ => LogM (W : Mat)

/-- **The first term of the form at `𝐉 = 0`, with the shifted operator of the walk sequence**:
`firstOp(𝐔, 0)ν = Inv(πν) - a_c^{-2}ν(c)` if `Inv` is a left inverse of `Y + Σ𝒵` on `T`; `T` has the bonds of the
layers, the configurations, and `Y` of the old sequence (`layerInverse_eq_shifted` on `T`). -/
theorem firstOp_zero_eq_T (S : SeqDom) {n : ℕ} (mw : ℕ) (hmw : mw ≤ (oldSeq S n).mM)
    (hC : RetainedBaseCells (oldSeq S n) mw) {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM}
    {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R} (m : ℝ)
    {ΩD : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))} (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD)
    [Fact (S.IsWide ΩD)]
    (U : Config N (SequenceAverages.N0 (oldSeq S n)))
    (hQ : ∀ (x : Form1 N (SequenceAverages.N0 (oldSeq S n))) (c : LBond (oldSeq S n)),
      Qseq (oldSeq S n) (fun _ => True) logM U
        (piF1 hG ((oldSeq S n).ef ⁻¹' ΩD) x) c ∈ G.lieC)
    (Inv : (LBond (walkSeq S n mw hmw hC) → Mat) →L[ℂ] (LBond (walkSeq S n mw hmw hC) → Mat))
    (hInv : IsInvOn (retainedLayerBonds (walkSeq S n mw hmw hC) ΩD)
      (yop (walkSeq S n mw hmw hC) hG ((walkSeq S n mw hmw hC).ef ⁻¹' ΩD) U + zsum hG m hD) Inv)
    (ν : LBond (oldSeq S n) → Mat) :
    firstOp hG S n ΩD U 0 ν =
      (show LBond (oldSeq S n) → Mat from Inv (projD hG (walkSeq S n mw hmw hC) ν)) -
        ConcretePairing.mulW (fun c : LBond (oldSeq S n) => (((c.ac : ℝ) : ℂ) ^ 2)⁻¹) ν := by
  change retainedLayerInverseL (S := oldSeq S n) hG ΩD U
    (dirichletG1 (S := oldSeq S n) hG ΩD U 0) ν - _ = _
  rw [dirichletG1_zero (S := oldSeq S n) (ΩD := ΩD) hG U]
  have h := layerInverse_eq_shifted (walkSeq S n mw hmw hC) hG m hD U hQ Inv hInv ν
  exact congrArg (· - ConcretePairing.mulW (fun c : LBond (oldSeq S n) => (((c.ac : ℝ) : ℂ) ^ 2)⁻¹) ν) h

/-- **`Â` at `𝐉 = 0`** (`eq:unit-form-zero`, the operator in the brackets):
`Âν = a_n²1_{𝖻(𝒪)}Inv(π1_{𝖻(𝒪)}ν) + (𝒢ν - 1_{𝖻(𝒪)}ν)`; at the bonds of `𝖻(𝒪)` the spacing is `a_n`, so that
`a_n³a_c^{-2}a_n^{-1} = 1`. -/
theorem ahat_split (S : SeqDom) {n : ℕ} (hn : n < S.k) (mw : ℕ) (hmw : mw ≤ (oldSeq S n).mM)
    (hC : RetainedBaseCells (oldSeq S n) mw) {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM}
    {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R} (m : ℝ)
    {ΩD : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))} (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD)
    [Fact (S.IsWide ΩD)]
    (U : Config N (SequenceAverages.N0 (oldSeq S n)))
    (hQ : ∀ (x : Form1 N (SequenceAverages.N0 (oldSeq S n))) (c : LBond (oldSeq S n)),
      Qseq (oldSeq S n) (fun _ => True) logM U
        (piF1 hG ((oldSeq S n).ef ⁻¹' ΩD) x) c ∈ G.lieC)
    (Inv : (LBond (walkSeq S n mw hmw hC) → Mat) →L[ℂ] (LBond (walkSeq S n mw hmw hC) → Mat))
    (hInv : IsInvOn (retainedLayerBonds (walkSeq S n mw hmw hC) ΩD)
      (yop (walkSeq S n mw hmw hC) hG ((walkSeq S n mw hmw hC).ef ⁻¹' ΩD) U + zsum hG m hD) Inv)
    (V : Config N (nn (hS S) S.mT S.k n)) (ν : LBond (oldSeq S n) → Mat) :
    ahat S n hG ΩD U V ν =
      (((((sp S.L S.k n) ^ 2 : ℝ) : ℂ) • restrS S n (bO S n)).comp
        (Inv.comp ((projD hG (walkSeq S n mw hmw hC)).comp (restrS S n (bO S n))))) ν +
      (ghat S n V - restrS S n (bO S n) :
        (LBond (oldSeq S n) → Mat) →L[ℂ] (LBond (oldSeq S n) → Mat)) ν := by
  refine (ahat_apply hG hn _ _ _ _).trans ?_
  rw [firstOp_zero_eq_T hG S mw hmw hC m hD U hQ Inv hInv]
  have ha : (((sp S.L S.k n : ℝ) : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.2 sp_pos'.ne'
  -- `Inv π` is linear
  have h1 : projD hG (walkSeq S n mw hmw hC) ((((sp S.L S.k n : ℝ) : ℂ))⁻¹ • restrS S n (bO S n) ν) =
      (((sp S.L S.k n : ℝ) : ℂ))⁻¹ • projD hG (walkSeq S n mw hmw hC) (restrS S n (bO S n) ν) := by
    exact (projD hG (walkSeq S n mw hmw hC)).map_smul _ (restrS S n (bO S n) ν)
  have hlin : Inv (projD hG (walkSeq S n mw hmw hC) ((((sp S.L S.k n : ℝ) : ℂ))⁻¹ • restrS S n (bO S n) ν)) =
      (((sp S.L S.k n : ℝ) : ℂ))⁻¹ • Inv (projD hG (walkSeq S n mw hmw hC) (restrS S n (bO S n) ν)) := by
    rw [h1]
    exact map_smul Inv _ _
  rw [hlin]
  funext c
  change (((sp S.L S.k n ^ 3 : ℝ) : ℂ)) • restrS S n (bO S n) (show LBond (oldSeq S n) → Mat from fun c' =>
      (((sp S.L S.k n : ℝ) : ℂ))⁻¹ • Inv (projD hG (walkSeq S n mw hmw hC) (restrS S n (bO S n) ν)) c' -
        (((c'.ac : ℝ) : ℂ) ^ 2)⁻¹ • ((((sp S.L S.k n : ℝ) : ℂ))⁻¹ • restrS S n (bO S n) ν c')) c +
      liftFL S n (g2op S n V (formOfDataL S n (bO S n) ν)) c =
    (((sp S.L S.k n ^ 2 : ℝ) : ℂ)) • restrS S n (bO S n)
      (fun c' : LBond (oldSeq S n) => Inv (projD hG (walkSeq S n mw hmw hC) (restrS S n (bO S n) ν)) c') c +
      (liftFL S n (g2op S n V (formOfDataL S n (bO S n) ν)) c - restrS S n (bO S n) ν c)
  by_cases hc : FromBO S n c
  · simp only [restrS_bO_apply, hc, if_true]
    rw [ac_of_fromBO hc]
    simp only [smul_sub, smul_smul]
    have e1 : (((sp S.L S.k n ^ 3 : ℝ) : ℂ)) * (((sp S.L S.k n : ℝ) : ℂ))⁻¹ = (((sp S.L S.k n ^ 2 : ℝ) : ℂ)) := by
      push_cast
      field_simp
    have e2 : (((sp S.L S.k n ^ 3 : ℝ) : ℂ)) * ((((sp S.L S.k n : ℝ) : ℂ) ^ 2)⁻¹ * (((sp S.L S.k n : ℝ) : ℂ))⁻¹) =
        1 := by
      push_cast
      field_simp
    rw [e1, e2, one_smul]
    abel
  · simp only [restrS_bO_apply, hc, if_false, smul_zero, zero_add, sub_zero]

/-- `Ĉᵀ` vanishes at the bonds of the layers which carry no bond of `𝖻(𝒪)`. -/
lemma chatT_of_not {S : SeqDom} {n : ℕ} (hn : n < S.k) (V : Config N (nn (hS S) S.mT S.k n))
    (μ : LBond (oldSeq S n) → Mat) {c : LBond (oldSeq S n)} (h : ¬ FromBO S n c) : chatT S n V μ c = 0 := by
  classical
  refine eq_of_ntr_mul fun Z => ?_
  have hz : formOfDataL S n (bO S n) (Pi.single c Z) = 0 := by
    funext ν z
    by_cases hO : (ν, z) ∈ bO S n
    · rw [formOfDataL_of_mem hn subset_rfl _ (b := (ν, z)) hO, Pi.single_eq_of_ne]
      · rfl
      · exact fun e => h (e ▸ ⟨(ν, z), hO, rfl⟩)
    · exact formOfDataL_of_not _ (b := (ν, z)) hO
  have hch : chat S n V (Pi.single c Z) = 0 :=
    (congrArg (fun B => liftFL S n (CmapVL S n V B)) hz).trans (by rw [map_zero, map_zero])
  rw [← wpair_single, wpair_symm, chatT_spec, hch, map_zero, Matrix.mul_zero]
  simp [ntr]

open scoped Classical in
/-- **`eq:unit-form-zero` as a product of operators** (`gammaS_zero_dat`, `ahat_split`):
`Γ_S(𝐔, 0) = (1_Sπ)(Ĉᵀ((a_n²1_{𝖻(𝒪)}Inv π1_{𝖻(𝒪)} + 𝒢 - 1_{𝖻(𝒪)})Ĉ))1_S`. -/
theorem gammaS_split (S : SeqDom) {n : ℕ} (hn : n < S.k) (mw : ℕ) (hmw : mw ≤ (oldSeq S n).mM)
    (hC : RetainedBaseCells (oldSeq S n) mw) {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM}
    {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R} (m : ℝ)
    {ΩD : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))} (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD)
    [Fact (S.IsWide ΩD)]
    (U : Config N (SequenceAverages.N0 (oldSeq S n)))
    (hQ : ∀ (x : Form1 N (SequenceAverages.N0 (oldSeq S n))) (c : LBond (oldSeq S n)),
      Qseq (oldSeq S n) (fun _ => True) logM U
        (piF1 hG ((oldSeq S n).ef ⁻¹' ΩD) x) c ∈ G.lieC)
    (Inv : (LBond (walkSeq S n mw hmw hC) → Mat) →L[ℂ] (LBond (walkSeq S n mw hmw hC) → Mat))
    (hInv : IsInvOn (retainedLayerBonds (walkSeq S n mw hmw hC) ΩD)
      (yop (walkSeq S n mw hmw hC) hG ((walkSeq S n mw hmw hC).ef ⁻¹' ΩD) U + zsum hG m hD) Inv)
    {rM : ℝ} (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n) (hc : σ.cset = Finset.univ.filter (· ∈ cO S n))
    (hbs : ∀ b ∈ bStarO S n, b ∈ σ.bStar) {Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n))}
    (hSb : Sb ⊆ bStarO S n) :
    GammaS hG S n ΩD U 0 σ Sb =
      ((restrS S n Sb).comp (projD hG (walkSeq S n mw hmw hC))).comp
        (((chatT S n σ.Vref).comp
          ((((((sp S.L S.k n) ^ 2 : ℝ) : ℂ) • restrS S n (bO S n)).comp
              (Inv.comp ((projD hG (walkSeq S n mw hmw hC)).comp (restrS S n (bO S n)))) +
            (ghat S n σ.Vref - restrS S n (bO S n))).comp (chat S n σ.Vref))).comp (restrS S n Sb)) := by
  refine ContinuousLinearMap.ext fun ν => ?_
  refine (gammaS_zero_dat hG hn _ U σ hc hbs hSb ν).trans ?_
  rw [ahat_split hG S hn mw hmw hC m hD U hQ Inv hInv σ.Vref]
  rfl

open scoped Classical in
/-- **The family of `Γ_S(𝐔, 0)`** (`lem:unit-form-walks`(i)): given the families of the terms `𝒞^T_□`, `𝒦^U_□`, `𝒞^U_□`
(`termCT_family`, `termKU_family`, `termCU_family`) and a family of the inverse of `Y + Σ𝒵` with the exponent `-2`
(`lem:block-inverse-walks`(iv)), all with the rate `δ`, the operators `1_Sπ𝒞^T_□𝒦_κ𝒞^U_{□'}1_S`, for the linked triples
of a term `𝒞^T_□`, a term `𝒦_κ` of the union of `a_n²1_{𝖻(𝒪)}𝒴'_κπ1_{𝖻(𝒪)}` (`inv_layer_family`) and `𝒦^U_□`, and a term
`𝒞^U_{□'}`, with the composed walks, form a family with the exponent `0` and the rate `δ/4` (`triple_family`;
`walkFamily_diag` with `‖1_SπX‖ ≤ (2 + √N)‖X‖`), which at every admissible pair at which the inverse family is an expansion
of a left inverse of `Y + Σ𝒵` is an expansion of `Γ_S(𝐔, 0)` (`gammaS_split`). -/
theorem gamma_family (S : SeqDom) {n : ℕ} (hn : n < S.k) (mw : ℕ) (hmw : mw ≤ (oldSeq S n).mM)
    (hC : RetainedBaseCells (oldSeq S n) mw) {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM}
    {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
    {ΩD : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))} (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD)
    [Fact (S.IsWide ΩD)] {RW : ℕ}
    (h28 : 28 ≤ (walkSeq S n mw hmw hC).L)
    (hsep : 27 * ((20 + 2 * RW) * (walkSeq S n mw hmw hC).L) ≤ (walkSeq S n mw hmw hC).R)
    (hRMT : 2 * ((walkSeq S n mw hmw hC).L : ℝ) ≤
      (((walkSeq S n mw hmw hC).R * (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM : ℕ) : ℝ))
    (hRM1 : (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R *
      (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM)
    {𝔔 : DomFamily (S := walkSeq S n mw hmw hC) (hM := hM) (hR := hR) (N := N)} {δ BT BK BU BI : ℝ} (hδ : 0 < δ)
    (hr1 : ((walkSeq S n mw hmw hC).toContSeq).r1 (1 / 4) δ ≤
      (((walkSeq S n mw hmw hC).R * (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM : ℕ) : ℝ))
    (hr2 : ((walkSeq S n mw hmw hC).toContSeq).r1 (1 / 4) (δ / 2) ≤
      (((walkSeq S n mw hmw hC).R * (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM : ℕ) : ℝ))
    -- the bonds of `𝖻(𝒪)` start in `Ω_D`
    (hbO : StepInDomain S n ΩD)
    (Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n))) {ωT ωK ωU : DCube hD → RWalk hD RW}
    (hT : IsWalkFamily G (dataKind (walkSeq S n mw hmw hC)) (dataKind (walkSeq S n mw hmw hC)) 𝔔 BT 0 δ ωT
      (fun _ => BT) (fun q Φ => (hMul (hsq hD q.1)).comp (chatT S n (RetainedUnit.Vq (hS S) S.mT S.k Φ.U n))))
    (hK : IsWalkFamily G (dataKind (walkSeq S n mw hmw hC)) (dataKind (walkSeq S n mw hmw hC)) 𝔔 BK 0 δ ωK
      (fun _ => BK) (fun q Φ => (hMul (hsq hD q.1)).comp
        (ghat S n (RetainedUnit.Vq (hS S) S.mT S.k Φ.U n) - restrS S n (bO S n))))
    (hU : IsWalkFamily G (dataKind (walkSeq S n mw hmw hC)) (dataKind (walkSeq S n mw hmw hC)) 𝔔 BU 0 δ ωU
      (fun _ => BU) (fun q Φ => (hMul (hsq hD q.1)).comp (chat S n (RetainedUnit.Vq (hS S) S.mT S.k Φ.U n))))
    {J : Type} {ωI : J → RWalk hD RW} {bI : J → ℝ}
    {KI : J → Quad (walkSeq S n mw hmw hC) N →
      (LBond (walkSeq S n mw hmw hC) → Mat) →L[ℂ] (LBond (walkSeq S n mw hmw hC) → Mat)}
    (hI : IsWalkFamily G (dataKind (walkSeq S n mw hmw hC)) (dataKind (walkSeq S n mw hmw hC)) 𝔔 BI (-2) δ ωI bI KI) :
    let KM := Sum.elim (fun (j : J) (Φ : Quad (walkSeq S n mw hmw hC) N) =>
        ((((sp S.L S.k n) ^ 2 : ℝ) : ℂ) • restrS S n (bO S n)).comp
          ((KI j Φ).comp ((projD hG (walkSeq S n mw hmw hC)).comp (restrS S n (bO S n)))))
      (fun (q : DCube hD) (Φ : Quad (walkSeq S n mw hmw hC) N) => (hMul (hsq hD q.1)).comp
        (ghat S n (RetainedUnit.Vq (hS S) S.mT S.k Φ.U n) - restrS S n (bO S n)))
    let C := (2 + Real.sqrt N) * 1 *
      (((walkSeq S n mw hmw hC).toContSeq).c1 (1 / 4) (δ / 2) * countN2 (walkSeq S n mw hmw hC).L RW * BT *
        (((walkSeq S n mw hmw hC).toContSeq).c1 (1 / 4) δ * countN2 (walkSeq S n mw hmw hC).L RW *
          ((S.L : ℝ) ^ 2 * (2 + Real.sqrt N) * BI + BK) * BU))
    -- the family: the products `𝒞^T_□·𝒦_ι·𝒞^U_□'` along the linked triples
    let I := ProdIdx ωT (prodW (Sum.elim ωI ωK) ωU)
    let ω := prodW ωT (prodW (Sum.elim ωI ωK) ωU)
    let fT := fun ι : I => ι.1.1
    let fM := fun ι : I => ι.1.2.1.1
    let fU := fun ι : I => ι.1.2.1.2
    ∃ b : I → ℝ,
      (∀ ι, (ω ι).cubes = (ωT (fT ι)).cubes ++ ((Sum.elim ωI ωK (fM ι)).cubes ++ (ωU (fU ι)).cubes)) ∧
      IsWalkFamily G (dataKind (walkSeq S n mw hmw hC)) (dataKind (walkSeq S n mw hmw hC)) 𝔔 C 0 (δ / 2 / 2) ω b
        (fun ι Φ => ((restrS S n Sb).comp (projD hG (walkSeq S n mw hmw hC))).comp
          ((((hMul (hsq hD (fT ι).1)).comp (chatT S n (RetainedUnit.Vq (hS S) S.mT S.k Φ.U n))).comp
            ((KM (fM ι) Φ).comp ((hMul (hsq hD (fU ι).1)).comp
              (chat S n (RetainedUnit.Vq (hS S) S.mT S.k Φ.U n))))).comp (restrS S n Sb))) ∧
      ∀ (m : ℝ) (Φ : Quad (walkSeq S n mw hmw hC) N), Admissible hD RW 𝔔 Set.univ Φ →
        ∀ Inv : (LBond (walkSeq S n mw hmw hC) → Mat) →L[ℂ] (LBond (walkSeq S n mw hmw hC) → Mat),
        IsInvOn (retainedLayerBonds (walkSeq S n mw hmw hC) ΩD)
          (yop (walkSeq S n mw hmw hC) hG ((walkSeq S n mw hmw hC).ef ⁻¹' ΩD) Φ.U + zsum hG m hD) Inv →
        IsWalkExpansion KI Φ Inv →
        (∀ (x : Form1 N (SequenceAverages.N0 (oldSeq S n))) (c : LBond (oldSeq S n)),
          Qseq (oldSeq S n) (fun _ => True) logM Φ.U
            (piF1 hG ((oldSeq S n).ef ⁻¹' ΩD) x) c ∈
              G.lieC) →
        ∀ {rM : ℝ} (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n),
        σ.Vref = RetainedUnit.Vq (hS S) S.mT S.k Φ.U n → σ.cset = Finset.univ.filter (· ∈ cO S n) →
        (∀ b ∈ bStarO S n, b ∈ σ.bStar) → Sb ⊆ bStarO S n →
        IsWalkExpansion
          (fun (ι : I) (Φ' : Quad (walkSeq S n mw hmw hC) N) =>
            ((restrS S n Sb).comp (projD hG (walkSeq S n mw hmw hC))).comp
            ((((hMul (hsq hD (fT ι).1)).comp (chatT S n (RetainedUnit.Vq (hS S) S.mT S.k Φ'.U n))).comp
              ((KM (fM ι) Φ').comp ((hMul (hsq hD (fU ι).1)).comp
                (chat S n (RetainedUnit.Vq (hS S) S.mT S.k Φ'.U n))))).comp (restrS S n Sb)))
          Φ (GammaS hG S n ΩD Φ.U 0 σ Sb) := by
  intro KM C I ω fT fM fU
  have hIn := inv_layer_family hG S mw hmw hC hRMT hRM1 hI
  have hMid := hIn.sumElim hK
  obtain ⟨b, hcub, hfam, hexp⟩ := triple_family G h28 hsep hδ hr1 hr2 hT hMid hU
  have hpi : (0 : ℝ) ≤ 2 + Real.sqrt N := by positivity
  have hp0 : piProj hG (0 : Mat) = 0 := by simpa using proj_smul hG 0 (0 : Mat)
  have restrS_apply' : ∀ (f : LBond (walkSeq S n mw hmw hC) → Mat) (c : LBond (walkSeq S n mw hmw hC)),
      restrS S n Sb f c = if ∃ b ∈ Sb,
        ((n, levelPoint S n b.2, b.1) : ℕ × Tor (ellT S.L S.mT) × Fin 4) = c.1 then f c else 0 :=
    fun f c => WalkFamilies.restrS_apply (S := S) (n := n) Sb f c
  have hdiag := walkFamily_diag hfam ((restrS S n Sb).comp (projD hG (walkSeq S n mw hmw hC))) (restrS S n Sb)
    hpi zero_le_one 0 ?_ ?_ ?_ ?_ ?_
  · refine ⟨_, hcub, hdiag, ?_⟩
    intro m Φ hΦ Inv hInv hIexp hQ rM σ hV hc hbs hSb
    -- a bond of the layers with the base point outside `Ω_D` carries no bond of `𝖻(𝒪)`
    have hoff : ∀ c : LBond (walkSeq S n mw hmw hC), (walkSeq S n mw hmw hC).ef (WalkFamilies.cm c) ∉ ΩD → ¬ FromBO S n c := by
      rintro c hc' ⟨b, hb, hbc⟩
      refine hc' ?_
      have e : (walkSeq S n mw hmw hC).ef (WalkFamilies.cm c) = c.1.2.1 := LayerBump.ef_initialFine _ c
      rw [e, ← congrArg (fun p => p.2.1) hbc]
      exact (hbO b hb).1
    have hTe := hsq_expansion hD (fun Φ' : Quad (walkSeq S n mw hmw hC) N =>
      chatT S n (RetainedUnit.Vq (hS S) S.mT S.k Φ'.U n)) Φ fun f c hc' => chatT_of_not hn _ f (hoff c hc')
    have hUe := hsq_expansion hD (fun Φ' : Quad (walkSeq S n mw hmw hC) N =>
      chat S n (RetainedUnit.Vq (hS S) S.mT S.k Φ'.U n)) Φ fun f c hc' => liftFL_of_not (hoff c hc') _
    have hKz : ∀ (V : Config N (nn (hS S) S.mT S.k n)) (f : LBond (oldSeq S n) → Mat) (c : LBond (oldSeq S n)),
        ¬ FromBO S n c → (ghat S n V - restrS S n (bO S n) :
          (LBond (oldSeq S n) → Mat) →L[ℂ] (LBond (oldSeq S n) → Mat)) f c = 0 := fun V f c hc' => by
      have h1 : ghat S n V f c = 0 := liftFL_of_not hc' _
      have h2 : restrS S n (bO S n) f c = 0 := (restrS_bO_apply f c).trans (if_neg hc')
      exact (congrArg₂ (fun a b : Mat => a - b) h1 h2).trans (sub_zero 0)
    have hKe := hsq_expansion hD (fun Φ' : Quad (walkSeq S n mw hmw hC) N =>
      ghat S n (RetainedUnit.Vq (hS S) S.mT S.k Φ'.U n) - restrS S n (bO S n)) Φ fun f c hc' =>
        hKz _ f c (hoff c hc')
    have hIe := walkExpansion_diag hIexp ((((sp S.L S.k n) ^ 2 : ℝ) : ℂ) • restrS S n (bO S n))
      ((projD hG (walkSeq S n mw hmw hC)).comp (restrS S n (bO S n)))
    have h3 := hexp Φ _ _ _ hΦ hTe (IsWalkExpansion.sum hIe hKe) hUe
    have h4 := walkExpansion_diag h3 ((restrS S n Sb).comp (projD hG (walkSeq S n mw hmw hC))) (restrS S n Sb)
    rw [gammaS_split hG S hn mw hmw hC m hD Φ.U hQ Inv hInv σ hc hbs hSb, hV]
    exact h4
  · -- the left factor `1_Sπ`: `‖πX‖ ≤ (2 + √N)‖X‖`
    intro g c
    rw [zpow_zero, mul_one]
    show ‖restrS S n Sb (projD hG (walkSeq S n mw hmw hC) g) c‖ ≤ _
    rw [restrS_apply']
    split_ifs
    · exact norm_piProj_le hG (g c)
    · rw [norm_zero]
      positivity
  · -- the right factor `1_S`
    intro f c
    show ‖restrS S n Sb f c‖ ≤ 1 * ‖f c‖
    rw [restrS_apply', one_mul]
    split_ifs
    · exact le_rfl
    · rw [norm_zero]
      exact norm_nonneg _
  · intro X f
    funext c
    show restrS S n Sb ((dataKind (walkSeq S n mw hmw hC)).rest X f) c =
      if LayerBump.initialFine (walkSeq S n mw hmw hC) c ∈ X then restrS S n Sb f c else 0
    rw [restrS_apply', restrS_apply']
    show (if _ then (if LayerBump.initialFine (walkSeq S n mw hmw hC) c ∈ X then f c else 0) else 0) = _
    split_ifs <;> rfl
  · intro u hu g
    funext c
    show restrS S n Sb (projD hG (walkSeq S n mw hmw hC) ((dataKind (walkSeq S n mw hmw hC)).act u g)) c =
      Ad (u (LayerBump.initialFine (walkSeq S n mw hmw hC) c))
        (restrS S n Sb (projD hG (walkSeq S n mw hmw hC) g) c)
    rw [restrS_apply', restrS_apply']
    split_ifs
    · exact piProj_Ad hG (hu _) _
    · simp [Ad]
  · intro u hu f
    funext c
    show restrS S n Sb ((dataKind (walkSeq S n mw hmw hC)).act u f) c =
      Ad (u (LayerBump.initialFine (walkSeq S n mw hmw hC) c)) (restrS S n Sb f c)
    rw [restrS_apply', restrS_apply']
    split_ifs
    · rfl
    · simp [Ad]

omit [NeZero N] in
/-- `1_S1_S = 1_S`. -/
lemma restrS_idem (S : SeqDom) (n : ℕ) (Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n))) :
    (restrS (N := N) S n Sb).comp (restrS S n Sb) = restrS S n Sb := by
  refine ContinuousLinearMap.ext fun ν => funext fun c => ?_
  rw [ContinuousLinearMap.comp_apply]
  simp only [restrS_apply]
  split_ifs <;> rfl

end WalkFamilies
end CoreLean

end
