module

public import CoreLean.USB

@[expose] public section

/-! # `lem:unit-second-entry`, US9b: `Γ_S(𝐔, 𝐉) - Γ_S(𝐔, 0)` as the operator of the triple product

BALABAN_CORE.tex, proof of `lem:unit-second-entry`, (ii): "By `eq:unit-form` and `eq:unit-form-zero`,
`Γ_S(𝐔, 𝐉) - Γ_S(𝐔, 0) = 1_SC^TδK C1_S` with `δK := a_n²1_{𝖻(𝒪)}((QG₁Q^*)^{-1} - Y^{-1})1_{𝖻(𝒪)} + 𝒥`, where `𝒥` is
the operator of the term of the current". With `Inv₁` a left inverse of `QG₁Q^* + Σ𝒵` and `Inv₀` one of `Y + Σ𝒵`,
the first operator of `eq:unit-form` is `Inv₁π - 𝖺` at `𝐉` (`layerInverse_eq_shifted_cinv`, the operator `G₁` being
the compressed inverse of `Δ_𝖺 - Δ'_π - Δ^{(2)}_π`) and `Inv₀π - 𝖺` at `0` (`firstOp_zero_eq_T`), so that
`X = (Inv₁ - Inv₀)π`; and the current term is `curW V w` with `w = Inv₁QG₁𝐉` (`h1_current`, `hmap_eq_hmapV`), so that
`gammaS_diff` applies.
* `firstOp_diff_T`, `curBil_eq_curW_T`, `gammaS_diff_T`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge

open scoped Classical

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "logM" => fun W : Matˣ => LogM (W : Mat)

variable {S : SeqDom} {n : ℕ} (mw : ℕ) (hmw : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)

local notation "T" => walkSeq S n mw hmw hC
local notation "DT" => SeqDom.ef (walkSeq S n mw hmw hC) ⁻¹' (Set.univ : Set (Tor (ellT (SeqDom.L (walkSeq S n mw hmw hC))
  (SeqDom.mT (walkSeq S n mw hmw hC)))))
local notation "Dat" => (LBond (walkSeq S n mw hmw hC) → Mat)

/-- **The first operator of `eq:unit-form` at `𝐉` and at `0`**: `firstOp(𝐔, 𝐉) = firstOp(𝐔, 0) + (Inv₁ - Inv₀)π`. -/
theorem firstOp_diff_T {hM : 12 ≤ (T).L ^ (T).mM} {hR : 12 * (T).L ≤ (T).R} (m : ℝ)
    (hD : GridDirichlet T hM hR (Set.univ : Set (Tor (ellT (T).L (T).mT)))) (Φ : Quad T N)
    (hd : dirichletG1 hG Set.univ Φ.U Φ.J = g1D hG DT Φ)
    (hQ : ∀ (x : Form1 N (SequenceAverages.N0 T)) (c : LBond T),
      Qseq T (fun _ => True) logM Φ.U (piF1 hG DT x) c ∈ G.lieC)
    (Inv₁ Inv₀ : Dat →L[ℂ] Dat)
    (h₁ : Inv₁.comp (LinearMap.toContinuousLinearMap (Qseq T (fun _ => True) logM Φ.U ∘ₗ g1D hG DT Φ ∘ₗ
      QseqStar T (fun _ => True) logM Φ.U) + zsum hG m hD) = ContinuousLinearMap.id ℂ _)
    (h₀ : Inv₀.comp (yop T hG DT Φ.U + zsum hG m hD) = ContinuousLinearMap.id ℂ _) (ν : LBond (oldSeq S n) → Mat) :
    firstOp hG S n (Set.univ : Set (Tor (ellT S.L S.mT))) Φ.U Φ.J ν =
      firstOp hG S n (Set.univ : Set (Tor (ellT S.L S.mT))) Φ.U 0 ν +
        (show LBond (oldSeq S n) → Mat from ((Inv₁ - Inv₀).comp (projD hG T)) ν) := by
  have e1 : firstOp hG S n (Set.univ : Set (Tor (ellT S.L S.mT))) Φ.U Φ.J ν =
      (show LBond (oldSeq S n) → Mat from Inv₁ (projD hG T ν)) -
        ConcretePairing.mulW (fun c : LBond (oldSeq S n) => (((c.ac : ℝ) : ℂ) ^ 2)⁻¹) ν := by
    show (retainedLayerInverseL (S := oldSeq S n) hG (Set.univ : Set (Tor (ellT (oldSeq S n).L (oldSeq S n).mT)))
      Φ.U (dirichletG1 (S := oldSeq S n) hG (Set.univ : Set (Tor (ellT (oldSeq S n).L (oldSeq S n).mT))) Φ.U Φ.J) -
        ConcretePairing.mulW (fun c : LBond (oldSeq S n) => (((c.ac : ℝ) : ℂ) ^ 2)⁻¹) :
          Module.End ℂ (LBond (oldSeq S n) → Mat)) ν = _
    rw [LinearMap.sub_apply, ← bridge_G1 hG mw hmw hC Φ.U Φ.J, hd]
    exact congrArg (· - ConcretePairing.mulW (fun c : LBond (oldSeq S n) => (((c.ac : ℝ) : ℂ) ^ 2)⁻¹) ν)
      (layerInverse_eq_shifted_cinv (S := T) (hG := hG)
        (X := DeltaAD T hG (fun _ => True) (fun W => LogM (W : Mat)) Φ.U 1 DT (PairConcrete.aC_ne T) - deltaPiD hG DT Φ -
          pcalTD hG DT Φ ∘ₗ delta2D hG DT Φ ∘ₗ pcalD hG DT Φ)
        (m := m) (hD := hD) (U := Φ.U) (hQ := hQ) (Inv := Inv₁) (hInv := h₁) (ν := ν))
  have e0 := firstOp_zero_eq_T hG S mw hmw hC m hD Φ.U hQ Inv₀ h₀ ν
  rw [e1, e0]
  funext c
  exact (show ∀ a b m : Mat, a - m = (b - m) + (a - b) from fun a b m => by abel) _ _ _

/-- **The current term is `curW V w` with `w = Inv₁QG₁𝐉`.** -/
theorem curBil_eq_curW_T (Φ : Quad T N)
    (hd : dirichletG1 hG Set.univ Φ.U Φ.J = g1D hG DT Φ)
    (hQ : ∀ (x : Form1 N (SequenceAverages.N0 T)) (c : LBond T),
      Qseq T (fun _ => True) logM Φ.U (piF1 hG DT x) c ∈ G.lieC)
    (Inv₁ : Dat →L[ℂ] Dat) (hl : ∀ ν, retainedLayerInverseL hG Set.univ Φ.U (g1D hG DT Φ) ν = Inv₁ (projD hG T ν))
    (hc : cinv (piFun hG (LBond T)) (Qseq T (fun _ => True) logM Φ.U ∘ₗ g1D hG DT Φ ∘ₗ
      QseqStar T (fun _ => True) logM Φ.U) = (Inv₁ : Dat →ₗ[ℂ] Dat) * piFun hG (LBond T))
    {rM : ℝ} (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n) (hcs : σ.cset = Finset.univ.filter (· ∈ cO S n))
    (B B' : Form1 N (nn (hS S) S.mT S.k n)) :
    curBil hG S n (Set.univ : Set (Tor (ellT S.L S.mT))) Φ.U Φ.J σ B B' =
      curW S n σ.Vref (Inv₁ (Qseq T (fun _ => True) logM Φ.U (g1D hG DT Φ Φ.J))) B B' := by
  show -(2 * ConcretePairing.pairForm1 (PairConcrete.aC (oldSeq S n))
      (WalkLocal.dirichletH1 (S := oldSeq S n) hG (Set.univ : Set (Tor (ellT (oldSeq S n).L (oldSeq S n).mT)))
        Φ.U Φ.J (embB S n (σ.hmap fun c => Ct2bil σ.Vref B B' (RetainedUnit.cm (hS S) S.mT S.k n c) c.1 (hS S)))) Φ.J) = _
  rw [hmap_eq_hmapV σ hcs, ← bridge_H1 hG mw hmw hC Φ.U Φ.J]
  have h := h1_current (S := T) hG Φ hd Inv₁ hl hc hQ
    (embB S n (hmapV S n σ.Vref fun c => Ct2bil σ.Vref B B' (RetainedUnit.cm (hS S) S.mT S.k n c) c.1 (hS S)))
  exact congrArg (fun z => -(2 * z)) h


/-- **`Γ_S(𝐔, 𝐉) - Γ_S(𝐔, 0) = 1_SπĈ^T(a_n²1_{𝖻(𝒪)}(Inv₁ - Inv₀)π1_{𝖻(𝒪)} + 𝒥_w)Ĉ1_S`**, `w = Inv₁QG₁𝐉`, at the
setting `σ` with `V^{ref} = Mⁿ(𝐔)`, `c' = 𝖼(𝒪)`, `𝖻^*(𝒪) ⊆ b'^*`, for `S ⊆ 𝖻^*(𝒪)`. -/
theorem gammaS_diff_T (hn : n < S.k) {hM : 12 ≤ (T).L ^ (T).mM} {hR : 12 * (T).L ≤ (T).R} (m : ℝ)
    (hD : GridDirichlet T hM hR (Set.univ : Set (Tor (ellT (T).L (T).mT)))) (Φ : Quad T N)
    (hd : dirichletG1 hG Set.univ Φ.U Φ.J = g1D hG DT Φ)
    (hQ : ∀ (x : Form1 N (SequenceAverages.N0 T)) (c : LBond T),
      Qseq T (fun _ => True) logM Φ.U (piF1 hG DT x) c ∈ G.lieC)
    (Inv₁ Inv₀ : Dat →L[ℂ] Dat)
    (h₁ : Inv₁.comp (LinearMap.toContinuousLinearMap (Qseq T (fun _ => True) logM Φ.U ∘ₗ g1D hG DT Φ ∘ₗ
      QseqStar T (fun _ => True) logM Φ.U) + zsum hG m hD) = ContinuousLinearMap.id ℂ _)
    (h₀ : Inv₀.comp (yop T hG DT Φ.U + zsum hG m hD) = ContinuousLinearMap.id ℂ _)
    (hc : cinv (piFun hG (LBond T)) (Qseq T (fun _ => True) logM Φ.U ∘ₗ g1D hG DT Φ ∘ₗ
      QseqStar T (fun _ => True) logM Φ.U) = (Inv₁ : Dat →ₗ[ℂ] Dat) * piFun hG (LBond T))
    {rM : ℝ} (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n)
    (hV : σ.Vref = RetainedUnit.Vq (hS S) S.mT S.k Φ.U n) (hcs : σ.cset = Finset.univ.filter (· ∈ cO S n))
    (hbs : ∀ b ∈ bStarO S n, b ∈ σ.bStar) {Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n))}
    (hSb : Sb ⊆ bStarO S n) :
    GammaS hG S n (Set.univ : Set (Tor (ellT S.L S.mT))) Φ.U Φ.J σ Sb -
        GammaS hG S n (Set.univ : Set (Tor (ellT S.L S.mT))) Φ.U 0 σ Sb =
      ((restrS S n Sb).comp (projD hG T)).comp
        (((chatT S n (RetainedUnit.Vq (hS S) S.mT S.k Φ.U n)).comp
          (((show (LBond (oldSeq S n) → Mat) →L[ℂ] (LBond (oldSeq S n) → Mat) from
              (((((sp S.L S.k n) ^ 2 : ℝ) : ℂ) • restrS S n (bO S n)).comp
                ((Inv₁ - Inv₀).comp ((projD hG T).comp (restrS S n (bO S n)))))) +
            jop S n (RetainedUnit.Vq (hS S) S.mT S.k Φ.U n)
              (Inv₁ (Qseq T (fun _ => True) logM Φ.U (g1D hG DT Φ Φ.J)))).comp
            (chat S n (RetainedUnit.Vq (hS S) S.mT S.k Φ.U n)))).comp (restrS S n Sb)) := by
  have hl : ∀ ν, retainedLayerInverseL hG Set.univ Φ.U (g1D hG DT Φ) ν = Inv₁ (projD hG T ν) := fun ν =>
    layerInverse_eq_shifted_cinv (S := T) (hG := hG)
      (X := DeltaAD T hG (fun _ => True) (fun W => LogM (W : Mat)) Φ.U 1 DT (PairConcrete.aC_ne T) -
        deltaPiD hG DT Φ - pcalTD hG DT Φ ∘ₗ delta2D hG DT Φ ∘ₗ pcalD hG DT Φ)
      (m := m) (hD := hD) (U := Φ.U) (hQ := hQ) (Inv := Inv₁) (hInv := h₁) (ν := ν)
  have hX := firstOp_diff_T hG mw hmw hC m hD Φ hd hQ Inv₁ Inv₀ h₁ h₀
  have hcur : ∀ B B', curBil hG S n (Set.univ : Set (Tor (ellT S.L S.mT))) Φ.U Φ.J σ B B' =
      curW S n (RetainedUnit.Vq (hS S) S.mT S.k Φ.U n)
        (Inv₁ (Qseq T (fun _ => True) logM Φ.U (g1D hG DT Φ Φ.J))) B B' := fun B B' => by
    rw [curBil_eq_curW_T hG mw hmw hC Φ hd hQ Inv₁ hl hc σ hcs B B', hV]
  exact gammaS_diff hG hn (Set.univ : Set (Tor (ellT S.L S.mT))) Φ.U Φ.J σ hcs hbs hSb
    (RetainedUnit.Vq (hS S) S.mT S.k Φ.U n) hV ((Inv₁ - Inv₀).comp (projD hG T)) hX _ hcur

end WalkFamilies
end CoreLean

end
