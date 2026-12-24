module

public import CoreLean.ScalarWalkExpansionStatementT
public import CoreLean.GridSupD

@[expose] public section

/-! # The families of `lem:scalar-walk-expansion` under grid maps

The walks of `G'` (`a₀²G'_ω`) are the family `fac·𝒟G'_ω` with `𝒟` the identity, and the transposed walks
(`(0, a₀G'^T_ωD^*_μ, 0)`) are the family `fac·G'^T_ω𝒟'` with `𝒟' = D^*_μ`, followed by the embedding into the sources.
`FamTransport.congr` replaces the terms of two families by equal ones; the forms are transported componentwise. -/

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies WalkBridge PartitionUnity WalkLocal RetainedUnit LatticePaths SmallFieldDecay
  CompressedInverse

section Congr

variable {N n : ℕ} {T T' : SeqDom} {hM : 12 ≤ T.L ^ T.mM} {hR : 12 * T.L ≤ T.R} {hM' : 12 ≤ T'.L ^ T'.mM}
  {hR' : 12 * T'.L ≤ T'.R} {X : Set (Site (SequenceAverages.N0 T))}
  {ΩD : Set (Tor (ellT T.L T.mT))} {ΩD' : Set (Tor (ellT T'.L T'.mT))} {RW : ℕ}
  {hD : GridDirichlet T hM hR ΩD} {hD' : GridDirichlet T' hM' hR' ΩD'}
  {τ : GridMap T T' n X} {hk : T'.k = T.k} {E₁ E₂ E₁' E₂' : Type*} [NormedAddCommGroup E₁]
  [NormedSpace ℂ E₁] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [NormedAddCommGroup E₁'] [NormedSpace ℂ E₁']
  [NormedAddCommGroup E₂'] [NormedSpace ℂ E₂'] {T₁ : E₁ → E₁'} {T₂ : E₂ → E₂'}
  {𝔔 : DomFamily (S := T) (hM := hM) (hR := hR) (N := N)}
  {supp : RWalk hD RW → Set (Site (SequenceAverages.N0 T))} {supp' : RWalk hD' RW → Set (Site (SequenceAverages.N0 T'))}

/-- **Equal terms**: the relation passes to families with the same terms. -/
theorem FamTransport.congr {I I' : Type*} {ω : I → RWalk hD RW} {K K₂ : I → Quad T N → E₁ →L[ℂ] E₂}
    {ω' : I' → RWalk hD' RW} {K' K₂' : I' → Quad T' N → E₁' →L[ℂ] E₂'}
    (h : FamTransport τ hk T₁ T₂ 𝔔 supp supp' ω K ω' K') (hK : ∀ ι Φ, K₂ ι Φ = K ι Φ)
    (hK' : ∀ ι Φ, K₂' ι Φ = K' ι Φ) : FamTransport τ hk T₁ T₂ 𝔔 supp supp' ω K₂ ω' K₂' := by
  obtain ⟨e, he⟩ := h
  exact ⟨e, fun ι => ⟨(he ι).1, fun Φ Φ' hΦ hE f => by rw [hK, hK']; exact (he ι).2 Φ Φ' hΦ hE f⟩⟩

end Congr

variable {N : ℕ}

lemma permSel_none (σ : Equiv.Perm (Fin 4)) : permSel σ none = none := rfl

lemma permSel_some (σ : Equiv.Perm (Fin 4)) (b : Bool) (μ : Fin 4) : permSel σ (some (b, μ)) = some (b, σ μ) := rfl

/-- The factor of the identity: `a₀²`. -/
lemma supFac_none (S : SeqDom) (U : Config N (SequenceAverages.N0 S))
    (W : Module.End ℂ (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ)) :
    supFac S none • (diffSel U none * W) = (((SequenceAverages.a0 S : ℝ) : ℂ)) ^ 2 • W := by
  rw [show supFac S none = (((SequenceAverages.a0 S : ℝ) : ℂ)) ^ 2 by simp [supFac],
    show diffSel U none = 1 from rfl, one_mul]

/-- The factor of `D^*_μ`: `a₀`, and `DbwM = DbwL`. -/
lemma supFac_bw [NeZero N] (S : SeqDom) (U : Config N (SequenceAverages.N0 S)) (μ : Fin 4)
    (W : Module.End ℂ (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ)) :
    supFac S (some (true, μ)) • (W * diffSel U (some (true, μ))) =
      ((SequenceAverages.a0 S : ℝ) : ℂ) • W * DbwL S U μ := by
  have hd : diffSel U (some (true, μ)) = DbwL S U μ := LinearMap.ext fun f => funext fun x => (DbwL_apply S U μ f x).symm
  rw [show supFac S (some (true, μ)) = ((SequenceAverages.a0 S : ℝ) : ℂ) by simp [supFac], hd,
    smul_mul_assoc]

/-- **The transport of the sources** `(K, ψ, p)` on `Y`, the component of the directions `μ, ν` to that of `σ(μ), σ(ν)`. -/
def GridMap.transportSrc {T T' : SeqDom} {n : ℕ} {X : Set (Site (SequenceAverages.N0 T))} (τ : GridMap T T' n X)
    (Y : Set (Site (SequenceAverages.N0 T)))
    (p : Form2 N (SequenceAverages.N0 T) × ((Site (SequenceAverages.N0 T) → Matrix (Fin N) (Fin N) ℂ) ×
      Form1 N (SequenceAverages.N0 T))) :
    Form2 N (SequenceAverages.N0 T') × ((Site (SequenceAverages.N0 T') → Matrix (Fin N) (Fin N) ℂ) ×
      Form1 N (SequenceAverages.N0 T')) :=
  (fun μ ν => τ.transportL Y (p.1 (τ.σ.symm μ) (τ.σ.symm ν)),
    (τ.transportL Y p.2.1, fun μ => τ.transportL Y (p.2.2 (τ.σ.symm μ))))

namespace WGrid

open scoped Matrix.Norms.L2Operator

variable (G : WGrid)

/-- **`eq:walk-locality` for the walks of `G'`** (`lem:scalar-walk-expansion`(i)): the terms `a₀²G'_ω`. -/
theorem famTransport_scalarI [NeZero N] (𝔔 : DomFamily (S := G.T) (hM := G.hM) (hR := G.hR) (N := N))
    (RW : ℕ) :
    FamTransport G.τ G.hk (fun f => G.τ.transportL (N := N) G.X f) (fun f => G.τ.transportL (N := N) G.X f) 𝔔
      (fun ω => ω.X) (fun ω => ω.X) (G.ωD RW)
      (fun j Φ => LinearMap.toContinuousLinearMap ((((SequenceAverages.a0 G.T : ℝ) : ℂ)) ^ 2 •
        WalksG.walkTerm (DeltaS G.T.toDomSeq Φ.U (SFBounds.Wf G.T Φ.U)) (hCDir (N := N) _ G.hM G.hR G.hD)
          (fun r => cinv (piD (scalarCubeDir G.hM G.hR G.hme G.heM G.hD r))
            (scalarCubeOp G.hM G.hR G.hme G.heM G.hD Φ.U r)) j.1.1 j.1.2))
      (G.ωD' RW)
      (fun j Φ => LinearMap.toContinuousLinearMap ((((SequenceAverages.a0 G.T' : ℝ) : ℂ)) ^ 2 •
        WalksG.walkTerm (DeltaS G.T'.toDomSeq Φ.U (SFBounds.Wf G.T' Φ.U)) (hCDir (N := N) _ G.hM' G.hR' G.hD')
          (fun r => cinv (piD (scalarCubeDir G.hM' G.hR' G.hme G.heM' G.hD' r))
            (scalarCubeOp G.hM' G.hR' G.hme G.heM' G.hD' Φ.U r)) j.1.1 j.1.2)) :=
  (G.famTransport_supD 𝔔 RW none).congr (fun _ Φ => by rw [supFac_none])
    (fun _ Φ => by rw [permSel_none, supFac_none])

/-- **`eq:walk-locality` for the transposed walks** (`lem:scalar-walk-expansion`(ii)): the terms
`(0, a₀G'^T_ωD^*_μ, 0)`, the direction `μ` going to `σ(μ)`. -/
theorem famTransport_scalarII [NeZero N] (𝔔 : DomFamily (S := G.T) (hM := G.hM) (hR := G.hR) (N := N))
    (RW : ℕ) (μ : Fin 4) :
    FamTransport G.τ G.hk (fun f => G.τ.transportL (N := N) G.X f) (G.τ.transportSrc G.X) 𝔔
      (fun ω => ω.X) (fun ω => ω.X) (G.ω RW)
      (fun j Φ => (0 : (Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
          Form2 N (SequenceAverages.N0 G.T)).prod
        ((LinearMap.toContinuousLinearMap (((SequenceAverages.a0 G.T : ℝ) : ℂ) •
          scalarDirichletWalkTLinear G.hM G.hR G.hme G.heM G.hD Φ.U j.1.1 j.1.2 * DbwL G.T Φ.U μ)).prod
          (0 : (Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] Form1 N (SequenceAverages.N0 G.T))))
      (G.ω' RW)
      (fun j Φ => (0 : (Site (SequenceAverages.N0 G.T') → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
          Form2 N (SequenceAverages.N0 G.T')).prod
        ((LinearMap.toContinuousLinearMap (((SequenceAverages.a0 G.T' : ℝ) : ℂ) •
          scalarDirichletWalkTLinear G.hM' G.hR' G.hme G.heM' G.hD' Φ.U j.1.1 j.1.2 * DbwL G.T' Φ.U (G.τ.σ μ))).prod
          (0 : (Site (SequenceAverages.N0 G.T') → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
            Form1 N (SequenceAverages.N0 G.T')))) := by
  have h := ((G.famTransport_supT 𝔔 RW (some (true, μ))).comp_left
    ((0 : (Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] Form2 N (SequenceAverages.N0 G.T)).prod
      ((ContinuousLinearMap.id ℂ _).prod 0))
    ((0 : (Site (SequenceAverages.N0 G.T') → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] Form2 N (SequenceAverages.N0 G.T')).prod
      ((ContinuousLinearMap.id ℂ _).prod 0)) (T₃ := G.τ.transportSrc G.X) fun g => by
    simp only [GridMap.transportSrc, ContinuousLinearMap.prod_apply, zero_apply, ContinuousLinearMap.id_apply]
    exact Prod.ext (funext fun μ => funext fun ν => (map_zero (G.τ.transportL (N := N) G.X)).symm)
      (Prod.ext rfl (funext fun μ => (map_zero (G.τ.transportL (N := N) G.X)).symm)))
  refine h.congr (fun j Φ => ContinuousLinearMap.ext fun f => ?_) (fun j Φ => ContinuousLinearMap.ext fun f => ?_)
  · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, zero_apply,
      ContinuousLinearMap.id_apply, LinearMap.coe_toContinuousLinearMap', supFac_bw]
  · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, zero_apply,
      ContinuousLinearMap.id_apply, LinearMap.coe_toContinuousLinearMap', permSel_some, supFac_bw]

end WGrid

end GridMaps
end CoreLean
