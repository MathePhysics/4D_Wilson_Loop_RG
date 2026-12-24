module

public import CoreLean.US12b

@[expose] public section

/-! # `lem:unit-second-entry`, US12c: the family of `G𝒫^T`

BALABAN_CORE.tex, proof of `lem:unit-second-entry`, "The transposed projection on the left of `G`": with
`A = Σ_μ(0, a₀^{-1}G_aD^*_{𝐔,μ}·, 0)∘πΣ_□h²_□(·)_μ`, `𝔡 = A - 𝒞P𝒮A` (`dfrak_eq`) is a family sources to sources in
divergence form with the exponent `0` (`dfrak_family`), from the walks of `lem:scalar-walk-expansion`(ii) (the terms
`(0, a₀W_jD^*_{𝐔,μ}·, 0)`), the terms `πh²_□(·)_μ` (`hproj_family`, `cpi_family`), `𝒮_□` (`Sdiv_family`), `P`
(`lem:projection-walks`) and `𝒞_□` (`C_family`); and `G𝒫^T = G - (G∘f)∘𝔡` (`gpt_eq`) is a family sources to fields
with the exponent `1` (`gpt_family`).
* `gpt_perS`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SequenceOperators SFBounds
  CompressedInverse WalkIdentities PairConcrete SmallFieldBlocks SmallFieldDecay
open Classical

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "F0" => Fine → Mat
local notation "F1" => Form1 N (SequenceAverages.N0 S)
local notation "E3" => Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)
local notation "DD" => S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT)))
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
local notation "a0c" => ((SequenceAverages.a0 S : ℝ) : ℂ)

/-- The walks of `A = Σ_μT_μH_μ` (`dfrak_family`): four copies of the products of the scalar walks with `(□, 0)`. -/
abbrev gptAW (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT)))) {RW : ℕ} {IT : Type} (ωT : IT → RWalk hD RW) :=
  Sum.elim (Sum.elim (Sum.elim (prodW ωT (walkZ hD RW)) (prodW ωT (walkZ hD RW))) (prodW ωT (walkZ hD RW))) (prodW ωT (walkZ hD RW))

/-- The terms of `A_μ = T_μH_μ`: `T_μ = (0, a₀^{-1}G_aD^*_{𝐔,μ}·, 0)` on the scalar walks, `H_μ = πh²_□(·)_μ`. -/
abbrev gptA1K (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT)))) {RW : ℕ} {IT : Type} {ωT : IT → RWalk hD RW}
    (W : IT → Config N (SequenceAverages.N0 S) → Module.End ℂ F0) (μ : Fin 4) :=
  prodK (ω := ωT) (ω' := (walkZ hD RW))
    (fun (j : IT) (Φ : Quad S N) => embC (LinearMap.toContinuousLinearMap (aC S • W j Φ.U * DbwL S Φ.U μ)))
    (fun (q : DCube hD) (_ : Quad S N) => ((1 : ℂ) • piL hG S).comp (hprojL hD q.1 μ))

/-- The terms of `A`. -/
abbrev gptAK (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT)))) {RW : ℕ} {IT : Type} {ωT : IT → RWalk hD RW}
    (W : IT → Config N (SequenceAverages.N0 S) → Module.End ℂ F0) :=
  Sum.elim (Sum.elim (Sum.elim (gptA1K hG hD (ωT := ωT) W 0) (gptA1K hG hD (ωT := ωT) W 1))
    (gptA1K hG hD (ωT := ωT) W 2)) (gptA1K hG hD (ωT := ωT) W 3)

/-- The walks of `𝔡 = A - 𝒞P𝒮A`. -/
abbrev gptdW (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT)))) {RW : ℕ} {IT IP : Type} (ωT : IT → RWalk hD RW) (ωP : IP → RWalk hD RW) :=
  Sum.elim (gptAW hD ωT) (prodW (walkZ hD RW) (prodW ωP (prodW (walkZ hD RW) (gptAW hD ωT))))

/-- The terms of `𝔡`: those of `A` and the negatives of the products `𝒞_□P_ι𝒮_□'A_κ`. -/
abbrev gptdK (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT)))) {RW : ℕ} {IT IP : Type} {ωT : IT → RWalk hD RW} {ωP : IP → RWalk hD RW}
    (W : IT → Config N (SequenceAverages.N0 S) → Module.End ℂ F0) (KP : IP → Quad S N → F0 →L[ℂ] F0) :=
  Sum.elim (gptAK hG hD (ωT := ωT) W) (fun ι Φ => -(prodK (ω := (walkZ hD RW)) (ω' := prodW ωP (prodW (walkZ hD RW) (gptAW hD ωT)))
    (fun (q : DCube hD) (_ : Quad S N) => LinearMap.toContinuousLinearMap (CopL hD q.1))
    (prodK (ω := ωP) (ω' := prodW (walkZ hD RW) (gptAW hD ωT)) KP
      (prodK (ω := (walkZ hD RW)) (ω' := gptAW hD ωT)
        (fun (q : DCube hD) (_ : Quad S N) => LinearMap.toContinuousLinearMap (SdivL hD q.1))
        (gptAK hG hD (ωT := ωT) W))) ι Φ))

/-- The walks of `G𝒫^T = G - (G∘f)∘𝔡`. -/
abbrev gptW (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT)))) {RW : ℕ} {IT IP IG IF : Type} (ωT : IT → RWalk hD RW) (ωP : IP → RWalk hD RW)
    (ωG : IG → RWalk hD RW) (ωF : IF → RWalk hD RW) :=
  Sum.elim ωG (prodW ωF (gptdW hD ωT ωP))

/-- The terms of `G𝒫^T`. -/
abbrev gptK (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT)))) {RW : ℕ} {IT IP IG IF : Type} {ωT : IT → RWalk hD RW} {ωP : IP → RWalk hD RW}
    {ωF : IF → RWalk hD RW} (W : IT → Config N (SequenceAverages.N0 S) → Module.End ℂ F0)
    (KP : IP → Quad S N → F0 →L[ℂ] F0) (KG : IG → Quad S N → F1 →L[ℂ] F1) (KF : IF → Quad S N → E3 →L[ℂ] F1) :=
  Sum.elim KG (fun ι Φ => -(prodK (ω := ωF) (ω' := gptdW hD ωT ωP) KF (gptdK hG hD (ωT := ωT) (ωP := ωP) W KP) ι Φ))

/-- **The family of `G𝒫^T`** on one sequence. -/
theorem gpt_perS {hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT)))} {RW : ℕ} (β : ℝ)
    (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) {δ : ℝ} (hδ : 0 < δ)
    (hr : ∀ k : ℕ, k ≤ 4 → (S.toContSeq).r1 (1 / 4) (δ / 2 ^ k) ≤ RM ∧ 8 * Real.log S.L ≤ δ / 2 ^ k * RM)
    {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {P : Quad S N → Prop}
    (hP : ∀ Φ, P Φ → Admissible hD RW 𝔔 Set.univ Φ)
    (hcfg : ∀ Φ, P Φ → (∀ μ x, Φ.U μ x ∈ G.complexified) ∧
      (∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y, Wf S Φ.U y x ∈ G.complexified) ∧
      IsUnit (DeltaC S Φ.U))
    {Bt BP BC BG BF : ℝ} {IT IP : Type} {ωT : IT → RWalk hD RW}
    (W : IT → Config N (SequenceAverages.N0 S) → Module.End ℂ F0) {b3 : Fin 4 → IT → ℝ}
    (hT3 : ∀ μ, IsWalkFamily G sourceKind (divKind β) 𝔔 Bt 0 δ ωT (b3 μ)
      (fun j Φ => embC (LinearMap.toContinuousLinearMap (aC S • W j Φ.U * DbwL S Φ.U μ))))
    (eT3 : ∀ μ Φ, P Φ → IsWalkExpansion
      (fun j Φ => embC (LinearMap.toContinuousLinearMap (aC S • W j Φ.U * DbwL S Φ.U μ))) Φ
      (embC (LinearMap.toContinuousLinearMap (aC S • Gp' S.toDomSeq Φ.U (Wf S Φ.U) DD * DbwL S Φ.U μ))))
    {ωP : IP → RWalk hD RW} {bP : IP → ℝ} {KP : IP → Quad S N → F0 →L[ℂ] F0}
    (hPf : IsWalkFamily G sourceKind (fieldKind β) 𝔔 BP (-1) δ ωP bP KP)
    (eP : ∀ Φ, P Φ → IsWalkExpansion KP Φ (LinearMap.toContinuousLinearMap (PsD S hG (fun _ => True) logM Φ.U 1 DD)))
    {bC : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q} → ℝ}
    (hCf : IsWalkFamily G (fieldKind β) (divKind β) 𝔔 BC 0 δ (walkZ hD RW) bC
      (fun q _ => LinearMap.toContinuousLinearMap (CopL hD q.1)))
    {IGf : Type} {ωGf : IGf → RWalk hD RW} {KGf : IGf → Quad S N → _}
    (hGf : FamE hD RW G 𝔔 sourceKind1 (fieldKind1 β) BG 1 (δ / 16) P ωGf KGf
      (fun Φ => LinearMap.toContinuousLinearMap (gvD hG Φ)))
    {IFf : Type} {ωFf : IFf → RWalk hD RW} {KFf : IFf → Quad S N → _}
    (hFf : FamE hD RW G 𝔔 (divKind β) (fieldKind1 β) BF 1 (δ / 16) P ωFf KFf
      (fun Φ => LinearMap.toContinuousLinearMap (gvD hG Φ ∘ₗ fSource Φ.U))) :
    let c := fun k : ℕ => (S.toContSeq).c1 (1 / 4) (δ / 2 ^ k) * countN2 S.L RW
    let BA := 4 * (c 0 * Bt * (‖(1 : ℂ)‖ * Real.sqrt N * 1))
    let Bd := BA + c 3 * BC * ((c 2 * S.L) * BP * (c 1 * 1 * BA))
    FamE hD RW G 𝔔 sourceKind1 (fieldKind1 β) (BG + (S.toContSeq).c1 (1 / 4) (δ / 16) * countN2 S.L RW * BF * Bd)
      1 (δ / 16 / 2) P (gptW hD ωT ωP ωGf ωFf) (gptK hG hD (ωT := ωT) (ωP := ωP) (ωF := ωFf) W KP KGf KFf) (fun Φ => LinearMap.toContinuousLinearMap (gvD hG Φ ∘ₗ pcalTD hG DD Φ)) := by
  intro c BA Bd
  have h3 : ∀ k : ℕ, k ≤ 3 → (S.toContSeq).r1 (1 / 4) (δ / 2 ^ k) ≤ RM ∧ 8 * Real.log S.L ≤ δ / 2 ^ k * RM :=
    fun k hk => hr k (by omega)
  -- the terms `(0, a₀^{-1}G_aD^*_{𝐔,μ}·, 0)`
  have hT : ∀ μ, FamE hD RW G 𝔔 sourceKind (divKind β) Bt 0 δ P ωT
      (fun j Φ => embC (LinearMap.toContinuousLinearMap (aC S • W j Φ.U * DbwL S Φ.U μ))) (fun Φ => embC (S := S) (N := N)
      (LinearMap.toContinuousLinearMap (a0c⁻¹ • Gaop Φ.U * DbwL S Φ.U μ))) := fun μ =>
    ⟨_, hT3 μ, fun Φ hΦ => by
      have h := eT3 μ Φ hΦ
      show IsWalkExpansion _ Φ (embC (LinearMap.toContinuousLinearMap
        (a0c⁻¹ • (a0c ^ 2 • Gp' S.toDomSeq Φ.U (Wf S Φ.U) DD) * DbwL S Φ.U μ)))
      rw [vw_T3_eq]
      exact h⟩
  -- the terms `πh²_□(·)_μ`
  have hH : ∀ μ, FamE hD RW G 𝔔 sourceKind1 sourceKind (‖(1 : ℂ)‖ * Real.sqrt N * 1) 0 δ P (walkZ hD RW)
      (fun (q : DCube hD) (_ : Quad S N) => ((1 : ℂ) • piL hG S).comp (hprojL hD q.1 μ)) (fun Φ => (piL hG S).comp
      (∑ q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}, hprojL hD q.1 μ)) := fun μ =>
    ⟨_, cpi_family hG (hproj_family hD RW (G := G) 𝔔 hδ.le μ (walkZ hD RW) (fun _ => rfl)) 1,
      fun Φ _ s => by
        have h := hasSum_fintype (fun q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q} =>
          ((1 : ℂ) • piL hG S).comp (hprojL hD q.1 μ) s)
        convert h using 1
        rw [one_smul, ContinuousLinearMap.comp_apply, ContinuousLinearMap.sum_apply, map_sum]
        rfl⟩
  -- `𝒮 = Σ_□𝒮_□`
  have hS : FamE hD RW G 𝔔 (divKind β) sourceKind 1 1 δ P (walkZ hD RW)
      (fun (q : DCube hD) (_ : Quad S N) => LinearMap.toContinuousLinearMap (SdivL hD q.1)) (fun _ => ∑ q : {q : Cube S hM hR //
      (toDomainsDirichlet S hM hR hD).InD q}, LinearMap.toContinuousLinearMap (SdivL hD q.1)) :=
    ⟨_, Sdiv_family hD RW (G := G) 𝔔 β hδ.le (walkZ hD RW) (fun _ => rfl), fun Φ _ s => by
      have h := hasSum_fintype (fun q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q} =>
        LinearMap.toContinuousLinearMap (SdivL hD q.1) s)
      rw [ContinuousLinearMap.sum_apply]
      exact h⟩
  -- `𝒞 = Σ_□𝒞_□`
  have hC : FamE hD RW G 𝔔 (fieldKind β) (divKind β) BC 0 δ P (walkZ hD RW)
      (fun (q : DCube hD) (_ : Quad S N) => LinearMap.toContinuousLinearMap (CopL hD q.1)) (fun _ => ∑ q : {q : Cube S hM hR //
      (toDomainsDirichlet S hM hR hD).InD q}, LinearMap.toContinuousLinearMap (CopL hD q.1)) :=
    ⟨_, hCf, fun Φ _ s => by
      have h := hasSum_fintype (fun q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q} =>
        LinearMap.toContinuousLinearMap (CopL hD q.1) s)
      rw [ContinuousLinearMap.sum_apply]
      exact h⟩
  have hPx : FamE hD RW G 𝔔 sourceKind (fieldKind β) BP (-1) δ P ωP KP
      (fun Φ => LinearMap.toContinuousLinearMap (PsD S hG (fun _ => True) logM Φ.U 1 DD)) := ⟨_, hPf, eP⟩
  -- `𝔡`
  have hd := (dfrak_family β hsep hδ h3 hP hT hH hS hPx hC).congr (B' := Bd) rfl rfl rfl (A' := fun Φ => dOp hG Φ.U)
    fun Φ hΦ => by
      obtain ⟨hUc, hWS, hΔ⟩ := hcfg Φ hΦ
      exact (dfrak_eq hG hD Φ.U hUc hWS hΔ).symm
  -- `G𝒫^T = G - (G∘f)∘𝔡`
  have hr16 : (S.toContSeq).r1 (1 / 4) (δ / 16) ≤ RM := by
    have := (hr 4 (by norm_num)).1
    rwa [show δ / 2 ^ 4 = δ / 16 by norm_num] at this
  exact (gpt_family β hsep (by positivity) hr16 hP hGf hFf hd).congr rfl rfl rfl fun Φ _ => (gpt_eq hG Φ).symm

end WalkFamilies
end CoreLean

end
