module

public import CoreLean.US4b

@[expose] public section

/-! # `lem:unit-second-entry`, US4c: the identities of `𝔡` and `𝒫^T`

BALABAN_CORE.tex, proof of `lem:unit-second-entry`, "The transposed projection on the left of `G`":
`RG'D^*s = G'D^*s - PG'D^*s`, `G'D^*s = Σ_μΣ_□G'D^*_{𝐔,μ}(h_□²s_μ)`,
`(0, PG'D^*s, 0) = Σ_□𝒞_□PΣ_{□'}𝒮_{□'}(0, G'D^*s, 0)`, and `𝒫^T = I - DRG'D^*`, so that `f_{𝔡(s)} = D_𝐔RG'D^*_𝐔s` and
`𝒫^Ts = s - f_{𝔡(s)}`. In the formalisation `G' = πG_a = G_aπ` at the configurations of `thm:walks` (`Gp_S_eq`), the walks
of `lem:scalar-walk-expansion`(ii) expand `(0, a₀^{-1}G_aD^*_{𝐔,μ}k, 0)` with the unit spacing of `D^*_{𝐔,μ}` (`DbwL`), and
`D^*_𝐔` commutes with `π` (`Ds1L_scale_pi`); the projection `π` is put on the input, `s ↦ π(h_□²s_μ)`.
* `dOp`, `embC_comp`, `embC_sum`, `pcalTD_eq`, `dfrak_eq`, `gpt_eq`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SequenceOperators SFBounds
  CompressedInverse WalkIdentities PairConcrete
open Classical

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT))))

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "F0" => Fine → Mat
local notation "F1" => Form1 N (SequenceAverages.N0 S)
local notation "E3" => Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)
local notation "DD" => S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT)))
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
local notation "a0c" => ((SequenceAverages.a0 S : ℝ) : ℂ)

/-- **`T ↦ (0, T·, 0)`** for maps into `0`-forms. -/
def emb3 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (T : E →L[ℂ] F0) : E →L[ℂ] E3 :=
  (0 : E →L[ℂ] Form2 N (SequenceAverages.N0 S)).prod (T.prod (0 : E →L[ℂ] F1))

omit [NeZero N] in
lemma emb3_apply {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (T : E →L[ℂ] F0) (v : E) :
    emb3 (S := S) (N := N) T v = (0, T v, 0) := rfl

omit [NeZero N] in
lemma embC_comp (T : F0 →L[ℂ] F0) {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (M : E →L[ℂ] F0) :
    (embC (S := S) (N := N) T).comp M = emb3 (S := S) (N := N) (T.comp M) := by
  ext v <;> rfl

omit [NeZero N] in
lemma emb3_comp {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup E'] [NormedSpace ℂ E']
    (T : E →L[ℂ] F0) (M : E' →L[ℂ] E) :
    (emb3 (S := S) (N := N) T).comp M = emb3 (S := S) (N := N) (T.comp M) := by
  ext v <;> rfl

omit [NeZero N] in
lemma emb3_sum {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {ι : Type*} (s : Finset ι)
    (T : ι → E →L[ℂ] F0) :
    ∑ i ∈ s, emb3 (S := S) (N := N) (T i) = emb3 (S := S) (N := N) (∑ i ∈ s, T i) := by
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [sum_apply, emb3_apply]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [Prod.fst_sum]
  · simp [Prod.snd_sum, Prod.fst_sum]
  · simp [Prod.snd_sum]

omit [NeZero N] in
lemma emb3_sub {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (T T' : E →L[ℂ] F0) :
    emb3 (S := S) (N := N) T - emb3 (S := S) (N := N) T' = emb3 (S := S) (N := N) (T - T') := by
  refine ContinuousLinearMap.ext fun v => ?_
  simp [emb3_apply]

/-- **`𝔡 : s ↦ (0, RG'D^*_𝐔s, 0)`**. -/
def dOp (U : Config N (SequenceAverages.N0 S)) : F1 →L[ℂ] E3 :=
  emb3 (S := S) (N := N) (LinearMap.toContinuousLinearMap
    (RsD S hG (fun _ => True) logM U 1 DD ∘ₗ Gp S hG (fun _ => True) logM U 1 DD ∘ₗ Ds1L (aC S) U))

omit [NeZero N] in
/-- **`f_{(0, λ, 0)} = D_𝐔λ`.** -/
lemma fSource_mid (U : Config N (SequenceAverages.N0 S)) (l : F0) :
    fSource U ((0, l, 0) : E3) = D0L (aC S) U l := by
  show Ds2Lin (aC S) U 0 + D0L (aC S) U l + 0 = _
  rw [map_zero, zero_add, add_zero]

/-- **`𝒫^Ts = s - f_{𝔡(s)}`.** -/
lemma pcalTD_eq (Φ : Quad S N) (s : F1) :
    pcalTD hG DD Φ s = s - fSource Φ.U (dOp hG Φ.U s) := by
  rw [dOp, emb3_apply, fSource_mid]
  rfl

/-- **`G𝒫^T = G - G_f∘𝔡`** with `G_f = G∘f`. -/
lemma gpt_eq (Φ : Quad S N) :
    LinearMap.toContinuousLinearMap
        (GsD S hG (fun _ => True) logM Φ.U 1 DD (aC_ne S) ∘ₗ pcalTD hG DD Φ) =
      LinearMap.toContinuousLinearMap (GsD S hG (fun _ => True) logM Φ.U 1 DD (aC_ne S)) -
        (LinearMap.toContinuousLinearMap (GsD S hG (fun _ => True) logM Φ.U 1 DD (aC_ne S) ∘ₗ fSource Φ.U)).comp
          (dOp hG Φ.U) := by
  refine ContinuousLinearMap.ext fun s => ?_
  simp only [sub_apply, ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
    LinearMap.comp_apply]
  rw [pcalTD_eq, map_sub]

/-- **The identity of `𝔡`** at a configuration in `G^c` with the transports in `G^c` and `Δ'` invertible:
`(0, RG'D^*s, 0) = A s - 𝒞(P(𝒮(A s)))`, `A = Σ_μ(0, a₀^{-1}G_aD^*_{𝐔,μ}·, 0)∘πΣ_□h_□²(·)_μ`,
`𝒮 = Σ_□𝒮_□`, `𝒞 = Σ_□𝒞_□`. -/
lemma dfrak_eq (U : Config N (SequenceAverages.N0 S)) (hUc : ∀ μ x, U μ x ∈ G.complexified)
    (hWS : ∀ y ∈ SmallFieldBlocks.detB S.toDomSeq, ∀ x ∈ SmallFieldBlocks.Blk S.toDomSeq ((S.toDomSeq).sc y) y,
      Wf S U y x ∈ G.complexified)
    (hΔ : IsUnit (DeltaC S U)) :
    let T := fun μ : Fin 4 => embC (S := S) (N := N)
      (LinearMap.toContinuousLinearMap (a0c⁻¹ • Gaop U * DbwL S U μ))
    let H := fun μ : Fin 4 => (piL hG S).comp
      (∑ q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}, hprojL hD q.1 μ)
    let Sop := ∑ q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q},
      LinearMap.toContinuousLinearMap (SdivL hD q.1)
    let Pop := LinearMap.toContinuousLinearMap (PsD S hG (fun _ => True) logM U 1 DD)
    let Cop := ∑ q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q},
      LinearMap.toContinuousLinearMap (CopL hD q.1)
    dOp hG U = (∑ μ, (T μ).comp (H μ)) - Cop.comp (Pop.comp (Sop.comp (∑ μ, (T μ).comp (H μ)))) := by
  intro T H Sop Pop Cop
  obtain ⟨hGp, hcomm⟩ := Gp_S_eq hG U hUc hWS hΔ
  set y := LinearMap.toContinuousLinearMap
    (Gp S hG (fun _ => True) logM U 1 DD ∘ₗ Ds1L (aC S) U) with hydef
  -- `A = (0, G'D^*·, 0)`
  have hA : ∑ μ, (T μ).comp (H μ) = emb3 (S := S) (N := N) y := by
    simp only [T, embC_comp, emb3_sum]
    congr 1
    refine ContinuousLinearMap.ext fun s => ?_
    have hH : ∀ μ, H μ s = piL hG S (s μ) := fun μ => by
      simp only [H, ContinuousLinearMap.comp_apply, sum_apply]
      rw [hproj_sum hD μ s]
    rw [sum_apply]
    simp only [ContinuousLinearMap.comp_apply, hH, LinearMap.coe_toContinuousLinearMap', LinearMap.smul_apply,
      mul_apply_eq_comp]
    rw [← Finset.smul_sum, ← map_sum]
    have hsum : ∑ μ, DbwL S U μ (piL hG S (s μ)) = Ds1L 1 U (piF1 hG Set.univ s) := by
      funext x
      rw [Finset.sum_apply, Ds1L_apply]
      simp only [Ds1, DbwL_apply]
      refine Finset.sum_congr rfl fun μ _ => ?_
      congr 1
      funext z
      rw [piL_apply]
      simp [piF1, bondsOf]
    rw [hsum]
    have hsc : a0c⁻¹ • Gaop U (Ds1L 1 U (piF1 hG Set.univ s)) =
        Gaop U (Ds1L (aC S) U (piF1 hG Set.univ s)) := by
      rw [Ds1L_apply, Ds1L_apply, SFBounds.Ds1_scale (a := aC S), map_smul]
    rw [hsc, ← Ds1L_scale_pi S hG U hUc (aC S) s]
    show Gaop U (piF0 hG Set.univ (Ds1L (aC S) U s)) = Gp S hG (fun _ => True) logM U 1 DD (Ds1L (aC S) U s)
    rw [hGp, hcomm]
    rfl
  -- `𝒮(0, l, 0) = l`, `𝒞l = (0, l, 0)`
  have hS : Sop.comp (emb3 (S := S) (N := N) y) = y := by
    refine ContinuousLinearMap.ext fun s => ?_
    simp only [Sop, ContinuousLinearMap.comp_apply, sum_apply, emb3_apply,
      LinearMap.coe_toContinuousLinearMap']
    have hsum : ∀ l : F0, ∑ q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q},
        hmulL (h2D hD q.1) l = l := fun l => by
      funext x
      rw [Finset.sum_apply]
      show ∑ q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q},
        ((h2D hD q.1 x : ℝ) : ℂ) • l x = l x
      simp only [h2D, ← Finset.sum_smul]
      rw [← Complex.ofReal_sum, hWDir_sum_D hD (Set.mem_univ _), Complex.ofReal_one, one_smul]
    simpa [SdivL] using hsum (y s)
  have hC : Cop = embC (S := S) (N := N) (ContinuousLinearMap.id ℂ F0) := by
    refine ContinuousLinearMap.ext fun l => ?_
    have h := sum_hhL hD l
    simp only [Cop, sum_apply, LinearMap.coe_toContinuousLinearMap', embC_apply, ContinuousLinearMap.id_apply]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp [CopL, Prod.fst_sum]
    · simpa [CopL, Prod.snd_sum, Prod.fst_sum] using h
    · simp [CopL, Prod.snd_sum]
  rw [hA, hS, hC, embC_comp, emb3_sub]
  rw [dOp]
  congr 1
  refine ContinuousLinearMap.ext fun s => ?_
  simp only [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply, hydef]
  show (piF0 hG DD - PsD S hG (fun _ => True) logM U 1 DD) (Gp S hG (fun _ => True) logM U 1 DD (Ds1L (aC S) U s)) = _
  rw [LinearMap.sub_apply]
  congr 1
  rw [hGp, Set.preimage_univ]
  show piF0 hG Set.univ (piF0 hG Set.univ (Gaop U (Ds1L (aC S) U s))) = piF0 hG Set.univ (Gaop U (Ds1L (aC S) U s))
  rw [piF0_idem]

end WalkFamilies
end CoreLean

end
