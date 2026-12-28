module

public import CoreLean.AveragingCut
public import CoreLean.VW4g1
public import CoreLean.US4b

@[expose] public section

/-! # `lem:unit-second-entry`, US4c: the identities of `𝔡` and `𝒫^T`

BALABAN_CORE.tex, proof of `lem:unit-second-entry`, "The transposed projection on the left of `G`":
`RG'D^*s = G'D^*s - PG'D^*s`, `G'D^*s = Σ_μΣ_□G'D^*_{𝐔,μ}(h_□²s_μ)`,
`(0, PG'D^*s, 0) = Σ_□𝒞_□PΣ_{□'}𝒮_{□'}(0, G'D^*s, 0)`, and `𝒫^T = I - DRG'D^*`, so that `f_{𝔡(s)} = D_𝐔RG'D^*_𝐔s` and
`𝒫^Ts = s - f_{𝔡(s)}`. Outside `Ω_D` the sum `Σ_□h_□²` is not `1`; so the right side is an operator of its own (`dOpW`), equal
to `𝔡` at the forms which vanish outside `Ω_D`. In the formalisation `G' = πG_a = G_aπ` at the configurations of `thm:walks` (`Gp_S_eq`), the walks
of `lem:scalar-walk-expansion`(ii) expand `(0, a₀^{-1}G_aD^*_{𝐔,μ}k, 0)` with the unit spacing of `D^*_{𝐔,μ}` (`DbwL`), and
`D^*_𝐔` commutes with `π` (`Ds1L_scale_pi`); the projection `π` is put on the input, `s ↦ π(h_□²s_μ)`.
* `dOp`, `embC_comp`, `pcalTD_eq`, `dOpW`, `dfrak_eq`, `gptOp`, `gptOp_eq`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SequenceOperators SFBounds
  CompressedInverse WalkIdentities PairConcrete
open Classical

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "F0" => Fine → Mat
local notation "F1" => Form1 N (SequenceAverages.N0 S)
local notation "E3" => Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)
local notation "DD" => S.ef ⁻¹' ΩD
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
    pcalTD hG DD Φ s = s - fSource Φ.U (dOp (ΩD := ΩD) hG Φ.U s) := by
  rw [dOp, emb3_apply, fSource_mid]
  rfl

/-- **The operator of the family of `𝔡`**: `A - 𝒞P𝒮A`, `A = Σ_μ(0, a₀^{-1}G_aD^*_{𝐔,μ}·, 0)∘πΣ_□h_□²(·)_μ`,
`𝒮 = Σ_□𝒮_□`, `𝒞 = Σ_□𝒞_□`. It equals `𝔡` at the forms which vanish outside `Ω_D` (`dfrak_eq`). -/
def dOpW (U : Config N (SequenceAverages.N0 S)) : F1 →L[ℂ] E3 :=
  (∑ μ : Fin 4, (embC (S := S) (N := N) (LinearMap.toContinuousLinearMap (a0c⁻¹ • Gaop ΩD U * DbwL S U μ))).comp
      ((piL hG S).comp (∑ q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}, hprojL hD q.1 μ))) -
    (∑ q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}, LinearMap.toContinuousLinearMap (CopL hD q.1)).comp
      ((LinearMap.toContinuousLinearMap (PsD S hG (fun _ => True) logM U 1 DD)).comp
        ((∑ q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q},
          LinearMap.toContinuousLinearMap (SdivL hD q.1)).comp
          (∑ μ : Fin 4, (embC (S := S) (N := N) (LinearMap.toContinuousLinearMap (a0c⁻¹ • Gaop ΩD U * DbwL S U μ))).comp
            ((piL hG S).comp
              (∑ q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}, hprojL hD q.1 μ)))))

/-- **The identity of `𝔡`** at a configuration in `G^c` with the transports in `G^c` and `Δ'` invertible, for a form `s`
which vanishes outside `Ω_D`: `(0, RG'D^*s, 0) = As - 𝒞(P(𝒮(As)))`. -/
lemma dfrak_eq (U : Config N (SequenceAverages.N0 S)) (hUc : ∀ μ x, U μ x ∈ G.complexified)
    (hWS : ∀ y ∈ SmallFieldBlocks.detB S.toDomSeq, ∀ x ∈ SmallFieldBlocks.Blk S.toDomSeq ((S.toDomSeq).sc y) y,
      Wf S U y x ∈ G.complexified)
    (hΔ : IsUnit (CompressedInverse.ckern (SmallFieldDecay.piD (S.ef ⁻¹' ΩD)) (SmallFieldDecay.DeltaS S.toDomSeq U (Wf S U)))) {s : F1}
    (hs : ∀ μ x, S.ef x ∉ ΩD → s μ x = 0) : dOpW hG hD U s = dOp (ΩD := ΩD) hG U s := by
  obtain ⟨hGp, hcomm⟩ := Gp_S_eq hG U hUc hWS hΔ
  set g : F0 := Gp S hG (fun _ => True) logM U 1 DD (Ds1L (aC S) U s) with hgdef
  have hg : piF0 hG DD g = g := piF0_idem hG DD _
  have hP0 : ∀ x, S.ef x ∉ ΩD → PsD S hG (fun _ => True) logM U 1 DD g x = 0 :=
    zero_off_of_piF0 hG (piF0_idem hG DD _)
  -- `A s = (0, G'D^*s, 0)`
  have hA : (∑ μ : Fin 4, (embC (S := S) (N := N) (LinearMap.toContinuousLinearMap
      (a0c⁻¹ • Gaop ΩD U * DbwL S U μ))).comp ((piL hG S).comp
        (∑ q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}, hprojL hD q.1 μ))) s = ((0, g, 0) : E3) := by
    have hH : ∀ μ, (piL hG S).comp (∑ q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q},
        hprojL hD q.1 μ) s = piL hG S (s μ) := fun μ => by
      rw [ContinuousLinearMap.comp_apply, _root_.sum_apply, hproj_sum hD μ s (hs μ)]
    simp only [embC_comp, emb3_sum]
    rw [emb3_apply]
    refine congrArg (fun l : F0 => ((0, l, 0) : E3)) ?_
    rw [_root_.sum_apply]
    simp only [ContinuousLinearMap.comp_apply (LinearMap.toContinuousLinearMap _), hH,
      LinearMap.coe_toContinuousLinearMap', LinearMap.smul_apply, mul_apply_eq_comp]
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
    have hsc : a0c⁻¹ • Gaop ΩD U (Ds1L 1 U (piF1 hG Set.univ s)) =
        Gaop ΩD U (Ds1L (aC S) U (piF1 hG Set.univ s)) := by
      rw [Ds1L_apply, Ds1L_apply, SFBounds.Ds1_scale (a := aC S), map_smul]
    rw [hsc, ← Ds1L_scale_pi S hG U hUc (aC S) s, hgdef, hGp, hcomm]
    rfl
  -- `𝒮(0, l, 0) = l` and `𝒞l = (0, l, 0)` for a function `l` which vanishes outside `Ω_D`
  have hS : (∑ q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q},
      LinearMap.toContinuousLinearMap (SdivL hD q.1)) ((0, g, 0) : E3) = g := by
    have h := sigD0_absorb hD (zero_off_of_piF0 hG hg)
    rw [sigD0, _root_.sum_apply] at h
    rw [_root_.sum_apply]
    exact h
  have hC : ∀ l : F0, (∀ x, S.ef x ∉ ΩD → l x = 0) → (∑ q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q},
      LinearMap.toContinuousLinearMap (CopL hD q.1)) l = ((0, l, 0) : E3) := fun l hl => by
    have h := sum_hhL hD l hl
    simp only [_root_.sum_apply, LinearMap.coe_toContinuousLinearMap']
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp [CopL, Prod.fst_sum]
    · simpa [CopL, Prod.snd_sum, Prod.fst_sum] using h
    · simp [CopL, Prod.snd_sum]
  rw [dOpW, ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, hA, hS]
  refine (congrArg (fun v : E3 => ((0, g, 0) : E3) - v) (hC _ hP0)).trans ?_
  have hR : RsD S hG (fun _ => True) logM U 1 DD g = g - PsD S hG (fun _ => True) logM U 1 DD g :=
    congrArg (· - PsD S hG (fun _ => True) logM U 1 DD g) hg
  refine Eq.trans ?_ (congrArg (fun l : F0 => ((0, l, 0) : E3)) hR).symm
  exact Prod.ext (sub_zero _) (Prod.ext rfl (sub_zero _))

/-- **The operator of the family of `G𝒫^T`**: `G - G_f∘(A - 𝒞P𝒮A)` with `G_f = G∘f`. -/
def gptOp (Φ : Quad S N) : F1 →L[ℂ] F1 :=
  LinearMap.toContinuousLinearMap (GsD S hG (fun _ => True) logM Φ.U 1 DD (aC_ne S)) -
    (LinearMap.toContinuousLinearMap (GsD S hG (fun _ => True) logM Φ.U 1 DD (aC_ne S) ∘ₗ fSource Φ.U)).comp
      (dOpW hG hD Φ.U)

/-- **`G𝒫^T = G - G_f∘𝔡`** at a form which vanishes outside `Ω_D`. -/
lemma gptOp_eq (Φ : Quad S N) (hUc : ∀ μ x, Φ.U μ x ∈ G.complexified)
    (hWS : ∀ y ∈ SmallFieldBlocks.detB S.toDomSeq, ∀ x ∈ SmallFieldBlocks.Blk S.toDomSeq ((S.toDomSeq).sc y) y,
      Wf S Φ.U y x ∈ G.complexified)
    (hΔ : IsUnit (CompressedInverse.ckern (SmallFieldDecay.piD (S.ef ⁻¹' ΩD)) (SmallFieldDecay.DeltaS S.toDomSeq Φ.U (Wf S Φ.U)))) {s : F1}
    (hs : ∀ μ x, S.ef x ∉ ΩD → s μ x = 0) :
    gptOp hG hD Φ s = GsD S hG (fun _ => True) logM Φ.U 1 DD (aC_ne S) (pcalTD hG DD Φ s) := by
  rw [pcalTD_eq, map_sub, ← dfrak_eq hG hD Φ.U hUc hWS hΔ hs]
  rfl

end WalkFamilies
end CoreLean

end
