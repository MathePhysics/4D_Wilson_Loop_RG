module

public import CoreLean.BlockInverseScale
public import CoreLean.BlockInverseZ
public import CoreLean.BlockExtensionFinal

@[expose] public section

/-! # `lem:block-inverse-walks`, (P4): the block form at the reference pair and the chart's kernels

At the configuration `V` of the chart of `block_extension` the averages map the compressed forms to `𝔤^c`-valued data at
the retained bonds (`vectorAverage`). There the scaled entries of the shifted operator `Y + Σ_□𝒵_□` (`yop`, `zsum`)
are those of the chart's kernel extended to all matrices (`scaled_entry_shift`): on `𝔤^c` the kernel
`retainedLayerGreenKernel` (its values lie in `𝔤^c` by `yact_mem_on`, and `Y` kills the complement by `yact_kill_on`),
and `m(1 − π)` on the diagonal (`zsum_apply`, the scaling `a_c a_c^{-3}a_c² = 1`). The block form at `flat 𝐁` equals that
at the truncated configuration `V = moveC 1 (truncD 𝐁)` (`yop_congr`: the averages and the compressed inverse read the
configuration on the bonds near `Ω_D` only, `Qseq_local'`, `cube_small_field_operators_agree`). -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet KernelEmbed WalkBridge
  PartitionUnity SequenceOperators
open scoped Classical

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N} (hG : G.LieInput)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "EN" => EuclideanSpace ℂ (Fin N × Fin N)
local notation "logM" => fun W : Matˣ => LogM (W : Mat)

variable (S) in
/-- **The block form** `Y = QGQ^*` at a configuration, on the data. -/
def yop (D : Set (Site (SequenceAverages.N0 S))) (U : Config N (SequenceAverages.N0 S)) :
    (LBond S → Mat) →L[ℂ] (LBond S → Mat) :=
  LinearMap.toContinuousLinearMap (Qseq S (fun _ => True) logM U ∘ₗ
    SFBounds.GsD S hG (fun _ => True) logM U 1 D (PairConcrete.aC_ne S) ∘ₗ QseqStar S (fun _ => True) logM U)

lemma yop_apply (D : Set (Site (SequenceAverages.N0 S))) (U : Config N (SequenceAverages.N0 S)) (f : LBond S → Mat) :
    yop S hG D U f = Qseq S (fun _ => True) logM U
      (SFBounds.GsD S hG (fun _ => True) logM U 1 D (PairConcrete.aC_ne S) (QseqStar S (fun _ => True) logM U f)) :=
  rfl

/-- **The block form reads the configuration near `Ω_D` only.** -/
theorem yop_congr {D : Set (Site (SequenceAverages.N0 S))} {U V : Config N (SequenceAverages.N0 S)}
    (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l) (hWide : WideDom S D)
    (hNear : ∀ i x, x ∈ nearD S D → U i x = V i x) : yop S hG D U = yop S hG D V := by
  have hD (x : Site (SequenceAverages.N0 S)) (hx : S.ef x ∈ S.Ω 1) : x ∈ D := (hWide.hwide x hx).1
  have hB (i : Fin 4) (x : Site (SequenceAverages.N0 S)) (hx : x ∈ D) (_ : x + unit _ i ∈ D) : U i x = V i x :=
    hNear i x (mem_nearD_of_mem hx)
  have hQ := Qseq_local' hRM hn hD hWide hB
  have hQs := QseqStar_local hQ
  have hG' := (cube_small_field_operators_agree hG D U V hRM hn hWide hNear).vector
  ext1 f
  rw [yop_apply, yop_apply, hQ, hQs, hG']

/-- `e^{ia₀𝐁}` and `e^{ia₀ truncD 𝐁}` agree near `Ω_D`. -/
lemma moveC_trunc_near (D : Set (Site (SequenceAverages.N0 S))) (B : Form1 N (SequenceAverages.N0 S)) (i : Fin 4)
    {x : Site (SequenceAverages.N0 S)} (hx : x ∈ nearD S D) :
    AverageHolo.moveC (1 : Config N (SequenceAverages.N0 S)) B i x =
      AverageHolo.moveC (1 : Config N (SequenceAverages.N0 S)) (truncD S D B) i x := by
  simp only [AverageHolo.moveC, truncD_of_mem hx]

lemma entry_add (A A' : (LBond S → Mat) →L[ℂ] (LBond S → Mat)) (c c' : LBond S) (Z : Mat) :
    entry (A + A') c c' Z = entry A c c' Z + entry A' c c' Z := rfl

/-- **The scaled entries of the shifted block form at the chart's configuration**: for retained bonds `c, c'`,
`(K̂ + m P_{Wᗮ})[c, c']` applied to `flat Z` is `flat(a_c a_{c'}^{-3}(Y + Σ_□𝒵_□)[c, c']Z)`, `K` the chart's kernel. -/
theorem scaled_entry_shift {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} {ΩD : Set (Tor (ellT S.L S.mT))}
    (hD : GridDirichlet S hM hR ΩD) (U : Config N (SequenceAverages.N0 S)) (m : ℝ)
    (hQT : ∀ v : Form1 N (SequenceAverages.N0 S), piF1 hG (S.ef ⁻¹' ΩD) v = v → ∀ c : retainedLayerBonds S ΩD,
      Qseq S (fun _ => True) logM U v c.val ∈ G.lieC)
    (c c' : retainedLayerBonds S ΩD) (Z : Mat) :
    (embK (lieCE hG) (retainedLayerGreenKernel hG U
        (SFBounds.GsD S hG (fun _ => True) logM U 1 (S.ef ⁻¹' ΩD) (PairConcrete.aC_ne S))) +
      compK (lieCE hG) m : retainedLayerBonds S ΩD → retainedLayerBonds S ΩD → (EN →L[ℂ] EN)) c c' (flat Z) =
      flat ((((c.1.ac * (c'.1.ac ^ 3)⁻¹ : ℝ)) : ℂ) •
        entry (yop S hG (S.ef ⁻¹' ΩD) U + zsum hG m hD) c.1 c'.1 Z) := by
  set D := S.ef ⁻¹' ΩD with hDdef
  set F := SFBounds.GsD S hG (fun _ => True) logM U 1 D (PairConcrete.aC_ne S) with hF
  set s : ℂ := (((c.1.ac * (c'.1.ac ^ 3)⁻¹ : ℝ)) : ℂ) with hs
  -- `Q` maps the compressed forms to `𝔤^c` at the retained bonds
  have hQT' : ∀ x : Form1 N (SequenceAverages.N0 S), ∀ b ∈ retainedLayerBonds S ΩD,
      Qseq S (fun _ => True) logM U (piF1 hG D x) b ∈ G.lieC := fun x b hb =>
    hQT _ (piF1_idem hG D x) ⟨b, hb⟩
  -- `Y` kills the complement part of `Z`
  have hkill : entry (yop S hG D U) c.1 c'.1 (Z - piProj hG Z) = 0 := by
    unfold entry
    rw [yop_apply]
    refine congrFun (yact_kill_on hG S _ _ U 1 D (PairConcrete.aC_ne S) hQT' (Pi.single c'.1 (Z - piProj hG Z))
      (fun b hb => ?_) (fun b => ?_)) c.1
    · have hne : b ≠ c'.1 := fun he => hb (he ▸ c'.2)
      exact Pi.single_eq_of_ne hne _
    · by_cases hb : b = c'.1
      · subst hb
        rw [Pi.single_eq_same, sub_eq_add_neg, proj_add, ← neg_one_smul ℂ (piProj hG Z), proj_smul,
          piProj_idem, neg_one_smul, add_neg_cancel]
      · rw [Pi.single_eq_of_ne hb]
        have := proj_smul hG 0 (0 : Mat)
        simpa using this
  have hYZ : entry (yop S hG D U) c.1 c'.1 Z = entry (yop S hG D U) c.1 c'.1 (piProj hG Z) := by
    have e : Z = piProj hG Z + (Z - piProj hG Z) := by abel
    unfold entry at hkill ⊢
    conv_lhs => rw [e, Pi.single_add, map_add, Pi.add_apply, hkill, add_zero]
  -- the kernel part
  have hmem : entry (yop S hG D U) c.1 c'.1 (piProj hG Z) ∈ G.lieC := by
    unfold entry
    rw [yop_apply]
    exact yact_mem_on hG S _ _ U 1 D (PairConcrete.aC_ne S) hQT' _ c.2
  have hsmem : s • entry (yop S hG D U) c.1 c'.1 (piProj hG Z) ∈ G.lieC :=
    (GaugeGroup.mem_lieCSubmodule hG).mp
      ((GaugeGroup.lieCSubmodule hG).smul_mem _ ((GaugeGroup.mem_lieCSubmodule hG).mpr hmem))
  have hw : ((lieCE hG).orthogonalProjectionOnto (flat Z) : EN) = flat (piProj hG Z) := (flat_proj hG Z).symm
  have hK : embK (lieCE hG) (retainedLayerGreenKernel hG U F) c c' (flat Z) =
      flat (s • entry (yop S hG D U) c.1 c'.1 (piProj hG Z)) := by
    rw [embK_apply]
    have h := retainedLayerGreenKernel_matrix hG U F c c' ((lieCE hG).orthogonalProjectionOnto (flat Z))
    rw [hw, LinearEquiv.symm_apply_apply] at h
    have h2 : scaledLayerAverageGreenEntry S U F c.val c'.val (piProj hG Z) =
        s • entry (yop S hG D U) c.1 c'.1 (piProj hG Z) := rfl
    rw [h2, RelativeAverage.piProj_self hG hsmem] at h
    rw [← h, LinearEquiv.apply_symm_apply]
  -- the complement part
  have hZc : flat (s • entry (zsum hG m hD) c.1 c'.1 Z) = compK (lieCE hG) m c c' (flat Z) := by
    have hcΩ : S.ef (cm c.1) ∈ ΩD := by
      show S.ef (LayerBump.initialFine S c.1) ∈ ΩD
      rw [LayerBump.ef_initialFine]
      exact c.2.1
    unfold entry
    rw [zsum_apply hG m hD _ hcΩ]
    by_cases hcc : c = c'
    · subst hcc
      rw [Pi.single_eq_same]
      simp only [compK, if_true]
      have hP : (lieCE hG)ᗮ.starProjection (flat Z) = flat (Z - piProj hG Z) := by
        rw [map_sub, flat_proj]
        exact (eq_sub_of_add_eq' ((lieCE hG).starProjection_add_starProjection_orthogonal (flat Z)))
      rw [ContinuousLinearMap.smul_apply, hP, ← map_smul, smul_smul, ← Complex.ofReal_mul]
      congr 3
      have ha := c.1.ac_pos.ne'
      field_simp
    · have hne : c.1 ≠ c'.1 := fun he => hcc (Subtype.ext he)
      have hπ0 : piProj hG (0 : Mat) = 0 := by simpa using proj_smul hG 0 (0 : Mat)
      simp only [compK, if_neg hcc, ContinuousLinearMap.zero_apply]
      rw [Pi.single_eq_of_ne hne, hπ0, sub_zero, smul_zero, smul_zero, map_zero]
  rw [Pi.add_apply, Pi.add_apply, ContinuousLinearMap.add_apply, entry_add, smul_add, map_add, hK, hYZ, hZc]

end WalkFamilies
end CoreLean

end
