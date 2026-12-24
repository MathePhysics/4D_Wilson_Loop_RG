module

public import CoreLean.BlockInverseLocalRef

@[expose] public section

/-! # `lem:block-inverse-walks`, (P4f): the local inverse at the pair `(flat 𝐁, 0)` of `block_extension`

BALABAN_CORE.tex, l. 10333. At the pair `Φ₀ = (e^{ia₀𝐁}, 0)` of `block_extension`, where the family `(𝒴_ι)` (radii `0`,
the constants `(C_Y, 2, δ_Y)`) is an expansion of `Y`, let `S_□` be the retained bonds with the first end in `□̃⁰` and
`F = 1_□(Σ_{ι ∈ I_□}𝒴_ι + Σ_□'𝒵_□')1_□`. Its scaled entries are those of `Y(V) + Σ𝒵` (`V` the truncated configuration
of the chart, `yop_congr`, `scaled_entry_shift`) less the scaled entries of `Y − Σ_{I_□}𝒴_ι` on `𝐁_□`, which are at most
`L⁷N_𝒟C_Ye^{-11δ_YM_w}e^{-δ_Yd/2}` (`trunc_entry_le`, `spacing_ratio_le`). The chart gives the reference kernel and its
perturbation, and `shifted_local_inverse` inverts `F` on the functions on `S_□` (`ref_shifted_inverse`). -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal WalkBridge PartitionUnity BlockFormDirichlet KernelEmbed
  SFBounds SequenceOperators
open scoped Classical

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N} (hG : G.LieInput)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Dat" => (LBond S → Mat) →L[ℂ] (LBond S → Mat)
local notation "logM" => fun W : Matˣ => LogM (W : Mat)

lemma entry_restr_mem (T : Set (LBond S)) (X : Dat) {c c' : LBond S} (hc : c ∈ T) (hc' : c' ∈ T) (Z : Mat) :
    entry ((restrBonds T).comp (X.comp (restrBonds T))) c c' Z = entry X c c' Z := by
  unfold entry
  have hsingle : restrBonds T (Pi.single c' Z) = Pi.single c' Z := by
    funext c''
    rw [restr_apply]
    split_ifs with h
    · rfl
    · have hne : c'' ≠ c' := fun he => h (he ▸ hc')
      rw [Pi.single_eq_of_ne hne]
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hsingle, restr_apply, if_pos hc]

variable {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} {ΩD : Set (Tor (ellT S.L S.mT))}

/-- The retained bonds with the first end in `□̃⁰`. -/
def sq0 (q : Cube S hM hR) : Finset (retainedLayerBonds S ΩD) :=
  Finset.univ.filter fun c => cm c.1 ∈ enl q 0

lemma mem_sBonds_sq0 {q : Cube S hM hR} {b : LBond S} (hb : b ∈ sBonds (sq0 (ΩD := ΩD) q)) :
    b ∈ retainedLayerBonds S ΩD ∧ cm b ∈ enl q 0 := by
  obtain ⟨hR', hs⟩ := hb
  exact ⟨hR', (Finset.mem_filter.mp hs).2⟩

/-- **The local inverse of the shifted block form at the pair of `block_extension`.** -/
theorem ref_shifted_inverse (hD : GridDirichlet S hM hR ΩD) {RW : ℕ} (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R)
    (hRM2 : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l) (hWide : WideDom S (S.ef ⁻¹' ΩD))
    {L₀ : ℕ} (P : RetainedPropagatorCorollaryParameters L₀) {m : ℕ} (hm : m ≤ S.mM) (hC : RetainedBaseCells S m)
    (B : Form1 N (SequenceAverages.N0 S)) {α₁ a θc CQ κ γb CT₀ CP CT : ℝ}
    (chart : RetainedDivergenceOperatorChartAt (S := retainedBaseReblock S m hm hC) hG P ΩD 1 B 0 α₁ a θc CQ κ γb
      CT₀ CP CT)
    (hγb : 0 < γb) (hrate : 0 < P.rate)
    (𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)) {CY δY : ℝ} (hCY : 0 ≤ CY) (hδY : 0 < δY)
    {I : Type} {ωY : I → RWalk hD RW} {bY : I → ℝ}
    {KY : I → Quad S N → (LBond S → Mat) →L[ℂ] (LBond S → Mat)}
    (hY : IsWalkFamily G (dataKind S) (dataKind S) 𝔔 CY 2 δY ωY bY KY) (hrad : ∀ ι, ∀ c ∈ (ωY ι).cubes, c.2 = 0)
    (hadm : Admissible hD RW 𝔔 Set.univ (Quad.ofPair (AverageHolo.moveC 1 B) 0))
    (hexp : IsWalkExpansion KY (Quad.ofPair (AverageHolo.moveC 1 B) 0)
      (yop S hG (S.ef ⁻¹' ΩD) (AverageHolo.moveC 1 B)))
    {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) {θ₀ : ℝ} (hθ₀ : 0 < θ₀)
    (hθ₀' : θ₀ ≤ δY / 2 / 2) (hθ₀16 : θ₀ ≤ P.rate / 16)
    (hr1 : S.toContSeq.r1 (1 / 2) (P.rate / 8 / 2) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hr1' : S.toContSeq.r1 (1 / 2) (δY / 2) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hsmall : 4 * S.toContSeq.c1 (1 / 2) (δY / 2) * (Real.sqrt N * ((S.L : ℝ) ^ 7 * (countND RW * CY *
      Real.exp (-(11 * δY * (S.L : ℝ) ^ S.mM))))) ≤ γb / 8) :
    let s := sq0 (ΩD := ΩD) q
    let F : Dat := (restrBonds (sBonds s)).comp
      (((∑' t : {ι | (ωY ι).X ⊆ enl q (32 * S.L)}, KY t.1 (Quad.ofPair (AverageHolo.moveC 1 B) 0)) +
        zsum hG γb hD).comp (restrBonds (sBonds s)))
    let θ := min θ₀ (min (P.rate / 8 / 2)
      (γb * (P.rate / 8) / (6 * (max κ 1 + γb) * (4 * S.toContSeq.c1 (1 / 2) (P.rate / 8 / 2)))))
    ∃ Γ : Dat, F.comp Γ = restrBonds (sBonds s) ∧ Γ.comp F = restrBonds (sBonds s) ∧
      Γ.comp (restrBonds (sBonds s)) = Γ ∧ (restrBonds (sBonds s)).comp Γ = Γ ∧
      ∀ (k k' : s) (Z : Mat), ‖entry Γ k.1.1 k'.1.1 Z‖ ≤ Real.sqrt N * ((k.1.1.ac ^ 3)⁻¹ * k'.1.1.ac) *
        (2 / γb * Real.exp (-(θ * dB S (layerInitialCenter k.1.1) (layerInitialCenter k'.1.1)))) * ‖Z‖ := by
  intro s F θ
  set D := S.ef ⁻¹' ΩD with hDdef
  set V := AverageHolo.moveC (1 : Config N (SequenceAverages.N0 S)) (truncD S D B) with hV
  set Φ₀ := Quad.ofPair (AverageHolo.moveC (1 : Config N (SequenceAverages.N0 S)) B) 0 with hΦ₀
  have hRM : S.L ≤ S.R * S.L ^ S.mM := L_le_RM hR
  have hR2 : 2 * S.L ≤ S.R := by omega
  have hsepR : 27 * ((20 + 2 * RW) * S.L) ≤ S.R := hsep
  -- `Y` at `flat 𝐁` is `Y` at the truncated configuration `V`
  have hYV : yop S hG D (AverageHolo.moveC 1 B) = yop S hG D V :=
    yop_congr hG hRM2 hn hWide fun i x hx => moveC_trunc_near D B i hx
  -- the chart's data, for the sequence `S`
  have hQT : ∀ v : Form1 N (SequenceAverages.N0 S), piF1 hG D v = v → ∀ c : retainedLayerBonds S ΩD,
      Qseq S (fun _ => True) logM V v c.val ∈ G.lieC := chart.vectorAverage
  have href := chart.reference
  -- the operator `A = Y(V) + Σ𝒵` and its scaled entries
  set A : Dat := yop S hG D V + zsum hG γb hD with hA
  have hAent : ∀ (k k' : s) (Z : Mat),
      (embK (lieCE hG) (retainedLayerGreenKernel hG V (SFBounds.GsD S hG (fun _ => True) logM V 1 D
        (PairConcrete.aC_ne S))) + compK (lieCE hG) γb : retainedLayerBonds S ΩD → retainedLayerBonds S ΩD →
          (EuclideanSpace ℂ (Fin N × Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N × Fin N))) k.1 k'.1 (flat Z) =
        flat ((((k.1.1.ac * (k'.1.1.ac ^ 3)⁻¹ : ℝ)) : ℂ) • entry A k.1.1 k'.1.1 Z) :=
    fun k k' Z => scaled_entry_shift hG hD V γb hQT k.1 k'.1 Z
  -- the truncation error
  set Iq : Set I := {ι | (ωY ι).X ⊆ enl q (32 * S.L)} with hIq
  have hmemB : ∀ k : s, cm k.1.1 ∈ enl q 0 := fun k => (Finset.mem_filter.mp k.2).2
  have hE : ∀ (k k' : s) (Z : Mat),
      ‖(((k.1.1.ac * (k'.1.1.ac ^ 3)⁻¹ : ℝ)) : ℂ) • entry (A - F) k.1.1 k'.1.1 Z‖ ≤
        (S.L : ℝ) ^ 7 * (countND RW * CY * Real.exp (-(11 * δY * (S.L : ℝ) ^ S.mM))) *
          Real.exp (-(δY / 2 * dB S (layerInitialCenter k.1.1) (layerInitialCenter k'.1.1))) * ‖Z‖ := by
    intro k k' Z
    have hk := mem_sBonds s k
    have hk' := mem_sBonds s k'
    -- the entries of `A - F`
    have hAF : entry (A - F) k.1.1 k'.1.1 Z = entry (yop S hG D (AverageHolo.moveC 1 B)) k.1.1 k'.1.1 Z -
        entry (∑' t : Iq, KY t.1 Φ₀) k.1.1 k'.1.1 Z := by
      rw [entry_sub, entry_restr_mem _ _ hk hk', hA, entry_add, entry_add, hYV]
      abel
    have htr := trunc_entry_le (hD := hD) hsepR hδY.le hCY hY hrad hq Φ₀ hadm _ hexp k.1.1 k'.1.1 (hmemB k)
      (hmemB k') Z
    rw [entry_sub, entry_restr_mem _ _ (hmemB k) (hmemB k'), entry_restr_mem _ _ (hmemB k) (hmemB k')] at htr
    rw [hAF, norm_smul, Complex.norm_real]
    have hsc : 0 ≤ k.1.1.ac * (k'.1.1.ac ^ 3)⁻¹ :=
      mul_nonneg k.1.1.ac_pos.le (inv_nonneg.mpr (pow_nonneg k'.1.1.ac_pos.le _))
    rw [Real.norm_of_nonneg hsc]
    have hratio := spacing_ratio_le hD hq hR2 hRM2 (hmemB k) (hmemB k')
    have hv : vectorBlockSpacing S (cm k.1.1) ^ (2 : ℤ) = vectorBlockSpacing S (cm k.1.1) ^ 2 :=
      (zpow_two _).trans (sq _).symm
    have hd : S.dF (cm k.1.1) (cm k'.1.1) = dB S (layerInitialCenter k.1.1) (layerInitialCenter k'.1.1) := by
      rw [dB, layerInitialCenter_val S hRM, layerInitialCenter_val S hRM]
    rw [hv, hd] at htr
    have hX0 : 0 ≤ countND RW * CY * Real.exp (-(11 * δY * (S.L : ℝ) ^ S.mM)) *
        Real.exp (-(δY / 2 * dB S (layerInitialCenter k.1.1) (layerInitialCenter k'.1.1))) * ‖Z‖ := by
      have : (0 : ℝ) ≤ countND RW := by unfold countND; positivity
      positivity
    calc k.1.1.ac * (k'.1.1.ac ^ 3)⁻¹ * ‖entry (yop S hG D (AverageHolo.moveC 1 B)) k.1.1 k'.1.1 Z -
          entry (∑' t : Iq, KY t.1 Φ₀) k.1.1 k'.1.1 Z‖
        ≤ k.1.1.ac * (k'.1.1.ac ^ 3)⁻¹ * (countND RW * CY * vectorBlockSpacing S (cm k.1.1) ^ 2 *
          Real.exp (-(11 * δY * (S.L : ℝ) ^ S.mM)) *
          Real.exp (-(δY / 2 * dB S (layerInitialCenter k.1.1) (layerInitialCenter k'.1.1))) * ‖Z‖) :=
          mul_le_mul_of_nonneg_left htr hsc
      _ = (k.1.1.ac * vectorBlockSpacing S (cm k.1.1) ^ 2 * (k'.1.1.ac ^ 3)⁻¹) *
          (countND RW * CY * Real.exp (-(11 * δY * (S.L : ℝ) ^ S.mM)) *
          Real.exp (-(δY / 2 * dB S (layerInitialCenter k.1.1) (layerInitialCenter k'.1.1))) * ‖Z‖) := by ring
      _ ≤ (S.L : ℝ) ^ 7 * (countND RW * CY * Real.exp (-(11 * δY * (S.L : ℝ) ^ S.mM)) *
          Real.exp (-(δY / 2 * dB S (layerInitialCenter k.1.1) (layerInitialCenter k'.1.1))) * ‖Z‖) :=
          mul_le_mul_of_nonneg_right hratio hX0
      _ = _ := by ring
  -- `F = 1_sF1_s`
  have hFl : (restrBonds (sBonds s)).comp F = F := by
    ext1 f
    simp only [F, ContinuousLinearMap.comp_apply]
    exact restr_restr_self s _
  have hFr : F.comp (restrBonds (sBonds s)) = F := by
    ext1 f
    simp only [F, ContinuousLinearMap.comp_apply, restr_restr_self]
  have hND : (0 : ℝ) ≤ countND RW := by unfold countND; positivity
  -- the decay of the reference kernel, with `max κ 1 ≥ 1` in the place of `κ`
  exact shifted_local_inverse hG _ _ hrate (le_max_right κ 1) hγb (by positivity : 0 < δY / 2) hθ₀ hθ₀' hθ₀16
    (by positivity) hRM hr1 hr1'
    (fun c p => (href.decay c p).trans (mul_le_mul_of_nonneg_right (le_max_left κ 1) (Real.exp_pos _).le))
    href.real href.coercive href.perturbation chart.schurSlack s F A hFl hFr hAent hE hsmall

end WalkFamilies
end CoreLean

end
