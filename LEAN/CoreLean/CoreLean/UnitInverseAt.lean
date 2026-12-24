module

public import CoreLean.UnitInverseAtAux

@[expose] public section

/-! # `lem:unit-inverse-walks`(i) at a given pair

BALABAN_CORE.tex, l. 10757–10763.

* `ref_inverse_family`: the hypotheses of `unit_ref_core` from the properties of the family `(𝒦_ι)` at the pairs
  `(e^{ia₀t𝐁}, 0)`, `|t| < t₀`, admissible on `T^{(0)}`: `Γ₀ = Σ_ι𝒦_ι(1, 0)` and `Γ₁ = Σ_ι𝒦_ι(e^{ia₀𝐁}, 0)` have their
  values in `𝔤^c` (`π𝒦_ι = 𝒦_ι`, `tsum_val_lieC`); the entries of `Γ₀` are at most `N_𝒟C_Ue^{-δ_Ud}`
  (`eq:unit-entries`, `expansion_entry_le`); those of `Γ₁ − Γ₀` at most `2N_𝒟C_Ut₀^{-1}e^{-δ_Ud}` (the lemma of Schwarz,
  `schwarz_entries`); those of the long terms `Γ₁ − Σ_{ι ∈ I^U_□}𝒦_ι` on `S_□` at most
  `N_𝒟C_Ue^{-11δ_UM_w}e^{-δ_Ud/2}` (`trunc_entry_le_bd`, from `eq:unit-long-terms`). -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal WalkBridge PartitionUnity BlockFormDirichlet
  SmallFieldBlocks SFBounds
open scoped Classical

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} {G : GaugeGroup N}
  (hG : G.LieInput)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Dat" => (LBond S → Mat) →L[ℂ] (LBond S → Mat)

variable {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}
  {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {I : Type} {ω : I → RWalk hD RW} {b : I → ℝ}
  {K : I → Quad S N → (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond S → Matrix (Fin N) (Fin N) ℂ)}

/-- **The inverse at `(e^{ia₀𝐁}, 0)` from the properties of the family** (`lem:unit-inverse-walks`(i)). -/
theorem ref_inverse_family (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) {CU δU : ℝ} (hCU : 0 ≤ CU) (hδU : 0 < δU)
    (hK : IsWalkFamily G (dataKind S) (dataKind S) 𝔔 CU 0 δU ω b K)
    (hπK : ∀ ι Φ, (projD hG S).comp (K ι Φ) = K ι Φ)
    (Sbs : Set (LBond S)) [Fintype Sbs] (n : ℕ) (hSbsn : ∀ c ∈ Sbs, c.1.1 = n) (q : Cube S hM hR)
    (Y : Set (Site (SequenceAverages.N0 S))) (B' : Form1 N (SequenceAverages.N0 S)) (hB'c : ∀ μ y, B' μ y ∈ G.lieC)
    {t₀ : ℝ} (ht₀ : 1 < t₀)
    (hadm : ∀ t : ℂ, ‖t‖ < t₀ → Admissible hD RW 𝔔 Set.univ (Quad.ofPair (AverageHolo.moveC 1 (t • B')) 0))
    {γf x : ℝ} (hγf : 0 < γf) (hγf1 : γf ≤ 1) (hx : 0 ≤ x)
    (hlie0 : ∀ f : LBond S → Mat, (∀ c, f c ∈ G.lie) →
      ∀ c, (∑' ι, K ι (Quad.ofPair (AverageHolo.moveC 1 ((0 : ℂ) • B')) 0)) f c ∈ G.lie)
    (hpos0 : ∀ f : LBond S → Mat, (∀ c, f c ∈ G.lie) → (∀ c, c ∉ Sbs → f c = 0) →
      γf * ∑ c : Sbs, hs2 (f c.1) ≤
        (∑ c : Sbs, ntr (f c.1 * (∑' ι, K ι (Quad.ofPair (AverageHolo.moveC 1 ((0 : ℂ) • B')) 0)) f c.1)).re)
    (hlong : ∀ ι, ¬ (ω ι).X ⊆ Y → ∀ c ∈ {c | c ∈ Sbs ∧ cm c ∈ enl q 0}, ∀ c' ∈ {c | c ∈ Sbs ∧ cm c ∈ enl q 0},
      ∀ Z, ‖entry (K ι (Quad.ofPair (AverageHolo.moveC 1 B') 0)) c c' Z‖ ≤
        b ι * Real.exp (-(11 * δU * (S.L : ℝ) ^ S.mM)) * Real.exp (-(δU / 2 * (ω ι).dist (cm c) (cm c'))) * ‖Z‖)
    (hsmT : 4 * (S.toContSeq).c1 (1 / 2) δU * (Real.sqrt N * (2 * (countND RW * CU) / t₀)) ≤ γf / 8)
    (hsmE : 4 * (S.toContSeq).c1 (1 / 2) (δU / 2) *
      (Real.sqrt N * (countND RW * CU * Real.exp (-(11 * δU * (S.L : ℝ) ^ S.mM)))) ≤ γf / 8)
    (hr1 : (S.toContSeq).r1 (1 / 2) (δU / 2) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hr2 : (S.toContSeq).r1 (1 / 2) δU ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) :
    let Sq : Set (LBond S) := {c | c ∈ Sbs ∧ cm c ∈ enl q 0}
    let Γs : Dat := ∑' t : {ι | (ω ι).X ⊆ Y}, K t.1 (Quad.ofPair (AverageHolo.moveC 1 B') 0)
    let θ := min (δU / 4) (min (δU / 2)
      (γf * δU / (6 * ((x + Real.sqrt N * (countND RW * CU)) + (x + 1)) * (4 * (S.toContSeq).c1 (1 / 2) (δU / 2)))))
    ∃ Γ : Dat, (FSqG hG Sq Γs x).comp Γ = restrBonds Sq ∧ Γ.comp (FSqG hG Sq Γs x) = restrBonds Sq ∧
      Γ.comp (restrBonds Sq) = Γ ∧ (restrBonds Sq).comp Γ = Γ ∧
      (∀ c c' Z, ‖entry Γ c c' Z‖ ≤ Real.sqrt N * (2 / γf * Real.exp (-(θ * S.dF (cm c) (cm c')))) * ‖Z‖) ∧
      ∀ f : LBond S → Mat, 3 / 4 * γf * ∑ c ∈ Finset.univ.filter (· ∈ Sq), hs2 (f c) ≤
        (∑ c ∈ Finset.univ.filter (· ∈ Sq), ntr ((f c).conjTranspose * FSqG hG Sq Γs x f c)).re := by
  intro Sq Γs θ
  have hRM : S.L ≤ S.R * S.L ^ S.mM := L_le_RM hR
  have hND : (0 : ℝ) ≤ countND RW := by unfold countND; positivity
  have hD0 : 0 ≤ countND RW * CU := mul_nonneg hND hCU
  -- the reference pairs
  have hΦ₀ := hadm 0 (by rw [norm_zero]; linarith)
  have hΦ₁ : Admissible hD RW 𝔔 Set.univ (Quad.ofPair (AverageHolo.moveC 1 B') 0) := by
    have h := hadm 1 (by rw [norm_one]; exact ht₀)
    rwa [one_smul] at h
  have hs0 := family_clm_summable hRM hδU.le hK _ hΦ₀
  have hs1 := family_clm_summable hRM hδU.le hK _ hΦ₁
  set Γ₀ := ∑' ι, K ι (Quad.ofPair (AverageHolo.moveC 1 ((0 : ℂ) • B')) 0) with hΓ₀
  set Γ₁ := ∑' ι, K ι (Quad.ofPair (AverageHolo.moveC 1 B') 0) with hΓ₁
  have hΓ₀c : ∀ f c, Γ₀ f c ∈ G.lieC := tsum_val_lieC hG (fun ι => hπK ι _) hs0
  have hΓ₁c : ∀ f c, Γ₁ f c ∈ G.lieC := tsum_val_lieC hG (fun ι => hπK ι _) hs1
  have hΓ₁₀c : ∀ f c, (Γ₁ - Γ₀) f c ∈ G.lieC := fun f c => by
    rw [ContinuousLinearMap.sub_apply, Pi.sub_apply]
    exact (GaugeGroup.mem_lieCSubmodule hG).1 (sub_mem ((GaugeGroup.mem_lieCSubmodule hG).2 (hΓ₁c f c))
      ((GaugeGroup.mem_lieCSubmodule hG).2 (hΓ₀c f c)))
  have hexp0 : IsWalkExpansion K (Quad.ofPair (AverageHolo.moveC 1 ((0 : ℂ) • B')) 0) Γ₀ := fun g => by
    rw [hΓ₀, clm_tsum_apply hs0]
    exact (clm_summable_apply hs0 g).hasSum
  have hexp1 : IsWalkExpansion K (Quad.ofPair (AverageHolo.moveC 1 B') 0) Γ₁ := fun g => by
    rw [hΓ₁, clm_tsum_apply hs1]
    exact (clm_summable_apply hs1 g).hasSum
  -- `eq:unit-entries` at `(1, 0)`
  have hent0 : ∀ c c' (Z : Mat), ‖entry Γ₀ c c' Z‖ ≤
      countND RW * CU * Real.exp (-(δU * S.dF (cm c) (cm c'))) * ‖Z‖ := fun c c' Z => by
    have h := expansion_entry_le hsep hδU.le hCU hK _ hΦ₀ Γ₀ hexp0 c c' Z
    rwa [zpow_zero, mul_one] at h
  -- the lemma of Schwarz
  have hsch : ∀ c c' (Z : Mat), ‖entry (Γ₁ - Γ₀) c c' Z‖ ≤
      2 * (countND RW * CU) / t₀ * Real.exp (-(δU * S.dF (cm c) (cm c'))) * ‖Z‖ := fun c c' Z => by
    have h := schwarz_entries hG hsep hδU.le hCU hK hB'c ht₀ hadm c c' Z
    rw [one_smul, zpow_zero, mul_one] at h
    rw [entry_sub]
    refine h.trans (le_of_eq ?_)
    ring
  -- the long terms
  have htr : ∀ c ∈ Sq, ∀ c' ∈ Sq, ∀ W : Mat,
      ‖entry ((restrBonds Sq).comp (Γ₁.comp (restrBonds Sq)) - (restrBonds Sq).comp (Γs.comp (restrBonds Sq)))
        c c' W‖ ≤ countND RW * CU * Real.exp (-(11 * δU * (S.L : ℝ) ^ S.mM)) *
          Real.exp (-(δU / 2 * S.dF (cm c) (cm c'))) * ‖W‖ := fun c hc c' hc' W =>
    trunc_entry_le_bd hsep hδU.le hCU hK {ι | (ω ι).X ⊆ Y} _ hΦ₁ Γ₁ hexp1 Sq c c' hc hc' (Real.exp_pos _).le
      (fun ι hι Z => hlong ι hι c hc c' hc' Z) W
  have h := unit_ref_core hG Sbs n hSbsn hRM q Γ₀ Γ₁ Γs hΓ₀c hΓ₁c hΓ₁₀c (D := countND RW * CU)
    (ε₁ := 2 * (countND RW * CU) / t₀) (εE := countND RW * CU * Real.exp (-(11 * δU * (S.L : ℝ) ^ S.mM)))
    hδU hD0 (by positivity) (by positivity) hγf hγf1 hx hent0 hsch htr hlie0 hpos0 hsmT hsmE hr1 hr2
  exact h

/-- **`F^U_□ = 1_{S_□}(x + Γ_s)1_{S_□}`.** -/
def FU (Sq : Set (LBond S)) (Γs : Dat) (x : ℝ) : Dat :=
  (restrBonds Sq).comp ((((x : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (LBond S → Mat) + Γs).comp (restrBonds Sq))

omit [NeZero N] in
/-- The sum of `hs2` over all bonds is that over `T` for a function vanishing off `T`. -/
lemma sum_hs2_filter (T : Set (LBond S)) (μ : LBond S → Mat) (hμ : ∀ c, c ∉ T → μ c = 0) :
    ∑ c, hs2 (μ c) = ∑ c ∈ Finset.univ.filter (· ∈ T), hs2 (μ c) := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun c _ => ?_
  split_ifs with h
  · rfl
  · rw [hμ c h]
    simp [hs2, ntr]

/-- **`lem:unit-inverse-walks`(i) at a given pair**: the inverse at `(e^{ia₀𝐁}, 0)` (`ref_inverse_family`) conjugated
by the gauge transformation `v` with `e^{ia₀𝐁} = 𝐔^v` on `Y` (`transfer_inverse_gen`, `pos_transfer`); on the
`𝔤^c`-valued functions it inverts `F^U_□ = 1_{S_□}(x + Σ_{ι ∈ I^U_□}𝒦_ι)1_{S_□}`. -/
theorem unit_inverse_at (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R)
    (h𝔔U : ∀ q r (Φ Φ' : Quad S N), Φ.U = Φ'.U → (Φ ∈ 𝔔 q r ↔ Φ' ∈ 𝔔 q r))
    (h𝔔loc : ∀ q r (Φ Φ' : Quad S N), Φ.EqOn Φ' (enl q (r + 9)) → (Φ ∈ 𝔔 q r ↔ Φ' ∈ 𝔔 q r))
    {CU δU : ℝ} (hCU : 0 ≤ CU) (hδU : 0 < δU)
    (hK : IsWalkFamily G (dataKind S) (dataKind S) 𝔔 CU 0 δU ω b K)
    (hindep : ∀ ι (Φ Φ' : Quad S N), Φ.U = Φ'.U → K ι Φ = K ι Φ')
    (hπK : ∀ ι Φ, (projD hG S).comp (K ι Φ) = K ι Φ)
    (Sbs : Set (LBond S)) [Fintype Sbs] (n : ℕ) (hSbsn : ∀ c ∈ Sbs, c.1.1 = n) (q : Cube S hM hR)
    (Y : Set (Site (SequenceAverages.N0 S))) (B' : Form1 N (SequenceAverages.N0 S)) (hB'c : ∀ μ y, B' μ y ∈ G.lieC)
    {t₀ : ℝ} (ht₀ : 1 < t₀)
    (hadm : ∀ t : ℂ, ‖t‖ < t₀ → Admissible hD RW 𝔔 Set.univ (Quad.ofPair (AverageHolo.moveC 1 (t • B')) 0))
    {γf x : ℝ} (hγf : 0 < γf) (hγf1 : γf ≤ 1) (hx : 0 ≤ x)
    (hlie0 : ∀ f : LBond S → Mat, (∀ c, f c ∈ G.lie) →
      ∀ c, (∑' ι, K ι (Quad.ofPair (AverageHolo.moveC 1 ((0 : ℂ) • B')) 0)) f c ∈ G.lie)
    (hpos0 : ∀ f : LBond S → Mat, (∀ c, f c ∈ G.lie) → (∀ c, c ∉ Sbs → f c = 0) →
      γf * ∑ c : Sbs, hs2 (f c.1) ≤
        (∑ c : Sbs, ntr (f c.1 * (∑' ι, K ι (Quad.ofPair (AverageHolo.moveC 1 ((0 : ℂ) • B')) 0)) f c.1)).re)
    (hlong : ∀ ι, ¬ (ω ι).X ⊆ Y → ∀ c ∈ {c | c ∈ Sbs ∧ cm c ∈ enl q 0}, ∀ c' ∈ {c | c ∈ Sbs ∧ cm c ∈ enl q 0},
      ∀ Z, ‖entry (K ι (Quad.ofPair (AverageHolo.moveC 1 B') 0)) c c' Z‖ ≤
        b ι * Real.exp (-(11 * δU * (S.L : ℝ) ^ S.mM)) * Real.exp (-(δU / 2 * (ω ι).dist (cm c) (cm c'))) * ‖Z‖)
    (hsmT : 4 * (S.toContSeq).c1 (1 / 2) δU * (Real.sqrt N * (2 * (countND RW * CU) / t₀)) ≤ γf / 8)
    (hsmE : 4 * (S.toContSeq).c1 (1 / 2) (δU / 2) *
      (Real.sqrt N * (countND RW * CU * Real.exp (-(11 * δU * (S.L : ℝ) ^ S.mM)))) ≤ γf / 8)
    (hr1 : (S.toContSeq).r1 (1 / 2) (δU / 2) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hr2 : (S.toContSeq).r1 (1 / 2) δU ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (Φ : Quad S N) (hΦ : Admissible hD RW 𝔔 Y Φ)
    (v : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ) (hv : ∀ y, v y ∈ G.carrier)
    (hvc : ∀ y, v y ∈ G.complexified)
    (hB : ∀ μ y, y ∈ Y → y + unit _ μ ∈ Y → AverageHolo.moveC 1 B' μ y = Φ.U.gauge v μ y) :
    let Sq : Set (LBond S) := {c | c ∈ Sbs ∧ cm c ∈ enl q 0}
    let F : Dat := FU Sq (∑' ι : {ι | (ω ι).X ⊆ Y}, K ι.1 Φ) x
    let θ := min (δU / 4) (min (δU / 2)
      (γf * δU / (6 * ((x + Real.sqrt N * (countND RW * CU)) + (x + 1)) * (4 * (S.toContSeq).c1 (1 / 2) (δU / 2)))))
    ∃ Γ : Dat, (FSqG hG Sq (∑' ι : {ι | (ω ι).X ⊆ Y}, K ι.1 Φ) x).comp Γ = restrBonds Sq ∧
      Γ.comp (FSqG hG Sq (∑' ι : {ι | (ω ι).X ⊆ Y}, K ι.1 Φ) x) = restrBonds Sq ∧
      Γ = Γ.comp (restrBonds Sq) ∧ Γ = (restrBonds Sq).comp Γ ∧
      (∀ μ : LBond S → Mat, (∀ c, μ c ∈ G.lieC) → (∀ c, Γ μ c ∈ G.lieC) ∧
        F (Γ μ) = restrBonds Sq μ ∧ Γ (F μ) = restrBonds Sq μ) ∧
      (∀ μ : LBond S → Mat, (∀ c, μ c ∈ G.lieC) → (∀ c, c ∉ Sq → μ c = 0) →
        3 / 4 * γf * ∑ c, hs2 (μ c) ≤ (∑ c ∈ Finset.univ.filter (· ∈ Sq),
          ntr ((μ c).conjTranspose * F μ c)).re) ∧
      ∀ c c' Z, ‖entry Γ c c' Z‖ ≤ Real.sqrt N * (2 / γf * Real.exp (-(θ * S.dF (cm c) (cm c')))) * ‖Z‖ := by
  intro Sq F θ
  have hRM : S.L ≤ S.R * S.L ^ S.mM := L_le_RM hR
  have hΦ₁ : Admissible hD RW 𝔔 Set.univ (Quad.ofPair (AverageHolo.moveC 1 B') 0) := by
    have h := hadm 1 (by rw [norm_one]; exact ht₀)
    rwa [one_smul] at h
  have hs1 := family_clm_summable hRM hδU.le hK _ hΦ₁
  have hΓs : ∀ f c, (∑' t : {ι | (ω ι).X ⊆ Y}, K t.1 (Quad.ofPair (AverageHolo.moveC 1 B') 0)) f c ∈ G.lieC :=
    tsum_val_lieC hG (fun t => hπK t.1 _) (hs1.subtype _)
  obtain ⟨Γ₀, h1, h2, h3, h4, hent, hpos⟩ := ref_inverse_family hG hsep hCU hδU hK hπK Sbs n hSbsn q Y B' hB'c
    ht₀ hadm hγf hγf1 hx hlie0 hpos0 hlong hsmT hsmE hr1 hr2
  obtain ⟨hF, Γ, hΓdef, hFΓ, hΓF, hΓR, hRΓ, hbd⟩ := transfer_inverse_gen hD hRM 𝔔 h𝔔U h𝔔loc hδU.le hK hindep Y Sq
    ((((x : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (LBond S → Mat) +
      (ContinuousLinearMap.id ℂ (LBond S → Mat) - projD hG S))) (projD hG S)
    (fun u hu f => shiftC_act hG x u hu f) (fun u hu f => projD_act hG u hu f) (fun f => projD_restr hG Sq f)
    Φ hΦ v hv hvc B' hB hΦ₁ Γ₀ h1 h2 h3 h4
  -- the values in `𝔤^c`
  have hvμ : ∀ μ : LBond S → Mat, (∀ c, μ c ∈ G.lieC) → ∀ c, (dataKind S).act v μ c ∈ G.lieC :=
    fun μ hμ c => RelativeAverage.Ad_mem_lieC_of_mem G (hv _) (hμ c)
  have hΓμ : ∀ μ : LBond S → Mat, (∀ c, μ c ∈ G.lieC) → ∀ c, Γ μ c ∈ G.lieC := by
    intro μ hμ c
    rw [hΓdef]
    show Ad ((v (cm c))⁻¹) (Γ₀ ((dataKind S).act v μ) c) ∈ G.lieC
    exact RelativeAverage.Ad_mem_lieC_of_mem G (G.carrier.inv_mem (hv _))
      (shift_inv_lie hG Sq _ Γ₀ hx hΓs h1 h4 _ (hvμ μ hμ) c)
  refine ⟨Γ, hFΓ, hΓF, hΓR.symm, hRΓ.symm, fun μ hμ => ⟨hΓμ μ hμ, ?_, ?_⟩, fun μ hμ hsupp => ?_,
    fun c c' Z => ?_⟩
  · rw [show F (Γ μ) = FSqG hG Sq (∑' ι : {ι | (ω ι).X ⊆ Y}, K ι.1 Φ) x (Γ μ) from
      F_eq_FSqG hG Sq _ x (Γ μ) (hΓμ μ hμ)]
    exact congrArg (fun T : Dat => T μ) hFΓ
  · rw [show F μ = FSqG hG Sq (∑' ι : {ι | (ω ι).X ⊆ Y}, K ι.1 Φ) x μ from F_eq_FSqG hG Sq _ x μ hμ]
    exact congrArg (fun T : Dat => T μ) hΓF
  · have hP := pos_transfer (Finset.univ.filter (· ∈ Sq)) (FSqG hG Sq (∑' ι : {ι | (ω ι).X ⊆ Y}, K ι.1 Φ) x)
      (FSqG hG Sq (∑' t : {ι | (ω ι).X ⊆ Y}, K t.1 (Quad.ofPair (AverageHolo.moveC 1 B') 0)) x) v hv hF
      (γ := 3 / 4 * γf) (fun g => ∀ c, g c ∈ G.lieC) (fun g hg => hvμ g hg) (fun g _ => hpos g) μ hμ
    rw [sum_hs2_filter Sq μ hsupp,
      show F μ = FSqG hG Sq (∑' ι : {ι | (ω ι).X ⊆ Y}, K ι.1 Φ) x μ from F_eq_FSqG hG Sq _ x μ hμ]
    convert hP using 3 <;> (ext c; simp only [Finset.mem_filter])
  · exact hbd (fun c c' => Real.sqrt N * (2 / γf * Real.exp (-(θ * S.dF (cm c) (cm c'))))) hent c c' Z

end WalkFamilies
end CoreLean

end
