module

public import CoreLean.SecondOperatorWalksIII
public import CoreLean.ParamFinalE
public import CoreLean.ParamFinalG
public import CoreLean.ParamZUniv
public import CoreLean.TripleZBridge

@[expose] public section

/-! # `lem:remainder-local`(i), RL3-4: `ℋ_n((1, …, 1); 𝔟)` is the field of `prop:action-fluctuation`

The proof of `lem:remainder-local`(i): "the families of Proposition `prop:parameter-field`(i) are expansions of `H`,
`H₀`, and `G̃` there, and at `s = (1, …, 1)` the operators with parameters are these operators and
`ℋ_n((1, …, 1); 𝔟) = ℋ_n(𝔟)`". On the domain `Ω_D`, with the parameters `1` on all cells `σ₀` not in the centre:
* the operators with parameters are the operators of the expansions (`opParam_of_one`), which are the operators of
  `thm:critical` (`ParamMatch`, `hpiD_eq_dirichletHpi`);
* `Z(σ₀)` holds every fine site of `Ω_D` and the first ends of its layer bonds (`ParamZUniv`), and `H`, `H₀` read the
  data at these bonds only (`dirichletHpi_extend_restrict`, `dirichletH0_extend_restrict`, `restrict_extRows`);
* the function of the triple is then the critical solution (`TripleZBridge.tripleSolCan_eq_critical`), the force
  `G̃𝐉` vanishing at a critical configuration.
* `dirichletH0_extend_restrict`, `restrict_extRows`, `paramField_one_eq_critical`. -/

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity SequenceOperators Transports
  RetainedVariational

variable {N : ℕ} [NeZero N] {S : SeqDom} {ΩD : Set (Tor (ellT S.L S.mT))} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}

local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "F1" => Form1 N (SequenceAverages.N0 S)
local notation "Src" => Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)
local notation "Q4" => Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
  Form1 N (SequenceAverages.N0 S)
local notation "DD" => S.ef ⁻¹' ΩD
local notation "lg" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ => LogM (W : Matrix (Fin N) (Fin N) ℂ)

/-- `H₀` reads its data at the retained layer bonds only. -/
theorem dirichletH0_extend_restrict {G : GaugeGroup N} (hG : G.LieInput) (Ω : Set (Tor (ellT S.L S.mT)))
    (U : Config N (SequenceAverages.N0 S)) (ν : LBond S → Mat) :
    dirichletH0 hG Ω U (retainedLayerExtendL Ω (retainedLayerRestrictL Ω ν)) = dirichletH0 hG Ω U ν := by
  have hRead (u : BlockFormDirichlet.retainedLayerBonds S Ω → Mat) :
      retainedLayerRestrictL Ω (retainedLayerExtendL Ω u) = u := by
    funext c
    rw [retainedLayerExtendL_eq]
    simp [BlockFormDirichlet.extendLayerData, retainedLayerRestrictL]
  unfold dirichletH0
  dsimp only
  simp only [LinearMap.comp_apply, retainedLayerInverseL, hRead]

/-- The extension of the rows of `Z` by `0`, restricted to the retained layer bonds, is `rowsTo`. -/
theorem restrict_extRows {Ω Z : Set Torus} (hRows : ∀ c ∈ BlockFormDirichlet.retainedLayerBonds S Ω, c.1.2.1 ∈ Z)
    (ν : retainedTripleSetRows Z → Mat) : retainedLayerRestrictL Ω (extRows Z ν) = rowsTo hRows ν := by
  funext c
  have h1 : c.val ∈ retainedTripleSetRows (S := S) Z := hRows c.val c.prop
  show extRows Z ν c.val = ν ⟨c.val, h1⟩
  simp only [extRows, dif_pos h1]

/-- **`ℋ_n((1, …, 1); 𝔟)` is the critical solution** on the domain `Ω_D`, at a quadruple `Φ = Quad.move U v` at which the
families are expansions of the operators `H`, `H₀`, `G̃`, these are the operators of `thm:critical`, the second entry is
the current, `G̃𝐉 = 0` (a critical configuration), for data `𝔟` small for the balls of the triple and of the chart. -/
theorem paramField_one_eq_critical {G : GaugeGroup N} (hG : G.LieInput)
    {hD : GridDirichlet S hM hR ΩD} [Fact (S.IsWide ΩD)] {RW : ℕ} {m n : ℕ} {Yc : Set Torus}
    {κp β B δ θ ccube cE γ : ℝ} {RX : ℕ} {IH I0 IT : Type}
    {ωH : IH → RWalk hD RW} {KH : IH → Quad S N → (LBond S → Mat) →L[ℂ] F1}
    {ω0 : I0 → RWalk hD RW} {K0 : I0 → Quad S N → (LBond S → Mat) →L[ℂ] F1}
    {ωT : IT → RWalk hD RW} {KT : IT → Quad S N → Src →L[ℂ] F1} {c₁₂ C₁₉ a₃ a₅ : ℝ}
    (hPF : PFConclusions hG m n Yc κp β B δ θ ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ C₁₉ a₃ a₅) (hκ : 0 < κp)
    (hmn : m + n ≤ S.mT + S.k) (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (hnn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (σ₀ : Finset Torus) (hσ₀ : (σ₀ : Set Torus) = paramCubes (S := S) m n Yc)
    (U : Config N (SequenceAverages.N0 S)) (v : Q4) (hv : LieCQuad G v) (hskew : ∀ μ ν x, v.2.1 μ ν x = -v.2.1 ν μ x)
    (hadm : Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β)
      (YSigma (S := S) m n Yc (σ₀ : Set Torus)) (Quad.move U v))
    -- the expansions and the identifications at the quadruple
    (hexpH : IsWalkExpansion KH (Quad.move U v) (LinearMap.toContinuousLinearMap (hpiD hG DD (Quad.move U v))))
    (hHid : hpiD hG DD (Quad.move U v) = dirichletHpi hG ΩD (Quad.move U v).U (Quad.move U v).J)
    (Inv : (LBond S → Mat) →L[ℂ] (LBond S → Mat))
    (hexp0 : IsWalkExpansion K0 (Quad.move U v)
      ((LinearMap.toContinuousLinearMap (SFBounds.GsD S hG (fun _ => True) lg (Quad.move U v).U 1 DD
        (PairConcrete.aC_ne S))).comp
        ((LinearMap.toContinuousLinearMap (QseqStar S (fun _ => True) lg (Quad.move U v).U)).comp Inv)))
    (hH0id : ∀ ν, dirichletH0 hG ΩD (Quad.move U v).U ν = SFBounds.GsD S hG (fun _ => True) lg (Quad.move U v).U 1 DD
      (PairConcrete.aC_ne S) (QseqStar S (fun _ => True) lg (Quad.move U v).U (Inv (projD hG S ν))))
    (hexpT : IsWalkExpansion KT (Quad.move U v) ((LinearMap.toContinuousLinearMap (gtD hG DD (Quad.move U v))).comp
      (LinearMap.toContinuousLinearMap (fSource (Quad.move U v).U))))
    (hTid : gtD hG DD (Quad.move U v) = retainedSecondProjectedGreen hG ΩD (Quad.move U v).U (Quad.move U v).J)
    -- the background
    (hJ : (Quad.move U v).J = current (PairConcrete.aC S) hG (Quad.move U v).U)
    (hsrc : retainedTripleSource (Quad.move U v).U v.2 = current (PairConcrete.aC S) hG (Quad.move U v).U)
    (hcrit : retainedSecondProjectedGreen hG ΩD (Quad.move U v).U (current (PairConcrete.aC S) hG (Quad.move U v).U)
      (current (PairConcrete.aC S) hG (Quad.move U v).U) = 0)
    {α₀ a₄ B_H C₆ : ℝ} (d : RetainedCriticalSolutionData hG (Quad.move U v).U α₀ a₄ B_H C₆ ΩD)
    -- the data
    (𝔟 : retainedTripleSetRows (ZSigma hD m n Yc (σ₀ : Set Torus)) → Mat) (h𝔟 : ∀ c, 𝔟 c ∈ G.lieC)
    (hX5 : C₁₉ * Real.exp (16 * κp) * retainedTripleSetLayerNorm (ZSigma hD m n Yc (σ₀ : Set Torus)) (fun _ => 1) 𝔟 ≤
      min a₄ a₅)
    (hX4 : C₁₉ * Real.exp (112 * κp) *
      (5 * (S.L : ℝ) ^ 4 * (S.L : ℝ) ^ (2 * β) * γ *
        (C₁₉ * Real.exp (16 * κp) * retainedTripleSetLayerNorm (ZSigma hD m n Yc (σ₀ : Set Torus)) (fun _ => 1) 𝔟) +
        (C₁₉ * Real.exp (16 * κp) * retainedTripleSetLayerNorm (ZSigma hD m n Yc (σ₀ : Set Torus)) (fun _ => 1) 𝔟) ^ 2)
      ≤ a₄)
    (hXr : C₁₉ * Real.exp (112 * κp) *
      (5 * (S.L : ℝ) ^ 4 * (S.L : ℝ) ^ (2 * β) * γ *
        (C₁₉ * Real.exp (16 * κp) * retainedTripleSetLayerNorm (ZSigma hD m n Yc (σ₀ : Set Torus)) (fun _ => 1) 𝔟) +
        (C₁₉ * Real.exp (16 * κp) * retainedTripleSetLayerNorm (ZSigma hD m n Yc (σ₀ : Set Torus)) (fun _ => 1) 𝔟) ^ 2) +
      C₁₉ * Real.exp (16 * κp) * retainedTripleSetLayerNorm (ZSigma hD m n Yc (σ₀ : Set Torus)) (fun _ => 1) 𝔟 <
        min a₃ (retainedLinearisingRadius S.L d.c₄ d.κ d.κ' d.B))
    (hγ0 : 0 ≤ γ) :
    let hRows := (by rw [hσ₀]; exact ZSigma_all_rows hD m n Yc :
      ∀ c ∈ BlockFormDirichlet.retainedLayerBonds S ΩD, c.1.2.1 ∈ ZSigma hD m n Yc (σ₀ : Set Torus))
    (paramField hG m n Yc σ₀ ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam σ₀ fun _ => 1) (Quad.move U v) 𝔟).val =
      retainedCriticalSolution d (rowsTo hRows 𝔟) := by
  intro hRows
  set s := extendParam σ₀ fun _ => (1 : ℂ)
  have hZ : S.ef ⁻¹' ΩD ⊆ S.ef ⁻¹' (ZSigma hD m n Yc (σ₀ : Set Torus))  := by
    rw [hσ₀]; exact ef_preimage_ZSigma_all hD m n Yc
  have hs1 : ∀ c ∈ paramCubes (S := S) m n Yc, s c = 1 := by
    intro c hc
    have hc' : c ∈ σ₀ := by rw [← Finset.mem_coe, hσ₀]; exact hc
    simp only [s, extendParam, dif_pos hc']
  -- the conclusions of `prop:parameter-field` at the quadruple and the parameters `1`
  obtain ⟨⟨hopH, hopH0, hopG, -⟩, -, -, -, -, -, -, -, hix, -⟩ :=
    hPF σ₀ (le_of_eq hσ₀) U (fun _ => 1) v hv hskew hadm (fun c => by
      rw [norm_one]; have := Real.exp_lt_exp.2 hκ; rwa [Real.exp_zero] at this)
  obtain ⟨B', c₄, κ, κ', C₇, ha3, ha5, h4, hC71, hB'0, hB'b, hC7b, hH0b, D, -, hFPD⟩ := hix
  set op := paramTripleOps hG (ZSigma hD m n Yc (σ₀ : Set Torus)) m n Yc ωH KH ω0 K0 ωT KT s (Quad.move U v)
  set J := current (PairConcrete.aC S) hG (Quad.move U v).U
  -- the operators of the triple
  have hH : ∀ ν, (op.H ν).val = retainedLinearisingHpi hG ΩD (Quad.move U v).U J (rowsTo hRows ν) := fun ν => by
    rw [hopH ν, opParam_of_one hmn hs1 ωH KH (Quad.move U v) _ hexpH]
    show hpiD hG DD (Quad.move U v) (extRows (ZSigma hD m n Yc (σ₀ : Set Torus)) ν) = _
    rw [hHid, hJ, ← dirichletHpi_extend_restrict, restrict_extRows hRows]
    rfl
  have hH₀ : (op.H₀ 𝔟).val = dirichletH0 hG ΩD (Quad.move U v).U (retainedLayerExtendL ΩD (rowsTo hRows 𝔟)) := by
    rw [hopH0 𝔟, opParam_of_one hmn hs1 ω0 K0 (Quad.move U v) _ hexp0, ← restrict_extRows hRows,
      dirichletH0_extend_restrict, hH0id]
    have hp : projD hG S (extRows (ZSigma hD m n Yc (σ₀ : Set Torus)) 𝔟) = extRows (ZSigma hD m n Yc (σ₀ : Set Torus)) 𝔟 := by
      funext c
      rw [projD_apply]
      unfold extRows
      split_ifs with h
      · exact RelativeAverage.piProj_self hG (h𝔟 _)
      · exact RelativeAverage.piProj_self hG (G.lieCSubmodule hG).zero_mem
    rw [hp]
    rfl
  have hGr : ∀ X : F1, (op.green (retainedTripleCompress hG (ZSigma hD m n Yc (σ₀ : Set Torus)) X)).val = retainedSecondProjectedGreen hG ΩD (Quad.move U v).U J X := by
    intro X
    rw [hopG, opParam_of_one hmn hs1 ωT KT (Quad.move U v) _ hexpT]
    show gtD hG DD (Quad.move U v) (fSource (Quad.move U v).U (0, 0, (retainedTripleCompress hG (ZSigma hD m n Yc (σ₀ : Set Torus)) X).val)) = _
    have hf : fSource (Quad.move U v).U (0, 0, (retainedTripleCompress hG (ZSigma hD m n Yc (σ₀ : Set Torus)) X).val) = (retainedTripleCompress hG (ZSigma hD m n Yc (σ₀ : Set Torus)) X).val := by
      simp only [fSource, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply,
        map_zero, zero_add]
    have hc : (retainedTripleCompress hG (ZSigma hD m n Yc (σ₀ : Set Torus)) X).val =
        piF1 hG (S.ef ⁻¹' (ZSigma hD m n Yc (σ₀ : Set Torus))) X := rfl
    rw [hf, hTid, hJ, hc, ← retained_nested_projected_green_compress hG ΩD _ _ (piF1 hG _ X), piF1_piF1_sub (hG := hG) hZ X,
      retained_nested_projected_green_compress]
  -- the force
  set f := op.green (retainedTripleCompress hG (ZSigma hD m n Yc (σ₀ : Set Torus)) (retainedTripleSource (Quad.move U v).U ((Quad.move U v).K, (Quad.move U v).ψ, (Quad.move U v).p)))
  have hfv : f.val = retainedSecondProjectedGreen hG ΩD (Quad.move U v).U J J := by
    rw [hGr]
    exact congrArg _ hsrc
  have hf0 : landauFieldNorm (Quad.move U v).U (fun _ => 1) f.val = 0 := by
    rw [hfv, hcrit]
    exact landauFieldNorm_zero' (Quad.move U v).U
  -- the sizes
  set nb := retainedTripleSetLayerNorm (ZSigma hD m n Yc (σ₀ : Set Torus)) (fun _ => 1) 𝔟
  have hnb0 : 0 ≤ nb := layerNorm_nonneg' (ZSigma hD m n Yc (σ₀ : Set Torus)) 𝔟
  set X := C₁₉ * Real.exp (16 * κp) * nb
  have hnA : landauFieldNorm (Quad.move U v).U (fun _ => 1) (op.H₀ 𝔟).val ≤ X :=
    (hH0b 𝔟 h𝔟).trans (mul_le_mul_of_nonneg_right hB'b hnb0)
  have hnA0 : 0 ≤ landauFieldNorm (Quad.move U v).U (fun _ => 1) (op.H₀ 𝔟).val :=
    landauFieldNorm_nonneg _ _ (fun _ => zero_le_one) _
  have hΓγ : 0 ≤ 5 * (S.L : ℝ) ^ 4 * (S.L : ℝ) ^ (2 * β) * γ := mul_nonneg (by positivity) hγ0
  have hbudget : C₇ * (5 * (S.L : ℝ) ^ 4 * (S.L : ℝ) ^ (2 * β) * γ * landauFieldNorm (Quad.move U v).U (fun _ => 1) (op.H₀ 𝔟).val +
      landauFieldNorm (Quad.move U v).U (fun _ => 1) (op.H₀ 𝔟).val ^ 2) ≤
      C₁₉ * Real.exp (112 * κp) * (5 * (S.L : ℝ) ^ 4 * (S.L : ℝ) ^ (2 * β) * γ * X + X ^ 2) := by
    have h1 : 5 * (S.L : ℝ) ^ 4 * (S.L : ℝ) ^ (2 * β) * γ * landauFieldNorm (Quad.move U v).U (fun _ => 1) (op.H₀ 𝔟).val +
        landauFieldNorm (Quad.move U v).U (fun _ => 1) (op.H₀ 𝔟).val ^ 2 ≤
        5 * (S.L : ℝ) ^ 4 * (S.L : ℝ) ^ (2 * β) * γ * X + X ^ 2 :=
      add_le_add (mul_le_mul_of_nonneg_left hnA hΓγ) (pow_le_pow_left₀ hnA0 hnA 2)
    have h2 : 0 ≤ 5 * (S.L : ℝ) ^ 4 * (S.L : ℝ) ^ (2 * β) * γ * landauFieldNorm (Quad.move U v).U (fun _ => 1) (op.H₀ 𝔟).val +
        landauFieldNorm (Quad.move U v).U (fun _ => 1) (op.H₀ 𝔟).val ^ 2 := by positivity
    calc _ ≤ C₇ * (5 * (S.L : ℝ) ^ 4 * (S.L : ℝ) ^ (2 * β) * γ * X + X ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (zero_le_one.trans hC71)
      _ ≤ _ := mul_le_mul_of_nonneg_right hC7b
          (add_nonneg (mul_nonneg hΓγ (mul_nonneg (hB'0.le.trans hB'b) hnb0)) (sq_nonneg _))
  -- the bridge
  have hFP' := hFPD
  rw [ha3] at hXr ⊢
  have key := tripleSolCan_eq_critical (E := ℂ) (q₀ := 0) (V := fun _ => (Quad.move U v).U) (s := fun _ => ((Quad.move U v).K, (Quad.move U v).ψ, (Quad.move U v).p))
    (opF := fun _ => op) (Fact.out : S.IsWide ΩD) hRM hnn hZ hRows hFP' hH hGr hsrc d ha5 (ha3 ▸ h4) 𝔟 hH₀ f hfv
    ((hnA.trans hX5).trans (min_le_right _ _)) (by rw [hf0]; positivity)
    ((hnA.trans hX5).trans (min_le_left _ _))
    (by beta_reduce; rw [hf0, mul_zero, zero_add]; exact hbudget.trans hX4)
    (by beta_reduce; rw [hf0, mul_zero, zero_add]; linarith only [hbudget, hXr, hnA])
  exact key
