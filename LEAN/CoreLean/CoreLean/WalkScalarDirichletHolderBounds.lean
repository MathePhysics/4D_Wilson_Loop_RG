module

public import CoreLean.WalkScalarDirichletUniformData
public import CoreLean.WalkScalarHolderCatalogue
public import CoreLean.WalkScalarDirichletFirstHolderUniform
public import CoreLean.WalkScalarDirichletMixedHolderUniform
public import CoreLean.WalkScalarDirichletTransposeHolderUniform

@[expose] public section

/-! The common local Hölder bounds on the actual scalar walks. -/

namespace CoreLean.WalkLocal

open Lattices WalkBridge PartitionUnity SmallFieldBlocks SmallFieldDecay SFBounds SFBox
  CompressedInverse Transports
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The three local scalar Hölder estimates at a common rate and step coefficient. -/
def ScalarWalkHolderClaims (S : SeqDom) (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
    {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
    (V : Config N (SequenceAverages.N0 S)) (β₀ η C_w B₁ B₂ r : ℝ) : Prop :=
  let M := (S.L : ℝ) ^ S.mM
  ∀ (q : (WalkBridge.toScales S hM hR).Idx) (l : List (WalkBridge.toScales S hM hR).Idx),
    (toDomainsDirichlet S hM hR hD).InD q → (toDomainsDirichlet S hM hR hD).InD (WalksG.lastCube q l) →
  ∀ β : ℝ, 0 ≤ β → β ≤ β₀ →
  ∀ (y p : Bp S) (ζ : Site (SequenceAverages.N0 S) → ℝ) {Z₀ Zβ : ℝ}, 0 ≤ Z₀ → 0 ≤ Zβ →
    BlockHolderCutoff S y β ζ Z₀ Zβ →
  ∀ (s : Bool) (κ : Fin 4) (t : Bool) (ν : Fin 4) (f : Site (SequenceAverages.N0 S) → Mat)
    {A B : ℝ}, 0 ≤ A → 0 ≤ B → (∀ x, aB S p ≤ (Blocks.dinf x p.1 : ℝ) → f x = 0) →
    (∀ x, ‖f x‖ ≤ A) → ∀ Dω : ℝ, 0 ≤ Dω →
    let H := hCDir (N := N) S hM hR hD
    let G := fun r => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD r))
      (scalarCubeOp hM hR hme heM hD V r)
    let Δ := DeltaS S.toDomSeq V (Wf S V)
    let P := (Z₀ + Zβ) * (C_w / M) ^ l.length * Real.exp (-(r * Dω))
    (WalksG.IsLow (ptsB hM hR) (dB S) l y p Dω →
      holderNorm S.L (S.toDomSeq.sc y.1) V β
        (fun (_ : Unit) x => (ζ x : ℂ) • Dd s V κ (WalksG.walkTerm Δ H G q l f) x) ≤
        B₁ * aB S y * P * A) ∧
    (WalksG.IsLow (ptsB hM hR) (dB S) (q :: l).reverse.tail y p Dω →
      holderNorm S.L (S.toDomSeq.sc y.1) V β
        (fun (_ : Unit) x => (ζ x : ℂ) • scalarDirichletWalkT hM hR hme heM hD V q l (Dd s V κ f) x) ≤
        B₁ * aB S y * P * A) ∧
    (WalksG.IsLow (ptsB hM hR) (dB S) l y p Dω →
      holderNorm S.L (S.toDomSeq.sc p.1) V (β + η) (fun (_ : Unit) => f) ≤ B →
      holderNorm S.L (S.toDomSeq.sc y.1) V β
        (fun (_ : Unit) x => (ζ x : ℂ) • Dd s V κ (WalksG.walkTerm Δ H G q l (Dd t V ν f)) x) ≤
        B₂ * P * (B + 3 * A))
/-- The first, reversed, and mixed local Hölder estimates with uniform
coefficients, a common step factor, and preserved spatial decay. -/
theorem scalar_dirichlet_walk_holder_bounds (R : SeqDom) (C₁ C₂ C_w : ℝ)
    (hC₁ : 0 ≤ C₁) (hLip : ∀ x y, |prof x - prof y| ≤ C₁ * |x - y|)
    (hC₂ : 0 ≤ C₂) (hSecond : ∀ x a b,
      |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤ C₂ * (|a| * |b|))
    (hC_w : 0 < C_w) (β₀ η : ℝ) (hβ₀ : 0 ≤ β₀) (hβ₁ : β₀ < 1) (hη : 0 < η) :
    ∃ B₁ B₂ : ℝ, 0 ≤ B₁ ∧ 0 ≤ B₂ ∧
      ∀ S : SeqDom, S.L = R.L → ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
        {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM), 3 ≤ S.mM →
        ∀ {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD),
          WideDom S (S.ef ⁻¹' ΩD) →
        ∀ (V : Config N (SequenceAverages.N0 S)) (α : ℝ), RetainedScalarWalkData S hM hR hme heM hD V α →
          let M := (S.L : ℝ) ^ S.mM
          let c := S.toContSeq.c1 (3 / 8) (dsf0 S)
          let c₁ := S.toContSeq.c1 (7 / 16) (dsf0 S)
          Cw S N (dsf0 S) α C₁ C₂ * c₁ ≤ C_w →
          Cw S N (dsf0 S) α C₁ C₂ * c ≤ C_w →
          bSE S S N (dsf0 S) C₁ C₂ * M * c ≤ C_w →
        ∀ r : ℝ, r ≤ 3 / 8 * dsf0 R →
          ScalarWalkHolderClaims S hM hR hme heM hD V β₀ η C_w B₁ B₂ r := by
  obtain ⟨K, hK, hOne, hMix₀⟩ := exists_scalar_walk_holder_catalogue R N C₁ C₂ C_w hC₁ hC₂ hC_w β₀ hβ₀ hβ₁
  obtain ⟨K', hK', hMix⟩ := hMix₀ η hη
  let L := (R.L : ℝ)
  let σ := 7 / 16 * dsf0 R
  let C := 4 * L * (2 + 1) + L + 1
  let D := 16 * (L + 3) ^ 4 * L ^ 4 * C * L ^ 2
  let B₁ := D * Real.exp (σ * (16 * L + 4 + (8 * L ^ 2 + 2))) * K
  let B₂ := C * Real.exp (2 * σ * (8 * L + 2)) * K'
  have hD₀ : 0 ≤ D := by dsimp only [D, C, L]; positivity
  have hC₀ : 0 ≤ C := by dsimp only [C, L]; positivity
  refine ⟨B₁, B₂, by dsimp only [B₁]; positivity, by dsimp only [B₂]; positivity, ?_⟩
  intro S hSL hM hR e m' hme heM hM₃ ΩD hD hWide V α hData M c c₁ hStepF hStepM hStepT r hr
  unfold ScalarWalkHolderClaims
  intro _ q l hq hLast β hβ hβb y p ζ Z₀ Zβ hZ₀ hZβ hζ s κ t ν f A B hA hB hf hfA Dω hDω₀ H G Δ P
  have hδ := dsf0_pos S
  have hδR : dsf0 S = dsf0 R := by simp only [dsf0, hSL]
  have hLpos : (0 : ℝ) < S.toContSeq.L := by change (0 : ℝ) < S.L; exact_mod_cast S.Lpos
  have hc : 0 < c := by dsimp only [c, Summation.ContSeq.c1]; positivity
  have hc₁ : 0 < c₁ := by dsimp only [c₁, Summation.ContSeq.c1]; positivity
  have hM₀ : 0 < M := by dsimp only [M]; change (0 : ℝ) < (S.toContSeq.L : ℝ) ^ S.mM; positivity
  let BF := C_w / c₁
  let BM := C_w / c
  let bt := BM / M
  have hBF : 0 < BF := div_pos hC_w hc₁
  have hBM : 0 < BM := div_pos hC_w hc
  have hbt : 0 < bt := div_pos hBM hM₀
  have hCoefF : Cw S N (dsf0 S) α C₁ C₂ ≤ BF := (le_div_iff₀ hc₁).2 hStepF
  have hCoefM : Cw S N (dsf0 S) α C₁ C₂ ≤ BM := (le_div_iff₀ hc).2 hStepM
  have hCoefT : bSE S S N (dsf0 S) C₁ C₂ ≤ bt := (le_div_iff₀ hM₀).2 ((le_div_iff₀ hc).2 hStepT)
  let ε := Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)
  let ρ := (7 / 8 * dsf0 S - ε) / 2
  have hε := logL_div_le S hδ ((r1_716_le S hδ).trans hData.summation_size)
  have hε₀ : 0 ≤ ε := div_nonneg (Real.log_nonneg (by exact_mod_cast S.Lpos)) S.RMS_pos.le
  have hρ₀ : 0 ≤ ρ := by dsimp only [ρ]; linarith only [hε, hδ]
  have hρ₁ : 3 / 8 * dsf0 R ≤ ρ := by dsimp only [ρ]; linarith only [hε, hδR]
  have hρ₂ : ρ ≤ σ := by dsimp only [ρ, σ]; linarith only [hε₀, hδR]
  have hσ₁ : 3 / 8 * dsf0 R ≤ σ := by dsimp only [σ]; have := dsf0_pos R; linarith
  have hFrame q hq := (hData.cubes q hq).2.2
  have hW q hq := (hData.cubes q hq).1
  let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
  have hT : T.L = R.L := hSL
  have hSingle γ (hγ : 1 / 2 ≤ γ) (hγ' : γ ≤ max β₀ (1 / 2)) :=
    hOne T S hT hSL α γ hData.strength_nonneg hData.strength_le hγ hγ' hρ₀
  have hMixed β' γ (hβl : min η (1 / 2) ≤ β') (hβu : β' ≤ max β₀ (1 / 2)) (hγ : η ≤ γ) :=
    hMix T S hT hSL α β' γ hData.strength_nonneg hData.strength_le hβl hβu hγ
  have hE (r : ℝ) (hr : r ≤ σ) :
      Real.exp (r * (16 * L + 4 + (8 * L ^ 2 + 2))) ≤
        Real.exp (σ * (16 * L + 4 + (8 * L ^ 2 + 2))) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hr (by dsimp only [L]; positivity))
  have hB₁ (r : ℝ) (hr : r ≤ σ) :
      D * Real.exp (r * (16 * L + 4 + (8 * L ^ 2 + 2))) * K ≤ B₁ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hE r hr) hD₀) hK
  have hB₂ : C * Real.exp (2 * ρ * (8 * L + 2)) * K' ≤ B₂ := by
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC₀) hK'
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hρ₂ (by norm_num)) (by dsimp only [L]; positivity)
  have hd (r' : ℝ) (hr' : r ≤ r') :
      Real.exp (-(r' * Dω)) ≤ Real.exp (-(r * Dω)) :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hr' hDω₀))
  have hStep (q : ℝ) (hq : 0 < q) : (C_w / q) / M * q = C_w / M := by field_simp [hq.ne', hM₀.ne']
  have hz : 0 ≤ Z₀ + Zβ := add_nonneg hZ₀ hZβ
  have hp₀ : 0 ≤ C_w / M := div_nonneg hC_w.le hM₀.le
  have hBound (F a r' A' : ℝ) (hF : 0 ≤ F) (hFr : F ≤ a) (ha : 0 ≤ A') (hr' : r ≤ r') :
      F * (Z₀ + Zβ) * (C_w / M) ^ l.length * Real.exp (-(r' * Dω)) * A' ≤ a * P * A' := by
    have ha₀ := hF.trans hFr
    exact (mul_le_mul_of_nonneg_right (mul_le_mul
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hFr hz) (pow_nonneg hp₀ _))
      (hd r' hr') (Real.exp_pos _).le (by positivity)) ha).trans_eq (by dsimp only [P]; ring)
  let df := (16 : ℝ) * ((S.L : ℝ) + 3) ^ 4 * (S.L : ℝ) ^ 4 *
    (4 * (S.L : ℝ) * (2 + 1) + S.L + 1) * (S.L : ℝ) ^ 2
  let x := 16 * (S.L : ℝ) + 4 + (8 * (S.L : ℝ) ^ 2 + 2)
  have hdf : df = D := by simp only [df, D, C, L, hSL]
  have hx : x = 16 * L + 4 + (8 * L ^ 2 + 2) := by simp only [x, L, hSL]
  have hσ : 7 / 16 * dsf0 S = σ := by dsimp only [σ]; rw [hδR]
  refine ⟨?_, ?_, ?_⟩
  · intro hLow
    have h := scalar_dirichlet_walk_first_holder_uniform hM hR hme heM hD V hM₃ hC₁ hLip hC₂ hSecond
      hFrame hW hWide (by norm_num) hData.bond (by norm_num) hData.transport hBF.le hCoefF
      ((r1_716_le S hδ).trans hData.summation_size) hData.region_size hData.fine_size
      hq hβ₁ hK (fun γ hγ hγ' => (hSingle γ hγ hγ').2.1)
      β hβ hβb y ζ hZ₀ hZβ hζ s κ l p f hA hf hfA Dω hLow
    have hh : BF / M * c₁ = C_w / M := hStep c₁ hc₁
    change _ ≤ (df * Real.exp (7 / 16 * dsf0 S * x) * K) * (Z₀ + Zβ) * aB S y * (BF / M * c₁) ^ l.length *
      Real.exp (-(7 / 16 * dsf0 S * Dω)) * A at h
    rw [hdf, hx, hσ, hh] at h
    change _ ≤ B₁ * (Z₀ + Zβ) * aB S y * (C_w / M) ^ l.length * Real.exp (-(σ * Dω)) * A at h
    have he : B₁ * (Z₀ + Zβ) * aB S y * (C_w / M) ^ l.length * Real.exp (-(σ * Dω)) * A =
        (B₁ * aB S y) * (Z₀ + Zβ) * (C_w / M) ^ l.length * Real.exp (-(σ * Dω)) * A := by ring
    exact h.trans ((le_of_eq he).trans (hBound (B₁ * aB S y) (B₁ * aB S y) σ A
      (by have := (aB_pos S y).le; positivity) le_rfl hA (hr.trans hσ₁)))
  · intro hLow
    have h := scalar_dirichlet_walk_transpose_holder_uniform hM hR hme heM hD V hM₃
      hData.strength_nonneg hC₁ hLip hC₂ hSecond hFrame hW hWide (by norm_num) hData.transport
      hbt hCoefT hData.summation_size hData.region_size hData.fine_size hβ₁ hK
      (hSingle (1 / 2) le_rfl (le_max_right _ _)).1 (fun γ hγ hγ' => (hSingle γ hγ hγ').2.2)
      β hβ hβb y ζ hZ₀ hZβ hζ q l hq hLast s κ p f hA hf hfA Dω hLow
    have hh : bt * c = C_w / M := hStep c hc
    let Bρ := D * Real.exp (ρ * (16 * L + 4 + (8 * L ^ 2 + 2))) * K
    change _ ≤ (df * Real.exp (ρ * x) * K) * (Z₀ + Zβ) * aB S y * (bt * c) ^ l.length *
      Real.exp (-(ρ * Dω)) * A at h
    rw [hdf, hx, hh] at h
    change _ ≤ Bρ * (Z₀ + Zβ) * aB S y * (C_w / M) ^ l.length * Real.exp (-(ρ * Dω)) * A at h
    have he : Bρ * (Z₀ + Zβ) * aB S y * (C_w / M) ^ l.length * Real.exp (-(ρ * Dω)) * A =
        (Bρ * aB S y) * (Z₀ + Zβ) * (C_w / M) ^ l.length * Real.exp (-(ρ * Dω)) * A := by ring
    exact h.trans ((le_of_eq he).trans (hBound (Bρ * aB S y) (B₁ * aB S y) ρ A
      (by dsimp only [Bρ]; have := (aB_pos S y).le; positivity)
      (mul_le_mul_of_nonneg_right (hB₁ ρ hρ₂) (aB_pos S y).le) hA (hr.trans hρ₁)))
  · intro hLow hfB
    have h := scalar_dirichlet_walk_mixed_holder_uniform hM hR hme heM hD V hM₃
      hData.strength_nonneg hC₁ hLip hC₂ hSecond hFrame hW hWide (by norm_num) hData.bond
      (by norm_num) hData.transport hBM hCoefM hData.summation_size hData.region_size hData.fine_size
      hq hβ₁ hη hK'
      (fun γ hγ => (hMixed _ γ le_rfl ((min_le_right _ _).trans (le_max_right _ _)) hγ).1)
      (fun β' γ hβl hβu hγ => (hMixed β' γ hβl (hβu.trans (max_le_max le_rfl (min_le_right _ _))) hγ).2)
      β hβ hβb y ζ hZ₀ hZβ hζ s κ t ν l p f hA hB hf hfA hfB Dω hLow
    let Bρ := C * Real.exp (2 * ρ * (8 * L + 2)) * K'
    have hh : BM / M * c = C_w / M := hStep c hc
    refine h.trans ((le_of_eq ?_).trans (hBound Bρ B₂ ρ (B + 3 * A)
      (by dsimp only [Bρ]; positivity) hB₂ (by positivity) (hr.trans hρ₁)))
    change (4 * (S.L : ℝ) * (2 + 1) + S.L + 1) * (Z₀ + Zβ) * Real.exp (2 * ρ * (8 * S.L + 2)) *
        K' * (BM / M * c) ^ l.length * Real.exp (-(ρ * Dω)) * (B + 3 * A) = _
    rw [hh, hSL]
    dsimp only [Bρ, C, L]
    ring

end CoreLean.WalkLocal
