module

public import CoreLean.RetainedVectorCommutatorFactorMixedPointwise
public import CoreLean.RetainedVectorCommutatorFactorInputHolder
public import CoreLean.RetainedVectorCommutatorFactorOutputHolder
public import CoreLean.RetainedWalkUnitsMixedHolder

@[expose] public section

/-! Mixed Hölder bounds on the physical localized vector factor. -/
namespace CoreLean.WalkLocal

open Lattices SeqDom WalkBridge SequenceAverages SequenceOperators PairConcrete SFBounds SmallFieldBlocks Transports
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {S : SeqDom} {N : ℕ} [NeZero N]
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
set_option quotPrecheck false in
local notation "block[" y "]" => Blk S.toDomSeq (S.toDomSeq.sc (y : Bp S).1) y.1

omit [NeZero N] in
private theorem retained_vector_holder_component_le {ι : Type} [Fintype ι]
    (U : Config N (SequenceAverages.N0 S)) (y : Bp S) (β : ℝ) (F : ι → Forms) (i : ι) (μ : Fin 4) :
    walkUnitHolder U y β (F i μ) ≤ retainedVectorUnitHolder U β y F := by
  unfold walkUnitHolder retainedVectorUnitHolder
  have hN := (norm_le_pi_norm (F i) μ).trans (norm_le_pi_norm F i)
  refine add_le_add ?_ hN
  let H := holderNorm S.L (S.toDomSeq.sc y.1) U β (fun q : ι × Fin 4 => F q.1 q.2)
  have hH : 0 ≤ H := holderNorm_nonneg
  refine (holderNorm_le_iff hH).2 fun _ x x' γ hne hd hγ => ?_
  exact (holderNorm_le_iff hH).1 (show holderNorm S.L (S.toDomSeq.sc y.1) U β
    (fun q : ι × Fin 4 => F q.1 q.2) ≤ H from le_rfl) (i, μ) x x' γ hne hd hγ

set_option maxHeartbeats 5600000 in
/-- The mixed physical vector derivative in the family block Hölder
norm. The principal term, output cutoff error and counted input correction
use the same local inverse and the same common constant. -/
theorem retained_vector_factor_DFD_holder {G : GaugeGroup N} (hG : G.LieInput)
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
    {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    {q : (toScales S hM hR).Idx} (hq : (toDomains S hM hR).InD q)
    {ΩD : Set (Tor (ellT S.L S.mT))}
    (hGeo : RetainedWalkCubeLocalGeometry hM hR hme heM hq ΩD)
    {U V W : Config N (SequenceAverages.N0 S)} {c_sf δ Ch β β₀ ε B₀ Bβ B'₀ B'β : ℝ}
    (hδ : 0 ≤ δ) (hCh : 1 ≤ Ch) (hβ : 0 ≤ β) (hβ₀ : β ≤ β₀) (hε : 0 ≤ ε) (hβε : β + ε ≤ 1)
    (hB₀ : 0 ≤ B₀) (hBβ : 0 ≤ Bβ) (hB'₀ : 0 ≤ B'₀) (hB'β : 0 ≤ B'β) :
    let T := cubeT hM hR hq hme heM
    let Ω := cubeSmallFieldDomain hM hR hme heM (r := 0) hq ΩD
    let D := T.ef ⁻¹' Ω
    let c := cubeC hM hR (q := q)
    let K : Module.End ℂ Forms := GsD T hG (fun _ => True) logM U 1 D (aC_ne T)
    (∀ ν z, z ∈ nearD T D → U ν z = W ν z) →
    CubeSmallFieldOperatorAgreement (S := T) hG D U W →
    VectorPhysicalPropagatorClaims (S := T) hG Ω V W δ β₀ ε B₀ Bβ B'₀ B'β →
    RetainedWalkCubeTransport U V q.1 c c_sf →
    RetainedWalkCubeLeibniz U q.1 c →
    RetainedWalkCubeFirstDifferences U ΩD q.1 c →
    ∀ h : Fine → ℝ, (∀ z, |h z| ≤ 1) →
    (∀ b κ z, ‖walkCubeCutoffDifference b κ h z‖ ≤ Ch / sM S q.1) →
    (∀ b d κ ν z, S.ef z ∈ ΩD →
      ‖walkCubeCutoffDifference b κ (walkUnitRealCutoffDifference d ν h) z‖ ≤ Ch / (sM S q.1)^2) →
    ∀ y p : Bp S, y.1 ∈ tcube S q.1 c 0 → p.1 ∈ tcube S q.1 c 0 →
      RetainedWalkCubeNeighbourhood q.1 c δ Ch y p → RetainedWalkCubeNeighbourhood q.1 c δ Ch p p →
      RetainedWalkCubeProducts U V q.1 h Ch y p →
      ∀ ζ : Fine → ℝ, (∀ z ∉ walkCubeEnlargedBlock y, ζ z = 0) →
      ∀ (ι : Type) [Fintype ι] (Λ : ι → Forms),
      retainedVectorUnitSource (G := G) (S.ef ⁻¹' ΩD) (walkCubeEnlargedBlock p) Λ →
      ∀ (b d : Bool) (κ ν : Fin 4),
      let F : Module.End ℂ Forms := HL (N := N) h * K * HL h
      let D₁ := vectorSignedDiff (T := S) b (aC S) U κ
      let D₂ := vectorSignedDiff (T := S) d (aC S) U ν
      retainedVectorUnitHolder U β y (fun i => HL ζ (D₁ (F (D₂ (Λ i))))) ≤
        retainedVectorUnitConstant S.L N Ch δ * (B₀ + Bβ + B'₀ + B'β) *
          (walkCubeCutoffHolder (S.toDomSeq.sc y.1) β ζ + ‖ζ‖) * Real.exp (-(δ * dB S y p)) *
            retainedVectorUnitHolder U (β + ε) p Λ := by
  intro T Ω D c K hUW hOp hPhys hTransport hLeib hDiff h hh hFirst hSecond y p hy hp hNear hNearP hProducts ζ hζ
    ι _ Λ hΛ b d κ ν F D₁ D₂
  let J : ι → Forms := fun i => HL h (Λ i)
  let R : ι → Forms := fun i => -(fun μ => walkUnitSourceCorrection U h d ν (Λ i μ))
  let a := a0 S * aB S y
  let Q := Real.exp (-(δ * dB S y p))
  let E := Real.exp (34 * (S.L : ℝ) * δ)
  let Nc := 3 * (8 * (S.L : ℝ) + 2)^4
  let M := sM S q.1
  let m := Ch / M
  let A := ‖Λ‖
  let Γ := retainedVectorUnitHolder U (β + ε) p Λ
  let H := 6 * Ch * Γ
  let Z := walkCubeCutoffHolder (S.toDomSeq.sc y.1) β ζ + ‖ζ‖
  let C := 96 * Nc * Ch^2 * (S.L : ℝ)^2 * E
  let P := C * (B₀ + Bβ + B'₀ + B'β) * Z * Q * Γ
  let φ := walkUnitRealCutoffDifference b κ h
  let step := if b then unit (SequenceAverages.N0 S) κ else -unit (SequenceAverages.N0 S) κ
  let ζ₁ z := ζ z * h (z + step)
  have hA : 0 ≤ A := norm_nonneg _
  have hAΓ : A ≤ Γ := le_add_of_nonneg_left holderNorm_nonneg
  have hΓ : 0 ≤ Γ := hA.trans hAΓ
  have hQ : 0 ≤ Q := Real.exp_nonneg _
  have hE : 1 ≤ E := Real.one_le_exp (by positivity)
  have hE₀ := zero_le_one.trans hE
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hL₂ : 1 ≤ (S.L : ℝ)^2 := one_le_pow₀ hL
  have hLp : (S.L : ℝ) ≤ (S.L : ℝ)^2 := le_self_pow₀ hL (by omega)
  have hNc : 1 ≤ Nc := one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by linarith : 1 ≤ 8 * (S.L : ℝ) + 2))
  have hCh₀ := zero_le_one.trans hCh
  have hZ : 0 ≤ Z := add_nonneg holderNorm_nonneg (norm_nonneg _)
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  have hMpos : 0 < M := sM_pos (S := S) q.1
  have hm : 0 ≤ m := div_nonneg hCh₀ hMpos.le
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  have ha : 0 ≤ a := mul_nonneg (a0_pos S).le (aB_pos S y).le
  have hRoom : m * a ≤ Ch := hNear.2.2.2.2.2
  have haM : a ≤ M := by
    have H' : (Ch / M) * a ≤ Ch := hRoom
    rw [div_mul_eq_mul_div, div_le_iff₀ hMpos] at H'
    exact le_of_mul_le_mul_left H' (zero_lt_one.trans_le hCh)
  have hβ₁ : β ≤ 1 := by linarith only [hβε, hε]
  have hζ₁ (z : Fine) (hz : z ∉ walkCubeEnlargedBlock y) : ζ₁ z = 0 := by simp only [ζ₁, hζ z hz, zero_mul]
  have hZ₁ : ‖ζ₁‖ + walkCubeCutoffHolder (S.toDomSeq.sc y.1) β ζ₁ ≤ (1 + Ch) * Z := by
    rw [add_comm]
    exact (hProducts.2.2 β hβ hβ₁).1 ζ step hζ
  have hφ (z : Fine) : |φ z| ≤ m := by
    have H' := hFirst b κ z
    rwa [← walkUnitRealCutoffDifference_cast, Complex.norm_real, Real.norm_eq_abs] at H'
  obtain ⟨hJD, hJV, hRS, hRV, hSplit⟩ := retained_vector_mixed_source_data hM hR hme heM hq hGeo
    p hp hNearP hLeib h hh d ν (hFirst d ν) Λ hΛ
  have hJH : ∀ i μ, holderNorm S.L (S.toDomSeq.sc p.1) V (β + ε) (fun (_ : Unit) => J i μ) ≤ H :=
    retained_vector_cutoff_source_reference_holder y p hProducts hCh (add_nonneg hβ hε) hβε Λ (fun i => (hΛ i).2)
  have hJWide (i : ι) : VecUnits.SuppIn (walkCubeEnlargedBlock p) (J i) := VecUnits.HL_supp h (hΛ i).2
  have hJSmaller (i : ι) (μ : Fin 4) :
      holderNorm S.L (S.toDomSeq.sc p.1) V ε (fun (_ : Unit) => J i μ) ≤ H + A := by
    have hNorm : ‖J i μ‖ ≤ A := (pi_norm_le_iff_of_nonneg hA).2 (hJV i μ)
    exact (le_add_of_nonneg_right (norm_nonneg _)).trans
      ((walkUnitHolder_mono_exponent V p (J i μ) (by linarith only [hβ] : ε ≤ β + ε)).trans
        (add_le_add (hJH i μ) hNorm))
  let Out : ι → Forms := fun i => HL ζ (D₁ (F (D₂ (Λ i))))
  let Rem (r : Bp S) (i : ι) : Forms := fun μ => Set.indicator (↑block[r] : Set Fine) (R i μ)
  let S_out (r : Bp S) (i : ι) := HL ζ (D₁ (HL h (K (Rem r i))))
  have hRem (r : Bp S) : ‖Rem r‖ ≤ 2 * m * A := by
    have hmA : 0 ≤ 2 * m * A := by positivity
    apply (pi_norm_le_iff_of_nonneg hmA).2
    intro i
    apply (pi_norm_le_iff_of_nonneg hmA).2
    intro μ
    apply (pi_norm_le_iff_of_nonneg hmA).2
    intro z
    simp only [Rem, Set.indicator_apply]
    split
    · exact hRV i μ z
    · rw [norm_zero]; exact hmA
  have hBlock : ∀ i, ∑ r ∈ walkCubeNearBlocks p, Rem r i = R i := by
    intro i
    funext μ
    rw [Finset.sum_apply]
    exact retained_walk_unit_source_blocks p (R i μ) (hRS i μ)
  have hCard : ((walkCubeNearBlocks p).card : ℝ) ≤ Nc := by
    dsimp only [Nc]
    exact_mod_cast (hNear.1 p hp).2.1
  have hCorrection (r : Bp S) (hr : r ∈ walkCubeNearBlocks p) :
      retainedVectorUnitHolder U β y (S_out r) ≤ 48 * Ch^2 * (S.L : ℝ)^2 * E * (B₀ + Bβ) * Z * Q * Γ := by
    have Hr := retained_vector_factor_DF_holder_near_source hG hM hR hme heM hq hGeo hδ hCh hβ hβ₁ hβ₀ hB₀ hBβ
      hUW hOp hPhys hTransport hLeib hDiff h hFirst hSecond y p hy hp hNear hProducts r hr ζ hζ ι (Rem r)
      (fun i μ z hz => Set.indicator_of_notMem hz _) b κ
    change retainedVectorUnitHolder U β y (S_out r) ≤
      (24 * Ch * (S.L : ℝ)^2 * E) * (B₀ + Bβ) * a * Z * Q * ‖Rem r‖ at Hr
    have hNorm := hRem r
    refine Hr.trans ?_
    calc
      _ ≤ (24 * Ch * (S.L : ℝ)^2 * E) * (B₀ + Bβ) * a * Z * Q * (2 * m * A) := by gcongr
      _ = (m * a) * (48 * Ch * (S.L : ℝ)^2 * E * (B₀ + Bβ) * Z * Q * A) := by ring
      _ ≤ Ch * (48 * Ch * (S.L : ℝ)^2 * E * (B₀ + Bβ) * Z * Q * Γ) := by gcongr
      _ = _ := by ring
  have hOne (i : ι) (μ : Fin 4) : walkUnitHolder U y β (Out i μ) ≤ P := by
    let v := K (D₂ (J i))
    let f₁ := hmulL ζ₁ (D₁ v μ)
    let f₂ := hmulL ζ (hmulL φ (v μ))
    let f₃ := HL ζ (D₁ (HL h (K (R i)))) μ
    have hPrincipal := (retained_vector_factor_source_holder_principal hG hM hR hme heM hq hGeo
      hδ hβ hβ₁ hβ₀ hBβ hB'β hTransport y p hy hp ζ₁ hζ₁ (J i) hA (hJWide i) (hJV i) b d κ ν μ
      hUW hOp hPhys (hJD i)).2 hβε H hH (hJH i)
    have hHΓ : H + A ≤ 7 * Ch * Γ := by
      have H' := le_mul_of_one_le_left hΓ hCh
      dsimp only [H]; nlinarith only [hAΓ, H']
    have hLow : H + A + A ≤ 8 * Ch * Γ := by
      have H' := le_mul_of_one_le_left hΓ hCh
      dsimp only [H]; nlinarith only [hAΓ, H']
    have h₁ : walkUnitHolder U y β f₁ ≤ 84 * Ch^2 * B'β * Z * Q * Γ := by
      change walkUnitHolder U y β f₁ ≤
        6 * (B'β * Q) * ((‖ζ₁‖ + walkCubeCutoffHolder (S.toDomSeq.sc y.1) β ζ₁) * (H + A)) at hPrincipal
      refine hPrincipal.trans ?_
      calc
        _ ≤ 6 * (B'β * Q) * (((1 + Ch) * Z) * (7 * Ch * Γ)) := by gcongr
        _ ≤ 6 * (B'β * Q) * (((2 * Ch) * Z) * (7 * Ch * Γ)) := by gcongr; linarith only [hCh]
        _ = _ := by ring
    have hv (z : Fine) (hz : z ∉ S.ef ⁻¹' ΩD) : v μ z = 0 :=
      GsD_out hG T U 1 D (aC_ne T) _ μ (fun hz' => hz hz'.1)
    have hφD (e : Bool) (ρ : Fin 4) (z : Fine) (hz : v μ z ≠ 0) :
        ‖walkCubeCutoffDifference e ρ φ z‖ ≤ Ch / (sM S q.1)^2 :=
      hSecond e b ρ κ z (not_not.mp (fun hz' => hz (hv z hz')))
    have hNearV (z : Fine) (hz : Blocks.dinf z y.1 ≤ 2 * S.L ^ S.toDomSeq.sc y.1) (e : Bool) (ρ : Fin 4) :
        ‖v μ z‖ ≤ 2 * Bβ * (E * Q) * (S.L * a) * A ∧
        ‖signedDiff (T := S) e (aC S) U ρ (v μ) z‖ ≤ 8 * Ch * B'₀ * E * Q * Γ := by
      let zB : Bp S := ⟨bc S.toDomSeq z, bc_mem_detB S z⟩
      have hzB : z ∈ block[zB] := mem_blk_bc S z
      have hzNear : zB ∈ walkCubeNearBlocks y := Finset.mem_filter.mpr ⟨Finset.mem_univ _, z, hzB, by omega⟩
      have hzSelf : zB.1 ∈ block[zB] := by
        have Hz := mem_blk_bc S zB.1
        rwa [bc_of_detB S zB.2] at Hz
      have hz3 : zB.1 ∈ tcube S q.1 c 3 :=
        tcube_mono S q.1 c (by decide : 1 ≤ 3) (((hNear.1 y hy).2.2 zB hzNear).2 hzSelf)
      have hbP := retained_walk_unit_near_self p
      have hDecay : Real.exp (-(δ * dB S zB p)) ≤ E * Q := (hNear.2.1 z (by omega) p hbP).1
      have hSp : a0 S * aB S zB ≤ S.L * a := by
        have Hz := mul_le_mul_of_nonneg_left ((hNear.1 y hy).2.2 zB hzNear).1 (a0_pos S).le
        exact Hz.trans_eq (by dsimp only [a]; ring)
      have hSp₀ : 0 ≤ a0 S * aB S zB := mul_nonneg (a0_pos S).le (aB_pos S zB).le
      obtain ⟨hValue, hDeriv⟩ := retained_vector_factor_mixed_pointwise_principal hG hM hR hme heM hq hGeo
        hδ (hβ.trans hβ₀) hBβ hB'₀ zB p hz3 hp z hzB (J i) hA (add_nonneg hH hA)
        (hJWide i) (hJV i) (hJSmaller i) e d ρ ν μ hUW hOp hPhys hPhys (hJD i)
      constructor
      · exact hValue.trans (by gcongr)
      · change ‖vectorSignedDiff (T := S) e (aC S) U ρ v μ z‖ ≤ _ at hDeriv
        rw [vectorSignedDiff_apply] at hDeriv
        refine hDeriv.trans ?_
        calc
          _ ≤ B'₀ * (E * Q) * (8 * Ch * Γ) := by gcongr
          _ = _ := by ring
    have h₂ : walkUnitHolder U y β f₂ ≤ 44 * Ch^2 * (S.L : ℝ)^2 * (Bβ + B'₀) * E * Z * (Q * Γ) := by
      have hV (z : Fine) (hz : Blocks.dinf z y.1 ≤ 2 * S.L ^ S.toDomSeq.sc y.1) :
          ‖v μ z‖ ≤ 3 * (1 : ℝ) * Ch * (S.L : ℝ)^2 * Bβ * a * E * (Q * A) := by
        refine (hNearV z hz b κ).1.trans ?_
        calc
          _ = (2 * S.L) * (Bβ * a * E * (Q * A)) := by ring
          _ ≤ (3 * Ch * (S.L : ℝ)^2) * (Bβ * a * E * (Q * A)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have H' := le_mul_of_one_le_left (show 0 ≤ (S.L : ℝ)^2 by positivity) hCh
            nlinarith only [H', hLp, hL]
          _ = _ := by ring
      have hD (e : Bool) (ρ : Fin 4) (z : Fine) (hz : Blocks.dinf z y.1 ≤ 2 * S.L ^ S.toDomSeq.sc y.1) :
          ‖signedDiff (T := S) e (aC S) U ρ (v μ) z‖ ≤ 8 * (1 : ℝ) * Ch * S.L * (Bβ + B'₀) * E * (Q * Γ) := by
        refine (hNearV z hz e ρ).2.trans ?_
        calc
          _ ≤ 8 * Ch * (Bβ + B'₀) * E * Q * Γ := by gcongr; linarith only [hBβ]
          _ ≤ (S.L : ℝ) * (8 * Ch * (Bβ + B'₀) * E * Q * Γ) := le_mul_of_one_le_left (by positivity) hL
          _ = _ := by ring
      have H' := retained_walk_unit_mixed_holder_error hDiff hLeib y hy hβ hβ₁ ζ φ (v μ)
        hCh (zero_le_one : 0 ≤ (1 : ℝ)) hE₀ hQ hBβ (le_add_of_nonneg_right hB'₀) hA hAΓ haM
        hζ hv hφ hφD hV hD
      exact H'.trans_eq (by dsimp only [Z]; ring)
    have hSum : f₃ = ∑ r ∈ walkCubeNearBlocks p, S_out r i μ := by
      let op : Module.End ℂ Forms := HL ζ * D₁ * HL h * K
      change op (R i) μ = _
      simp only [← show ∀ r, op (Rem r i) μ = S_out r i μ from fun _ => rfl,
        ← Finset.sum_apply, ← map_sum, hBlock i]
    have h₃ : walkUnitHolder U y β f₃ ≤ 48 * Nc * Ch^2 * (S.L : ℝ)^2 * E * (B₀ + Bβ) * Z * Q * Γ := by
      rw [hSum]
      refine (walkUnitHolder_sum_le U y β _ _).trans ((Finset.sum_le_sum (fun r hr =>
        (retained_vector_holder_component_le U y β (S_out r) i μ).trans (hCorrection r hr))).trans ?_)
      rw [Finset.sum_const, nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right hCard (by positivity)).trans_eq (by ring)
    have hEq : Out i μ = (f₁ + f₂) + f₃ := by
      have H' := retained_vector_signed_output_product hLeib ζ h v b κ
      have hs (z : Fine) : walkCubeShift (S := S) b κ z = z + step := by
        cases b <;> simp [step, walkCubeShift, sub_eq_add_neg]
      rw [show (fun z => ζ z * h (walkCubeShift b κ z)) = ζ₁ from
        funext (fun z => congrArg (fun x => ζ z * h x) (hs z))] at H'
      have Hv := congrFun H' μ
      have hProd₂ : HL (fun z => ζ z * φ z) v = HL ζ (HL φ v) := (VecUnits.HL_mul ζ φ v).symm
      rw [hProd₂] at Hv
      change HL ζ (D₁ (HL h v)) μ = f₁ + f₂ at Hv
      change HL ζ (D₁ (HL h (K (HL h (D₂ (Λ i)))))) μ = _
      rw [hSplit i, map_add, map_add, map_add D₁, map_add, Pi.add_apply, Hv]
    have hC₁ : 84 * Ch^2 ≤ C := by
      have H' : 1 ≤ Nc * (S.L : ℝ)^2 * E := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hNc hL₂) hE
      have H'' := le_mul_of_one_le_left (show 0 ≤ 96 * Ch^2 by positivity) H'
      dsimp only [C]; nlinarith only [H'', sq_nonneg Ch]
    have hC₃ : 48 * Nc * Ch^2 * (S.L : ℝ)^2 * E + 44 * Ch^2 * (S.L : ℝ)^2 * E ≤ C := by
      have H' : 44 * (Ch^2 * (S.L : ℝ)^2 * E) ≤ 44 * Nc * (Ch^2 * (S.L : ℝ)^2 * E) :=
        mul_le_mul_of_nonneg_right (by linarith only [hNc]) (by positivity)
      have H'' : 0 ≤ Nc * Ch^2 * (S.L : ℝ)^2 * E := by positivity
      dsimp only [C]; nlinarith only [H', H'']
    rw [hEq]
    refine (walkUnitHolder_add_le U y β _ _).trans
      ((add_le_add ((walkUnitHolder_add_le U y β _ _).trans (add_le_add h₁ h₂)) h₃).trans ?_)
    calc
      _ ≤ (84 * Ch^2 * B'β + (48 * Nc * Ch^2 * (S.L : ℝ)^2 * E + 44 * Ch^2 * (S.L : ℝ)^2 * E) *
          (B₀ + Bβ + B'₀)) * Z * Q * Γ := by
        have hA₁ : Bβ + B'₀ ≤ B₀ + Bβ + B'₀ := by linarith only [hB₀]
        have hA₂ : B₀ + Bβ ≤ B₀ + Bβ + B'₀ := by linarith only [hB'₀]
        have X₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA₁
          (by positivity : 0 ≤ 44 * Ch^2 * (S.L : ℝ)^2 * E)) (mul_nonneg (mul_nonneg hZ hQ) hΓ)
        have X₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA₂
          (by positivity : 0 ≤ 48 * Nc * Ch^2 * (S.L : ℝ)^2 * E)) (mul_nonneg (mul_nonneg hZ hQ) hΓ)
        nlinarith only [X₁, X₂]
      _ ≤ (C * B'β + C * (B₀ + Bβ + B'₀)) * Z * Q * Γ := by gcongr
      _ = P := by dsimp only [P]; ring
  have hH' (i : ι) (μ : Fin 4) : holderNorm S.L (S.toDomSeq.sc y.1) U β (fun (_ : Unit) => Out i μ) ≤ P :=
    (le_add_of_nonneg_right (norm_nonneg _)).trans (hOne i μ)
  have hV (i : ι) (μ : Fin 4) (z : Fine) : ‖Out i μ z‖ ≤ P :=
    (norm_le_pi_norm _ z).trans ((le_add_of_nonneg_left holderNorm_nonneg).trans (hOne i μ))
  refine (retained_vector_unitHolder_family U β y Out hP hP hH' hV).trans ?_
  let Cn := retainedVectorUnitConstant S.L N Ch δ
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.pos N
  have hExtra : 1 ≤ N * (S.L : ℝ)^4 := one_le_mul_of_one_le_of_one_le hN (one_le_pow₀ hL)
  have hCn : 2 * C ≤ Cn := by
    calc
      _ = 192 * (Nc * Ch^2 * (S.L : ℝ)^2 * E) := by dsimp only [C]; ring
      _ ≤ ((2^10 : ℝ) * (N * (S.L : ℝ)^4)) * (Nc * Ch^2 * (S.L : ℝ)^2 * E) :=
        mul_le_mul_of_nonneg_right (by linarith only [hExtra]) (by positivity)
      _ = _ := by unfold Cn retainedVectorUnitConstant; dsimp only [Nc, E]; ring
  calc
    _ = (2 * C) * (B₀ + Bβ + B'₀ + B'β) * Z * Q * Γ := by dsimp only [P]; ring
    _ ≤ _ := by change _ ≤ Cn * (B₀ + Bβ + B'₀ + B'β) * Z * Q * Γ; gcongr

end

end CoreLean.WalkLocal
