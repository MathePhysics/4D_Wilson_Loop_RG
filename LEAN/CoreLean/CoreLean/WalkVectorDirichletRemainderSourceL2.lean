import CoreLean.WalkVectorDirichletDifferentiatedRemainderL2
import CoreLean.WalkVectorDirichletLocalSourceL2

/-! The differentiated vector remainder bound from the clipped Green
and projection kernels. -/

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom WalkBridge PartitionUnity SmallFieldBlocks SFBounds SmallPlaquettes
  SequenceOperators BlockCalc SequenceSymmetry ConcretePairing PairConcrete VecUnits
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N} (hG : G.LieInput)
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "ScalarOp" => Module.End ℂ (Fine → Mat)
local notation "Op" => Module.End ℂ Forms
local notation "block(" y ")" => Blk S.toDomSeq (S.toDomSeq.sc y) y
variable (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)

/-- The sum of the elliptic, projection-difference, and local projection
commutator constants for a differentiated factor. The stated scale
and decay hypotheses keep this coefficient uniform in the cube. -/
noncomputable def vectorDirichletDifferentiatedRemainderCoeff (L : ℝ) (N : ℕ)
    (C₁ C₂ Kq ω ρ Cv r b bG bL cS cT ε : ℝ) : ℝ :=
  let k₁ := 776 * max C₁ 3 * L + 3
  let k₂ := (1000 * C₂ + 6000000 * max C₁ 3 ^ 2) * L ^ 2
  let U := Cv * Real.exp (4 * ρ) * (1 + 2 * (k₁ * L) * cT * L * Real.exp (3 * (4 * r) * (8 * L + 2)))
  let A := U * L ^ 2 * Real.exp (4 * (r + ε)) * cT
  let B := (3 * L) * U * Real.exp (4 * r) * cT
  let R := 16 * L + 4
  let CΔ := 4 * k₁ * L * (1 + 2 * Real.exp (2 * r * (L + 4)) * cS) * B + 4 * k₂ * L ^ 2 * A
  let CF := 72 * (60 + 252 * (N : ℝ) * Real.sqrt N) * Real.sqrt N * (k₁ * L) * ω *
    (Real.exp (16 * r) * cS * (L * Real.exp (8 * ε)) * A)
  let CQ := Real.exp (2 * r * R) * cS * √((N : ℝ) ^ 3) * (768 * N * L * Kq ^ 2 * (k₁ * L ^ 3)) *
    √(L * Real.exp (ε * R)) * A
  let KP := b + (16 * L ^ 3 / (12 * r)) *
    (bG + bL * (L ^ 4 * Real.exp (3 * (12 * r)) + Real.exp (2 * (12 * r)) * cT))
  let CD := √((N : ℝ) ^ 3) * (16 * KP) * A * cS
  let kh := k₁ * L ^ 2 * (Real.exp (2 * r) / (2 * r - ε))
  let CL := √((N : ℝ) ^ 3) * (16 * (4 * bL) * kh * Real.exp (4 * (2 * r))) * A * cT
  CΔ + CF + CQ + CD + CL

/-- The differentiated remainder coefficient at the actual spacing loss. -/
noncomputable def vectorDirichletDifferentiatedRemainderConstant (S : SeqDom) (N : ℕ)
    (C₁ C₂ Kq ω ρ Cv r b bG bL cS cT : ℝ) : ℝ :=
  vectorDirichletDifferentiatedRemainderCoeff S.L N C₁ C₂ Kq ω ρ Cv r b bG bL cS cT
    (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ))

set_option maxHeartbeats 1000000 in
/-- Replacing the actual spacing loss by an upper bound increases the
differentiated remainder coefficient as long as the decay gap is positive. -/
theorem vector_dirichlet_differentiated_remainder_coeff_mono
    {L C₁ C₂ Kq ω ρ Cv r b bG bL cS cT ε ε' : ℝ}
    (hL : 0 ≤ L) (hC₂ : 0 ≤ C₂) (hω : 0 ≤ ω) (hCv : 0 ≤ Cv)
    (hr : 0 < r) (hb : 0 ≤ b) (hbG : 0 ≤ bG) (hbL : 0 ≤ bL)
    (hcS : 0 ≤ cS) (hcT : 0 ≤ cT) (he : ε ≤ ε') (he' : ε' < 2 * r) :
    vectorDirichletDifferentiatedRemainderCoeff L N C₁ C₂ Kq ω ρ Cv r b bG bL cS cT ε ≤
      vectorDirichletDifferentiatedRemainderCoeff L N C₁ C₂ Kq ω ρ Cv r b bG bL cS cT ε' := by
  have hDen : 0 < 2 * r - ε' := sub_pos.mpr he'
  dsimp only [vectorDirichletDifferentiatedRemainderCoeff]
  gcongr

private theorem block_exp_sum_weaken (T : SeqDom) {r t c : ℝ} (hrt : r ≤ t)
    (y : Bp T) (h : ∑ z : Bp T, Real.exp (-(r * T.dF y.1 z.1)) ≤ c) :
    ∑ z : Bp T, Real.exp (-(t * T.dF y.1 z.1)) ≤ c :=
  (Finset.sum_le_sum fun z _ =>
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hrt (T.dF_nonneg _ _)))).trans h

set_option maxHeartbeats 4200000 in
-- The source and output estimates use one common rate after both spacing transfers.
/-- The actual compressed vector remainder applied to a physical
backward difference on one original source block. The local Green
and projection kernel hypotheses are used to bound all three terms
before the finite sum over retained cubes. -/
theorem vector_dirichlet_remainder_source_Dbw_l2
    (U : Config N (SequenceAverages.N0 S)) (hU : ∀ i x, U i x ∈ G.complexified)
    (hFine : 1 < SequenceAverages.N0 S) (hM3 : 3 ≤ S.mM)
    (hRM : 18 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hML : 6 * S.L + 12 ≤ S.L ^ S.mM)
    (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤
      MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
    {C₁ C₂ Kq ω ρ Cv r b bG bL cS cT : ℝ}
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hKq : 0 ≤ Kq)
    (hω₀ : 0 ≤ ω) (hω : ω ≤ 1 / 96) (hr : 0 < r) (hρ : 4 * r ≤ ρ) (hCv : 0 ≤ Cv)
    (hb : 0 ≤ b) (hbG : 0 ≤ bG) (hbL : 0 ≤ bL) (hcS : 0 ≤ cS) (hcT : 0 ≤ cT)
    (hεS : Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) ≤ r)
    (hLip : ∀ x z, |prof x - prof z| ≤ C₁ * |x - z|)
    (hDiff : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤ C₂ * (|a| * |b|))
    (hlink : ∀ i x Z, ‖Ad (U i x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (U i x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hlinkHS : ∀ i x Z, hs (Ad (U i x)⁻¹ Z) ≤ 2 * hs Z)
    (hP : ∀ i x, S.ef x ∈ ΩD → ∀ μ ν z, μ < ν → Contains μ ν z i x →
      ‖((plaq U μ ν z : Matˣ) : Mat) - 1‖ ≤ ω * ((S.L : ℝ) ^ S.toDomSeq.sc x)⁻¹)
    (hQ : ∀ (f : Forms) (q : ℕ × Fine × Fin 4), q ∈ QB S →
      ‖Qat S U f q‖ ≤ Kq * (((S.L : ℝ) ^ q.1) ^ 4)⁻¹ * ∑ a ∈ Bq S q.1 q.2.1 q.2.2, ‖f a.2 a.1‖)
    (hsumS : ∀ y : Bp S, ∑ p : Bp S, Real.exp (-(r * S.dF y.1 p.1)) ≤ cS)
    (y p : Bp S) (κ : Fin 4) (J : Forms) (hJ : SuppIn (↑(block(p.1)) : Set Fine) J) :
    let D := S.ef ⁻¹' ΩD
    let d : Data S N := ⟨fun _ => True, fun W => LogM (W : Mat), U, 0, 1, D⟩
    let P := PsD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
    let M := (S.L : ℝ) ^ S.mM
    UnitG' S hG d → UnitMD S hG d →
    (∀ i j : Fin 4, BB (aB S) (dB S) (DfwL S U i * P * DbwL S U j : ScalarOp)
      (nrmB S) (nrmB S) Finset.univ Finset.univ bG (-2) (12 * r)) →
    (∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let Dl := scalarCubeDir (S := S) hM hR hme heM hD q
      let dl : Data T N := ⟨fun _ => True, fun W => LogM (W : Mat), U, 0, 1, Dl⟩
      let Pl : ScalarOp := PsD T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 Dl
      let Xi := ptsB hM hR q
      let I := inF hM hR (q := q)
      2 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) ∧
      Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ) ≤ r ∧
      (∀ y : Bp T, ∑ z : Bp T, Real.exp (-(r * T.dF y.1 z.1)) ≤ cT) ∧
      ClippedVectorL2Kernel T U (vectorCubeGreen hM hR hme heM hD hG U q) ρ Cv ∧
      UnitG' T hG dl ∧ UnitMD T hG dl ∧
      ∀ i j : Fin 4,
        let Q : ScalarOp := DfwL S U i * (P - Pl) * DbwL S U j
        BB (aB S) (dB S) (fun f => hmul (blkI S I) (Q (hmul (blkI S Xi) f)))
          (nrmB S) (nrmB S) I Xi (b / M) (-2) (12 * r / 4) ∧
        BB (aB S) (dB S) (fun f => hmul (blkI S Xi) (Q (hmul (blkI S I) f)))
          (nrmB S) (nrmB S) Xi I (b / M) (-2) (12 * r / 4) ∧
        BB (aB T) (dB T) (show Module.End ℂ (Site (SequenceAverages.N0 T) → Mat) from
          DfwL S U i * Pl * DbwL S U j)
          (nrmB T) (nrmB T) Finset.univ Finset.univ bL (-2) (12 * r)) →
    let Eret := piF1 hG D
    let H : (WalkBridge.toScales S hM hR).Idx → Op := fun q => HL (hWDir S hM hR hD q)
    let F := vectorCubeGreen hM hR hme heM hD hG U
    let Δ := DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
    let Aop := Asop S hG U
    let R := Eret * WalkIdentities.RG Aop (Aop - Δ) (vectorCubeProjectionPart hM hR hme heM hD hG U) H F * Eret
    let Jd := vectorDbw (SequenceAverages.a0 S : ℂ) U κ J
    let B := vectorDirichletDifferentiatedRemainderConstant S N C₁ C₂ Kq ω ρ Cv r b bG bL cS cT
    n2 (restr (↑(block(y.1)) : Set Fine) (R Jd)) ≤
      48 * (B / (M * (SequenceAverages.a0 S * aB S y)) * Real.exp (-(r * S.dF y.1 p.1)) * n2 J) := by
  classical
  dsimp only
  intro hGS hMS hProj hLoc
  let L := (S.L : ℝ)
  let M := L ^ S.mM
  let s := SequenceAverages.a0 S
  let ε := Real.log L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)
  let k₁ := 776 * max C₁ 3 * L + 3
  let k₂ := (1000 * C₂ + 6000000 * max C₁ 3 ^ 2) * L ^ 2
  let Uf := Cv * Real.exp (4 * ρ) * (1 + 2 * (k₁ * L) * cT * L * Real.exp (3 * (4 * r) * (8 * L + 2)))
  let A := Uf * L ^ 2 * Real.exp (4 * (r + ε)) * cT
  let B := (3 * L) * Uf * Real.exp (4 * r) * cT
  let R₀ := 16 * L + 4
  let EΔ := 4 * k₁ * L * (1 + 2 * Real.exp (2 * r * (L + 4)) * cS) * B + 4 * k₂ * L ^ 2 * A
  let EF := 72 * (60 + 252 * (N : ℝ) * Real.sqrt N) * Real.sqrt N * (k₁ * L) * ω *
    (Real.exp (16 * r) * cS * (L * Real.exp (8 * ε)) * A)
  let EQ := Real.exp (2 * r * R₀) * cS * √((N : ℝ) ^ 3) * (768 * N * L * Kq ^ 2 * (k₁ * L ^ 3)) *
    √(L * Real.exp (ε * R₀)) * A
  let KP := b + (16 * L ^ 3 / (12 * r)) *
    (bG + bL * (L ^ 4 * Real.exp (3 * (12 * r)) + Real.exp (2 * (12 * r)) * cT))
  let EP := √((N : ℝ) ^ 3) * (16 * KP) * A * cS
  let kh := k₁ * L ^ 2 * (Real.exp (2 * r) / (2 * r - ε))
  let EL := √((N : ℝ) ^ 3) * (16 * (4 * bL) * kh * Real.exp (4 * (2 * r))) * A * cT
  let C₀ := EΔ + EF + EQ + EP + EL
  let W := (M * (s * aB S y))⁻¹ * Real.exp (-(r * S.dF y.1 p.1)) * n2 J
  have hnJ := n2_nonneg J
  have hs : 0 < s := SequenceAverages.a0_pos S
  have hL : 0 < L := by dsimp only [L]; exact_mod_cast S.Lpos
  have hM₀ : 0 < M := pow_pos hL _
  have hay := aB_pos S y
  have hε : ε ≤ r := hεS
  have hgap : 0 < 2 * r - ε := by linarith only [hr, hε]
  have hUf : 0 ≤ Uf := by dsimp only [Uf, k₁]; positivity
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hC₀ : 0 ≤ C₀ := by dsimp only [C₀, EΔ, EF, EQ, EP, EL, kh, KP, k₁, k₂]; positivity
  refine vector_dirichlet_remainder_source_Dbw_l2_of_factors hG hM hR hme heM hD U hM3
    y p κ J hJ (σ := r) (B := C₀) hC₀ ?_
  intro q hq hp
  obtain ⟨hRMT, hεT, hsumT, hKernel, hGT, hMT, hProjT⟩ := hLoc q hq
  let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
  let D := S.ef ⁻¹' ΩD
  let Dl := scalarCubeDir (S := S) hM hR hme heM hD q
  let UT : Config N (SequenceAverages.N0 T) := U
  let h := hWDir S hM hR hD q
  let Jd := vectorDbw (s : ℂ) U κ J
  let v := vectorCubeGreen hM hR hme heM hD hG U q (HL h Jd)
  let Y := block(y.1)
  let YD := Y.filter fun x => x ∈ D
  let Pₗ : Module.End ℂ (Site (SequenceAverages.N0 T) → Mat) :=
    PsD T hG (fun _ => True) (fun W => LogM (W : Mat)) UT 1 Dl
  let Qₗ : Op := vectorDirichletDP hG T UT Dl
  let Qg := vectorDirichletDP hG S U D
  let Aop := Asop S hG U
  have hεT' : Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ) ≤ r := hεT
  have hRate : ε + Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ) + 2 * r ≤ 4 * r := by
    linarith only [hε, hεT']
  have hNear : dist (S.ef p.1) (cubeC hM hR (q := q)) ≤ 3 * sM S q.1 := by
    have hh := near_of_ptsQ hM hR (inD_of_inDdir S hM hR hD hq) hM3 ((mem_ptsB hM hR).mp hp)
      (bc_of_detB S p.2)
    linarith only [hh, sM_pos (S := S) q.1]
  let pT : Bp T := ⟨p.1, (detB_near_iff hM hR _ hme heM hNear).mpr p.2⟩
  have hsum₄ (z : Bp T) := block_exp_sum_weaken T (by linarith only [hr] : r ≤ 4 * r) z (hsumT z)
  have hsum₆ (z : Bp T) := block_exp_sum_weaken T (by linarith only [hr] : r ≤ 12 * r / 2) z (hsumT z)
  have hLocal (z : Bp T) := (vector_dirichlet_local_source_l2 hM hR hme heM hD hG U hM3 q hq p hp κ J hJ
    hC₁ hLip (by positivity : 0 ≤ 4 * r) hρ hCv hcT (hlinkHS κ) hRMT
    (hεT'.trans (by linarith only [hr])) hKernel (hsum₄ pT) z 0).1
  have hOriginal (z : Bp S) (i : Fin 4) := vector_dirichlet_local_source_original_profiles_l2 hM hR hme heM hD hG
    U hM3 q hq p z hp i κ J hJ hC₁ hLip (by positivity : 0 ≤ 4 * r) hρ hr.le hCv hcT
    (hlinkHS κ) hRMT hRate hKernel (hsum₄ pT) (hsumT pT)
  have hV (z : Bp S) : n2 (restr (↑(block(z.1)) : Set Fine) v) ≤
      (s * aB S z) * (A * n2 J) * Real.exp (-(r * S.dF z.1 p.1)) :=
    (hOriginal z 0).1.trans_eq (by
      change (s * aB S z) * A * Real.exp (-(r * S.dF z.1 p.1)) * n2 J = _
      ring)
  have hGrad (i : Fin 4) (z : Bp S) :
      n2 (restr (↑(block(z.1)) : Set Fine) (vectorDfw (s : ℂ) U i v)) ≤
        (B * n2 J) * Real.exp (-(r * S.dF z.1 p.1)) :=
    (hOriginal z i).2.trans_eq (by
      change B * Real.exp (-(r * S.dF z.1 p.1)) * n2 J = _
      ring)
  have hLocalV (z : Bp T) :
      n2 (restr (↑(Blk T.toDomSeq (T.toDomSeq.sc z.1) z.1) : Set (Site (SequenceAverages.N0 T))) v) ≤
        (s * aB T z) * (Uf * n2 J) * Real.exp (-(4 * r * T.dF z.1 p.1)) :=
    (hLocal z).trans_eq (by
      change (s * aB T z) * Uf * Real.exp (-(4 * r * T.dF z.1 p.1)) * n2 J = _
      ring)
  have hεS' : 2 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) ≤ 12 * r / 4 := by
    change 2 * ε ≤ _
    linarith only [hε, hr]
  have hεT'' : 2 * (Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ)) ≤ 12 * r / 4 := by
    linarith only [hεT', hr]
  have hP' (i : Fin 4) (x : Fine) (hx : x ∈ YD) (μ ν : Fin 4) (z : Fine)
      (hμν : μ < ν) (hz : Contains μ ν z i x) :
      ‖((plaq U μ ν z : Matˣ) : Mat) - 1‖ ≤ ω * ((S.L : ℝ) ^ S.toDomSeq.sc y.1)⁻¹ := by
    obtain ⟨hxB, hxD⟩ := Finset.mem_filter.mp hx
    have hh := hP i x hxD μ ν z hμν hz
    rwa [sc_of_mem_blk S y.2 hxB] at hh
  have hEll := vector_dirichlet_elliptic_comm_l2 hG hM hR hD U hFine hM3 hRM hn q hq
    y p YD (Finset.filter_subset _ _) (fun x hx => (Finset.mem_filter.mp hx).2) v
    hC₁ hC₂ hKq hω₀ hω hr.le (mul_nonneg hA hnJ) (mul_nonneg hB hnJ) hcS
    hLip hDiff hlink hlinkHS hP' hQ (hsumS y) hV hGrad
  have hDiff' := vector_dirichlet_projection_difference_all_blocks_l2 hG hM hR hme heM hD U q hq hML
    hb hbG hbL (by positivity : 0 < 12 * r) hcT hr.le (by linarith only [hr] : 2 * r ≤ 12 * r / 4)
    (mul_nonneg hA hnJ) hεS' hεT'' hGS hMS hGT hMT hsum₆
    (fun i j => ⟨(hProjT i j).1, (hProjT i j).2.1, hProj i j, (hProjT i j).2.2⟩)
    y p (hsumS y) v hV
  have hMask (f : Site (SequenceAverages.N0 T) → Mat) :
      hmul (blkI T (Finset.univ : Finset (Bp T))) f = f := by
    funext x
    simp [blkI, hmul]
  have hLocalBB := BB_vector_of_mixed_scalar T UT Pₗ (s : ℂ) Finset.univ Finset.univ hbL
    (fun i j => by
      simp only [hMask]
      exact (hProjT i j).2.2)
  have hLocalQ : BB (aB T) (dB T) (show Module.End ℂ (Form1 N (SequenceAverages.N0 T)) from Qₗ)
      (nrmB1 T) (nrmB1 T) Finset.univ Finset.univ (4 * bL / s ^ 2) (-2) (12 * r) := by
    let masked (f : Form1 N (SequenceAverages.N0 T)) :=
      D0L (s : ℂ) UT (Pₗ (Ds1L (s : ℂ) UT (fun j => hmul (blkI T (Finset.univ : Finset (Bp T))) (f j))))
    have he (f : Form1 N (SequenceAverages.N0 T)) :
        (fun i => hmul (blkI T (Finset.univ : Finset (Bp T))) (masked f i)) = Qₗ f := by
      simp only [masked, hMask]
      rfl
    have h := BB_congr he hLocalBB
    have hcoef : 4 * ‖((s : ℂ)⁻¹)‖ ^ 2 * bL = 4 * bL / s ^ 2 := by
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hs.le]
      field_simp
    rwa [hcoef] at h
  have hComm := vector_dirichlet_projection_commutator_original_l2 hG hM hR hme heM hD U hM3
    q hq p y hp v hC₁ hLip (by positivity : 0 ≤ 4 * bL) (by positivity : 0 ≤ 2 * r)
    (by change ε < 2 * r; linarith only [hε, hr])
    (by positivity : 0 ≤ 4 * r) (by linarith only [hr] : 2 * (4 * r) ≤ 12 * r - 2 * r)
    hr.le (mul_nonneg hUf hnJ) hcT hGT hMT hLocalQ hRate hsum₄ (hsumT pT) hLocalV
  have hEll' : n2 (restr (↑YD : Set Fine) (HL h (Aop v) - Aop (HL h v))) ≤ (EΔ + EF + EQ) * W := by
    refine hEll.trans_eq ?_
    change ((4 * k₁ * L * (1 + 2 * Real.exp (2 * r * (L + 4)) * cS) * (B * n2 J) +
      4 * k₂ * L ^ 2 * (A * n2 J)) +
      72 * (60 + 252 * (N : ℝ) * Real.sqrt N) * Real.sqrt N * (k₁ * L) * ω *
        (Real.exp (16 * r) * cS * (L * Real.exp (8 * ε)) * (A * n2 J)) +
      Real.exp (2 * r * R₀) * cS * √((N : ℝ) ^ 3) * (768 * N * L * Kq ^ 2 * (k₁ * L ^ 3)) *
        √(L * Real.exp (ε * R₀)) * (A * n2 J)) /
          (M * (s * aB S y)) * Real.exp (-(r * S.dF y.1 p.1)) = (EΔ + EF + EQ) * W
    dsimp only [EΔ, EF, EQ, W]
    ring
  have hDiff'' : n2 (restr (↑Y : Set Fine) ((Qg - Qₗ) (HL h v))) ≤ EP * W := by
    refine hDiff'.trans_eq ?_
    change (√((N : ℝ) ^ 3) * (16 * KP) * (A * n2 J) * cS) / (M * (s * aB S y)) *
      Real.exp (-(r * S.dF y.1 p.1)) = _
    dsimp only [EP, W]
    ring
  have hComm' : n2 (restr (↑Y : Set Fine) (projectionCutoffComm Qₗ h v)) ≤ EL * W := by
    refine hComm.trans_eq ?_
    change (√((N : ℝ) ^ 3) * (16 * (4 * bL) * kh * Real.exp (4 * (2 * r))) * (Uf * n2 J) * cT) /
      (M * s) * L ^ 2 * Real.exp (4 * (r + ε)) * cT * (aB S y)⁻¹ *
      Real.exp (-(r * S.dF y.1 p.1)) = _
    dsimp only [EL, W, A]
    field_simp [hM₀.ne', hs.ne', hay.ne']
    <;> ring
  have out := vector_dirichlet_factor_block_l2_of_terms hG hM hR hme heM hD U hU q hq y Jd hEll' hDiff'' hComm'
  exact out.trans_eq (by dsimp only [C₀, W]; ring)

end WalkLocal
end CoreLean
