module

public import CoreLean.WalkVectorDirichletRemainderBlockL2
public import CoreLean.WalkVectorDirichletRemainderSourceL2

@[expose] public section

/-! The mixed vector Green bound with both remainder estimates derived
from the stated scalar and local vector kernel bounds. -/

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom WalkBridge PartitionUnity SmallFieldBlocks SFBounds SmallPlaquettes
  SequenceOperators BlockCalc SequenceSymmetry ConcretePairing PairConcrete VecUnits CompressedInverse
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
-- Match the rate and coefficient of the differentiated remainder with the Neumann estimate.
/-- The mixed Hilbert–Schmidt estimate for the compressed vector Green
operator, using the ordinary and differentiated remainder estimates
derived from the local kernels and factor bounds. -/
theorem vector_dirichlet_green_mixed_l2
    (U : Config N (SequenceAverages.N0 S)) (hU : ∀ i x, U i x ∈ G.complexified)
    (hFine : 1 < SequenceAverages.N0 S) (hM3 : 3 ≤ S.mM)
    (hRM : 18 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hML : 6 * S.L + 12 ≤ S.L ^ S.mM)
    (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤
      MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
    {C₁ C₂ Kq ω ρ Cv r b bG bL cS cT bR δ : ℝ}
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hKq : 0 ≤ Kq)
    (hω₀ : 0 ≤ ω) (hω : ω ≤ 1 / 96) (hr : 0 < r) (hρ : 4 * r ≤ ρ) (hCv : 0 ≤ Cv)
    (hb : 0 ≤ b) (hbG : 0 ≤ bG) (hbL : 0 ≤ bL) (hcS : 0 ≤ cS) (hcT : 0 ≤ cT)
    (hεS : Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) ≤ r)
    (hbR : 0 ≤ bR) (hSmall : (48 * (N : ℝ) ^ 2 * bR) * S.L * cS ≤ 1 / 2)
    (hRate : Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) + 2 * r ≤ δ)
    (hLip : ∀ x z, |prof x - prof z| ≤ C₁ * |x - z|)
    (hDiff : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤ C₂ * (|a| * |b|))
    (hlink : ∀ i x Z, ‖Ad (U i x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (U i x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hlinkHS : ∀ i x Z, hs (Ad (U i x)⁻¹ Z) ≤ 2 * hs Z)
    (hP : ∀ i x, S.ef x ∈ ΩD → ∀ μ ν z, μ < ν → Contains μ ν z i x →
      ‖((plaq U μ ν z : Matˣ) : Mat) - 1‖ ≤ ω * ((S.L : ℝ) ^ S.toDomSeq.sc x)⁻¹)
    (hQ : ∀ (f : Forms) (q : ℕ × Fine × Fin 4), q ∈ QB S →
      ‖Qat S U f q‖ ≤ Kq * (((S.L : ℝ) ^ q.1) ^ 4)⁻¹ * ∑ a ∈ Bq S q.1 q.2.1 q.2.2, ‖f a.2 a.1‖)
    (hUnit : ∀ q, (toDomainsDirichlet S hM hR hD).InD q →
      IsUnit (ckern (piF1 hG (scalarCubeDir hM hR hme heM hD q))
        (vectorCubeOp hM hR hme heM hD hG U q)))
    (hsumS : ∀ y : Bp S, ∑ p : Bp S, Real.exp (-(r * S.dF y.1 p.1)) ≤ cS)
    (y p : Bp S) (ν κ : Fin 4) (J : Forms) (hJ : SuppIn (↑(block(p.1)) : Set Fine) J) :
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
    let Eret : Op := piF1 hG D
    let V := vectorDirichletFactor hM hR hme heM hD hG U
    let Vt := vectorDirichletFactorT hG hM hR hme heM hD U
    let Δ := DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
    let s := SequenceAverages.a0 S
    let Jd := vectorDbw (s : ℂ) U κ J
    let k := 776 * max C₁ 3 * (S.L : ℝ) + 3
    let E := Real.exp (r * (8 * S.L + 2))
    let Ch := max 1 (k * S.L)
    let C₀ := 48 * (6 * (E * cT) * Ch ^ 2 * (S.L * E) * (3 * S.L * Cv * Real.exp (4 * ρ)))
    let C₁' := 48 * Cv * Real.exp (4 * ρ) * (3 * S.L + k * S.L)
    let Cᵣ := vectorDirichletDifferentiatedRemainderConstant S N C₁ C₂ Kq ω ρ Cv r b bG bL cS cT
    (∀ q (p : Bp S) (f : Forms) (m : ℝ), (∀ i x, ‖f i x‖ ≤ m) →
      (∀ i x, bc S.toDomSeq x ≠ p.1 → f i x = 0) →
      ∀ i x, ‖(Eret * V q) f i x‖ ≤ bR * Real.exp (-(δ * S.dF (bc S.toDomSeq x) p.1)) * m) →
    (∀ q (p : Bp S) (f : Forms) (m : ℝ), Eret f = f → (∀ i x, ‖f i x‖ ≤ m) →
      (∀ i x, bc S.toDomSeq x ≠ p.1 → f i x = 0) →
      ∀ i x, ‖(Eret * Vt q) f i x‖ ≤ bR * Real.exp (-(δ * S.dF (bc S.toDomSeq x) p.1)) * m) →
    n2 (restr (↑(block(y.1)) : Set Fine) (vectorDfw (s : ℂ) U ν (cinv Eret Δ Jd))) ≤
      (C₀ + C₁' * cS * (48 * Cᵣ / M) / (1 - (48 * (N : ℝ) ^ 2 * bR) * S.L * cS)) *
        Real.exp (-(r * S.dF y.1 p.1)) * n2 J := by
  dsimp only
  intro hGS hMS hProj hLoc hV hVt
  let M := (S.L : ℝ) ^ S.mM
  let Cᵣ := vectorDirichletDifferentiatedRemainderConstant S N C₁ C₂ Kq ω ρ Cv r b bG bL cS cT
  let B := 48 * Cᵣ / M
  have hL : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hM₀ : 0 < M := pow_pos hL _
  have hGap : 0 < 2 * r - Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    linarith only [hεS, hr]
  have hB : 0 ≤ B := by
    dsimp only [B, Cᵣ, vectorDirichletDifferentiatedRemainderConstant,
      vectorDirichletDifferentiatedRemainderCoeff]
    positivity
  refine vector_dirichlet_green_mixed_l2_of_factors hG hM hR hme heM hD U hU hM3
    (by linarith only [hRM, hL]) hn hC₁ hLip hr.le (by linarith only [hr, hρ]) hCv
    hbR hcS hcT hB hSmall hRate hsumS ?_ y p ν κ J hJ (hlinkHS κ) hGS hMS ?_ hV hVt ?_
  · intro q hq
    obtain ⟨hRT, hεT, hsT, hKern, -⟩ := hLoc q hq
    exact ⟨hRT, by linarith only [hεT, hr, hρ], hKern, hsT⟩
  · intro q hq
    exact ⟨(hLoc q hq).2.2.2.2.1, (hLoc q hq).2.2.2.2.2.1, hUnit q hq⟩
  · intro z
    have h := vector_dirichlet_remainder_source_Dbw_l2 hG hM hR hme heM hD U hU
      hFine hM3 hRM hML hn hC₁ hC₂ hKq hω₀ hω hr hρ hCv hb hbG hbL hcS hcT
      hεS hLip hDiff hlink hlinkHS hP hQ hsumS z p κ J hJ hGS hMS hProj hLoc
    refine h.trans_eq ?_
    change 48 * (Cᵣ / (M * (SequenceAverages.a0 S * aB S z)) *
      Real.exp (-(r * S.dF z.1 p.1)) * n2 J) =
        (SequenceAverages.a0 S * aB S z)⁻¹ * (B * n2 J) * Real.exp (-(r * S.dF z.1 p.1))
    dsimp only [B]
    rw [div_eq_mul_inv Cᵣ, div_eq_mul_inv (48 * Cᵣ)]
    field_simp [(SequenceAverages.a0_pos S).ne', (aB_pos S z).ne', hM₀.ne']
    <;> ring

end WalkLocal
end CoreLean
