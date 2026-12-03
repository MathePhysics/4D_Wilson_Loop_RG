import CoreLean.WalkVectorDirichletHolderProjectionOriginal
import CoreLean.WalkVectorDirichletTransposedBound

/-! Assembly of transposed vector remainder rows in the cutoff Hölder norm. -/

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom WalkBridge PartitionUnity SmallFieldBlocks SmallFieldDecay SFBounds
  SequenceOperators CompressedInverse BlockCalc Transports SFBox SFBox.SeqDomBox
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Op" => Module.End ℂ Forms

set_option maxHeartbeats 5500000 in
/-- The three contributions to a transposed vector factor bound its
original-block Hölder row, with the retained Lie projection. -/
theorem vector_dirichlet_transposed_factor_holder_of_terms
    (U : Config N (SequenceAverages.N0 S)) (hU : ∀ i x, U i x ∈ G.complexified)
    (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (hML : 6 * S.L + 12 ≤ S.L ^ S.mM)
    (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hW : WideDom S (S.ef ⁻¹' ΩD)) (y p : Bp S) (hy : 1 ≤ S.toDomSeq.sc y.1)
    (J : Forms) (hsrc : ∀ i x, bc S.toDomSeq x ≠ p.1 → J i x = 0)
    (hret : piF1 hG (S.ef ⁻¹' ΩD) J = J)
    {β Z₀ Zβ E I O C : ℝ} (hE₀ : 0 ≤ E) (hI₀ : 0 ≤ I) (hO₀ : 0 ≤ O) (hC₀ : 0 ≤ C)
    (ζ : Fine → ℝ) (hζ : BlockHolderCutoff S y β ζ Z₀ Zβ) (i : Fin 4) :
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    let D := S.ef ⁻¹' ΩD
    let Dq := scalarCubeDir (S := S) hM hR hme heM hD q
    let P := vectorDirichletDP hG S U D
    let Q : Op := vectorDirichletDP hG T U Dq
    let H : Op := HL (hWDir S hM hR hD q)
    let F := vectorCubeGreen hM hR hme heM hD hG U q
    let A := Asop S hG U
    let Ii := inF hM hR (q := q)
    let Oo := outF hM hR (q := q)
    let K (f : Forms) := holderNorm S.L (S.toDomSeq.sc y.1) U β
      (fun (_ : Unit) x => (ζ x : ℂ) • f i x)
    K (H (F (H (A J) - A (H J)))) ≤ E →
    (p ∈ Ii → K (H (F (H ((P - Q) (HL (blkI S Ii) J))))) ≤ I) →
    (p ∈ Oo → K (H (F (H (P (HL (blkI S Oo) J))))) ≤ O) →
    (p ∈ Ii → K (H (F (H (Q J) - Q (H J)))) ≤ C) →
    K (piF1 hG D (vectorDirichletFactorT hG hM hR hme heM hD U q J)) ≤
      Real.sqrt N * (E + I + O + C) := by
  classical
  dsimp only
  intro hEll hInner hOuter hComm
  let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
  let D := S.ef ⁻¹' ΩD
  let Dq := scalarCubeDir (S := S) hM hR hme heM hD q
  let P := vectorDirichletDP hG S U D
  let Q : Op := vectorDirichletDP hG T U Dq
  let H : Op := HL (hWDir S hM hR hD q)
  let F := vectorCubeGreen hM hR hme heM hD hG U q
  let A := Asop S hG U
  let Ii := inF hM hR (q := q)
  let Oo := outF hM hR (q := q)
  let V := vectorDirichletFactorT hG hM hR hme heM hD U q
  let X := H (F (H (A J) - A (H J)))
  let Y := H (F (H ((P - Q) J)))
  let Z := H (F (H (Q J) - Q (H J)))
  let W := H (F (H (P J)))
  let g (f : Forms) (x : Fine) := (ζ x : ℂ) • f i x
  let K (f : Forms) := holderNorm S.L (S.toDomSeq.sc y.1) U β (fun (_ : Unit) x => g f x)
  change K (piF1 hG D (V J)) ≤ _
  refine (vector_dirichlet_piF1_holder_positive hG D hW hRM U hU y hy i (V J) ζ hζ).trans
    (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  have hmask (B : Finset (Bp S)) (hp : p ∈ B) : HL (blkI S B) J = J := by
    funext j z
    change (blkI S B z : ℂ) • J j z = J j z
    by_cases hz : bc S.toDomSeq z = p.1
    · have h : (⟨bc S.toDomSeq z, bc_mem_detB S z⟩ : Bp S) = p := Subtype.ext hz
      simp [blkI, h, hp]
    · rw [hsrc j z hz, smul_zero]
  have hNeg : K (-X) ≤ E := by
    have he : (fun (_ : Unit) x => g (-X) x) = (fun (_ : Unit) x => (-1 : ℂ) • g X x) := by
      funext _ x
      simp [g, smul_neg]
    change holderNorm S.L (S.toDomSeq.sc y.1) U β (fun (_ : Unit) x => g (-X) x) ≤ _
    rw [he]
    have h := holderNorm_const_smul_le U (S.toDomSeq.sc y.1) β (-1 : ℂ) (g X)
    exact (by simpa only [norm_neg, norm_one, one_mul] using h : _ ≤ K X).trans hEll
  have hAdd (f g' : Forms) : K (f + g') ≤ K f + K g' := by
    have he : (fun (_ : Unit) x => g (f + g') x) =
        (fun (_ : Unit) x => g f x + g g' x) := by
      funext _ x
      simp only [g, Pi.add_apply, smul_add]
    change holderNorm S.L (S.toDomSeq.sc y.1) U β (fun (_ : Unit) x => g (f + g') x) ≤ _
    rw [he]
    exact holderNorm_add_le' (g f) (g g')
  by_cases hp : p ∈ Ii
  · have hY : K Y ≤ I := by
      have hi := hInner hp
      rw [hmask Ii hp] at hi
      exact hi
    have hZ : K Z ≤ C := hComm hp
    have he : V J = -X + Y + Z :=
      vector_factor_transposed_terms hM hR hme heM hD hG U hU q hq J hret
    rw [he]
    refine (hAdd (-X + Y) Z).trans ?_
    have ha := (hAdd (-X) Y).trans (add_le_add hNeg hY)
    linarith only [add_le_add ha hZ, hO₀]
  · have hpO : p ∈ Oo := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      by_contra hn
      exact hp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩)
    have hW' : K W ≤ O := by
      have ho := hOuter hpO
      rw [hmask Oo hpO] at ho
      exact ho
    let JO := HL (blkI S Oo) J
    have he : V JO =
        -(H (F (H (A JO) - A (H JO)))) + (H * F * H * P * HL (blkI S Oo) : Op) J :=
      vector_factor_transposed_exterior hM hR hme heM hD hG U hU q hq hML J hret
    have hJO : JO = J := hmask Oo hpO
    have he' : V J = -X + W := by
      simpa only [mul_apply_eq_comp, hmask Oo hpO, hJO] using he
    rw [he']
    refine (hAdd (-X) W).trans ?_
    linarith only [add_le_add hNeg hW', hI₀, hC₀]

set_option maxHeartbeats 4100000 in
/-- Only the active retained cubes contribute to the projected
transposed remainder in the supported Hölder test. -/
theorem vector_dirichlet_transposed_remainder_holder_of_factors
    (U : Config N (SequenceAverages.N0 S)) (hM3 : 3 ≤ S.mM)
    (y : Bp S) (J : Forms) (i : Fin 4) (ζ : Fine → ℝ)
    {β Z₀ Zβ b : ℝ} (hb : 0 ≤ b) (hζ : BlockHolderCutoff S y β ζ Z₀ Zβ) :
    let P : Op := piF1 hG (S.ef ⁻¹' ΩD)
    let V := vectorDirichletFactorT hG hM hR hme heM hD U
    (∀ q ∈ holderCutoffCubes hM hR y, (toDomainsDirichlet S hM hR hD).InD q →
      holderNorm S.L (S.toDomSeq.sc y.1) U β (fun (_ : Unit) x => (ζ x : ℂ) • P (V q (P J)) i x) ≤ b) →
    holderNorm S.L (S.toDomSeq.sc y.1) U β
      (fun (_ : Unit) x => (ζ x : ℂ) • ((∑ q, P * V q * P : Op) J) i x) ≤ 48 * b := by
  classical
  dsimp only
  intro hRows
  let P : Op := piF1 hG (S.ef ⁻¹' ΩD)
  let V := vectorDirichletFactorT hG hM hR hme heM hD U
  let I := (holderCutoffCubes hM hR y).filter (toDomainsDirichlet S hM hR hD).InD
  let f (q : (WalkBridge.toScales S hM hR).Idx) (x : Fine) := (ζ x : ℂ) • P (V q (P J)) i x
  have hZero (q : (WalkBridge.toScales S hM hR).Idx) (hq : q ∉ I) (x : Fine) : f q x = 0 := by
    by_cases hx : ζ x = 0
    · simp [f, hx]
    have hNear : (Blocks.dinf x y.1 : ℝ) < (S.L : ℝ) ^ S.toDomSeq.sc y.1 := by
      have hh : Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1 :=
        lt_of_not_ge (fun h => hx (hζ.supported x h))
      exact_mod_cast hh
    let h := hWDir S hM hR hD q
    have hz : h x = 0 := by
      by_contra hn
      have hRet : (toDomainsDirichlet S hM hR hD).InD q := by
        by_contra he
        exact hn (by simp [h, hWDir, Domains.hpu, he])
      apply hq
      refine Finset.mem_filter.mpr ⟨?_, hRet⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr
        ⟨y.2, x, hNear, x, by rw [dinf_self'' S]; omega, dir_cutoff_ne_zero hM hR hD hn⟩⟩
    have hOut : V q (P J) i x = 0 := by
      dsimp only [V, vectorDirichletFactorT]
      simp only [mul_apply_eq_comp]
      change (h x : ℂ) • (_ : Mat) = (0 : Mat)
      rw [hz, Complex.ofReal_zero, zero_smul]
    change (ζ x : ℂ) • (bondsOf (S.ef ⁻¹' ΩD) i).indicator
      (fun z => piProj hG (V q (P J) i z)) x = 0
    by_cases he : x ∈ bondsOf (S.ef ⁻¹' ΩD) i
    · rw [Set.indicator_of_mem he, hOut]
      have hh : piProj hG (0 : Mat) = 0 := by
        simpa only [zero_smul] using proj_smul hG (0 : ℂ) (0 : Mat)
      rw [hh, smul_zero]
    · rw [Set.indicator_of_notMem he, smul_zero]
  have hSum : (fun (_ : Unit) x => (ζ x : ℂ) • ((∑ q, P * V q * P : Op) J) i x) =
      fun (_ : Unit) x => ∑ q ∈ I, f q x := by
    funext _ x
    rw [LinearMap.sum_apply, Finset.sum_apply, Finset.sum_apply, Finset.smul_sum]
    exact (Finset.sum_subset (Finset.subset_univ I) (fun q _ hq => hZero q hq x)).symm
  change holderNorm S.L (S.toDomSeq.sc y.1) U β
    (fun (_ : Unit) x => (ζ x : ℂ) • ((∑ q, P * V q * P : Op) J) i x) ≤ _
  rw [hSum]
  refine (holderNorm_sum_le S I f).trans ?_
  have hTerm (q : (WalkBridge.toScales S hM hR).Idx) (hq : q ∈ I) :
      holderNorm S.L (S.toDomSeq.sc y.1) U β (fun (_ : Unit) x => f q x) ≤ b :=
    hRows q (Finset.mem_filter.mp hq).1 (Finset.mem_filter.mp hq).2
  refine (Finset.sum_le_sum hTerm).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : (I.card : ℝ) ≤ 48 := by
    exact_mod_cast (Finset.card_filter_le _ _).trans (card_holderCutoffCubes_le hM hR hM3 y)
  exact mul_le_mul_of_nonneg_right hcard hb

set_option maxHeartbeats 4900000 in
/-- The actual transposed remainder has its Hölder row when the
elliptic and cutoff-commutator rows and the two projection kernels are
inserted on the active retained cubes. The input projection preserves
the source block. -/
theorem vector_dirichlet_transposed_remainder_holder_of_kernels
    (U : Config N (SequenceAverages.N0 S)) (hU : ∀ i x, U i x ∈ G.complexified)
    (hM3 : 3 ≤ S.mM) (hML : 6 * S.L + 12 ≤ S.L ^ S.mM)
    (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hW : WideDom S (S.ef ⁻¹' ΩD))
    {β ρ σ C₁ Bv Bg A Z₀ Zβ c bE bI bO bC : ℝ}
    (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ) (hσρ : σ ≤ ρ)
    (hC₁ : 0 ≤ C₁) (hBv : 0 ≤ Bv) (hBg : 0 ≤ Bg)
    (hA : 1 ≤ A) (hZ₀ : 0 ≤ Z₀) (hZβ : 0 ≤ Zβ) (hc : 0 ≤ c)
    (hbE : 0 ≤ bE) (hbI : 0 ≤ bI) (hbO : 0 ≤ bO) (hbC : 0 ≤ bC)
    (hLip : ∀ x z, |prof x - prof z| ≤ C₁ * |x - z|)
    (hLink : ∀ ν x Z, ‖Ad (U ν x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (y p : Bp S) (hy : 1 ≤ S.toDomSeq.sc y.1) (hTrans : VectorBlockTransports S U y A)
    (hRate : σ ≤ (ρ - 2 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ))) / 2)
    (hsum : ∑ z : Bp S, Real.exp (-((ρ - 2 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ))) /
      2 * dB S y z)) ≤ c)
    (ζ : Fine → ℝ) (hζ : BlockHolderCutoff S y β ζ Z₀ Zβ)
    (i : Fin 4) (J : Forms) (m : ℝ) (hm : 0 ≤ m) (hJ : ∀ i x, ‖J i x‖ ≤ m)
    (hSrc : ∀ i x, bc S.toDomSeq x ≠ p.1 → J i x = 0) :
    let D := S.ef ⁻¹' ΩD
    let P : Op := piF1 hG D
    let V := vectorDirichletFactorT hG hM hR hme heM hD U
    let a := SequenceAverages.a0 S
    let M := (S.L : ℝ) ^ S.mM
    let B := vectorValueHolderFactorConstant S.L N C₁ ρ Bv Bg A Z₀ Zβ * (S.L : ℝ) ^ 2 * c * (4 * a ^ 2)
    (∀ q ∈ holderCutoffCubes hM hR y, ∀ hq : (toDomainsDirichlet S hM hR hD).InD q,
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let Dq := scalarCubeDir (S := S) hM hR hme heM hD q
      let F := vectorCubeGreen hM hR hme heM hD hG U q
      let H : Op := HL (hWDir S hM hR hD q)
      let Aop := Asop S hG U
      let Q : Op := vectorDirichletDP hG T U Dq
      let Pq := vectorDirichletDP hG S U D
      let I := inF hM hR (q := q)
      let O := outF hM hR (q := q)
      2 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) ∧
        ρ ≤ 7 / 8 * dsf1 T N ∧ ClippedVectorKernel T U F Bv Bg ∧
        BB (aB S) (dB S) (HL (blkI S (ptsB hM hR q)) * (Pq - Q) * HL (blkI S I) : Op)
          (nrmB1 S) (nrmB1 S) (ptsB hM hR q) I (bI / M) (-2) ρ ∧
        BB (aB S) (dB S) (HL (blkI S (ptsB hM hR q)) * Pq * HL (blkI S O) : Op)
          (nrmB1 S) (nrmB1 S) (ptsB hM hR q) O (bO / M) (-2) ρ ∧
        (∀ (f : Forms) (n : ℝ), 0 ≤ n → (∀ i x, ‖f i x‖ ≤ n) →
          (∀ i x, bc S.toDomSeq x ≠ p.1 → f i x = 0) →
          holderNorm S.L (S.toDomSeq.sc y.1) U β
            (fun (_ : Unit) x => (ζ x : ℂ) • H (F (H (Aop f) - Aop (H f))) i x) ≤
            bE / M * Real.exp (-(σ * dB S y p)) * n) ∧
        (p ∈ I → ∀ (f : Forms) (n : ℝ), 0 ≤ n → (∀ i x, ‖f i x‖ ≤ n) →
          (∀ i x, bc S.toDomSeq x ≠ p.1 → f i x = 0) →
          holderNorm S.L (S.toDomSeq.sc y.1) U β
            (fun (_ : Unit) x => (ζ x : ℂ) • H (F (H (Q f) - Q (H f))) i x) ≤
            bC / M * Real.exp (-(σ * dB S y p)) * n)) →
    holderNorm S.L (S.toDomSeq.sc y.1) U β
      (fun (_ : Unit) x => (ζ x : ℂ) • ((∑ q, P * V q * P : Op) J) i x) ≤
      48 * (N : ℝ) * ((bE + B * (bI + bO) + bC) / M) * Real.exp (-(σ * dB S y p)) * m := by
  classical
  dsimp only
  intro hData
  let D := S.ef ⁻¹' ΩD
  let P : Op := piF1 hG D
  let V := vectorDirichletFactorT hG hM hR hme heM hD U
  let a := SequenceAverages.a0 S
  let M := (S.L : ℝ) ^ S.mM
  let B := vectorValueHolderFactorConstant S.L N C₁ ρ Bv Bg A Z₀ Zβ * (S.L : ℝ) ^ 2 * c * (4 * a ^ 2)
  let J₀ := P J
  let n := Real.sqrt N * m
  let d := Real.exp (-(σ * dB S y p))
  let eB := bE / M * d * n
  let iB := B * (bI / M) * d * n
  let oB := B * (bO / M) * d * n
  let cB := bC / M * d * n
  have hA₀ := zero_le_one.trans hA
  have hn : 0 ≤ n := by dsimp only [n]; positivity
  have hB : 0 ≤ B := by dsimp only [B, vectorValueHolderFactorConstant]; positivity
  have heB : 0 ≤ eB := by dsimp only [eB, d, M]; positivity
  have hiB : 0 ≤ iB := by dsimp only [iB, d, M]; positivity
  have hoB : 0 ≤ oB := by dsimp only [oB, d, M]; positivity
  have hcB : 0 ≤ cB := by dsimp only [cB, d, M]; positivity
  have hJ₀ (i : Fin 4) (x : Fine) : ‖J₀ i x‖ ≤ n := by
    change ‖(bondsOf D i).indicator (fun z => piProj hG (J i z)) x‖ ≤ n
    by_cases hx : x ∈ bondsOf D i
    · rw [Set.indicator_of_mem hx]
      exact (WalkGSeries.norm_piProj_le hG _).trans
        (mul_le_mul_of_nonneg_left (hJ i x) (Real.sqrt_nonneg _))
    · rw [Set.indicator_of_notMem hx, norm_zero]
      exact hn
  have hSrc₀ (i : Fin 4) (x : Fine) (hx : bc S.toDomSeq x ≠ p.1) : J₀ i x = 0 := by
    change (bondsOf D i).indicator (fun z => piProj hG (J i z)) x = 0
    by_cases hz : x ∈ bondsOf D i
    · rw [Set.indicator_of_mem hz, hSrc i x hx]
      simpa only [zero_smul] using proj_smul hG (0 : ℂ) (0 : Mat)
    · exact Set.indicator_of_notMem hz _
  have hRet : P J₀ = J₀ := piF1_idem hG D J
  have hRows (q : (WalkBridge.toScales S hM hR).Idx) (hY : q ∈ holderCutoffCubes hM hR y)
      (hq : (toDomainsDirichlet S hM hR hD).InD q) :
      holderNorm S.L (S.toDomSeq.sc y.1) U β (fun (_ : Unit) x => (ζ x : ℂ) • P (V q J₀) i x) ≤
        Real.sqrt N * (eB + iB + oB + cB) := by
    obtain ⟨hRMt, hρt, hK, hI, hO, hE, hC⟩ := hData q hY hq
    have hM₀ : 0 ≤ M := by dsimp only [M]; positivity
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    let Dq := scalarCubeDir (S := S) hM hR hme heM hD q
    let Pq := vectorDirichletDP hG S U D
    let Q : Op := vectorDirichletDP hG T U Dq
    refine vector_dirichlet_transposed_factor_holder_of_terms hG hM hR hme heM hD U hU q hq hML
      hRM hW y p hy J₀ hSrc₀ hRet heB hiB hoB hcB ζ hζ i (hE J₀ n hn hJ₀ hSrc₀) ?_ ?_ ?_
    · intro hp
      have he := vector_dirichlet_transposed_projection_holder_of_BB hM hR hme heM hD hG U
        (Pq - Q) hM3 hβ₀ hβ₁ hρ hσ hσρ hC₁ hBv hBg hA hZ₀ hZβ (div_nonneg hbI hM₀)
        hLip hLink y p hTrans hRate hsum ζ hζ q hY hq ⟨hRMt, hρt, hK⟩ _ hp hI i J₀ n hn hJ₀ hSrc₀
      refine he.trans_eq ?_
      dsimp only [iB, B, d]
      ring
    · intro hp
      have he := vector_dirichlet_transposed_projection_holder_of_BB hM hR hme heM hD hG U
        Pq hM3 hβ₀ hβ₁ hρ hσ hσρ hC₁ hBv hBg hA hZ₀ hZβ (div_nonneg hbO hM₀)
        hLip hLink y p hTrans hRate hsum ζ hζ q hY hq ⟨hRMt, hρt, hK⟩ _ hp hO i J₀ n hn hJ₀ hSrc₀
      refine he.trans_eq ?_
      dsimp only [oB, B, d]
      ring
    · intro hp
      exact hC hp J₀ n hn hJ₀ hSrc₀
  have he := vector_dirichlet_transposed_remainder_holder_of_factors hG hM hR hme heM hD U hM3
    y J i ζ (by positivity : 0 ≤ Real.sqrt N * (eB + iB + oB + cB)) hζ hRows
  refine he.trans_eq ?_
  have hNN : Real.sqrt N * Real.sqrt N = (N : ℝ) :=
    Real.mul_self_sqrt (Nat.cast_nonneg N)
  calc
    _ = 48 * (Real.sqrt N * Real.sqrt N) * ((bE + B * (bI + bO) + bC) / M) * d * m := by
      dsimp only [eB, iB, oB, cB, n]
      ring
    _ = _ := by rw [hNN]

end WalkLocal
end CoreLean
