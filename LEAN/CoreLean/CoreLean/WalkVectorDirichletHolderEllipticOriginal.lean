import CoreLean.WalkVectorDirichletHolderElliptic
import CoreLean.WalkVectorDirichletEllipticGlobal
import CoreLean.WalkVectorDirichletHolderOriginalValue

/-! The original-block Hölder row for the transposed elliptic commutator. -/

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom WalkBridge PartitionUnity SmallFieldBlocks SmallFieldDecay SFBounds SFBox
  SequenceOperators CompressedInverse WalkCommutators Transports
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
local notation "Op" => Module.End ℂ (Form1 N (SequenceAverages.N0 S))

variable (q : (WalkBridge.toScales S hM hR).Idx)

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)

set_option maxHeartbeats 4100000 in
/-- The original Hölder test and its transport bound transfer to an
active cube after multiplication by the outer walk cutoff. -/
theorem vector_dirichlet_transfer_holder_test
    (hq : (toDomainsDirichlet S hM hR hD).InD q) (hM3 : 3 ≤ S.mM)
    (U : Config N (SequenceAverages.N0 S)) (y : Bp S)
    (hyQ : q ∈ holderCutoffCubes hM hR y) (ζ : Fine → ℝ)
    {β A Z₀ Zβ C₁ : ℝ}
    (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) (hZ₀ : 0 ≤ Z₀) (hZβ : 0 ≤ Zβ)
    (h1 : 0 ≤ C₁) (hC₁ : ∀ x y, |prof x - prof y| ≤ C₁ * |x - y|)
    (hζ : BlockHolderCutoff S y β ζ Z₀ Zβ) (hTrans : VectorBlockTransports S U y A) :
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    let h := hWDir S hM hR hD q
    let k₁ := 776 * max C₁ 3 * (S.L : ℝ) + 3
    let zβ := Zβ + Z₀ * (k₁ * S.L)
    ∃ yT : Bp T, yT.1 = y.1 ∧ T.toDomSeq.sc yT.1 = S.toDomSeq.sc y.1 ∧
      BlockHolderCutoff T yT β (fun x => ζ x * h x) Z₀ zβ ∧ VectorBlockTransports T U yT A := by
  let hqt := inD_of_inDdir S hM hR hD hq
  let T := cubeT hM hR hqt hme heM
  let h := hWDir S hM hR hD q
  let a := SequenceAverages.a0 S
  let L := (S.L : ℝ)
  let k₁ := 776 * max C₁ 3 * L + 3
  let t := k₁ / sM S q.1
  let zβ := Zβ + Z₀ * (k₁ * L)
  have ha : 0 < a := SequenceAverages.a0_pos S
  have hL : 1 ≤ L := by dsimp only [L]; exact_mod_cast S.Lpos
  have hL₀ := zero_lt_one.trans_le hL
  have hk₁ : 0 ≤ k₁ := by dsimp only [k₁]; positivity
  have ht : 0 ≤ t := div_nonneg hk₁ (sM_pos (S := S) q.1).le
  have hyQt : y.1 ∈ ptsQt hM hR (q := q) := (Finset.mem_filter.mp hyQ).2
  obtain ⟨hyDet, hySc⟩ := ptsQt_T hM hR hqt hme heM hM3 hyQt
  let yT : Bp T := ⟨y.1, hyDet⟩
  have hsc := (holderCutoffCube_scales hM hR hM3 y hyQ).2
  have haB : aB T yT = aB S y := by change L ^ T.toDomSeq.sc y.1 = L ^ S.toDomSeq.sc y.1; rw [hySc]
  have hScale : t * a * aB S y ≤ k₁ * L := by
    have hPow : aB S y ≤ L ^ ((q.1 : ℕ) + 1) := pow_le_pow_right₀ hL hsc
    have hM₀ : 0 < L ^ S.mM := pow_pos hL₀ _
    have hq₀ : 0 < L ^ (q.1 : ℕ) := pow_pos hL₀ _
    have hs : sM S q.1 = L ^ S.mM * L ^ (q.1 : ℕ) * a := by
      change sM S q.1 = (S.L : ℝ) ^ S.mM * (S.L : ℝ) ^ (q.1 : ℕ) * eta S.L S.k
      simp only [sM, sp, Nat.cast_pow]
      ring
    calc
      _ ≤ t * a * L ^ ((q.1 : ℕ) + 1) :=
        mul_le_mul_of_nonneg_left hPow (mul_nonneg ht ha.le)
      _ = k₁ * L / L ^ S.mM := by
        rw [show t = k₁ / sM S q.1 from rfl, hs, pow_succ]
        field_simp [ha.ne', hM₀.ne', hq₀.ne'] <;> ring
      _ ≤ _ := div_le_self (by positivity) (one_le_pow₀ hL)
  have hH (x : Fine) : |h x| ≤ 1 := by
    have hx := (toDomainsDirichlet S hM hR hD).pu_mem q (WalkBridge.lift S x)
    exact (abs_of_nonneg hx.1).trans_le hx.2
  have hHLip (x x' : Fine) (_ : Blocks.d1 x x' ≤ S.L ^ S.toDomSeq.sc y.1) :
      |h x' - h x| ≤ (t * a) * (Blocks.d1 x x' : ℝ) := by
    have he := hWDir_lip S hM hR hD h1 hC₁ q x' x
    have hd : (Blocks.dinf x' x : ℝ) ≤ Blocks.d1 x x' := by
      rw [Blocks.dinf_comm]
      exact_mod_cast Blocks.dinf_le_d1 x x'
    exact he.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd ha.le) ht).trans_eq (by ring))
  obtain ⟨hSup, hMod⟩ := holder_test_mul_of_lipschitz (S := S) ζ h (S.toDomSeq.sc y.1)
    hβ₀ hβ₁ hZ₀ hZβ (by norm_num : 0 ≤ (1 : ℝ)) (mul_nonneg ht ha.le)
    hζ.norm_le hH hζ.modulus hHLip
  have hCut : BlockHolderCutoff T yT β (fun x => ζ x * h x) Z₀ zβ := by
    refine ⟨?_, fun x => by simpa only [mul_one] using hSup x, ?_⟩
    · intro x hx
      change S.L ^ T.toDomSeq.sc y.1 ≤ Blocks.dinf x y.1 at hx
      rw [hySc] at hx
      simp only [hζ.supported x hx, zero_mul]
    · intro x x' hd
      change Blocks.d1 x x' ≤ S.L ^ T.toDomSeq.sc y.1 at hd
      rw [hySc] at hd
      rw [haB]
      refine (hMod x x' hd).trans ?_
      have he := mul_le_mul_of_nonneg_left hScale hZ₀
      have hc : Zβ * 1 + Z₀ * (t * a) * L ^ S.toDomSeq.sc y.1 ≤ zβ := by
        change Zβ * 1 + Z₀ * (t * a) * aB S y ≤ Zβ + Z₀ * (k₁ * L)
        linarith only [he, mul_assoc Z₀ (t * a) (aB S y)]
      exact mul_le_mul_of_nonneg_right hc (by positivity)
  have hTT : VectorBlockTransports T U yT A := by
    intro x γ hx hh hn Z
    change (Blocks.dinf x y.1 < S.L ^ T.toDomSeq.sc y.1 ∨
      Blocks.dinf (pend x γ) y.1 < S.L ^ T.toDomSeq.sc y.1) at hx
    change γ.length ≤ S.L ^ T.toDomSeq.sc y.1 at hn
    rw [hySc] at hx hn
    exact hTrans x γ hx hh hn Z
  exact ⟨yT, rfl, hySc, hCut, hTT⟩

set_option maxHeartbeats 9000000 in
/-- The transposed elliptic contribution has a uniform Hölder row for
a source on an original determining block. -/
theorem vector_dirichlet_transposed_elliptic_holder_original
    {G : GaugeGroup N} (hG : G.LieInput)
    (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (hM3 : 3 ≤ S.mM) (hML : 12 * S.L ^ 2 ≤ S.L ^ S.mM)
    (hRMS : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
    (hFine : 1 < SequenceAverages.N0 S)
    (U : Config N (SequenceAverages.N0 S)) (J : Forms)
    {H K α C₁ C₂ β ρ σ Bv Bg A Z₀ Zβ c Bₛ cₛ : ℝ}
    (hHnorm : 0 ≤ H) (hK : 0 ≤ K) (hJ : ∀ i x, ‖J i x‖ ≤ H)
    (hU : ∀ j z Z, ‖Ad (U j z) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (U j z)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (h1 : 0 ≤ C₁) (hC₁ : ∀ x y, |prof x - prof y| ≤ C₁ * |x - y|) (h2 : 0 ≤ C₂)
    (hC₂ : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤ C₂ * (|a| * |b|))
    (hα : 0 ≤ α) (hα' : α ≤ 1 / 512) (hω : 10 * α * (S.L : ℝ) ≤ 1 / 48)
    (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ)
    (hBv : 0 ≤ Bv) (hBg : 0 ≤ Bg) (hA : 1 ≤ A) (hZ₀ : 0 ≤ Z₀) (hZβ : 0 ≤ Zβ)
    (hσρ : 2 * σ ≤ ρ / 2) (hBₛ : 0 ≤ Bₛ) (hc : 0 ≤ c)
    (y p : Bp S) (hy : 1 ≤ S.toDomSeq.sc y.1)
    (hyQ : q ∈ holderCutoffCubes hM hR y)
    (ζ : Fine → ℝ) (hζ : BlockHolderCutoff S y β ζ Z₀ Zβ) (i : Fin 4)
    (hTrans : VectorBlockTransports S U y A)
    (hSrc : ∀ i x, bc S.toDomSeq x ≠ p.1 → J i x = 0)
    (X : Forms) (g : Fine → GLN) (hg : ∀ z, (g z : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    let D := scalarCubeDir hM hR hme heM hD q
    let F := vectorCubeGreen hM hR hme heM hD hG U q
    let h := hWDir S hM hR hD q
    let k₁ := 776 * max C₁ 3 * S.L + 3
    let k₂ := (1000 * C₂ + 6000000 * max C₁ 3 ^ 2) * (S.L : ℝ) ^ 2
    let B := 4 * k₂ * (S.L : ℝ) ^ 2 +
      ((120 + 504 * ((N : ℝ) * Real.sqrt N)) * (10 * α * S.L) + 768 * N * K ^ 2 * S.L) * k₁ * S.L
    (18 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ)) →
    WideDom T D → RegFieldOn T D X α →
    (∀ μ z, z ∈ nearD T D → U μ z = (cfgX X).gauge g μ z) →
    (∀ (F : Form1 N (SequenceAverages.N0 T)) (q : ℕ × Site (SequenceAverages.N0 T) × Fin 4),
      q ∈ QB T → ‖Qat T U F q‖ ≤ K * (((T.L : ℝ) ^ q.1) ^ 4)⁻¹ *
        ∑ b ∈ Bq T q.1 q.2.1 q.2.2, ‖F b.2 b.1‖) →
    ClippedVectorSignedSourceHolderKernel T U F false β (2 * σ) Bₛ →
    (∀ y : Bp T, ∑ z : Bp T, Real.exp (-(ρ / 2 * dB T y z)) ≤ c) →
    (∀ p : Bp T, ∑ z : Bp T, Real.exp (-(σ * dB T p z)) ≤ cₛ) →
    ρ ≤ 7 / 8 * dsf1 T N → ClippedVectorKernel T U F Bv Bg →
    σ ≤ (ρ - 2 * (Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ))) / 2 →
    (∀ y : Bp T, ∑ z : Bp T, Real.exp (-((ρ - 2 * (Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ))) /
      2 * dB T y z)) ≤ c) →
    let zβ := Zβ + Z₀ * (k₁ * S.L)
    let Cₛ := (4 * Real.sqrt N * Bv * c * S.L) *
      Real.exp (3 * ρ + (2 * σ) * (16 * S.L + 2) + Real.log S.L * (8 * S.L))
    let KJ : Forms := HL h (Asop S hG U J) - Asop S hG U (HL h J)
    holderNorm S.L (S.toDomSeq.sc y.1) U β
      (fun (_ : Unit) x => (ζ x : ℂ) • HL h (F KJ) i x) ≤
      ((12 * (Bₛ * (Z₀ + zβ) + Z₀ * Cₛ) * (k₁ * S.L) * cₛ *
          Real.exp (2 * σ * (8 * S.L + 2)) +
        vectorValueHolderFactorConstant S.L N C₁ ρ Bv Bg A Z₀ Zβ * (S.L : ℝ) ^ 2 * c * B *
          Real.exp (σ * (16 * S.L + 4))) / (S.L : ℝ) ^ S.mM) *
        H * Real.exp (-(σ * dB S y p)) := by
  classical
  dsimp only
  intro hRMT hwide hX hagree hQ hKH hsumρ hSumP hρ' hKer hRate hsum
  let hqt := inD_of_inDdir S hM hR hD hq
  let T := cubeT hM hR hqt hme heM
  let F := vectorCubeGreen hM hR hme heM hD hG U q
  let h := hWDir S hM hR hD q
  let L := (S.L : ℝ)
  let k₁ := 776 * max C₁ 3 * L + 3
  let zβ := Zβ + Z₀ * (k₁ * L)
  have hTL : T.L = S.L := rfl
  have hL : 1 ≤ L := by dsimp only [L]; exact_mod_cast S.Lpos
  have hk₁ : 0 ≤ k₁ := by dsimp only [k₁]; positivity
  have hA₀ := zero_le_one.trans hA
  have hzβ : 0 ≤ zβ := by dsimp only [zβ]; positivity
  have hcₛ : 0 ≤ cₛ := (Finset.sum_nonneg (fun _ _ => (Real.exp_pos _).le)).trans
    (hSumP ⟨bc T.toDomSeq y.1, bc_mem_detB T y.1⟩)
  obtain ⟨yT, hyval, hySc, hCut, hTT⟩ :=
    vector_dirichlet_transfer_holder_test hM hR hme heM hD q hq hM3 U y hyQ ζ
      hβ₀ hβ₁ hZ₀ hZβ h1 hC₁ hζ hTrans
  have hyT : 1 ≤ T.toDomSeq.sc yT.1 := hySc.symm ▸ hy
  have hyUp : T.toDomSeq.sc yT.1 ≤ (q.1 : ℕ) + 1 :=
    hySc.symm ▸ (holderCutoffCube_scales hM hR hM3 y hyQ).2
  let c₀ := cubeC (S := S) hM hR (q := q)
  let r := sM S q.1
  let J' : Forms := fun k x => if dist (S.ef x) c₀ ≤ 2 * r then J k x else 0
  have hLoc (k x) (hx : dist (S.ef x) c₀ ≤ 2 * r) : J k x = J' k x := (ite_eq_left hx).symm
  have hJ' (k x) : ‖J' k x‖ ≤ H := by
    dsimp only [J']
    split_ifs
    · exact hJ k x
    · simpa only [norm_zero] using hHnorm
  have he := vector_dirichlet_elliptic_source_local hG hM hR hD q hq hML hRMS hn U J J' hLoc
  dsimp only at he
  rw [he]
  by_cases hZero : J' = 0
  · rw [hZero]
    simp only [map_zero, sub_zero, Pi.zero_apply, smul_zero]
    refine (holderNorm_le_iff ?_).2 ?_
    · unfold vectorValueHolderFactorConstant
      positivity
    · intro _ x x' γ hne hd hγ
      simp only [show Ad (U.hol γ) 0 = 0 by simp [Ad], sub_zero, norm_zero, mul_zero]
      unfold vectorValueHolderFactorConstant
      positivity
  have hNZ : ∃ k x, J' k x ≠ 0 := by
    by_contra h
    push Not at h
    exact hZero (funext fun k => funext fun x => h k x)
  have hb (k : Fin 4) (x : Fine) (hx : J' k x ≠ 0) : bc T.toDomSeq x = p.1 := by
    have hNear : dist (S.ef x) c₀ ≤ 2 * r := by
      by_contra hn'
      exact hx (ite_eq_right hn')
    have hbc : bc S.toDomSeq x = p.1 := by
      by_contra hne
      exact hx ((hLoc k x hNear).symm.trans (hSrc k x hne))
    have hn₀ := (sM_pos (S := S) q.1).le
    exact (bc_local_eq hM hR hqt hme heM (hNear.trans (by dsimp only [r]; linarith))).trans hbc
  obtain ⟨k₀, x₀, hx₀⟩ := hNZ
  let pT : Bp T := ⟨p.1, (hb k₀ x₀ hx₀) ▸ bc_mem_detB T x₀⟩
  have hSrc' (k x) (hx : bc T.toDomSeq x ≠ pT.1) : J' k x = 0 := by
    by_contra nh
    exact hx (hb k x nh)
  have hBound := vector_dirichlet_transposed_elliptic_holder hM hR hme heM hD q
    hG hq (show 2 ≤ S.mM by omega) hML hRMS hn hFine U J' hHnorm hK hJ' hU
    h1 hC₁ h2 hC₂ hα hα' hω hβ₀ hβ₁ hρ hσ hBv hBg hA hZ₀ hzβ hσρ hBₛ hc
    X g hg hRMT hwide hX hagree hQ yT pT ζ i hyT hyUp hKH hsumρ (hSumP pT)
    hTT hCut hρ' hKer hRate (hsum yT) hSrc'
  dsimp only at hBound
  rw [show T.toDomSeq.sc yT.1 = S.toDomSeq.sc y.1 from hySc, hTL] at hBound
  refine hBound.trans ?_
  let ε := Real.log S.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ)
  let V := 2 * Real.sqrt N * Bv * Real.exp (2 * ρ)
  let G₀ := 2 * Real.sqrt N * Bg * Real.exp (2 * ρ)
  let M (e : ℝ) := V * L ^ 2 * Real.exp (2 * (e * (8 * L)) + ρ * (8 * L))
  let C (e : ℝ) := A * (G₀ * (2 * L) * Real.exp (ρ * (L + 2))) * L *
    Real.exp (e * (8 * L) + ρ * (8 * L + 2))
  have hε : ε ≤ Real.log S.L := by
    dsimp only [ε]
    apply div_le_self (Real.log_nonneg hL)
    change 1 ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ)
    rw [hTL] at hRMT
    linarith only [hRMT, hL]
  have hMCmp : M ε ≤ M (Real.log S.L) := by dsimp only [M, V]; gcongr
  have hC : C ε ≤ C (Real.log S.L) := by dsimp only [C, G₀]; gcongr
  have hValue : Z₀ * C ε + A * zβ * M ε ≤ vectorValueHolderFactorConstant S.L N C₁ ρ Bv Bg A Z₀ Zβ := by
    change _ ≤ Z₀ * C (Real.log S.L) + A * zβ * M (Real.log S.L)
    gcongr
  have hDist : Real.exp (-(σ * T.dF yT.1 pT.1)) ≤ Real.exp (-(σ * dB S y p)) := by
    refine Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left ?_ hσ))
    rw [hyval]
    exact dF_cube_ge hM hR hme heM hqt (r := 0) (by norm_num) y.1 p.1
  gcongr
  unfold vectorValueHolderFactorConstant
  positivity

end WalkLocal
end CoreLean
