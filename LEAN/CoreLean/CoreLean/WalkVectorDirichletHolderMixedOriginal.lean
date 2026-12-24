module

public import CoreLean.WalkVectorDirichletHolderMixedCutoff
public import CoreLean.WalkVectorDirichletHolderCount

@[expose] public section

/-! Transfer and summation of the mixed first approximation. -/

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom WalkBridge PartitionUnity SmallFieldBlocks SmallFieldDecay SFBounds SFBox SequenceOperators VecUnits Transports
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Op" => Module.End ℂ Forms

/-- The mixed cutoff rows on retained cubes give the original-lattice
first approximation. Both stencils are confined to the active cubes. -/
theorem vector_dirichlet_first_approx_mixed_holder_of_local
    (U : Config N (SequenceAverages.N0 S)) (b d : Bool) (hM3 : 3 ≤ S.mM)
    (y p : Bp S) {β σ Z₀ Zβ C : ℝ} (hσ : 0 ≤ σ) (hC : 0 ≤ C)
    (ζ : Fine → ℝ) (hζ : BlockHolderCutoff S y β ζ Z₀ Zβ)
    (i κ ν : Fin 4) (J : Forms) (m B : ℝ) (hm : 0 ≤ m) (hB : 0 ≤ B)
    (hJ : ∀ i x, ‖J i x‖ ≤ m)
    (hJH : ∀ i, holderNorm S.L (S.toDomSeq.sc p.1) U β (fun (_ : Unit) x => J i x) ≤ B)
    (hSrc : ∀ i x, aB S p ≤ (Blocks.dinf x p.1 : ℝ) → J i x = 0) :
    let a := SequenceAverages.a0 S
    let H : (WalkBridge.toScales S hM hR).Idx → Op := fun q => HL (hWDir S hM hR hD q)
    let F := vectorCubeGreen hM hR hme heM hD hG U
    let G₀ := WalkIdentities.G0 H F
    (∀ q ∈ holderCutoffCubes hM hR y, ∀ hq : (toDomainsDirichlet S hM hR hD).InD q,
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      p.1 ∈ ptsQt hM hR (q := q) → ∀ (yT pT : Bp T), yT.1 = y.1 → pT.1 = p.1 →
        T.toDomSeq.sc yT.1 = S.toDomSeq.sc y.1 → T.toDomSeq.sc pT.1 = S.toDomSeq.sc p.1 →
        BlockHolderCutoff T yT β ζ Z₀ Zβ →
        (∀ i x, aB T pT ≤ (Blocks.dinf x pT.1 : ℝ) → J i x = 0) →
        (∀ i, holderNorm T.L (T.toDomSeq.sc pT.1) U β (fun (_ : Unit) x => J i x) ≤ B) →
        holderNorm T.L (T.toDomSeq.sc yT.1) U β (fun (_ : Unit) x => (ζ x : ℂ) •
          vectorSignedDiff b (a : ℂ) U κ ((H q) (F q ((H q) (vectorSignedDiff d (a : ℂ) U ν J)))) i x) ≤
          C * Real.exp (-(σ * dB T yT pT)) * (B + m)) →
    holderNorm S.L (S.toDomSeq.sc y.1) U β (fun (_ : Unit) x => (ζ x : ℂ) •
      vectorSignedDiff b (a : ℂ) U κ (G₀ (vectorSignedDiff d (a : ℂ) U ν J)) i x) ≤
      48 * C * Real.exp (-(σ * dB S y p)) * (B + m) := by
  classical
  dsimp only
  intro hLocal
  let a := SequenceAverages.a0 S
  let D₁ := vectorSignedDiff b (a : ℂ) U κ
  let D₂ := vectorSignedDiff d (a : ℂ) U ν
  let H : (WalkBridge.toScales S hM hR).Idx → Op := fun q => HL (hWDir S hM hR hD q)
  let F := vectorCubeGreen hM hR hme heM hD hG U
  let I := holderCutoffCubes hM hR y
  let f (q : (WalkBridge.toScales S hM hR).Idx) (x : Fine) :=
    (ζ x : ℂ) • D₁ ((H q) (F q ((H q) (D₂ J)))) i x
  let K := C * Real.exp (-(σ * dB S y p)) * (B + m)
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hZeroOut (q : (WalkBridge.toScales S hM hR).Idx) (hq : q ∉ I) (x : Fine) : f q x = 0 := by
    by_cases hx : ζ x = 0
    · simp [f, hx]
    have hNear : (Blocks.dinf x y.1 : ℝ) < (S.L : ℝ) ^ S.toDomSeq.sc y.1 := by
      exact_mod_cast (lt_of_not_ge (fun h => hx (hζ.supported x h)) :
        Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1)
    let h := hWDir S hM hR hD q
    have hz (z : Fine) (hd : Blocks.dinf x z ≤ 1) : h z = 0 := by
      by_contra hn
      exact hq (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr
        ⟨y.2, x, hNear, z, by rwa [Blocks.dinf_comm], dir_cutoff_ne_zero hM hR hD hn⟩⟩)
    have h0 := hz x (by rw [dinf_self'' S]; omega)
    have h1 := hz (x + sh b κ) (by rw [Blocks.dinf_comm]; exact dinf_sh_le b κ x)
    let v := F q ((H q) (D₂ J))
    have hv₀ : (H q) v i x = 0 := by simp [H, HL_apply, hmul, h, h0]
    have hv₁ : (H q) v i (x + sh b κ) = 0 := by simp [H, HL_apply, hmul, h, h1]
    change (ζ x : ℂ) • vectorSignedDiff b (a : ℂ) U κ ((H q) v) i x = 0
    rw [vectorSignedDiff_apply]
    cases b
    · simp only [sh, Bool.false_eq_true, ite_false, ← sub_eq_add_neg] at hv₁
      simp [signedDiff, Dbw, hv₀, hv₁, Ad]
    · simp only [sh, ite_true] at hv₁
      simp [signedDiff, Dfw, hv₀, hv₁, Ad]
  have hSum : (fun (_ : Unit) x => (ζ x : ℂ) • D₁ (WalkIdentities.G0 H F (D₂ J)) i x) =
      fun (_ : Unit) x => ∑ q ∈ I, f q x := by
    funext _ x
    rw [WalkIdentities.G0, LinearMap.sum_apply, map_sum, Finset.sum_apply, Finset.sum_apply, Finset.smul_sum]
    exact (Finset.sum_subset (Finset.subset_univ I) (fun q _ hq => hZeroOut q hq x)).symm
  change holderNorm S.L (S.toDomSeq.sc y.1) U β
    (fun (_ : Unit) x => (ζ x : ℂ) • D₁ (WalkIdentities.G0 H F (D₂ J)) i x) ≤ _
  rw [hSum]
  refine (holderNorm_sum_le S I f).trans ?_
  have hTerm (q : (WalkBridge.toScales S hM hR).Idx) (hq : q ∈ I) :
      holderNorm S.L (S.toDomSeq.sc y.1) U β (fun (_ : Unit) x => f q x) ≤ K := by
    let h := hWDir S hM hR hD q
    have hZero (h₀ : (H q) (D₂ J) = 0) :
        holderNorm S.L (S.toDomSeq.sc y.1) U β (fun (_ : Unit) x => f q x) ≤ K := by
      have he (x : Fine) : f q x = 0 := by simp [f, h₀, map_zero]
      refine (holderNorm_le_iff hK).2 ?_
      intro _ x x' γ hne hd hγ
      simpa [he, Ad] using hK
    by_cases hq' : (toDomainsDirichlet S hM hR hD).InD q
    swap
    · apply hZero
      funext k x
      simp [H, hWDir, Domains.hpu, hq', HL_apply, hmul]
    by_cases hp : p.1 ∈ ptsQt hM hR (q := q)
    swap
    · apply hZero
      funext k x
      by_cases hx : h x = 0
      · simp [H, HL_apply, hmul, h, hx]
      have he (z : Fine) (hd : Blocks.dinf x z ≤ 1) : aB S p ≤ (Blocks.dinf z p.1 : ℝ) := by
        by_contra hn
        exact hp (Finset.mem_filter.mpr ⟨p.2, z, lt_of_not_ge hn, x, hd, dir_cutoff_ne_zero hM hR hD hx⟩)
      have hSelf : Blocks.dinf x x ≤ 1 := by rw [dinf_self'' S]; omega
      have h0 := hSrc k x (he x hSelf)
      have hd := dinf_sh_le d ν x
      rw [Blocks.dinf_comm] at hd
      have h1 := hSrc k (x + sh d ν) (he _ hd)
      change (h x : ℂ) • vectorSignedDiff d (a : ℂ) U ν J k x = 0
      rw [vectorSignedDiff_apply]
      cases d
      · simp only [sh, Bool.false_eq_true, ite_false, ← sub_eq_add_neg] at h1
        simp [signedDiff, Dbw, h0, h1, Ad]
      · simp only [sh, ite_true] at h1
        simp [signedDiff, Dfw, h0, h1, Ad]
    let hqt := inD_of_inDdir S hM hR hD hq'
    let T := cubeT hM hR hqt hme heM
    have hyQt : y.1 ∈ ptsQt hM hR (q := q) := (Finset.mem_filter.mp hq).2
    obtain ⟨hyDet, hySc⟩ := ptsQt_T hM hR hqt hme heM hM3 hyQt
    obtain ⟨hpDet, hpSc⟩ := ptsQt_T hM hR hqt hme heM hM3 hp
    let yT : Bp T := ⟨y.1, hyDet⟩
    let pT : Bp T := ⟨p.1, hpDet⟩
    have hySc' : T.toDomSeq.sc yT.1 = S.toDomSeq.sc y.1 := hySc
    have hpSc' : T.toDomSeq.sc pT.1 = S.toDomSeq.sc p.1 := hpSc
    have hTL : T.L = S.L := rfl
    have hCut : BlockHolderCutoff T yT β ζ Z₀ Zβ := by
      refine ⟨?_, hζ.norm_le, ?_⟩
      · intro x hx
        exact hζ.supported x (by rw [hTL, hySc'] at hx; exact hx)
      · intro x x' hd
        rw [hTL, hySc'] at hd
        unfold aB
        rw [hTL, hySc']
        exact hζ.modulus x x' hd
    have hSrcT (k : Fin 4) (x : Fine) (hx : aB T pT ≤ (Blocks.dinf x pT.1 : ℝ)) : J k x = 0 := by
      apply hSrc
      simpa only [aB, hTL, hpSc'] using hx
    have hHolderT (k : Fin 4) :
        holderNorm T.L (T.toDomSeq.sc pT.1) U β (fun (_ : Unit) x => J k x) ≤ B := by
      rw [hTL, hpSc']
      exact hJH k
    have hbd := hLocal q hq hq' hp yT pT rfl rfl hySc' hpSc' hCut hSrcT hHolderT
    rw [hTL, hySc'] at hbd
    refine hbd.trans ?_
    have hDist : dB S y p ≤ dB T yT pT :=
      dF_cube_ge hM hR hme heM hqt (r := 0) (by norm_num) y.1 p.1
    dsimp only [K]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hDist hσ))) hC) (add_nonneg hB hm)
  refine (Finset.sum_le_sum hTerm).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : (I.card : ℝ) ≤ 48 := by exact_mod_cast card_holderCutoffCubes_le hM hR hM3 y
  exact (mul_le_mul_of_nonneg_right hcard hK).trans_eq (by dsimp only [K]; ring)

/-- The mixed first-approximation coefficient on the original
determining blocks, with its cutoff bounds as explicit arguments. -/
noncomputable def mixedFirstApproximationConstant (l N : ℕ) (b : Bool)
    (ρ σ C₁ C₂ Bv Bg Hg Hs Hm A Z₀ Zβ c : ℝ) : ℝ :=
  let L := (l : ℝ)
  let k₁ := 776 * max C₁ 3 * L + 3
  let k₂ := (1000 * C₂ + 6000000 * max C₁ 3 ^ 2) * L ^ 2
  let V := 2 * Real.sqrt N * Bv * Real.exp (2 * ρ)
  let G := 2 * Real.sqrt N * Bg * Real.exp (2 * ρ)
  let Hv (e : ℝ) := V * L ^ 2 * Real.exp (2 * (e * (8 * L)) + ρ * (8 * L))
  let Cv (e : ℝ) := A * (G * (2 * L) * Real.exp (ρ * (L + 2))) * L * Real.exp (e * (8 * L) + ρ * (8 * L + 2))
  let Gv (e : ℝ) := (G * signedHolderGradientShift l ρ b) * L * Real.exp (e * (8 * L) + ρ * (8 * L))
  let Hsrc := (4 * Real.sqrt N * Bv * c * L) *
    Real.exp (3 * ρ + σ * (16 * L + 2) + Real.log L * (8 * L))
  let t₀ := k₁ * L
  let z₁ := Zβ + Z₀ * t₀
  let z₂ := Z₀ * t₀
  let zβ₂ := Zβ * t₀ + Z₀ * (k₂ * L ^ 2)
  let Cg := Hg * (Z₀ + z₁) + Z₀ * Gv (Real.log L) +
    (z₂ * Cv (Real.log L) + A * zβ₂ * Hv (Real.log L))
  let C := Hm * (Z₀ + z₁) * (1 + t₀) + (Hs * (z₂ + zβ₂) + z₂ * Hsrc) +
    Cg * c * (2 * t₀ * Real.exp (σ * (8 * L + 2)))
  48 * C

/-- The mixed first approximation on original determining blocks.
The cutoff slopes are balanced by the physical spacings at both
ends, and the coefficient is independent of the walk cube. -/
theorem vector_dirichlet_first_approx_mixed_holder_uniform
    (U : Config N (SequenceAverages.N0 S)) (b d : Bool) (hM3 : 3 ≤ S.mM)
    (hW : WideDom S (S.ef ⁻¹' ΩD))
    (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    {β ρ σ C₁ C₂ Bv Bg Hg Hs Hm A Z₀ Zβ c : ℝ}
    (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ) (hσρ : σ ≤ ρ / 2)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hBv : 0 ≤ Bv) (hBg : 0 ≤ Bg)
    (hHg : 0 ≤ Hg) (hHs : 0 ≤ Hs) (hHm : 0 ≤ Hm) (hc : 0 ≤ c)
    (hA : 1 ≤ A) (hZ₀ : 0 ≤ Z₀) (hZβ : 0 ≤ Zβ)
    (hLip : ∀ x z, |prof x - prof z| ≤ C₁ * |x - z|)
    (hDiff : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤ C₂ * (|a| * |b|))
    (hAd : ∀ ν x Z, ‖Ad (U ν x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (U ν x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (y p : Bp S) (hy : 1 ≤ S.toDomSeq.sc y.1)
    (hTrans : VectorBlockTransports S U y A)
    (ζ : Fine → ℝ) (hζ : BlockHolderCutoff S y β ζ Z₀ Zβ) :
    let a := SequenceAverages.a0 S
    let H : (WalkBridge.toScales S hM hR).Idx → Op := fun q => HL (hWDir S hM hR hD q)
    let F := vectorCubeGreen hM hR hme heM hD hG U
    let G₀ := WalkIdentities.G0 H F
    (∀ q ∈ holderCutoffCubes hM hR y, ∀ hq : (toDomainsDirichlet S hM hR hD).InD q,
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      2 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) ∧
      ρ ≤ 7 / 8 * dsf1 T N ∧ ClippedVectorKernel T U (F q) Bv Bg ∧
      ClippedVectorSignedGradientHolderKernel T U (F q) b β ρ Hg ∧
      ClippedVectorSignedSourceHolderKernel T U (F q) d β σ Hs ∧
      ClippedVectorMixedHolderKernel T U (F q) b d β σ Hm ∧
      ∀ z : Bp T, ∑ w : Bp T, Real.exp (-(ρ / 2 * dB T z w)) ≤ c) →
    let C := mixedFirstApproximationConstant S.L N b ρ σ C₁ C₂ Bv Bg Hg Hs Hm A Z₀ Zβ c
    0 ≤ C ∧ ∀ (i κ ν : Fin 4) (J : Forms) (m B : ℝ), 0 ≤ m → 0 ≤ B →
      (∀ i x, ‖J i x‖ ≤ m) →
      (∀ i, holderNorm S.L (S.toDomSeq.sc p.1) U β (fun (_ : Unit) x => J i x) ≤ B) →
      (∀ i x, aB S p ≤ (Blocks.dinf x p.1 : ℝ) → J i x = 0) →
      holderNorm S.L (S.toDomSeq.sc y.1) U β (fun (_ : Unit) x => (ζ x : ℂ) •
        vectorSignedDiff b (a : ℂ) U κ (G₀ (vectorSignedDiff d (a : ℂ) U ν J)) i x) ≤
        C * Real.exp (-(σ * dB S y p)) * (B + m) := by
  classical
  dsimp only
  intro hData
  let L := (S.L : ℝ)
  let a := SequenceAverages.a0 S
  let k₁ := 776 * max C₁ 3 * L + 3
  let k₂ := (1000 * C₂ + 6000000 * max C₁ 3 ^ 2) * L ^ 2
  let V := 2 * Real.sqrt N * Bv * Real.exp (2 * ρ)
  let G := 2 * Real.sqrt N * Bg * Real.exp (2 * ρ)
  let Hv (e : ℝ) := V * L ^ 2 * Real.exp (2 * (e * (8 * L)) + ρ * (8 * L))
  let Cv (e : ℝ) := A * (G * (2 * L) * Real.exp (ρ * (L + 2))) * L * Real.exp (e * (8 * L) + ρ * (8 * L + 2))
  let Gv (e : ℝ) := (G * signedHolderGradientShift S.L ρ b) * L * Real.exp (e * (8 * L) + ρ * (8 * L))
  let Hsrc := (4 * Real.sqrt N * Bv * c * L) *
    Real.exp (3 * ρ + σ * (16 * L + 2) + Real.log L * (8 * L))
  let t₀ := k₁ * L
  let z₁ := Zβ + Z₀ * t₀
  let z₂ := Z₀ * t₀
  let zβ₂ := Zβ * t₀ + Z₀ * (k₂ * L ^ 2)
  let Cg := Hg * (Z₀ + z₁) + Z₀ * Gv (Real.log L) +
    (z₂ * Cv (Real.log L) + A * zβ₂ * Hv (Real.log L))
  let C := Hm * (Z₀ + z₁) * (1 + t₀) + (Hs * (z₂ + zβ₂) + z₂ * Hsrc) +
    Cg * c * (2 * t₀ * Real.exp (σ * (8 * L + 2)))
  have ha : 0 < a := SequenceAverages.a0_pos S
  have hL : 1 ≤ L := by dsimp only [L]; exact_mod_cast S.Lpos
  have hl := zero_le_one.trans hL
  have hA₀ := zero_le_one.trans hA
  have hShift := signedHolderGradientShift_nonneg S.L ρ b
  have hCg : 0 ≤ Cg := by dsimp only [Cg, z₁, z₂, zβ₂, t₀, k₁, k₂, Gv, Cv, Hv, G, V]; positivity
  have hC : 0 ≤ C := by dsimp only [C, z₁, z₂, zβ₂, t₀, k₁, k₂, Hsrc]; positivity
  refine ⟨show 0 ≤ 48 * C by positivity, ?_⟩
  intro i κ ν J m B hm hB hJ hJH hSrc
  apply vector_dirichlet_first_approx_mixed_holder_of_local hG hM hR hme heM hD U b d hM3 y p hσ hC
    ζ hζ i κ ν J m B hm hB hJ hJH hSrc
  intro q hqY hq
  dsimp only
  intro hqP yT pT hyval hpval hySc hpSc hζT hSrcT hJHT
  obtain ⟨hRMT, hρT, hKT, hGrad, hSource, hMixed, hsum⟩ := hData q hqY hq
  let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
  let P := vectorCubeGreen hM hR hme heM hD hG U q
  let h := hWDir S hM hR hD q
  let r := sM S q.1
  let t := k₁ / r
  let u := (k₂ * a ^ 2 / r ^ 2) / a
  let s := a * aB T yT
  let w₁ := Zβ + Z₀ * (t * a) * aB T yT
  let w₂ := Z₀ * t
  let wβ₂ := Zβ * t + Z₀ * u * aB T yT
  have hTL : T.L = S.L := rfl
  have hySc' : T.toDomSeq.sc yT.1 = S.toDomSeq.sc y.1 := hySc
  have hpSc' : T.toDomSeq.sc pT.1 = S.toDomSeq.sc p.1 := hpSc
  have hay : aB T yT = aB S y := by
    change L ^ T.toDomSeq.sc yT.1 = L ^ S.toDomSeq.sc y.1
    rw [hySc']
  have hap : aB T pT = aB S p := by
    change L ^ T.toDomSeq.sc pT.1 = L ^ S.toDomSeq.sc p.1
    rw [hpSc']
  have hs : 0 < s := mul_pos ha (aB_pos T yT)
  have hya : 1 ≤ T.toDomSeq.sc yT.1 := hySc.symm ▸ hy
  have hr : 0 < r := sM_pos (S := S) q.1
  have hk₁ : 0 ≤ k₁ := by dsimp only [k₁]; positivity
  have hk₂ : 0 ≤ k₂ := by dsimp only [k₂]; positivity
  have ht : 0 ≤ t := div_nonneg hk₁ hr.le
  have hu : 0 ≤ u := by dsimp only [u]; positivity
  have hWp : 0 ≤ w₁ := by dsimp only [w₁]; have := aB_pos T yT; positivity
  have hWq : 0 ≤ w₂ := by dsimp only [w₂]; positivity
  have hWβq : 0 ≤ wβ₂ := by dsimp only [wβ₂]; have := aB_pos T yT; positivity
  have hRatio (z : Bp S) (hz : z.1 ∈ ptsQt hM hR (q := q)) : a * aB S z / r ≤ L := by
    have hqz : q ∈ holderCutoffCubes hM hR z := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩
    have hsc := (holderCutoffCube_scales hM hR hM3 z hqz).2
    have hPow : aB S z ≤ L ^ ((q.1 : ℕ) + 1) := pow_le_pow_right₀ hL hsc
    have he : r = L ^ S.mM * L ^ (q.1 : ℕ) * a := by
      change sM S q.1 = (S.L : ℝ) ^ S.mM * (S.L : ℝ) ^ (q.1 : ℕ) * eta S.L S.k
      simp only [sM, sp, Nat.cast_pow]
      ring
    have h₁ := mul_le_mul_of_nonneg_left hPow ha.le
    rw [pow_succ] at h₁
    have h₂ := mul_le_mul_of_nonneg_right (one_le_pow₀ hL (n := S.mM))
      (by positivity : 0 ≤ L * L ^ (q.1 : ℕ) * a)
    apply (div_le_iff₀ hr).2
    rw [he]
    nlinarith only [h₁, h₂]
  have hRatioY : s / r ≤ L := by dsimp only [s]; rw [hay]; exact hRatio y (Finset.mem_filter.mp hqY).2
  have hRatioP : (a * aB T pT) / r ≤ L := by rw [hap]; exact hRatio p hqP
  have hScaleY : t * s ≤ t₀ := by
    calc _ = k₁ * (s / r) := by dsimp only [t]; ring
         _ ≤ _ := mul_le_mul_of_nonneg_left hRatioY hk₁
  have hScaleP : t * (a * aB T pT) ≤ t₀ := by
    calc _ = k₁ * (a * aB T pT / r) := by dsimp only [t]; ring
         _ ≤ _ := mul_le_mul_of_nonneg_left hRatioP hk₁
  have hScale₂ : u * aB T yT * s ≤ k₂ * L ^ 2 := by
    calc
      _ = k₂ * (s / r) ^ 2 := by
        dsimp only [u, s]
        field_simp [hr.ne', ha.ne'] <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hRatioY 2) hk₂
  have hW₁ : w₁ ≤ z₁ := by
    have h := mul_le_mul_of_nonneg_left hScaleY hZ₀
    dsimp only [w₁, z₁, s] at *
    linarith only [h, mul_assoc Z₀ (t * a) (aB T yT)]
  have hW₂ : w₂ * s ≤ z₂ := by
    dsimp only [w₂, z₂]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hScaleY hZ₀
  have hWβ₂ : wβ₂ * s ≤ zβ₂ := by
    calc
      _ = Zβ * (t * s) + Z₀ * (u * aB T yT * s) := by dsimp only [wβ₂]; ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hScaleY hZβ)
        (mul_le_mul_of_nonneg_left hScale₂ hZ₀)
  have hConvert (w : Fine → ℝ) (Z₀' Zβ' : ℝ) (hw : BlockHolderCutoff S y β w Z₀' Zβ') :
      BlockHolderCutoff T yT β w Z₀' Zβ' := by
    refine ⟨?_, hw.norm_le, ?_⟩
    · intro x hx
      exact hw.supported x (by rwa [hTL, hySc', hyval] at hx)
    · intro x x' hx
      rw [hay]
      apply hw.modulus
      rwa [hTL, hySc'] at hx
  obtain ⟨hCut₁, hCut₂⟩ := dirichlet_gradient_holder_cutoffs hM hR hD hW hRM q y hy b κ
    hC₁ hC₂ hLip hDiff hβ₀ hβ₁ hZ₀ hZβ ζ hζ
  have h₁ : BlockHolderCutoff T yT β (fun x => ζ x * h (x + sh b κ)) Z₀ w₁ := by
    have he := hConvert _ _ _ hCut₁
    dsimp only [w₁]
    rw [hay]
    exact he
  have h₂ : BlockHolderCutoff T yT β (fun x => ζ x * (h (x + sh b κ) - h x) / a) w₂ wβ₂ := by
    have he := hConvert _ _ _ hCut₂
    dsimp only [w₂, wβ₂]
    rw [hay]
    exact he
  have hTT : VectorBlockTransports T U yT A := by
    intro x γ hx hh hn Z
    change (Blocks.dinf x yT.1 < S.L ^ T.toDomSeq.sc yT.1 ∨
      Blocks.dinf (pend x γ) yT.1 < S.L ^ T.toDomSeq.sc yT.1) at hx
    change γ.length ≤ S.L ^ T.toDomSeq.sc yT.1 at hn
    rw [hySc', hyval] at hx
    rw [hySc'] at hn
    exact hTrans x γ hx hh hn Z
  have hLink (ν x Z) := (hAd ν x Z).2
  let ε := Real.log L / ((T.R * T.L ^ T.mM : ℕ) : ℝ)
  have hε : ε ≤ Real.log L := by
    have h₁ : 1 ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) := by rw [hTL] at hRMT; linarith only [hRMT, hL]
    exact div_le_self (Real.log_nonneg hL) h₁
  have hHv : Hv ε ≤ Hv (Real.log L) := by dsimp only [Hv, V]; gcongr
  have hCv : Cv ε ≤ Cv (Real.log L) := by dsimp only [Cv, G]; gcongr
  have hGv : Gv ε ≤ Gv (Real.log L) := by dsimp only [Gv, G]; gcongr
  have hHpos (e : ℝ) : 0 ≤ Hv e := by dsimp only [Hv, V]; positivity
  have hCpos (e : ℝ) : 0 ≤ Cv e := by dsimp only [Cv, G]; positivity
  have hGpos (e : ℝ) : 0 ≤ Gv e := by dsimp only [Gv, G]; positivity
  let Q : Op := vectorSignedDiff b (a : ℂ) U κ * HL h * P
  have hRows (z : Bp T) (f : Forms) (n : ℝ) (hn : 0 ≤ n)
      (hf : ∀ k x, ‖f k x‖ ≤ n) (hSrc₀ : ∀ k x, bc T.toDomSeq x ≠ z.1 → f k x = 0) :
      holderNorm T.L (T.toDomSeq.sc yT.1) U β (fun (_ : Unit) x => (ζ x : ℂ) • Q f i x) ≤
        (Cg * s) * Real.exp (-(ρ * dB T yT z)) * n := by
    have hSupp : SuppIn (↑(Blk T.toDomSeq (T.toDomSeq.sc z.1) z.1) : Set (Site (SequenceAverages.N0 T))) f := by
      intro k x hx
      apply hSrc₀
      intro he
      apply hx
      have hh := mem_blk_bc T x
      rwa [he] at hh
    have he := clipped_vector_signed_cutoff_holder (S := T) U P b hRMT hβ₀ hβ₁ hρ hρT hBv hBg hA
      hKT hGrad hLink yT z hya hTT i κ f hn hf hSupp h ζ hZ₀ hWp hWq hWβq h₁ h₂
    refine he.trans ?_
    change ((Hg * (Z₀ + w₁) + Z₀ * Gv ε) * s + (w₂ * Cv ε + A * wβ₂ * Hv ε) * s ^ 2) *
          Real.exp (-(ρ * dB T yT z)) * n ≤ _
    have hCoef : Hg * (Z₀ + w₁) + Z₀ * Gv ε + ((w₂ * s) * Cv ε + A * (wβ₂ * s) * Hv ε) ≤ Cg := by
      dsimp only [Cg]
      gcongr
    calc
      _ = ((Hg * (Z₀ + w₁) + Z₀ * Gv ε + ((w₂ * s) * Cv ε + A * (wβ₂ * s) * Hv ε)) * s) *
        Real.exp (-(ρ * dB T yT z)) * n := by ring
      _ ≤ _ := by gcongr
  have hh (x : Fine) : |h x| ≤ 1 := by
    have hx := (toDomainsDirichlet S hM hR hD).pu_mem q (WalkBridge.lift S x)
    exact (abs_of_nonneg hx.1).trans_le hx.2
  have hLipH (x x' : Fine) : |h x' - h x| ≤ t * a * (Blocks.d1 x x' : ℝ) := by
    have he := hWDir_lip S hM hR hD hC₁ hLip q x' x
    have hd : (Blocks.dinf x' x : ℝ) ≤ Blocks.d1 x x' := by
      rw [Blocks.dinf_comm]
      exact_mod_cast Blocks.dinf_le_d1 x x'
    exact he.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd ha.le) ht).trans_eq (by ring))
  have he := clipped_vector_mixed_cutoff_holder (S := T) U P b d hRMT hβ₀ hβ₁ hρ hσ hσρ hρT hBv hc
    hCg hZ₀ hWp hWq hWβq ht hKT hMixed hSource hsum hAd yT pT hya ζ h i κ ν
    h₁ h₂ hh hLipH (fun x => dir_cutoff_signed_first hM hR hD hC₁ hLip q x d ν)
    J hm hB hJ hJHT hSrcT hRows
  refine he.trans ?_
  change (Hm * (Z₀ + w₁) * (B + t * (a * aB T pT) * m + m) +
    (Hs * (w₂ + wβ₂) + w₂ * Hsrc) * s * m +
    Cg * s * c * (2 * t * m * Real.exp (σ * (8 * L + 2)))) *
      Real.exp (-(σ * dB T yT pT)) ≤ _
  have hmB : m ≤ B + m := by linarith only [hB]
  have hIn : B + t * (a * aB T pT) * m + m ≤ (1 + t₀) * (B + m) := by
    have h := mul_le_mul_of_nonneg_right hScaleP hm
    have h₀ : 0 ≤ t₀ * B := by dsimp only [t₀]; positivity
    nlinarith only [h, h₀]
  have hm₁ : Hm * (Z₀ + w₁) * (B + t * (a * aB T pT) * m + m) ≤
      Hm * (Z₀ + z₁) * (1 + t₀) * (B + m) := by
    calc
      _ ≤ Hm * (Z₀ + z₁) * ((1 + t₀) * (B + m)) := by
        have hP := (aB_pos T pT).le
        have hZ : 0 ≤ z₁ := by dsimp only [z₁, t₀]; positivity
        exact mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add (le_refl Z₀) hW₁) hHm)
          hIn (by positivity) (by positivity)
      _ = _ := by ring
  have hs₁ : (Hs * (w₂ + wβ₂) + w₂ * Hsrc) * s * m ≤
      (Hs * (z₂ + zβ₂) + z₂ * Hsrc) * (B + m) := by
    have hHs₀ : 0 ≤ Hsrc := by dsimp only [Hsrc]; positivity
    have hz₂ : 0 ≤ z₂ := by dsimp only [z₂, t₀]; positivity
    have hzβ₂ : 0 ≤ zβ₂ := by dsimp only [zβ₂, t₀]; positivity
    calc
      _ = (Hs * (w₂ * s + wβ₂ * s) + (w₂ * s) * Hsrc) * m := by ring
      _ ≤ _ := mul_le_mul (add_le_add (mul_le_mul_of_nonneg_left (add_le_add hW₂ hWβ₂) hHs)
          (mul_le_mul_of_nonneg_right hW₂ hHs₀)) hmB hm
          (add_nonneg (mul_nonneg hHs (add_nonneg hz₂ hzβ₂)) (mul_nonneg hz₂ hHs₀))
  have hg₁ : Cg * s * c * (2 * t * m * Real.exp (σ * (8 * L + 2))) ≤
      (Cg * c * (2 * t₀ * Real.exp (σ * (8 * L + 2)))) * (B + m) := by
    have ht₀ : 0 ≤ t₀ := by dsimp only [t₀]; positivity
    have hE := (Real.exp_pos (σ * (8 * L + 2))).le
    calc
      _ = (Cg * c * (2 * (t * s) * Real.exp (σ * (8 * L + 2)))) * m := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hScaleY zero_le_two) hE) (mul_nonneg hCg hc)) hmB hm
          (mul_nonneg (mul_nonneg hCg hc) (mul_nonneg (mul_nonneg zero_le_two ht₀) hE))
  refine (mul_le_mul_of_nonneg_right (add_le_add (add_le_add hm₁ hs₁) hg₁) (Real.exp_pos _).le).trans_eq ?_
  dsimp only [C]
  ring

-- Supply the explicit coefficient to the existential statement.
/-- The mixed first approximation with its coefficient left existential. -/
theorem vector_dirichlet_first_approx_mixed_holder
    (U : Config N (SequenceAverages.N0 S)) (b d : Bool) (hM3 : 3 ≤ S.mM)
    (hW : WideDom S (S.ef ⁻¹' ΩD))
    (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    {β ρ σ C₁ C₂ Bv Bg Hg Hs Hm A Z₀ Zβ c : ℝ}
    (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ) (hσρ : σ ≤ ρ / 2)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hBv : 0 ≤ Bv) (hBg : 0 ≤ Bg)
    (hHg : 0 ≤ Hg) (hHs : 0 ≤ Hs) (hHm : 0 ≤ Hm) (hc : 0 ≤ c)
    (hA : 1 ≤ A) (hZ₀ : 0 ≤ Z₀) (hZβ : 0 ≤ Zβ)
    (hLip : ∀ x z, |prof x - prof z| ≤ C₁ * |x - z|)
    (hDiff : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤ C₂ * (|a| * |b|))
    (hAd : ∀ ν x Z, ‖Ad (U ν x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (U ν x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (y p : Bp S) (hy : 1 ≤ S.toDomSeq.sc y.1)
    (hTrans : VectorBlockTransports S U y A)
    (ζ : Fine → ℝ) (hζ : BlockHolderCutoff S y β ζ Z₀ Zβ) :
    let a := SequenceAverages.a0 S
    let H : (WalkBridge.toScales S hM hR).Idx → Op := fun q => HL (hWDir S hM hR hD q)
    let F := vectorCubeGreen hM hR hme heM hD hG U
    let G₀ := WalkIdentities.G0 H F
    (∀ q ∈ holderCutoffCubes hM hR y, ∀ hq : (toDomainsDirichlet S hM hR hD).InD q,
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      2 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) ∧
      ρ ≤ 7 / 8 * dsf1 T N ∧ ClippedVectorKernel T U (F q) Bv Bg ∧
      ClippedVectorSignedGradientHolderKernel T U (F q) b β ρ Hg ∧
      ClippedVectorSignedSourceHolderKernel T U (F q) d β σ Hs ∧
      ClippedVectorMixedHolderKernel T U (F q) b d β σ Hm ∧
      ∀ z : Bp T, ∑ w : Bp T, Real.exp (-(ρ / 2 * dB T z w)) ≤ c) →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (i κ ν : Fin 4) (J : Forms) (m B : ℝ), 0 ≤ m → 0 ≤ B →
      (∀ i x, ‖J i x‖ ≤ m) →
      (∀ i, holderNorm S.L (S.toDomSeq.sc p.1) U β (fun (_ : Unit) x => J i x) ≤ B) →
      (∀ i x, aB S p ≤ (Blocks.dinf x p.1 : ℝ) → J i x = 0) →
      holderNorm S.L (S.toDomSeq.sc y.1) U β (fun (_ : Unit) x => (ζ x : ℂ) •
        vectorSignedDiff b (a : ℂ) U κ (G₀ (vectorSignedDiff d (a : ℂ) U ν J)) i x) ≤
        C * Real.exp (-(σ * dB S y p)) * (B + m) := by
  dsimp only
  intro hData
  have h := vector_dirichlet_first_approx_mixed_holder_uniform hG hM hR hme heM hD U b d hM3 hW hRM
    hβ₀ hβ₁ hρ hσ hσρ hC₁ hC₂ hBv hBg hHg hHs hHm hc hA hZ₀ hZβ hLip hDiff hAd
    y p hy hTrans ζ hζ hData
  exact ⟨mixedFirstApproximationConstant S.L N b ρ σ C₁ C₂ Bv Bg Hg Hs Hm A Z₀ Zβ c, h.1, h.2⟩


end WalkLocal
end CoreLean
