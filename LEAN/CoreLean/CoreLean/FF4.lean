module

public import CoreLean.FF3
public import CoreLean.WalkVectorDirichletHolderOriginal
public import CoreLean.DeterminingBlockCutoff

@[expose] public section

/-! # `lem:g-walks`: Hölder bounds of the cut-off differences of `h_□G_□h_□J`

BALABAN_CORE.tex, proof of `lem:g-walks`, "terms of one cube" (l. 9968), the Hölder norms of the pieces
`ζ_p D_μ(h_□G_□h_□J)_i` of the field norm (`first_factor_fieldNorm4`), for a source `J` in one block `Δ(z)`:
* at a point `p` of positive scale, the Hölder row of the local Green operator on the original blocks
  (`vector_dirichlet_factor_forward_holder`, with the cut-off `ζ_p` of `determiningCutoff_holder`, the clipped kernel
  and its Hölder kernel at the rate `κ = ⅞δ_sf`, the transports of `V`), and `D_1 = a₀D_{a₀}`; if `p` lies in no
  `ptsQt` of `□`, then `h_□` vanishes at every site of `Δ̃(p)` and at its forward neighbours, and the piece is `0`;
* at a point of scale `0`, the cut-off is supported at one site, every distinct pair of the Hölder norm is one bond,
  and the norm is at most `3` times the supremum of the difference near `p` (`hold_scale0`), bounded by `ff_grad` on
  the block of a neighbouring point (`near_points`).
* `hold_scale0`, `ff_hold_zero`, `ff_hold_pos`, `ff_hold`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge SequenceOperators WalkLocal PartitionUnity SmallFieldBlocks
  CompressedInverse Transports

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

omit [NeZero N] in
/-- **The Hölder norm at scale `0`** of a function cut off to the site of `p`: every distinct pair is one bond, so the
norm is at most `3` times the supremum near `p`. -/
lemma hold_scale0 {S : SeqDom} (V : Config N (SequenceAverages.N0 S)) (p : Bp S) (hp : S.toDomSeq.sc p.1 = 0)
    (hVT : VectorBlockTransports S V p 2) (β : ℝ) (ζ : Site (SequenceAverages.N0 S) → ℝ)
    (hζs : ∀ x, S.L ^ S.toDomSeq.sc p.1 ≤ Blocks.dinf x p.1 → ζ x = 0) (hζ1 : ∀ x, |ζ x| ≤ 1)
    (g : Site (SequenceAverages.N0 S) → Mat) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ u, Blocks.dinf u p.1 < 1 → ‖g u‖ ≤ M) :
    holderNorm S.L (S.toDomSeq.sc p.1) V β (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • g x) ≤ 3 * M := by
  have hf : ∀ u, ‖((ζ u : ℝ) : ℂ) • g u‖ ≤ M := by
    intro u
    by_cases hu : Blocks.dinf u p.1 < 1
    · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      calc |ζ u| * ‖g u‖ ≤ 1 * M := mul_le_mul (hζ1 u) (hM u hu) (norm_nonneg _) zero_le_one
        _ = M := one_mul M
    · have h0 : ζ u = 0 := hζs u (by rw [hp, pow_zero]; omega)
      rw [h0, Complex.ofReal_zero, zero_smul, norm_zero]; exact hM0
  refine (holderNorm_le_iff (by positivity)).2 fun _ x x' γ hne hd hγ => ?_
  have hd1 : Blocks.d1 x x' = 1 := by
    have h1 : Blocks.d1 x x' ≤ 1 := by simpa only [hp, pow_zero] using hd
    have h2 := d1_pos hne
    omega
  rw [hd1, hp, Nat.cast_one, pow_zero, div_one, Real.one_rpow, one_mul]
  refine (norm_sub_le _ _).trans ?_
  by_cases hx' : ζ x' = 0
  · rw [hx', Complex.ofReal_zero, zero_smul]
    simp only [Ad, mul_zero, zero_mul, norm_zero, zero_add]
    linarith [hf x]
  · have hx'n : Blocks.dinf x' p.1 < S.L ^ S.toDomSeq.sc p.1 := by
      by_contra h; exact hx' (hζs x' (not_lt.1 h))
    have hLen : γ.length ≤ S.L ^ S.toDomSeq.sc p.1 := by rw [hγ.2.2]; exact hd
    have ht := hVT x γ (Or.inr (by rw [hγ.2.1]; exact hx'n)) hγ.1 hLen (((ζ x' : ℝ) : ℂ) • g x')
    linarith [hf x, hf x']

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (SFBounds.WideDom S (S.ef ⁻¹' ΩD))]

/-- **The Hölder norm of a piece at a point of scale `0`.** -/
theorem ff_hold_zero {G : GaugeGroup N} (hG : G.LieInput) (hML : 12 * S.L ^ 2 ≤ S.L ^ S.mM)
    (hRM : 8 * (S.L : ℝ) ^ 3 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (hRMT : 2 * ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L : ℝ) ≤
      (((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).R *
        (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L ^
          (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).mM : ℕ) : ℝ))
    {C1 : ℝ} (hC10 : 0 ≤ C1) (hC1 : ∀ x y, |prof x - prof y| ≤ C1 * |x - y|)
    (V : Config N (SequenceAverages.N0 S)) {Bv Bg : ℝ} (hBv : 0 ≤ Bv) (hBg : 0 ≤ Bg)
    (hK : ClippedVectorKernel (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) V
      (vectorCubeGreen hM hR hme heM hD hG V q) Bv Bg)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (i μ : Fin 4) (J : Form1 N (SequenceAverages.N0 S)) (p z : Bp S) (hp : S.toDomSeq.sc p.1 = 0)
    (hVT : VectorBlockTransports S V p 2)
    (hJz : ∀ i x, x ∉ Blk S.toDomSeq (S.toDomSeq.sc z.1) z.1 → J i x = 0) (A : ℝ) (hA : 0 ≤ A)
    (hJA : ∀ i x, ‖J i x‖ ≤ A) :
    holderNorm S.L (S.toDomSeq.sc p.1) V β (fun (_ : Unit) x => ((determiningCutoff p x : ℝ) : ℂ) •
        Dd true V μ (HL (hWDir S hM hR hD q)
          (vectorCubeGreen hM hR hme heM hD hG V q (HL (hWDir S hM hR hD q) J)) i) x) ≤
      3 * (ffg S (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) N Bv Bg C1 * (S.L : ℝ) ^ 2 *
        Real.exp (7 / 8 * dsf1 (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) N * (8 * (S.L : ℝ) ^ 3))) *
        aB S p * Real.exp (-(7 / 8 * dsf1 (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) N * S.dF p.1 z.1)) *
          A := by
  set T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM with hT
  set κ := 7 / 8 * dsf1 T N with hκd
  have hκ : 0 ≤ κ := by have := dsf1_pos T N; rw [hκd]; positivity
  have ha0 := SequenceAverages.a0_pos S
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hRM8 : 8 * (S.L : ℝ) ^ 2 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    have h23 : (S.L : ℝ) ^ 2 ≤ (S.L : ℝ) ^ 3 := pow_le_pow_right₀ hL1 (by norm_num)
    linarith only [hRM, h23]
  have hcut := determiningCutoff_holder (S := S) hRM8 p hβ0 hβ1
  have hBv' : 0 ≤ SequenceAverages.a0 S ^ 2 * Bv := mul_nonneg (sq_nonneg _) hBv
  have hg0 : 0 ≤ ffg S T N Bv Bg C1 := by
    have : (0 : ℝ) ≤ max C1 3 := le_max_of_le_right (by norm_num)
    unfold ffg; positivity
  have haBp : aB S p = 1 := by unfold aB; rw [hp, pow_zero]
  have hrw : 3 * (ffg S T N Bv Bg C1 * (S.L : ℝ) ^ 2 * Real.exp (κ * (8 * (S.L : ℝ) ^ 3))) * aB S p *
      Real.exp (-(κ * S.dF p.1 z.1)) * A =
      3 * (ffg S T N Bv Bg C1 * (S.L : ℝ) ^ 2 * Real.exp (κ * (8 * (S.L : ℝ) ^ 3)) *
        Real.exp (-(κ * S.dF p.1 z.1)) * A) := by rw [haBp]; ring
  rw [hrw]
  refine hold_scale0 V p hp hVT β (determiningCutoff p) hcut.supported (fun x => by
    have := hcut.norm_le x; linarith) _ (by positivity) fun u hu => ?_
  set w : Bp S := ⟨bc S.toDomSeq u, bc_mem_detB S u⟩
  have huw : u ∈ Blk S.toDomSeq (S.toDomSeq.sc w.1) w.1 := mem_blk_bc S u
  have huw' : Blocks.dinf u w.1 < S.L ^ S.toDomSeq.sc w.1 := by exact_mod_cast SFBounds.dinf_lt_of_blk S huw
  have hup : Blocks.dinf u p.1 < S.L ^ S.toDomSeq.sc p.1 := by rw [hp, pow_zero]; exact hu
  obtain ⟨hdwp, hsw, -⟩ := near_points hRM huw' hup
  have haw : aB S w ≤ (S.L : ℝ) ^ 2 := by
    unfold aB; exact pow_le_pow_right₀ hL1 (by omega)
  have hshift := exp_shift κ hκ p.1 w.1 z.1
  have hdpw : S.dF p.1 w.1 ≤ 8 * (S.L : ℝ) ^ 3 := by rw [S.dF_comm]; exact hdwp
  have hg := ff_grad hme heM hD hG hML hq hRMT hC10 hC1 V hBv hBg hK i μ J w z hJz A hA hJA u huw
  calc _ ≤ ffg S T N Bv Bg C1 * aB S w * Real.exp (-(κ * S.dF w.1 z.1)) * A := hg
    _ ≤ ffg S T N Bv Bg C1 * (S.L : ℝ) ^ 2 *
          (Real.exp (κ * (8 * (S.L : ℝ) ^ 3)) * Real.exp (-(κ * S.dF p.1 z.1))) * A := by
        gcongr
        refine hshift.trans ?_
        gcongr
    _ = _ := by ring

omit [NeZero N] in
lemma vghc_nonneg (L N : ℕ) {C₁ C₂ ρ Bv Bg B A Z₀ Zβ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hρ : 0 ≤ ρ)
    (hBv : 0 ≤ Bv) (hBg : 0 ≤ Bg) (hB : 0 ≤ B) (hA : 0 ≤ A) (hZ₀ : 0 ≤ Z₀) (hZβ : 0 ≤ Zβ) :
    0 ≤ vectorGradientHolderFactorConstant L N C₁ C₂ ρ Bv Bg B A Z₀ Zβ := by
  have hs := signedHolderGradientShift_nonneg L ρ true
  have hm : 0 ≤ max C₁ 3 := le_max_of_le_right (by norm_num)
  simp only [vectorGradientHolderFactorConstant, vectorSignedGradientHolderFactorConstant]
  positivity

/-- **The Hölder norm of a piece at a point of positive scale.** -/
theorem ff_hold_pos {G : GaugeGroup N} (hG : G.LieInput) (hM3 : 3 ≤ S.mM)
    (hRM8 : 8 * (S.L : ℝ) ^ 2 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (hRMT : 2 * ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L : ℝ) ≤
      (((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).R *
        (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L ^
          (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).mM : ℕ) : ℝ))
    {C1 C2 : ℝ} (hC10 : 0 ≤ C1) (hC1 : ∀ x y, |prof x - prof y| ≤ C1 * |x - y|) (hC20 : 0 ≤ C2)
    (hC2 : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤ C2 * (|a| * |b|))
    (V : Config N (SequenceAverages.N0 S)) {Bv Bg Bh : ℝ} (hBv : 0 ≤ Bv) (hBg : 0 ≤ Bg) (hBh : 0 ≤ Bh)
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hK : ClippedVectorKernel (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) V
      (vectorCubeGreen hM hR hme heM hD hG V q) Bv Bg)
    (hKH : ClippedVectorGradientHolderKernel (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) V
      (vectorCubeGreen hM hR hme heM hD hG V q) β
      (7 / 8 * dsf1 (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) N) Bh)
    (hLink : ∀ ν x (Z : Mat), ‖Ad (V ν x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (i μ : Fin 4) (J : Form1 N (SequenceAverages.N0 S)) (p z : Bp S) (hp : 1 ≤ S.toDomSeq.sc p.1)
    (hVT : VectorBlockTransports S V p 2)
    (hJz : ∀ i x, x ∉ Blk S.toDomSeq (S.toDomSeq.sc z.1) z.1 → J i x = 0) (A : ℝ) (hA : 0 ≤ A)
    (hJA : ∀ i x, ‖J i x‖ ≤ A) :
    holderNorm S.L (S.toDomSeq.sc p.1) V β (fun (_ : Unit) x => ((determiningCutoff p x : ℝ) : ℂ) •
        Dd true V μ (HL (hWDir S hM hR hD q)
          (vectorCubeGreen hM hR hme heM hD hG V q (HL (hWDir S hM hR hD q) J)) i) x) ≤
      SequenceAverages.a0 S ^ 2 * vectorGradientHolderFactorConstant S.L N C1 C2
          (7 / 8 * dsf1 (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) N) Bv Bg Bh 2 1
          (2 ^ 15 * (S.L : ℝ) ^ 2) *
        aB S p * Real.exp (-(7 / 8 * dsf1 (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) N * S.dF p.1 z.1)) *
          A := by
  classical
  set T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM with hT
  set κ := 7 / 8 * dsf1 T N with hκd
  set h := hWDir S hM hR hD q with hhd
  set F := vectorCubeGreen hM hR hme heM hD hG V q with hFd
  have hκ : 0 ≤ κ := by have := dsf1_pos T N; rw [hκd]; positivity
  have ha0 := SequenceAverages.a0_pos S
  have hcut := determiningCutoff_holder (S := S) hRM8 p hβ0.le hβ1
  have hK0 := vghc_nonneg S.L N (C₁ := C1) (C₂ := C2) (ρ := κ) (Bv := Bv) (Bg := Bg) (B := Bh) (A := 2) (Z₀ := 1)
    (Zβ := 2 ^ 15 * (S.L : ℝ) ^ 2) hC10 hC20 hκ hBv hBg hBh (by norm_num) zero_le_one (by positivity)
  have hRHS : 0 ≤ SequenceAverages.a0 S ^ 2 * vectorGradientHolderFactorConstant S.L N C1 C2 κ Bv Bg Bh 2 1
      (2 ^ 15 * (S.L : ℝ) ^ 2) * aB S p * Real.exp (-(κ * S.dF p.1 z.1)) * A := by
    have := aB_pos S p; positivity
  by_cases hqc : q ∈ holderCutoffCubes hM hR p
  swap
  · -- `h_□` vanishes near `Δ̃(p)`, the piece is `0`
    have hzero : (fun (_ : Unit) x => ((determiningCutoff p x : ℝ) : ℂ) • Dd true V μ (HL h (F (HL h J)) i) x) =
        fun (_ : Unit) _ => (0 : Mat) := by
      funext _ x
      by_cases hx : S.L ^ S.toDomSeq.sc p.1 ≤ Blocks.dinf x p.1
      · rw [hcut.supported x hx, Complex.ofReal_zero, zero_smul]
      · have hx' : ((Blocks.dinf x p.1 : ℕ) : ℝ) < (S.L : ℝ) ^ S.toDomSeq.sc p.1 := by
          have := not_le.1 hx; exact_mod_cast this
        have hnot : ∀ x', Blocks.dinf x' x ≤ 1 → h x' = 0 := by
          intro x' hx'1
          by_contra hne
          exact hqc (Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_filter.2 ⟨p.2, x, hx', x', hx'1,
            dir_cutoff_ne_zero hM hR hD hne⟩⟩)
        have h0 := hnot x (dinf_self_le_one x)
        have h1 := hnot (x + unit _ μ) (dinf_add_unit x μ)
        have e := Dd_hmul true V μ h (F (HL h J) i) x
        have hsh : x + sh (n := SequenceAverages.N0 S) true μ = x + unit _ μ := by simp [sh]
        rw [hsh, h0, h1] at e
        show ((determiningCutoff p x : ℝ) : ℂ) • Dd true V μ (hmul h (F (HL h J) i)) x = 0
        rw [e]; simp
    rw [hzero]
    exact (holderNorm_zero_le V β).trans hRHS
  have hSrc : ∀ i x, bc S.toDomSeq x ≠ z.1 → J i x = 0 := fun i x hx =>
    hJz i x fun hm => hx (bc_of_mem_blk _ z.2 hm)
  have hf := vector_dirichlet_factor_forward_holder hM hR hme heM hD hG V hM3 Fact.out
    (by have hL1 : (1 : ℝ) ≤ S.L := (by exact_mod_cast S.Lpos)
        have h12 : (S.L : ℝ) ≤ (S.L : ℝ) ^ 2 := le_self_pow₀ hL1 (by norm_num)
        linarith only [hRM8, h12])
    hβ0 hβ1 hκ hC10 hC20 hBv hBg hBh (by norm_num : (1 : ℝ) ≤ 2) zero_le_one (by positivity) hC1 hC2 hLink
    p z hp hVT (determiningCutoff p) hcut q hqc (fun _ => ⟨hRMT, le_rfl, hK, hKH⟩) i μ J A hA hJA hSrc
  have ha : (((SequenceAverages.a0 S : ℝ) : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.2 ha0.ne'
  have hfun : (fun (_ : Unit) x => ((determiningCutoff p x : ℝ) : ℂ) • Dd true V μ (HL h (F (HL h J)) i) x) =
      fun (_ : Unit) x => (((SequenceAverages.a0 S : ℝ) : ℂ)) • (((determiningCutoff p x : ℝ) : ℂ) •
        vectorDfw (((SequenceAverages.a0 S : ℝ) : ℂ)) V μ (HL h (F (HL h J))) i x) := by
    funext _ x
    rw [Dd_true, Dfw_one_eq ha, vectorDfw_apply, smul_comm]
  rw [hfun]
  refine (holderNorm_const_smul_le V _ β _ _).trans ?_
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0]
  calc SequenceAverages.a0 S * holderNorm S.L (S.toDomSeq.sc p.1) V β (fun (_ : Unit) x =>
        ((determiningCutoff p x : ℝ) : ℂ) • vectorDfw (((SequenceAverages.a0 S : ℝ) : ℂ)) V μ (HL h (F (HL h J))) i x)
      ≤ SequenceAverages.a0 S * (vectorGradientHolderFactorConstant S.L N C1 C2 κ Bv Bg Bh 2 1
          (2 ^ 15 * (S.L : ℝ) ^ 2) * (SequenceAverages.a0 S * aB S p) * Real.exp (-(κ * dB S p z)) * A) :=
        mul_le_mul_of_nonneg_left hf ha0.le
    _ = _ := by unfold dB; ring

/-- The number of the Hölder bound of the pieces of `h_□G_□h_□`. -/
def ffh (S T : SeqDom) (N : ℕ) (Bv Bg Bh C1 C2 : ℝ) : ℝ :=
  SequenceAverages.a0 S ^ 2 * vectorGradientHolderFactorConstant S.L N C1 C2 (7 / 8 * dsf1 T N) Bv Bg Bh 2 1
      (2 ^ 15 * (S.L : ℝ) ^ 2) +
    3 * (ffg S T N Bv Bg C1 * (S.L : ℝ) ^ 2 * Real.exp (7 / 8 * dsf1 T N * (8 * (S.L : ℝ) ^ 3)))

/-- **The Hölder norms of the pieces of `h_□G_□h_□J`** for a source in one block, at every point. -/
theorem ff_hold {G : GaugeGroup N} (hG : G.LieInput) (hML : 12 * S.L ^ 2 ≤ S.L ^ S.mM) (hM3 : 3 ≤ S.mM)
    (hRM : 8 * (S.L : ℝ) ^ 3 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (hRMT : 2 * ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L : ℝ) ≤
      (((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).R *
        (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L ^
          (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).mM : ℕ) : ℝ))
    {C1 C2 : ℝ} (hC10 : 0 ≤ C1) (hC1 : ∀ x y, |prof x - prof y| ≤ C1 * |x - y|) (hC20 : 0 ≤ C2)
    (hC2 : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤ C2 * (|a| * |b|))
    (V : Config N (SequenceAverages.N0 S)) {Bv Bg Bh : ℝ} (hBv : 0 ≤ Bv) (hBg : 0 ≤ Bg) (hBh : 0 ≤ Bh)
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hK : ClippedVectorKernel (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) V
      (vectorCubeGreen hM hR hme heM hD hG V q) Bv Bg)
    (hKH : ClippedVectorGradientHolderKernel (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) V
      (vectorCubeGreen hM hR hme heM hD hG V q) β
      (7 / 8 * dsf1 (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) N) Bh)
    (hLink : ∀ ν x (Z : Mat), ‖Ad (V ν x)⁻¹ Z‖ ≤ 2 * ‖Z‖) (hVT : ∀ y, VectorBlockTransports S V y 2)
    (i μ : Fin 4) (J : Form1 N (SequenceAverages.N0 S)) (p z : Bp S)
    (hJz : ∀ i x, x ∉ Blk S.toDomSeq (S.toDomSeq.sc z.1) z.1 → J i x = 0) (A : ℝ) (hA : 0 ≤ A)
    (hJA : ∀ i x, ‖J i x‖ ≤ A) :
    holderNorm S.L (S.toDomSeq.sc p.1) V β (fun (_ : Unit) x => ((determiningCutoff p x : ℝ) : ℂ) •
        Dd true V μ (HL (hWDir S hM hR hD q)
          (vectorCubeGreen hM hR hme heM hD hG V q (HL (hWDir S hM hR hD q) J)) i) x) ≤
      ffh S (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) N Bv Bg Bh C1 C2 * aB S p *
        Real.exp (-(7 / 8 * dsf1 (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) N / 2 * S.dF p.1 z.1)) * A := by
  set T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM with hT
  set κ := 7 / 8 * dsf1 T N with hκd
  have hκ : 0 ≤ κ := by have := dsf1_pos T N; rw [hκd]; positivity
  have ha0 := SequenceAverages.a0_pos S
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hRM8 : 8 * (S.L : ℝ) ^ 2 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    have h23 : (S.L : ℝ) ^ 2 ≤ (S.L : ℝ) ^ 3 := pow_le_pow_right₀ hL1 (by norm_num)
    linarith only [hRM, h23]
  have hE : Real.exp (-(κ * S.dF p.1 z.1)) ≤ Real.exp (-(κ / 2 * S.dF p.1 z.1)) :=
    Real.exp_le_exp.2 (by linarith only [mul_nonneg hκ (S.dF_nonneg p.1 z.1)])
  have hK0 := vghc_nonneg S.L N (C₁ := C1) (C₂ := C2) (ρ := κ) (Bv := Bv) (Bg := Bg) (B := Bh) (A := 2) (Z₀ := 1)
    (Zβ := 2 ^ 15 * (S.L : ℝ) ^ 2) hC10 hC20 hκ hBv hBg hBh (by norm_num) zero_le_one (by positivity)
  have hBv' : 0 ≤ SequenceAverages.a0 S ^ 2 * Bv := mul_nonneg (sq_nonneg _) hBv
  have hg0 : 0 ≤ ffg S T N Bv Bg C1 := by
    have : (0 : ℝ) ≤ max C1 3 := le_max_of_le_right (by norm_num)
    unfold ffg; positivity
  have hp0 := aB_pos S p
  rcases Nat.eq_zero_or_pos (S.toDomSeq.sc p.1) with hp | hp
  · refine (ff_hold_zero hme heM hD hG hML hRM hq hRMT hC10 hC1 V hBv hBg hK hβ0.le hβ1 i μ J p z hp (hVT p)
      hJz A hA hJA).trans ?_
    unfold ffh
    have h1 : 0 ≤ SequenceAverages.a0 S ^ 2 * vectorGradientHolderFactorConstant S.L N C1 C2 κ Bv Bg Bh 2 1
        (2 ^ 15 * (S.L : ℝ) ^ 2) := by positivity
    calc _ ≤ 3 * (ffg S T N Bv Bg C1 * (S.L : ℝ) ^ 2 * Real.exp (κ * (8 * (S.L : ℝ) ^ 3))) * aB S p *
          Real.exp (-(κ / 2 * S.dF p.1 z.1)) * A := by gcongr
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right ?_ hp0.le) (Real.exp_pos _).le) hA
        rw [hκd] at h1
        linarith
  · refine (ff_hold_pos hme heM hD hG hM3 hRM8 hq hRMT hC10 hC1 hC20 hC2 V hBv hBg hBh hβ0 hβ1 hK hKH hLink i μ J
      p z hp (hVT p) hJz A hA hJA).trans ?_
    unfold ffh
    have h1 : 0 ≤ 3 * (ffg S T N Bv Bg C1 * (S.L : ℝ) ^ 2 * Real.exp (κ * (8 * (S.L : ℝ) ^ 3))) := by positivity
    calc _ ≤ SequenceAverages.a0 S ^ 2 * vectorGradientHolderFactorConstant S.L N C1 C2 κ Bv Bg Bh 2 1
          (2 ^ 15 * (S.L : ℝ) ^ 2) * aB S p * Real.exp (-(κ / 2 * S.dF p.1 z.1)) * A := by gcongr
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right ?_ hp0.le) (Real.exp_pos _).le) hA
        rw [hκd] at h1
        linarith

end WalkFamilies
end CoreLean

end
