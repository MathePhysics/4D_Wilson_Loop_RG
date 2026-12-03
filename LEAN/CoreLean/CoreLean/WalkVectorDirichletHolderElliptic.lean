import CoreLean.WalkVectorDirichletEllipticTranspose
import CoreLean.WalkVectorDirichletHolderTransposeProjection
import CoreLean.WalkVectorDirichletHolderSourceFactor

/-! Hölder estimates for the transposed elliptic commutator. -/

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

set_option maxHeartbeats 4500000 in
/-- The order-zero contribution to the transposed elliptic commutator in
the cutoff Hölder norm, with the inverse-large-block coefficient. -/
theorem vector_dirichlet_transposed_elliptic_remainder_holder
    {G : GaugeGroup N} (hG : G.LieInput)
    (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (hM2 : 2 ≤ S.mM) (hML : 12 * S.L ^ 2 ≤ S.L ^ S.mM)
    (hRMS : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
    (hFine : 1 < SequenceAverages.N0 S)
    (U : Config N (SequenceAverages.N0 S)) (J : Forms)
    {H K α C₁ C₂ β ρ σ Bv Bg A Z₀ Zβ c : ℝ}
    (hH : 0 ≤ H) (hK : 0 ≤ K) (hJ : ∀ i x, ‖J i x‖ ≤ H)
    (hU : ∀ j z Z, ‖Ad (U j z) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (U j z)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (h1 : 0 ≤ C₁) (hC₁ : ∀ x y, |prof x - prof y| ≤ C₁ * |x - y|) (h2 : 0 ≤ C₂)
    (hC₂ : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤ C₂ * (|a| * |b|))
    (hα : 0 ≤ α) (hα' : α ≤ 1 / 512) (hω : 10 * α * (S.L : ℝ) ≤ 1 / 48)
    (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ)
    (hBv : 0 ≤ Bv) (hBg : 0 ≤ Bg) (hA : 1 ≤ A) (hZ₀ : 0 ≤ Z₀) (hZβ : 0 ≤ Zβ)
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
    ∀ (y p : Bp T) (ζ : Fine → ℝ) (i : Fin 4),
      VectorBlockTransports T U y A →
      BlockHolderCutoff T y β (fun x => ζ x * h x) Z₀ Zβ →
      ρ ≤ 7 / 8 * dsf1 T N → ClippedVectorKernel T U F Bv Bg →
      σ ≤ (ρ - 2 * (Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ))) / 2 →
      (∑ z : Bp T, Real.exp (-((ρ - 2 * (Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ))) /
        2 * dB T y z)) ≤ c) →
      (∀ i x, bc T.toDomSeq x ≠ p.1 → J i x = 0) →
      let a := SequenceAverages.a0 T
      let KJ : Forms := HL h (Asop S hG U J) - Asop S hG U (HL h J)
      let DJ : Forms := fun i x => ∑ ν, divPart (a : ℂ) (sBw U ν) (sFw U ν)
        (fun z => (h z : ℂ)) (J i) x
      let ε := Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ)
      let V := 2 * Real.sqrt N * Bv * Real.exp (2 * ρ)
      let G := 2 * Real.sqrt N * Bg * Real.exp (2 * ρ)
      let M := V * (T.L : ℝ) ^ 2 * Real.exp (2 * (ε * (8 * T.L)) + ρ * (8 * T.L))
      let C := A * (G * (2 * T.L) * Real.exp (ρ * (T.L + 2))) *
        T.L * Real.exp (ε * (8 * T.L) + ρ * (8 * T.L + 2))
      holderNorm T.L (T.toDomSeq.sc y.1) U β
        (fun (_ : Unit) x => (ζ x : ℂ) • HL h (F (KJ - DJ)) i x) ≤
        (Z₀ * C + A * Zβ * M) * (T.L : ℝ) ^ 2 * c * Real.exp (-(σ * T.dF y.1 p.1)) *
          ((B / (S.L : ℝ) ^ S.mM * H) * Real.exp (σ * (16 * S.L + 4))) := by
  dsimp only
  intro hRMT hwide hX hagree hQ y p ζ i hTrans hζ hρ' hKer hRate hsum hSrc
  let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
  let D := scalarCubeDir hM hR hme heM hD q
  let F := vectorCubeGreen hM hR hme heM hD hG U q
  let h := hWDir S hM hR hD q
  let a := SequenceAverages.a0 T
  let KJ : Forms := HL h (Asop S hG U J) - Asop S hG U (HL h J)
  let DJ : Forms := fun i x => ∑ ν, divPart (a : ℂ) (sBw U ν) (sFw U ν)
    (fun z => (h z : ℂ)) (J i) x
  let Rj : Forms := fun i => (bondsOf D i).indicator ((KJ - DJ) i)
  let k₁ : ℝ := 776 * max C₁ 3 * S.L + 3
  let k₂ := (1000 * C₂ + 6000000 * max C₁ 3 ^ 2) * (S.L : ℝ) ^ 2
  let B := 4 * k₂ * (S.L : ℝ) ^ 2 +
    ((120 + 504 * ((N : ℝ) * Real.sqrt N)) * (10 * α * S.L) + 768 * N * K ^ 2 * S.L) * k₁ * S.L
  let M₀ := B / (S.L : ℝ) ^ S.mM * H
  let R : ℝ := 16 * S.L + 4
  let m := M₀ * Real.exp (σ * R)
  obtain ⟨hcut, hRj, hRjFar⟩ := vector_dirichlet_transposed_elliptic_remainder_profile
    hM hR hme heM hD q hG hq hM2 hML hRMS hn hFine U J hH hK hJ hU h1 hC₁ h2 hC₂
    hα hα' hω X g hg hRMT hwide hX hagree hQ p hSrc
  have hM₀ : 0 ≤ M₀ := by dsimp only [M₀, B, k₁, k₂]; positivity
  have hm : 0 ≤ m := by dsimp only [m]; positivity
  have hRMT₂ : 2 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) := by linarith
  have hRow (k : Fin 4) (x : Fine) :
      ‖Rj k x‖ ≤ (vectorBlockSpacing T x) ^ (-2 : ℤ) *
        (m * Real.exp (-(σ * T.dF (bc T.toDomSeq x) p.1))) := by
    have ha := vectorBlockSpacing_pos T x
    by_cases hNear : T.dF p.1 (bc T.toDomSeq x) ≤ R
    · have hb : vectorBlockSpacing T x ^ 2 * ‖Rj k x‖ ≤ M₀ := hRj k x
      have hExp : 1 ≤ Real.exp (σ * (R - T.dF (bc T.toDomSeq x) p.1)) := by
        rw [Real.one_le_exp_iff, T.dF_comm (bc T.toDomSeq x) p.1]
        exact mul_nonneg hσ (sub_nonneg.mpr hNear)
      rw [zpow_neg, zpow_ofNat, inv_mul_eq_div, le_div_iff₀ (pow_pos ha 2), mul_comm]
      refine hb.trans ?_
      calc
        M₀ ≤ M₀ * Real.exp (σ * (R - T.dF (bc T.toDomSeq x) p.1)) :=
          le_mul_of_one_le_right hM₀ hExp
        _ = _ := by
          change M₀ * _ = (M₀ * Real.exp (σ * R)) * _
          rw [mul_assoc M₀ (Real.exp (σ * R)), ← Real.exp_add]
          congr 2
          ring
    · have hZero : Rj k x = 0 := hRjFar k x (lt_of_not_ge hNear)
      rw [hZero, norm_zero]
      positivity
  have hRead : F Rj = F (KJ - DJ) := hcut
  have he := clipped_vector_holder_inverse_square_input (S := T) U F hRMT₂ hβ₀ hβ₁ hρ hρ'
    hBv hBg hA hZ₀ hZβ hKer (fun ν x Z => (hU ν x Z).2) y p hTrans hσ hRate
    hsum (fun x => ζ x * h x) hζ i Rj hm hRow
  have hf : (fun (_ : Unit) x => ((ζ x * h x : ℝ) : ℂ) • F Rj i x) =
      (fun (_ : Unit) x => (ζ x : ℂ) • HL h (F (KJ - DJ)) i x) := by
    funext _ x
    change ((ζ x * h x : ℝ) : ℂ) • F Rj i x =
      (ζ x : ℂ) • ((h x : ℂ) • F (KJ - DJ) i x)
    rw [Complex.ofReal_mul, mul_smul]
    exact congrArg (fun v => (ζ x : ℂ) • ((h x : ℂ) • v)) (congrFun (congrFun hRead i) x)
  exact (congrArg (holderNorm T.L (T.toDomSeq.sc y.1) U β) hf.symm).le.trans he

set_option maxHeartbeats 4000000 in
/-- The divergence part of the elliptic cutoff commutator in the local
Hölder norm. Its slope is multiplied by one output-block spacing. -/
theorem clipped_vector_elliptic_divergence_holder
    (U : Config N (SequenceAverages.N0 S)) (P : Op)
    (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    {β ρ σ Bv Bg B c c' Z₀ Zβ m H : ℝ}
    (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ) (hσρ : σ ≤ ρ / 2)
    (hρ' : ρ ≤ 7 / 8 * dsf1 S N) (hBv : 0 ≤ Bv) (hc : 0 ≤ c)
    (hB : 0 ≤ B) (hZ₀ : 0 ≤ Z₀) (hZβ : 0 ≤ Zβ) (hm : 0 ≤ m) (hH : 0 ≤ H)
    (hK : ClippedVectorKernel S U P Bv Bg)
    (hKH : ClippedVectorSignedSourceHolderKernel S U P false β σ B)
    (hsum : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(ρ / 2 * dB S y z)) ≤ c)
    (hU : ∀ ν x Z, ‖Ad (U ν x) Z‖ ≤ 2 * ‖Z‖)
    (y p : Bp S) (hy : 1 ≤ S.toDomSeq.sc y.1)
    (hSumP : ∑ z : Bp S, Real.exp (-(σ / 2 * dB S p z)) ≤ c')
    (ζ : Fine → ℝ) (hζ : BlockHolderCutoff S y β ζ Z₀ Zβ)
    (h : Fine → ℂ) (J : Forms) (i : Fin 4)
    (hLip : ∀ ν x, ‖WalkCommutators.dfw (SequenceAverages.a0 S : ℂ) ν h x‖ ≤ m)
    (hJ : ∀ i x, ‖J i x‖ ≤ H)
    (hSrc : ∀ i x, bc S.toDomSeq x ≠ p.1 → J i x = 0) :
    let a := SequenceAverages.a0 S
    let C := (4 * Real.sqrt N * Bv * c * S.L) *
      Real.exp (3 * ρ + σ * (16 * S.L + 2) + Real.log S.L * (8 * S.L))
    holderNorm S.L (S.toDomSeq.sc y.1) U β (fun (_ : Unit) x => (ζ x : ℂ) •
      P (fun k z => ∑ ν, divPart (a : ℂ) (sBw U ν) (sFw U ν) h (J k) z) i x) ≤
      12 * (B * (Z₀ + Zβ) + Z₀ * C) * (a * aB S y) * m * H * c' *
        Real.exp (σ * (8 * S.L + 2) - (σ / 2) * dB S y p) := by
  classical
  let a := SequenceAverages.a0 S
  let C := (4 * Real.sqrt N * Bv * c * S.L) *
    Real.exp (3 * ρ + σ * (16 * S.L + 2) + Real.log S.L * (8 * S.L))
  let W := (B * (Z₀ + Zβ) + Z₀ * C) * (a * aB S y)
  let R : ℝ := 8 * S.L + 2
  let K (ν : Fin 4) : Forms := fun k x =>
    -(WalkCommutators.dfw (a : ℂ) ν h x) • (J k x + Ad (U ν x) (J k (x + unit _ ν)))
  let D (ν : Fin 4) : Op := vectorSignedDiff false (a : ℂ) U ν
  let Kb (ν : Fin 4) (z : Bp S) : Forms := fun k x => if bc S.toDomSeq x = z.1 then K ν k x else 0
  let n (z : Bp S) := (3 * m * H) * Real.exp (σ * (R - dB S p z))
  have ha := SequenceAverages.a0_pos S
  have haY := aB_pos S y
  have hW : 0 ≤ W := by dsimp only [W, C]; positivity
  have hn (z : Bp S) : 0 ≤ n z := by dsimp only [n]; positivity
  have hd (ν k x) : D ν (K ν) k x = divPart (a : ℂ) (sBw U ν) (sFw U ν) h (J k) x := by
    exact (vectorDbw_apply (a : ℂ) U ν (K ν) k x).trans
      (congrFun (vector_laplacian_divpart_as_backward S U (a : ℂ) ν h (J k)) x).symm
  have hNear (x w : Fine) (hbc : bc S.toDomSeq w = p.1)
      (hxw : Blocks.dinf x w ≤ 1) : S.dF p.1 (bc S.toDomSeq x) ≤ R := by
    have hw := mem_blk_bc S w
    rw [hbc] at hw
    have H₁ := dinf_lt_of_blk S hw
    have H₂ := (Blocks.dinf_triangle x w p.1).trans (Nat.add_le_add_right hxw _)
    have H₂' : (Blocks.dinf x p.1 : ℝ) ≤ 1 + (Blocks.dinf w p.1 : ℝ) := by exact_mod_cast H₂
    have H₃ : 1 ≤ (S.L : ℝ) ^ S.toDomSeq.sc p.1 :=
      one_le_pow₀ (by exact_mod_cast S.Lpos)
    have H₄ := dF_cube_le (S := S) hRM (y := p.1) (z := x) (by linarith only [H₁, H₂', H₃])
    have H₅ := dF_bc_le (S := S) x
    have H₆ := S.dF_triangle p.1 x (bc S.toDomSeq x)
    dsimp only [R]
    linarith
  have hKb (ν : Fin 4) (z : Bp S) (k : Fin 4) (x : Fine) : ‖Kb ν z k x‖ ≤ n z := by
    by_cases hb : bc S.toDomSeq x = z.1
    · simp only [Kb, ite_eq_left hb]
      by_cases hz : dB S p z ≤ R
      · have hBound : ‖K ν k x‖ ≤ 3 * m * H := by
          simp only [K, norm_smul, norm_neg]
          calc
            _ ≤ m * (‖J k x‖ + ‖Ad (U ν x) (J k (x + unit _ ν))‖) :=
              mul_le_mul (hLip ν x) (norm_add_le _ _) (norm_nonneg _) hm
            _ ≤ m * (H + 2 * H) := mul_le_mul_of_nonneg_left
              (add_le_add (hJ k x) ((hU ν x _).trans
                (mul_le_mul_of_nonneg_left (hJ k _) (by norm_num)))) hm
            _ = _ := by ring
        exact hBound.trans (le_mul_of_one_le_right (by positivity) (Real.one_le_exp_iff.2
          (mul_nonneg (by positivity) (sub_nonneg.mpr hz))))
      · have hJ₀ : J k x = 0 := hSrc k x (fun hv => hz
          (by simpa only [dB, hb] using hNear x x hv (by rw [dinf_self'' S]; norm_num)))
        have hxw : Blocks.dinf x (x + unit _ ν) ≤ 1 := by
          rw [Blocks.dinf_comm]
          exact SFBounds.dinf_add_unit' S x ν
        have hJ₁ : J k (x + unit _ ν) = 0 := hSrc k _ (fun hv => hz
          (by simpa only [dB, hb] using hNear x _ hv hxw))
        simpa [K, hJ₀, hJ₁, Ad] using hn z
    · simpa [Kb, hb] using hn z
  have hKbs (ν : Fin 4) (z : Bp S) (k : Fin 4) (x : Fine)
      (hx : aB S z ≤ (Blocks.dinf x z.1 : ℝ)) : Kb ν z k x = 0 := by
    refine ite_eq_right fun he => ?_
    have hmem := mem_blk_bc S x
    rw [he] at hmem
    exact (not_lt_of_ge hx) (dinf_lt_of_blk S hmem)
  have hDecomp (ν : Fin 4) : K ν = ∑ z : Bp S, Kb ν z := by
    funext k x
    let z₀ : Bp S := ⟨bc S.toDomSeq x, bc_mem_detB S x⟩
    simp only [Finset.sum_apply]
    rw [Finset.sum_eq_single z₀]
    · simp [Kb, z₀]
    · intro z _ hne
      exact ite_eq_right (fun h => hne (Subtype.ext h.symm))
    · simp
  have hRow (ν : Fin 4) (z : Bp S) :
      holderNorm S.L (S.toDomSeq.sc y.1) U β
        (fun (_ : Unit) x => (ζ x : ℂ) • P (D ν (Kb ν z)) i x) ≤
        W * Real.exp (-(σ * dB S y z)) * n z := by
    have hSup (x : Fine) : ‖(ζ x : ℂ) • P (D ν (Kb ν z)) i x‖ ≤
        Z₀ * (C * (a * aB S y) * Real.exp (-(σ * dB S y z)) * n z) := by
      by_cases hx : Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1
      · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul (hζ.norm_le x) (clipped_vector_signed_source_enlarged_profile U P false
          hRM hρ hσ hσρ hρ' hBv hc hK hsum hU y z i ν (Kb ν z) (hn z) (hKb ν z) (hKbs ν z)
          x hx) (norm_nonneg _) hZ₀
      · rw [hζ.supported x (le_of_not_gt hx), Complex.ofReal_zero, zero_smul, norm_zero]
        dsimp only [C]
        positivity
    refine (hKH y z hy i ν (Kb ν z) (n z) (hn z) (hKbs ν z) (hKb ν z) ζ Z₀ Zβ
      _ hZ₀ hZβ hζ hSup).trans_eq ?_
    dsimp only [W, dB]
    ring
  have hEq : (fun k z => ∑ ν, divPart (a : ℂ) (sBw U ν) (sFw U ν) h (J k) z) =
      ∑ ν, ∑ z : Bp S, D ν (Kb ν z) := by
    have hh (ν : Fin 4) : D ν (K ν) = ∑ z : Bp S, D ν (Kb ν z) := by
      rw [hDecomp ν, map_sum]
    funext k x
    simp only [← hh, Finset.sum_apply, hd]
  dsimp only
  rw [hEq, map_sum]
  simp only [Finset.sum_apply, Finset.smul_sum]
  refine (holderNorm_sum_le S _ _).trans ?_
  calc
    _ ≤ ∑ ν : Fin 4, ∑ z : Bp S, W * Real.exp (-(σ * dB S y z)) * n z := by
      refine Finset.sum_le_sum fun ν _ => ?_
      simp only [map_sum, Finset.sum_apply, Finset.smul_sum]
      exact (holderNorm_sum_le S _ _).trans (Finset.sum_le_sum fun z _ => hRow ν z)
    _ ≤ ∑ _ν : Fin 4, (W * (3 * m * H) *
        Real.exp (σ * R - (σ / 2) * dB S y p)) * c' := by
      refine Finset.sum_le_sum fun ν _ => ?_
      let E := W * (3 * m * H) * Real.exp (σ * R - (σ / 2) * dB S y p)
      calc
        _ ≤ ∑ z : Bp S, E * Real.exp (-(σ / 2 * dB S p z)) := Finset.sum_le_sum ?_
        _ ≤ _ := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left hSumP (by dsimp only [E]; positivity)
      intro z _
      have hTri := S.dF_triangle y.1 z.1 p.1
      rw [S.dF_comm z.1 p.1] at hTri
      have hOne : Real.exp (-(σ * dB S y z) + σ * (R - dB S p z)) ≤
          Real.exp ((σ * R - (σ / 2) * dB S y p) + -(σ / 2 * dB S p z)) := by
        apply Real.exp_le_exp.mpr
        have hT := mul_le_mul_of_nonneg_left hTri (show 0 ≤ σ / 2 by positivity)
        have hpos := mul_nonneg hσ (dB_nonneg S y z)
        have hPpos := mul_nonneg hσ (dB_nonneg S p z)
        dsimp only [dB] at *
        linarith only [hT, hpos, hPpos]
      convert mul_le_mul_of_nonneg_left hOne (show 0 ≤ W * (3 * m * H) by positivity) using 1 <;>
        rw [Real.exp_add] <;> dsimp only [n, E] <;> ring
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp only [W, R]
      ring

set_option maxHeartbeats 5000000 in
/-- Both pieces of the clipped transposed elliptic term have the same
inverse-large-block coefficient and exponential Hölder decay. -/
theorem vector_dirichlet_transposed_elliptic_holder
    {G : GaugeGroup N} (hG : G.LieInput)
    (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (hM2 : 2 ≤ S.mM) (hML : 12 * S.L ^ 2 ≤ S.L ^ S.mM)
    (hRMS : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
    (hFine : 1 < SequenceAverages.N0 S)
    (U : Config N (SequenceAverages.N0 S)) (J : Forms)
    {H K α C₁ C₂ β ρ σ Bv Bg A Z₀ Zβ c Bₛ cₛ : ℝ}
    (hH : 0 ≤ H) (hK : 0 ≤ K) (hJ : ∀ i x, ‖J i x‖ ≤ H)
    (hU : ∀ j z Z, ‖Ad (U j z) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (U j z)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (h1 : 0 ≤ C₁) (hC₁ : ∀ x y, |prof x - prof y| ≤ C₁ * |x - y|) (h2 : 0 ≤ C₂)
    (hC₂ : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤ C₂ * (|a| * |b|))
    (hα : 0 ≤ α) (hα' : α ≤ 1 / 512) (hω : 10 * α * (S.L : ℝ) ≤ 1 / 48)
    (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ)
    (hBv : 0 ≤ Bv) (hBg : 0 ≤ Bg) (hA : 1 ≤ A) (hZ₀ : 0 ≤ Z₀) (hZβ : 0 ≤ Zβ)
    (hσρ : 2 * σ ≤ ρ / 2) (hBₛ : 0 ≤ Bₛ) (hc : 0 ≤ c)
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
    ∀ (y p : Bp T) (ζ : Fine → ℝ) (i : Fin 4),
      1 ≤ T.toDomSeq.sc y.1 → T.toDomSeq.sc y.1 ≤ (q.1 : ℕ) + 1 →
      ClippedVectorSignedSourceHolderKernel T U F false β (2 * σ) Bₛ →
      (∀ y : Bp T, ∑ z : Bp T, Real.exp (-(ρ / 2 * dB T y z)) ≤ c) →
      (∑ z : Bp T, Real.exp (-(σ * dB T p z)) ≤ cₛ) →
      VectorBlockTransports T U y A →
      BlockHolderCutoff T y β (fun x => ζ x * h x) Z₀ Zβ →
      ρ ≤ 7 / 8 * dsf1 T N → ClippedVectorKernel T U F Bv Bg →
      σ ≤ (ρ - 2 * (Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ))) / 2 →
      (∑ z : Bp T, Real.exp (-((ρ - 2 * (Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ))) /
        2 * dB T y z)) ≤ c) →
      (∀ i x, bc T.toDomSeq x ≠ p.1 → J i x = 0) →
      let KJ : Forms := HL h (Asop S hG U J) - Asop S hG U (HL h J)
      let ε := Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ)
      let V := 2 * Real.sqrt N * Bv * Real.exp (2 * ρ)
      let G := 2 * Real.sqrt N * Bg * Real.exp (2 * ρ)
      let M := V * (T.L : ℝ) ^ 2 * Real.exp (2 * (ε * (8 * T.L)) + ρ * (8 * T.L))
      let C := A * (G * (2 * T.L) * Real.exp (ρ * (T.L + 2))) *
        T.L * Real.exp (ε * (8 * T.L) + ρ * (8 * T.L + 2))
      let Cₛ := (4 * Real.sqrt N * Bv * c * T.L) *
        Real.exp (3 * ρ + (2 * σ) * (16 * T.L + 2) + Real.log T.L * (8 * T.L))
      holderNorm T.L (T.toDomSeq.sc y.1) U β
        (fun (_ : Unit) x => (ζ x : ℂ) • HL h (F KJ) i x) ≤
        ((12 * (Bₛ * (Z₀ + Zβ) + Z₀ * Cₛ) * (k₁ * S.L) * cₛ *
            Real.exp (2 * σ * (8 * S.L + 2)) +
          (Z₀ * C + A * Zβ * M) * (T.L : ℝ) ^ 2 * c * B *
            Real.exp (σ * (16 * S.L + 4))) / (S.L : ℝ) ^ S.mM) *
          H * Real.exp (-(σ * T.dF y.1 p.1)) := by
  dsimp only
  intro hRMT hwide hX hagree hQ y p ζ i hy hyUp hKH hsumρ hSumP hTrans hζ hρ' hKer hRate hsum hSrc
  let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
  let F := vectorCubeGreen hM hR hme heM hD hG U q
  let h := hWDir S hM hR hD q
  let a := SequenceAverages.a0 T
  let l : ℝ := S.L
  let k₁ : ℝ := 776 * max C₁ 3 * l + 3
  let t := k₁ / sM S q.1
  let KJ : Forms := HL h (Asop S hG U J) - Asop S hG U (HL h J)
  let DJ : Forms := fun i x => ∑ ν, divPart (a : ℂ) (sBw U ν) (sFw U ν)
    (fun z => (h z : ℂ)) (J i) x
  have ha : 0 < a := SequenceAverages.a0_pos T
  have hl : 1 ≤ l := by dsimp only [l]; exact_mod_cast S.Lpos
  have hl₀ := zero_lt_one.trans_le hl
  have hq₀ : 0 < l ^ (q.1 : ℕ) := pow_pos hl₀ _
  have hM₀ : 0 < l ^ S.mM := pow_pos hl₀ _
  have hk₁ : 0 ≤ k₁ := by dsimp only [k₁]; positivity
  have ht : 0 ≤ t := div_nonneg hk₁ (sM_pos (S := S) q.1).le
  have hScale : a * aB T y * t ≤ k₁ * l / l ^ S.mM := by
    have hPow : aB T y ≤ l ^ ((q.1 : ℕ) + 1) := pow_le_pow_right₀ hl hyUp
    have hs : sM S q.1 = l ^ S.mM * l ^ (q.1 : ℕ) * a := by
      change sM S q.1 = (S.L : ℝ) ^ S.mM * (S.L : ℝ) ^ (q.1 : ℕ) * eta S.L S.k
      simp only [sM, sp, Nat.cast_pow]
      ring
    calc
      _ ≤ a * l ^ ((q.1 : ℕ) + 1) * t := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hPow ha.le) ht
      _ = _ := by
        rw [show t = k₁ / sM S q.1 from rfl, hs, pow_succ]
        field_simp [ha.ne', hq₀.ne', hM₀.ne'] <;> ring
  have hSlope (ν : Fin 4) (x : Fine) :
      ‖WalkCommutators.dfw (a : ℂ) ν (fun z => (h z : ℂ)) x‖ ≤ t := by
    have hh := dir_cutoff_signed_first hM hR hD h1 hC₁ q x true ν
    simp only [sh, ite_true] at hh
    have hh' : |h (x + unit _ ν) - h x| ≤ t * a := hh
    simp only [WalkCommutators.dfw, WalkCommutators.dF, norm_mul, norm_inv,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_pos ha]
    calc
      _ ≤ a⁻¹ * (t * a) := mul_le_mul_of_nonneg_left hh' (inv_nonneg.mpr ha.le)
      _ = t := by
        calc
          _ = t * (a⁻¹ * a) := by ring
          _ = _ := by rw [inv_mul_cancel₀ ha.ne', mul_one]
  have hRMT₂ : 2 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) := by linarith
  have hσeq : 2 * σ / 2 = σ := by ring
  have hSumP' : ∑ z : Bp T, Real.exp (-((2 * σ) / 2 * dB T p z)) ≤ cₛ := by
    simpa only [hσeq] using hSumP
  have hDiv := clipped_vector_elliptic_divergence_holder (S := T) U F hRMT₂ hρ
    (show 0 ≤ 2 * σ by positivity) hσρ hρ' hBv hc hBₛ hZ₀ hZβ ht hH hKer hKH hsumρ
    (fun ν x Z => (hU ν x Z).1) y p hy hSumP' (fun x => ζ x * h x)
    hζ (fun x => (h x : ℂ)) J i hSlope hJ hSrc
  have hRj := vector_dirichlet_transposed_elliptic_remainder_holder hM hR hme heM hD q
    hG hq hM2 hML hRMS hn hFine U J hH hK hJ hU h1 hC₁ h2 hC₂ hα hα' hω
    hβ₀ hβ₁ hρ hσ hBv hBg hA hZ₀ hZβ X g hg hRMT hwide hX hagree hQ y p ζ i
    hTrans hζ hρ' hKer hRate hsum hSrc
  let u (x : Fine) := (ζ x : ℂ) • HL h (F DJ) i x
  let v (x : Fine) := (ζ x : ℂ) • HL h (F (KJ - DJ)) i x
  have hu : (fun (_ : Unit) x => ((ζ x * h x : ℝ) : ℂ) • F DJ i x) = fun (_ : Unit) x => u x := by
    funext _ x
    simp only [u, HL_apply, hmul, Complex.ofReal_mul, mul_smul]
  have hSplit : (fun (_ : Unit) x => (ζ x : ℂ) • HL h (F KJ) i x) =
      fun (_ : Unit) x => u x + v x := by
    funext _ x
    have hsumJ : DJ + (KJ - DJ) = KJ := by abel
    conv_lhs => rw [← hsumJ]
    simp only [u, v, map_add, Pi.add_apply, smul_add]
  change holderNorm T.L (T.toDomSeq.sc y.1) U β
    (fun (_ : Unit) x => (ζ x : ℂ) • HL h (F KJ) i x) ≤ _
  rw [hSplit]
  have hdu := (congrArg (holderNorm T.L (T.toDomSeq.sc y.1) U β) hu).symm.le.trans hDiv
  refine (holderNorm_add_le' u v).trans ((add_le_add hdu hRj).trans ?_)
  dsimp only at *
  simp only [hσeq]
  let Cₛ := (4 * Real.sqrt N * Bv * c * T.L) *
    Real.exp (3 * ρ + (2 * σ) * (16 * T.L + 2) + Real.log T.L * (8 * T.L))
  have hcₛ : 0 ≤ cₛ := (Finset.sum_nonneg (fun _ _ => (Real.exp_pos _).le)).trans hSumP
  have hx : 12 * (Bₛ * (Z₀ + Zβ) + Z₀ * Cₛ) * (a * aB T y) * t * H * cₛ *
      Real.exp (2 * σ * (8 * T.L + 2) - σ * dB T y p) ≤
      12 * (Bₛ * (Z₀ + Zβ) + Z₀ * Cₛ) * (k₁ * l / l ^ S.mM) * H * cₛ *
      Real.exp (2 * σ * (8 * T.L + 2) - σ * dB T y p) := by
    calc
      _ = (12 * (Bₛ * (Z₀ + Zβ) + Z₀ * Cₛ) * H * cₛ * Real.exp
        (2 * σ * (8 * T.L + 2) - σ * dB T y p)) * (a * aB T y * t) := by ring
      _ ≤ _ * (k₁ * l / l ^ S.mM) :=
        mul_le_mul_of_nonneg_left hScale (by dsimp only [Cₛ]; positivity)
      _ = _ := by ring
  refine (add_le_add hx (le_refl _)).trans_eq ?_
  rw [show Real.exp (2 * σ * (8 * T.L + 2) - σ * dB T y p) =
    Real.exp (2 * σ * (8 * T.L + 2)) * Real.exp (-(σ * dB T y p)) by
      rw [sub_eq_add_neg, Real.exp_add]]
  dsimp only [Cₛ, k₁, l, dB]
  ring

end WalkLocal
end CoreLean
