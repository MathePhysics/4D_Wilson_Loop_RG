module

public import CoreLean.WilsonLoop.Core.DeltaPiCurrent
public import CoreLean.WilsonLoop.Core.LandauOperatorsTendsto
public import CoreLean.WilsonLoop.Core.LevelSecondOrder

/-!
# The second correction by the current on the `𝔤`-valued forms

Core `def:landau-operators`(iii) defines `Δ^{(2)}` as the symmetric operator of the form
`2⟨H 𝖢^{(2)}(A), J⟩`, and `Δ^{(2)}_π = 𝒫^T Δ^{(2)} 𝒫`.  On the `𝔤`-valued `1`-forms, where `H`
and `J` are real, the form of `Δ^{(2)}` is
`⟪f, Δ^{(2)} g⟫ = ⟪𝖢^{(2)}(f, g), Hᵀ J⟫ + ⟪𝖢^{(2)}(g, f), Hᵀ J⟫`: the powers of the spacing in the
pairings cancel.

## Main statements

* `GaugeGroup.LieSpace.projL2_apply_of_valL2`: a complex linear map which is real on the
  `𝔤`-valued functions commutes with the projection onto them.
* `PairConcrete.inner_compressForm1L2_Delta2`: the form of `Δ^{(2)}`.
* `PairConcrete.pairForm1_Delta2pi`, `PairConcrete.compressForm1L2_Delta2pi`:
  `Δ^{(2)}_π = 𝒫ᵀ Δ^{(2)} 𝒫` for the compressions.

## References

Core `def:landau-operators`(ii), (iii).
-/

@[expose] public section

open LinearMap
open scoped RealInnerProductSpace

noncomputable section

namespace CoreLean

open CompressedInverse ConcretePairing GaugeGroup GaugeGroup.LieSpace Lattices PairConcrete
  SequenceIndex SequenceAverages SequenceOperators WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)

local notation "curryF" n:max => LinearEquiv.curry ℂ (Matrix (Fin N) (Fin N) ℂ) (Fin 4) (Site n)

omit [NeZero N] in
/-- The projection onto the `𝔤`-valued functions vanishes on `i𝔤`. -/
theorem GaugeGroup.LieSpace.projL2_I_smul_valL2 {ι : Type*} (f : LieSpace.L2 hG ι) :
    projL2 hG ι (Complex.I • valL2 hG ι f) = 0 :=
  WithLp.ofLp_injective 2 <| funext fun _ ↦ proj_I_smul_val _

variable {hG} in
/-- **A complex linear map which is real on the `𝔤`-valued functions commutes with the projection
onto them**, if it reads only the projection `π` onto `𝔤^c`: `𝔤^c = 𝔤 ⊕ i𝔤`, and `i𝔤` is
orthogonal to `𝔤`. -/
theorem GaugeGroup.LieSpace.projL2_apply_of_valL2 {ι κ : Type*}
    {T : (ι → Matrix (Fin N) (Fin N) ℂ) →ₗ[ℂ] (κ → Matrix (Fin N) (Fin N) ℂ)}
    {H : LieSpace.L2 hG ι →ₗ[ℝ] LieSpace.L2 hG κ}
    (hT : ∀ f, T (valL2 hG ι f) = valL2 hG κ (H f)) (hπ : ∀ C, T (piFun hG ι C) = T C)
    (C : ι → Matrix (Fin N) (Fin N) ℂ) : projL2 hG κ (T C) = H (projL2 hG ι C) := by
  have hC : ∀ i, piFun hG ι C i ∈ G.lieC := fun i ↦ proj_mem hG (C i)
  choose X hX Y hY hXY using hC
  have hc : piFun hG ι C = valL2 hG ι (projL2 hG ι X) + Complex.I • valL2 hG ι (projL2 hG ι Y) := by
    rw [valL2_projL2_of_mem hX, valL2_projL2_of_mem hY]
    exact funext hXY
  have hp : projL2 hG ι C = projL2 hG ι X := by
    rw [show projL2 hG ι C = projL2 hG ι (piFun hG ι C) from
      WithLp.ofLp_injective 2 <| funext fun i ↦ (proj_piProj (C i)).symm, hc, map_add,
      projL2_I_smul_valL2, add_zero, projL2_valL2]
  rw [← hπ C, hc, map_add, map_smul, hT, hT, map_add,
    projL2_I_smul_valL2, add_zero, projL2_valL2, hp]

omit [NeZero N] in
/-- **The real part of the pairing of a `𝔤`-valued `1`-form with any `1`-form** at a real spacing
`a` is `a⁴` times the scalar product with the projection (Core `eq:pairing`). -/
theorem GaugeGroup.LieSpace.re_pairForm1_valForm1L2_proj {n : ℕ} [NeZero n] (a : ℝ)
    (f : LieSpace.L2 hG (Fin 4 × Site n)) (B : Form1 N n) :
    (pairForm1 (a : ℂ) (valForm1L2 hG n f) B).re = a ^ 4 * ⟪f, projForm1L2 hG n B⟫ := by
  rw [pairForm1_apply, pair1_eq_pow_mul_pair1_one, ← Complex.ofReal_pow, Complex.re_ofReal_mul,
    inner_projForm1L2]

namespace PairConcrete

variable {S : SeqDom} {d : Data S N}

/-- **The form of `Δ^{(2)}` on the `𝔤`-valued `1`-forms** (Core `def:landau-operators`(iii)):
`⟪f, Δ^{(2)} g⟫ = ⟪𝖢^{(2)}(f, g), Hᵀ J⟫ + ⟪𝖢^{(2)}(g, f), Hᵀ J⟫`, for a real current `J` and an
operator `H` which is real on the `𝔤`-valued functions. -/
theorem inner_compressForm1L2_Delta2
    {H : LieSpace.L2 hG (LBond S) →ₗ[ℝ] LieSpace.L2 hG (Fin 4 × Site (SequenceAverages.N0 S))}
    (hH : ∀ B, Hpi S hG d (valL2 hG _ B) = valForm1L2 hG _ (H B))
    (hJ : ∀ μ x, d.J μ x ∈ G.lie)
    (f g : LieSpace.L2 hG (Fin 4 × Site (SequenceAverages.N0 S))) :
    ⟪f, compressForm1L2 hG ((Delta2 S hG d).restrictScalars ℝ) g⟫ =
      ⟪d.secondOrderL2 hG f g, H.adjoint (projForm1L2 hG _ d.J)⟫ +
        ⟪d.secondOrderL2 hG g f, H.adjoint (projForm1L2 hG _ d.J)⟫ := by
  have hπ (C : LBond S → Matrix (Fin N) (Fin N) ℂ) :
      Hpi S hG d (piFun hG (LBond S) C) = Hpi S hG d C := by
    simp only [Hpi, Hop, LinearMap.comp_apply, cinv_P (piFun_idem hG (LBond S))]
  have hp (C : LBond S → Matrix (Fin N) (Fin N) ℂ) :
      projForm1L2 hG _ (Hpi S hG d C) = H (projL2 hG _ C) :=
    projL2_apply_of_valL2 (T := (curryF (SequenceAverages.N0 S)).symm.toLinearMap ∘ₗ Hpi S hG d)
      (fun B ↦ congrArg (curryF (SequenceAverages.N0 S)).symm (hH B))
      (fun C ↦ congrArg (curryF (SequenceAverages.N0 S)).symm (hπ C)) C
  have hβ (A B : LieSpace.L2 hG (Fin 4 × Site (SequenceAverages.N0 S))) :
      (beta2 S hG d (valForm1L2 hG _ A) (valForm1L2 hG _ B)).re =
        2 * (a0 S ^ 4 * ⟪d.secondOrderL2 hG A B, H.adjoint (projForm1L2 hG _ d.J)⟫) := by
    have e : beta2 S hG d (valForm1L2 hG _ A) (valForm1L2 hG _ B) =
        ((2 : ℝ) : ℂ) * pairForm1 (aC S) (valForm1L2 hG _ (projForm1L2 hG _ d.J))
          (Hpi S hG d (C2 S d.inN d.log d.U (valForm1L2 hG _ A) (valForm1L2 hG _ B))) := by
      rw [valForm1L2_projForm1L2_of_mem hJ, pairForm1_symm, Complex.ofReal_ofNat]
      simp only [beta2, LinearMap.compr₂_apply, LinearMap.comp_apply, LinearMap.smul_apply,
        map_smul, smul_eq_mul]
      rfl
    rw [e, Complex.re_ofReal_mul, re_pairForm1_valForm1L2_proj, hp, LinearMap.adjoint_inner_right,
      real_inner_comm]
    rfl
  refine mul_left_cancel₀ (pow_pos (a0_pos S) 4).ne' ?_
  have h := congrArg Complex.re (symOp_spec (hE := pairForm1_nondegenerate (a0_pos S))
    (β := beta2 S hG d) (valForm1L2 hG _ g) (valForm1L2 hG _ f))
  rw [show (2 : ℂ)⁻¹ = ((2⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul, Complex.add_re,
    hβ, hβ, pairForm1_symm, re_pairForm1_valForm1L2_proj] at h
  refine Eq.trans h ?_
  ring

/-- **The form of `Δ^{(2)}_π = 𝒫^T Δ^{(2)} 𝒫`** (Core `def:landau-operators`(iii)): that of
`Δ^{(2)}` at `𝒫A`, `𝒫B` (upstream's `PcalT_transpose`). -/
theorem pairForm1_Delta2pi (hK : d.InnerLandauInvertible hG)
    (A B : Form1 N (SequenceAverages.N0 S)) :
    pairForm1 (aC S) A (Delta2pi S hG d B) =
      pairForm1 (aC S) (Pcal S hG d A) (Delta2 S hG d (Pcal S hG d B)) := by
  rw [Delta2pi, LinearMap.comp_apply, LinearMap.comp_apply, pairForm1_symm,
    SequenceSymmetry.PcalT_transpose S hG d hK.isUnit_deltaP hK.isUnit_mop, pairForm1_symm]

/-- **`Δ^{(2)}_π = 𝒫ᵀ Δ^{(2)} 𝒫`** for the real compressions (Core `def:landau-operators`(iii)), at
a pair where `𝒫` preserves `𝔤` and the inverses in it exist. -/
theorem compressForm1L2_Delta2pi (hΩ : d.ΩD = Set.univ) (hV : LatticeKappa.IsGField G d.U)
    (hT : HasTransportsIn G S d.inN d.log d.U) (hK : d.InnerLandauInvertible hG) :
    compressForm1L2 hG ((Delta2pi S hG d).restrictScalars ℝ) =
      (compressForm1L2 hG ((Pcal S hG d).restrictScalars ℝ)).adjoint ∘ₗ
        compressForm1L2 hG ((Delta2 S hG d).restrictScalars ℝ) ∘ₗ
          compressForm1L2 hG ((Pcal S hG d).restrictScalars ℝ) := by
  have hP f : valForm1L2 hG _ (compressForm1L2 hG ((Pcal S hG d).restrictScalars ℝ) f) =
      Pcal S hG d (valForm1L2 hG _ f) :=
    valForm1L2_compressForm1L2_of_mapsTo (T := (Pcal S hG d).restrictScalars ℝ)
      (Pcal_valForm1L2_mem hG hΩ hV hT) f
  have hE (T : Module.End ℂ (Form1 N (SequenceAverages.N0 S)))
      (f g : LieSpace.L2 hG (Fin 4 × Site (SequenceAverages.N0 S))) :
      a0 S ^ 4 * ⟪f, compressForm1L2 hG (T.restrictScalars ℝ) g⟫ =
        (pairForm1 (aC S) (valForm1L2 hG _ f) (T (valForm1L2 hG _ g))).re :=
    (re_pairForm1_valForm1L2_proj hG (a0 S) f _).symm
  refine LinearMap.ext fun g ↦ ext_inner_left ℝ fun f ↦
    mul_left_cancel₀ (pow_pos (a0_pos S) 4).ne' ?_
  rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right, LinearMap.comp_apply, hE, hE, hP, hP,
    pairForm1_Delta2pi hG hK]

end PairConcrete

end CoreLean
