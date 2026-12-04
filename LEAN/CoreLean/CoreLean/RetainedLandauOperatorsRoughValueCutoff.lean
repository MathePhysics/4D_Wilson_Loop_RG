import CoreLean.RetainedLandauDivergenceLocal
import CoreLean.RetainedLandauOperatorsCutoff
import CoreLean.RetainedGlobalHolder

/-! Cutoff Hölder values for weighted one-forms with a full field bound. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceOperators PairConcrete SmallFieldBlocks SFBounds Transports
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)
local notation "spacing[" p "]" => (a0 S * aB S p)
local notation "wt[" ρ "," y "," p "]" => Real.exp (ρ * dB S y p)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2900000 in
-- Transfer the same weighted value and derivative envelopes to all output cutoffs.
/-- A full weighted field estimate gives order-minus-one value Hölder
estimates in the moved and reference transports for every block cutoff. -/
theorem retained_landau_value_cutoff_of_weighted_field {G : GaugeGroup N}
    {D : Set Fine} (hWide : WideDom S D) (U V : Config N (SequenceAverages.N0 S))
    (X A : Forms) {α ρ β M : ℝ} (hU : LatticeKappa.IsGField G U)
    (hα : 0 ≤ α) (hαs : 32 * (S.L : ℝ) * α ≤ 1)
    (hReg : RegCovFieldOn S (nearD S D) U X α)
    (hMove : V = AverageHolo.moveC U (truncD S D X))
    (hRM : 8 * (S.L : ℝ)^2 ≤ RM) (hρ : 0 ≤ ρ) (hβ : 0 ≤ β) (hβ₁ : β ≤ 1) (hM : 0 ≤ M)
    (hTrans : ∀ y : Bp S, VectorBlockTransports S V y 2)
    (y base : Bp S) (i : Fin 4) (ζ : Fine → ℝ) {Z₀ Zβ : ℝ}
    (hZ₀ : 0 ≤ Z₀) (hZβ : 0 ≤ Zβ) (hζ : BlockHolderCutoff S y β ζ Z₀ Zβ)
    (hA : dirichletWeightedFieldNorm V ρ base A ≤ M) :
    let E := (S.L : ℝ)^3 * Real.exp (ρ * (8 * S.L + 2))
    ScalarCutoffHolderBound U V y β (fun x => (ζ x : ℂ) • A i x)
      (24 * E * (Z₀ + Zβ) * M / (wt[ρ,y,base] * spacing[y])) := by
  intro E
  let w (p : Bp S) := wt[ρ,p,base]
  have hw : landauWeightOfRate ρ w := by
    refine ⟨fun _ => Real.exp_pos _, fun p q => ?_⟩
    dsimp only [w]
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_left (S.dF_triangle p.val q.val base.val) hρ
    simpa only [dB, mul_add] using h
  have hs (p : Bp S) : 0 < spacing[p] := mul_pos (a0_pos S) (aB_pos S p)
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  let L₀ (p : Bp S) := E * M / (w p * spacing[p])
  have hL₀ (p : Bp S) : 0 ≤ L₀ p :=
    div_nonneg (mul_nonneg hE hM) (mul_nonneg (hw.1 p).le (hs p).le)
  obtain ⟨hv, hg⟩ := (dirichletWeightedFieldNorm_le_iff V ρ base A).mp hA
  have hValue (j : Fin 4) (x : Fine) : landauSiteWeight w x * vectorBlockSpacing S x ^ 1 * ‖A j x‖ ≤ M := by
    let p : Bp S := ⟨bc S.toDomSeq x, bc_mem_detB S x⟩
    have h := hv p j x (mem_blk_bc S x)
    simpa only [landauSiteWeight, vectorBlockSpacing, w, aB, p, sc_bc, pow_one] using h
  have hGrad (j : Fin 4) (b : Bool) (κ : Fin 4) (x : Fine) :
      landauSiteWeight w x * vectorBlockSpacing S x ^ (1 + 1) * ‖physicalScalarDifference S V b κ (A j) x‖ ≤ M := by
    let p : Bp S := ⟨bc S.toDomSeq x, bc_mem_detB S x⟩
    have he : physicalScalarDifference S V b κ (A j) x = vectorSignedDiff b (aC S) V κ A j x := by
      cases b <;> simp [physicalScalarDifference_apply, vectorSignedDiff_apply, signedDiff, aC]
    rw [he]
    simpa only [landauSiteWeight, vectorBlockSpacing, w, aB, p, sc_bc] using
      hg p b j κ x (mem_blk_bc S x)
  have hEnv (p : Bp S) (j : Fin 4) := retained_landau_scalar_local_holder_of_gradient V hρ hβ hβ₁ hM hRM
    w hw p (hTrans p) (A j) 1 (by norm_num) (hValue j) (hGrad j)
  have hLoc : landauLocalHolderNorm V w β (-1) A ≤ 3 * E * M := by
    apply retained_local_holder_norm_le V w (fun p => (hw.1 p).le) β (-1) A L₀ (fun p => 2 * L₀ p) _
      hL₀ (fun p => mul_nonneg (by norm_num) (hL₀ p))
    · intro p j x hx; simpa only [L₀, pow_one] using (hEnv p j).1 x hx
    · intro p j x z path hx _ _ hd hp
      exact ((hEnv p j).2 x z path hx hd hp).trans_eq (by dsimp only [L₀]; rw [pow_one]; ring)
    · intro p
      apply le_of_eq
      rw [show -(-1 : ℝ) = 1 by norm_num, Real.rpow_one]
      dsimp only [L₀]
      field_simp [(hw.1 p).ne', (a0_pos S).ne', (aB_pos S p).ne'] <;> ring
  have hTransport (x z : Fine) (path : List (Bond (SequenceAverages.N0 S)))
      (hz : Blocks.dinf z y.1 < S.L ^ S.toDomSeq.sc y.1)
      (hd : Blocks.d1 x z ≤ S.L ^ S.toDomSeq.sc y.1) (hp : IsShortest x z path) :
      ‖Ad (V.hol path) (A i z)‖ ≤ 2 * ‖A i z‖ :=
    hTrans y x path (Or.inr (by rwa [hp.2.1])) hp.1 (hp.2.2.le.trans hd) (A i z)
  let H := 6 * E * (Z₀ + Zβ) * M / (w y * spacing[y])
  have hH : 0 ≤ H := div_nonneg (by positivity) (mul_nonneg (hw.1 y).le (hs y).le)
  have hCut : scalarCutoffNorm V y β ζ (A i) ≤ H := by
    have h := landauScalarCutoffNorm_le_localHolder V w (fun p => (hw.1 p).le) y β (-1) ζ A i
      hζ hZ₀ hZβ (by norm_num) hTransport
    have hScale₀ := Real.rpow_nonneg (hs y).le (-1 : ℝ)
    have h₀ := h.trans (mul_le_mul_of_nonneg_left hLoc (by positivity))
    apply (le_div_iff₀ (mul_pos (hw.1 y) (hs y))).2
    rw [Real.rpow_neg_one] at h₀
    calc
      _ = spacing[y] * (w y * scalarCutoffNorm V y β ζ (A i)) := by ring
      _ ≤ spacing[y] * ((Z₀ + Zβ * 2) * spacing[y]⁻¹ * (3 * E * M)) :=
        mul_le_mul_of_nonneg_left h₀ (hs y).le
      _ = (Z₀ + Zβ * 2) * (3 * E * M) := by field_simp [(a0_pos S).ne', (aB_pos S y).ne'] <;> ring
      _ ≤ _ := by nlinarith only [mul_nonneg hZ₀ (mul_nonneg hE hM)]
  have hRM' : 3 * (S.L : ℝ) ≤ RM := by
    have hL : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
    nlinarith only [hRM, hL, sq_nonneg ((S.L : ℝ) - 3)]
  have hReal := scalarCutoffNorm_background_le G hWide hRM' U hU X hα hαs hReg y hβ₁ ζ hζ (A i)
  rw [← hMove] at hReal
  have hLoss : 1 + 12 * (S.L : ℝ) * α ≤ 2 := by nlinarith only [hαs]
  have hRealSize : scalarCutoffNorm U y β ζ (A i) ≤ 2 * H :=
    hReal.trans ((mul_le_mul_of_nonneg_right hLoss (by
      exact add_nonneg holderNorm_nonneg (norm_nonneg _))).trans
      (mul_le_mul_of_nonneg_left hCut (by norm_num)))
  let v : Fine → Mat := fun x => (ζ x : ℂ) • A i x
  have hLocV : holderNorm S.L (S.toDomSeq.sc y.1) V β (fun (_ : Unit) => v) + ‖v‖ ≤ H := hCut
  have hLocU : holderNorm S.L (S.toDomSeq.sc y.1) U β (fun (_ : Unit) => v) ≤ 2 * H :=
    (le_add_of_nonneg_right (norm_nonneg v)).trans hRealSize
  have hSup (x : Fine) : ‖v x‖ ≤ H :=
    (norm_le_pi_norm v x).trans ((le_add_of_nonneg_left holderNorm_nonneg).trans hLocV)
  have hUG (j x) : (U j x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ := G.unitary _ (hU j x)
  have hPath (path : List (Bond (SequenceAverages.N0 S))) (Z : Mat) : ‖Ad (U.hol path) Z‖ ≤ ‖Z‖ :=
    (SupportCont.opNorm_Ad_unitary (hol_unitary U hUG path) _).le
  have hGlobal := holderNorm_global_of_block U S.L (S.toDomSeq.sc y.1) S.k S.Lpos
    hβ (by positivity : 0 ≤ 2 * H) hH hPath (fun (_ : Unit) => v) hLocU (fun _ => hSup)
  change holderNorm S.L S.k U β (fun (_ : Unit) => v) ≤
    (((S.L : ℝ) ^ S.k) / aB S y) ^ β * (2 * H + 2 * H) at hGlobal
  rw [holder_global_spacing_factor] at hGlobal
  have hOut : 24 * E * (Z₀ + Zβ) * M / (w y * spacing[y]) = 4 * H := by dsimp only [H]; ring
  change ScalarCutoffHolderBound U V y β v (24 * E * (Z₀ + Zβ) * M / (w y * spacing[y]))
  rw [hOut]
  exact ⟨hLocV.trans (by linarith), hGlobal.trans_eq (by ring)⟩

end

end CoreLean.WalkLocal
